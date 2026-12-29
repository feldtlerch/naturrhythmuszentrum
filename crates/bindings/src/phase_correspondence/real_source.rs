// SPDX-License-Identifier: AGPL-3.0-only
//! A pre-freeze builder lends only checked Real phase source coordinates.

use std::cell::RefMut;

use nrz_cas::{
    Cas, CheckedPhaseSource, Handle, PhaseSource, check_phase_source, limits::Budget,
    syntax::Operator,
};

use crate::{CheckedExpression, Context, Declaration, Role};

use super::PhaseCorrespondenceError;

/// Resource location for one source-coordinate request.
const AT: nrz_cas::Location = nrz_cas::Location::new("bindings real phase source proof");

impl Context {
    /// Lend a checked Real pair and declared direct Input coordinates to a proof.
    ///
    /// The closure runs in the producing store before this builder is frozen.
    /// Composite coordinates are available only as the checked phase source.
    ///
    /// # Errors
    /// Refuses stale or foreign checks, mismatched physical kinds, non-Input
    /// leaves, unsupported source shapes, or exhausted cumulative resources.
    pub fn with_real_phase_source<T>(
        &self,
        a: &CheckedExpression,
        b: &CheckedExpression,
        direct_inputs: &[&CheckedExpression],
        budget: &mut Budget,
        operation: impl FnOnce(
            &mut Cas,
            &Handle,
            &CheckedPhaseSource,
            &[Handle],
            &mut Budget,
        ) -> Result<T, PhaseCorrespondenceError>,
    ) -> Result<T, PhaseCorrespondenceError> {
        budget.with_work_phase("bindings.phase", "real phase source proof", |budget| {
            let count =
                u64::try_from(direct_inputs.len()).map_err(|_| PhaseCorrespondenceError::Source)?;
            let visits = 3_u64
                .checked_add(count)
                .ok_or(PhaseCorrespondenceError::Source)?;
            budget.work(visits, AT)?;
            let mut inspected = 0_u64;
            let admitted =
                self.checked_real_phase_source(a, b, direct_inputs, budget, &mut inspected);
            tracing::event!(name: "nrz.layout", target: "nrz::work", tracing::Level::TRACE,
                family = "bindings.phase", operation = "real phase source proof",
                tariff_revision = 1_u64, phase = "admission", action = "metadata-visit",
                count = inspected, unit = "records",
                outcome = if admitted.is_ok() { "completed" } else { "refused" },
                complete = true, loss = false);
            let (mut cas, checked, coordinates) = admitted?;
            operation(&mut cas, &self.semantic, &checked, &coordinates, budget)
        })
    }

    /// Validate the two components and the supplied declared Input leaves.
    fn checked_real_phase_source<'a>(
        &'a self,
        a: &CheckedExpression,
        b: &CheckedExpression,
        direct_inputs: &[&CheckedExpression],
        budget: &mut Budget,
        inspected: &mut u64,
    ) -> Result<(RefMut<'a, Cas>, CheckedPhaseSource, Vec<Handle>), PhaseCorrespondenceError> {
        *inspected += 1;
        self.validate_checked(a)?;
        *inspected += 1;
        self.validate_checked(b)?;
        if a.descriptor().role() != Role::Difference
            || b.descriptor().role() != Role::Difference
            || a.descriptor().kind() != b.descriptor().kind()
        {
            return Err(PhaseCorrespondenceError::Components);
        }
        let cas = self.engine()?;
        let checked = check_phase_source(
            &cas,
            PhaseSource::RealPair {
                a: a.coordinates.clone(),
                b: b.coordinates.clone(),
            },
            budget,
        )?;
        let mut coordinates = Vec::new();
        coordinates
            .try_reserve_exact(direct_inputs.len())
            .map_err(|_| PhaseCorrespondenceError::Source)?;
        for input in direct_inputs {
            *inspected += 1;
            self.validate_checked(input)?;
            if input.descriptor().role() != Role::Difference || input.nodes().len() != 1 {
                return Err(PhaseCorrespondenceError::Source);
            }
            let (operator, _) = cas.expression(&input.original().syntax, budget)?;
            let Operator::Free(name) = operator else {
                return Err(PhaseCorrespondenceError::Source);
            };
            if !matches!(self.declarations.get(name), Some(Declaration::Input { .. })) {
                return Err(PhaseCorrespondenceError::Source);
            }
            coordinates.push(input.coordinates.clone());
        }
        Ok((cas, checked, coordinates))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Declaration, Descriptor, Evidence, ExponentPolicy, Kind, Measure, Registry};
    use nrz_cas::{limits::Limits, syntax::Environment};

    type TestResult = Result<(), Box<dyn std::error::Error>>;
    use std::sync::{Arc, Mutex};

    /// Fields required of one admitted or refused layout event.
    #[derive(Default)]
    #[expect(
        clippy::struct_excessive_bools,
        reason = "the event contract has independent fields"
    )]
    struct LayoutFields {
        family: bool,
        operation: bool,
        revision: bool,
        phase: bool,
        action: bool,
        count: bool,
        unit: bool,
        outcome: Option<String>,
        complete: bool,
        loss: bool,
    }

    impl tracing::field::Visit for LayoutFields {
        fn record_str(&mut self, field: &tracing::field::Field, value: &str) {
            match field.name() {
                "family" => self.family = value == "bindings.phase",
                "operation" => self.operation = value == "real phase source proof",
                "phase" => self.phase = value == "admission",
                "action" => self.action = value == "metadata-visit",
                "unit" => self.unit = value == "records",
                "outcome" => self.outcome = Some(value.to_owned()),
                _ => {}
            }
        }

        fn record_u64(&mut self, field: &tracing::field::Field, value: u64) {
            match field.name() {
                "tariff_revision" => self.revision = value == 1,
                "count" => self.count = true,
                _ => {}
            }
        }

        fn record_bool(&mut self, field: &tracing::field::Field, value: bool) {
            match field.name() {
                "complete" => self.complete = value,
                "loss" => self.loss = !value,
                _ => {}
            }
        }

        fn record_debug(&mut self, _field: &tracing::field::Field, _value: &dyn std::fmt::Debug) {}
    }

    /// Retain the required event fields without pinning a diagnostic count.
    struct LayoutObserver(Arc<Mutex<Vec<LayoutFields>>>);

    impl tracing::Subscriber for LayoutObserver {
        fn enabled(&self, metadata: &tracing::Metadata<'_>) -> bool {
            metadata.name() == "nrz.layout"
        }

        fn new_span(&self, _attributes: &tracing::span::Attributes<'_>) -> tracing::span::Id {
            tracing::span::Id::from_u64(1)
        }

        fn record(&self, _span: &tracing::span::Id, _values: &tracing::span::Record<'_>) {}
        fn record_follows_from(&self, _span: &tracing::span::Id, _follows: &tracing::span::Id) {}

        fn event(&self, event: &tracing::Event<'_>) {
            let mut fields = LayoutFields::default();
            event.record(&mut fields);
            self.0
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .push(fields);
        }

        fn enter(&self, _span: &tracing::span::Id) {}
        fn exit(&self, _span: &tracing::span::Id) {}
    }

    /// Assert the event contract without asserting the number of visited records.
    fn event_fields(seen: &Arc<Mutex<Vec<LayoutFields>>>, outcome: &str) {
        let events = seen
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        assert_eq!(events.len(), 1);
        let event = &events[0];
        assert!(event.family && event.operation && event.revision);
        assert!(event.phase && event.action && event.count && event.unit);
        assert!(event.complete && event.loss);
        assert_eq!(event.outcome.as_deref(), Some(outcome));
        drop(events);
    }

    fn checked(
        context: &Context,
        name: &str,
    ) -> Result<CheckedExpression, Box<dyn std::error::Error>> {
        Ok(context.check(&context.parse(name, name)?)?)
    }

    /// The builder lends only checked direct Input leaves and retains prior Work.
    /// ´test:unit:real-phase-source-direct-inputs´
    #[test]
    #[expect(
        clippy::many_single_char_names,
        reason = "source labels mirror the original expressions"
    )]
    #[expect(
        clippy::too_many_lines,
        reason = "the source and refusal checks share one producing context"
    )]
    fn real_phase_source_direct_inputs() -> TestResult {
        let mut context = Context::new(
            Registry::new(ExponentPolicy::Rational),
            Limits::default(),
            Environment {
                declarations: ["a", "b", "c", "d", "p"]
                    .into_iter()
                    .map(|name| nrz_cas::syntax::Declaration {
                        key: name.into(),
                        display_name: name.into(),
                        sort: nrz_cas::syntax::Sort::Value(nrz_cas::syntax::AtomicSort::Scalar(
                            nrz_cas::syntax::Field::Real,
                        )),
                    })
                    .collect(),
                ..Environment::default()
            },
        )?;
        for name in ["a", "b"] {
            context.declare(
                name.into(),
                Declaration::Input {
                    descriptor: Descriptor::ratio(),
                    nonzero: false,
                    evidence: Evidence::default(),
                },
            )?;
        }
        context.declare(
            "c".into(),
            Declaration::Constant {
                descriptor: Descriptor::ratio(),
                value: nrz_cas::Rational::one(),
                evidence: Evidence::default(),
            },
        )?;
        for (name, role) in [("d", Role::Difference), ("p", Role::Point)] {
            context.declare(
                name.into(),
                Declaration::Input {
                    descriptor: Descriptor::new(Kind::Angle, Measure::coherent(), role)?,
                    nonzero: false,
                    evidence: Evidence::default(),
                },
            )?;
        }
        let a = checked(&context, "a")?;
        let b = checked(&context, "b")?;
        let c = checked(&context, "c")?;
        let d = checked(&context, "d")?;
        let p = checked(&context, "p")?;
        let mut budget = Budget::new(Limits::default())?;
        budget.work(7, AT)?;
        let completed = Arc::new(Mutex::new(Vec::new()));
        let result =
            crate::observer_dispatch::with_observer(LayoutObserver(Arc::clone(&completed)), || {
                context.with_real_phase_source(
                    &a,
                    &b,
                    &[&a, &b],
                    &mut budget,
                    |_cas, semantic, _source, coordinates, _budget| {
                        assert_eq!(coordinates.len(), 2);
                        let _ = semantic;
                        Ok(())
                    },
                )
            });
        result?;
        event_fields(&completed, "completed");
        let refused = Arc::new(Mutex::new(Vec::new()));
        let bad =
            crate::observer_dispatch::with_observer(LayoutObserver(Arc::clone(&refused)), || {
                context.with_real_phase_source(
                    &a,
                    &b,
                    &[&p],
                    &mut Budget::new(Limits::default())?,
                    |_cas, _semantic, _source, _coordinates, _budget| Ok(()),
                )
            });
        assert!(matches!(bad, Err(PhaseCorrespondenceError::Source)));
        event_fields(&refused, "refused");
        assert!(budget.usage().work > 12);
        assert!(matches!(
            context.with_real_phase_source(
                &a,
                &b,
                &[&c],
                &mut Budget::new(Limits::default())?,
                |_cas, _semantic, _source, _coordinates, _budget| Ok(())
            ),
            Err(PhaseCorrespondenceError::Source)
        ));
        for (left, right) in [(&p, &b), (&a, &d)] {
            assert!(matches!(
                context.with_real_phase_source(
                    left,
                    right,
                    &[],
                    &mut Budget::new(Limits::default())?,
                    |_cas, _semantic, _source, _coordinates, _budget| Ok(())
                ),
                Err(PhaseCorrespondenceError::Components)
            ));
        }
        assert!(matches!(
            context.with_real_phase_source(
                &a,
                &b,
                &[&p],
                &mut Budget::new(Limits::default())?,
                |_cas, _semantic, _source, _coordinates, _budget| Ok(())
            ),
            Err(PhaseCorrespondenceError::Source)
        ));
        let composite = checked(&context, "a+b")?;
        assert!(matches!(
            context.with_real_phase_source(
                &a,
                &b,
                &[&composite],
                &mut Budget::new(Limits::default())?,
                |_cas, _semantic, _source, _coordinates, _budget| Ok(())
            ),
            Err(PhaseCorrespondenceError::Source)
        ));
        let mut short = Budget::new(Limits {
            work: 10,
            ..Limits::default()
        })?;
        short.work(7, AT)?;
        assert!(matches!(
            context.with_real_phase_source(
                &a,
                &b,
                &[&a],
                &mut short,
                |_cas, _semantic, _source, _coordinates, _budget| Ok(())
            ),
            Err(PhaseCorrespondenceError::Algebra(_))
        ));
        assert_eq!(short.usage().work, 7);
        let full = budget.usage().work;
        let mut exact = Budget::new(Limits {
            work: full,
            ..Limits::default()
        })?;
        exact.work(7, AT)?;
        context.with_real_phase_source(
            &a,
            &b,
            &[&a, &b],
            &mut exact,
            |_cas, _semantic, _source, _coordinates, _budget| Ok(()),
        )?;
        assert_eq!(exact.usage().work, full);
        let mut one_below = Budget::new(Limits {
            work: full - 1,
            ..Limits::default()
        })?;
        one_below.work(7, AT)?;
        assert!(matches!(
            context.with_real_phase_source(
                &a,
                &b,
                &[&a, &b],
                &mut one_below,
                |_cas, _semantic, _source, _coordinates, _budget| Ok(())
            ),
            Err(PhaseCorrespondenceError::Algebra(_))
        ));
        assert!(one_below.usage().work >= 7);
        context.declare("note".into(), Declaration::Metadata("later".into()))?;
        assert!(matches!(
            context.with_real_phase_source(
                &a,
                &b,
                &[],
                &mut Budget::new(Limits::default())?,
                |_cas, _semantic, _source, _coordinates, _budget| Ok(())
            ),
            Err(PhaseCorrespondenceError::Snapshot(_))
        ));
        Ok(())
    }
}
