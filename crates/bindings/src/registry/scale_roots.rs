// SPDX-License-Identifier: AGPL-3.0-only
//! A bounded FIFO set of checked scale-root judgments owned by one bindings registry.

use std::sync::{Arc, Mutex, PoisonError};

use nrz_cas::{ExactConstant, Location, PositiveConstant, Rational, limits::BudgetKind};

use crate::{Budget, Limits, UnitError};

/// Cache accounting is separate from exact arithmetic and measure spelling.
const AT: Location = Location::new("coordinate scale root reuse");

/// Four entries retain a small mixed-measure working set without unbounded accumulation.
const CAPACITY: usize = 4;

/// Deterministic FIFO replacement never depends on addresses or reporting names.
#[derive(Debug)]
pub(super) struct ScaleRoots(Mutex<Entries>);

/// Fixed slot order bounds the uncharged key comparisons to four.
#[derive(Clone, Debug)]
struct Entries {
    /// At most four independently checked content-and-policy judgments.
    slots: [Option<Arc<CheckedRoot>>; CAPACITY],
    /// Next empty or oldest insertion slot; hits do not change this cursor.
    next: usize,
    /// Detect concurrent publication before committing a staged ownership envelope.
    generation: u64,
}

/// Cloned registries start with an empty operational cache, preserving declaration independence.
impl Clone for ScaleRoots {
    fn clone(&self) -> Self {
        Self::new()
    }
}

/// Exact content and the complete non-Work policy qualify one retained checked result.
#[derive(Debug)]
pub(super) struct CheckedRoot {
    /// Original positive exact content; structural equality never uses an address or spelling.
    source: PositiveConstant,
    /// Effective ceilings with only the cumulative generation allowance omitted from identity.
    policy: Limits,
    /// The unchanged exact result of the positive square-root checker.
    value: ExactConstant,
    /// Conservative retained input, result and entry envelope.
    bytes: u64,
}

/// A pending replacement stays private until the entire consuming operation succeeds.
#[derive(Debug)]
pub(super) enum RootUse {
    /// The positive unit axiom needs no arithmetic preparation or retained graph.
    Unit,
    /// An exact nonunit preparation, pending complete consumer success.
    Retained {
        /// Checked result and the exact key that authorized its reuse.
        checked: Arc<CheckedRoot>,
        /// Existing entries plus pending preparation, or just existing entries on a hit.
        reserved: u64,
        /// Only a miss may insert, and only if the observed cache has not changed.
        generation: Option<u64>,
    },
}

impl ScaleRoots {
    /// Empty cache construction keeps registry declarations available in constant contexts.
    pub(super) const fn new() -> Self {
        Self(Mutex::new(Entries {
            slots: [const { None }; CAPACITY],
            next: 0,
            generation: 0,
        }))
    }

    /// Cite checked content under the same policy, or prepare a private replacement.
    pub(super) fn prepare(
        &self,
        source: &PositiveConstant,
        budget: &mut Budget,
    ) -> Result<RootUse, UnitError> {
        if is_unit(source, budget)? {
            return Ok(RootUse::Unit);
        }
        budget.work(1, AT)?;
        let remainder = plus_one(source.value().structural_key_bytes())?;
        let admitted = budget.work(remainder, AT);
        tracing::event!(name: "nrz.layout", target: "nrz::work", tracing::Level::TRACE,
            family = "bindings.scale-roots", operation = "scale root discovery",
            tariff_revision = 1_u64, phase = "admission", action = "request-key",
            count = 0_u64, unit = "comparisons",
            outcome = if admitted.is_ok() { "completed" } else { "refused" },
            complete = true, loss = false);
        admitted?;
        let previous = self
            .0
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .clone();
        let mut policy = budget.limits().clone();
        policy.work = 0;
        let old_bytes = previous
            .slots
            .iter()
            .flatten()
            .fold(size_of::<Entries>() as u64, |total, entry| {
                total.saturating_add(entry.bytes)
            });
        let mut compared = 0_u64;
        for entry in previous.slots.iter().flatten() {
            compared = compared.saturating_add(1);
            if entry.policy == policy && entry.source.value() == source.value() {
                tracing::event!(name: "nrz.layout", target: "nrz::work", tracing::Level::TRACE,
                    family = "bindings.scale-roots", operation = "scale root discovery",
                    tariff_revision = 1_u64, phase = "lookup", action = "candidate-probe",
                    count = compared, unit = "comparisons", outcome = "hit",
                    complete = true, loss = false);
                retained(old_bytes, budget)?;
                return Ok(RootUse::Retained {
                    checked: Arc::clone(entry),
                    reserved: old_bytes,
                    generation: None,
                });
            }
        }
        tracing::event!(name: "nrz.layout", target: "nrz::work", tracing::Level::TRACE,
            family = "bindings.scale-roots", operation = "scale root discovery",
            tariff_revision = 1_u64, phase = "lookup", action = "candidate-probe",
            count = compared, unit = "comparisons", outcome = "miss",
            complete = true, loss = false);
        let retention = plus_one(copy_work(source.value()))?;
        budget.work(retention, AT)?;
        let checked = budget.with_retained_payload(old_bytes, AT, |budget| {
            CheckedRoot::prepare(source, policy, budget)
        })?;
        let replaced = previous.slots[previous.next]
            .as_ref()
            .map_or(0, |entry| entry.bytes);
        retained(
            old_bytes
                .saturating_sub(replaced)
                .saturating_add(checked.bytes),
            budget,
        )?;
        Ok(RootUse::Retained {
            reserved: old_bytes.saturating_add(checked.bytes),
            checked: Arc::new(checked),
            generation: Some(previous.generation),
        })
    }

    /// Publication is infallible and happens only after the consumer returns a complete result.
    pub(super) fn publish(&self, root: RootUse) {
        if let RootUse::Retained {
            checked,
            generation: Some(observed),
            ..
        } = root
        {
            let mut entries = self.0.lock().unwrap_or_else(PoisonError::into_inner);
            if entries.generation == observed
                && let Some(generation) = observed.checked_add(1)
            {
                let next = entries.next;
                entries.slots[next] = Some(checked);
                entries.next = (next + 1) % CAPACITY;
                entries.generation = generation;
            }
        }
    }
}

impl CheckedRoot {
    /// Preserve the existing exact checker and retain its unmodified result.
    fn prepare(
        source: &PositiveConstant,
        policy: Limits,
        budget: &mut Budget,
    ) -> Result<Self, UnitError> {
        let value = source.sqrt(budget)?;
        let bytes = constant_bytes(source.value())
            .saturating_add(constant_bytes(&value))
            .saturating_add(size_of::<Self>() as u64);
        retained(bytes, budget)?;
        Ok(Self {
            source: source.clone(),
            policy,
            value,
            bytes,
        })
    }
}

impl RootUse {
    /// Copy literal limbs or share the immutable checked exact graph with the result descriptor.
    pub(super) fn value(&self, budget: &mut Budget) -> Result<ExactConstant, UnitError> {
        match self {
            Self::Unit => {
                budget.work(2, AT)?;
                Ok(ExactConstant::one())
            }
            Self::Retained { checked, .. } => copy(&checked.value, budget),
        }
    }

    /// Reserve both current and pending owners through the rest of the operation.
    pub(super) const fn reserved(&self) -> u64 {
        match self {
            Self::Unit => 0,
            Self::Retained { reserved, .. } => *reserved,
        }
    }
}

/// Canonical positive components with one bit each are exactly one, without a temporary literal.
fn is_unit(source: &PositiveConstant, budget: &mut Budget) -> Result<bool, UnitError> {
    budget.work(1, AT)?;
    let Some(number) = source.value().as_rational() else {
        return Ok(false);
    };
    budget.work(2, AT)?;
    Ok(number.component_bits() == (1, 1))
}

/// Rational copies visit their actual component bytes; graph copies share one immutable owner.
fn copy_work(value: &ExactConstant) -> u64 {
    value.as_rational().map_or(1, |number| {
        let (top, bottom) = number.component_bits();
        top.div_ceil(8).saturating_add(bottom.div_ceil(8))
    })
}

/// Charge each owned exact value copy before copying its limbs or shared reference.
fn copy(value: &ExactConstant, budget: &mut Budget) -> Result<ExactConstant, UnitError> {
    budget.work(copy_work(value), AT)?;
    Ok(value.clone())
}

/// Bound limb allocation or graph records and their retained canonical structural key.
fn constant_bytes(value: &ExactConstant) -> u64 {
    value.as_rational().map_or_else(
        || {
            value.graph().map_or(512, |(graph, _)| {
                let counts = graph.counts();
                counts
                    .payload_bytes
                    .saturating_mul(2)
                    .saturating_add((counts.vertices as u64).saturating_mul(128))
                    .saturating_add((counts.edges as u64).saturating_mul(128))
                    .saturating_add(512)
            })
        },
        |number: &Rational| {
            let (top, bottom) = number.component_bits();
            top.div_ceil(8)
                .saturating_add(bottom.div_ceil(8))
                .saturating_mul(4)
                .saturating_add(128)
        },
    )
}

/// Both cold preparation and warm citation obey the active result and temporary ceilings.
fn retained(bytes: u64, budget: &Budget) -> Result<(), UnitError> {
    budget.check(BudgetKind::OutputBytes, bytes, AT)?;
    budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
    Ok(())
}

/// Add the fixed owner slot without wrapping the symbolic Work measure.
fn plus_one(amount: u64) -> Result<u64, UnitError> {
    amount
        .checked_add(1)
        .ok_or_else(|| nrz_cas::Fault::capacity(BudgetKind::Work, AT).into())
}

#[cfg(test)]
mod tariff_tests {
    use super::*;
    use nrz_cas::{Exhaustion, FaultKind};
    use std::sync::atomic::{AtomicUsize, Ordering};

    /// Construct a request-local positive nonunit without retained cache state.
    fn source() -> Result<PositiveConstant, UnitError> {
        let mut budget = Budget::new(Limits::default())?;
        let value = ExactConstant::from(Rational::from_ratio(4, 1, &mut budget)?);
        value.positive().ok_or(UnitError::InvalidScale)
    }

    /// Discovery entry and remainder preserve prior spend, while retention is atomic.
    /// ´test:unit:scale-root-symbolic-tariff-prefixes´
    #[test]
    fn scale_root_symbolic_tariff_prefixes() -> Result<(), UnitError> {
        const PRIOR: u64 = 17;
        let source = source()?;
        let cache = ScaleRoots::new();
        let initial = cache.prepare(&source, &mut Budget::new(Limits::default())?)?;
        cache.publish(initial);
        for (allowance, spent, accepted) in [(3, 3, false), (6, 4, false), (7, 7, true)] {
            let mut budget = Budget::new(Limits {
                work: PRIOR + allowance,
                ..Limits::default()
            })?;
            budget.work(PRIOR, AT)?;
            let result = cache.prepare(&source, &mut budget);
            assert_eq!(result.is_ok(), accepted);
            assert_eq!(budget.usage().work, PRIOR + spent);
        }
        let mut budget = Budget::new(Limits {
            work: PRIOR + 9,
            ..Limits::default()
        })?;
        budget.work(PRIOR, AT)?;
        let cold = ScaleRoots::new();
        assert!(matches!(
            cold.prepare(&source, &mut budget),
            Err(UnitError::Arithmetic(fault)) if matches!(
                fault.kind,
                FaultKind::Exhausted { budget: BudgetKind::Work, .. }
            )
        ));
        assert_eq!(budget.usage().work, PRIOR + 7);
        assert!(matches!(
            plus_one(u64::MAX),
            Err(UnitError::Arithmetic(fault)) if matches!(
                fault.kind,
                FaultKind::Exhausted {
                    budget: BudgetKind::Work,
                    reason: Exhaustion::Capacity,
                    ..
                }
            )
        ));
        Ok(())
    }

    /// Smaller nonunit prices let concrete storage ceilings refuse before Work.
    /// ´test:unit:scale-root-storage-precedence´
    #[test]
    fn scale_root_storage_precedence() -> Result<(), UnitError> {
        let source = source()?;
        // Discovery seven and retention three precede the old-byte reservation.
        let mut cold = Budget::new(Limits {
            work: 20,
            staged_payload_bytes: 1,
            ..Limits::default()
        })?;
        assert!(matches!(
            ScaleRoots::new().prepare(&source, &mut cold),
            Err(UnitError::Arithmetic(fault)) if matches!(
                fault.kind,
                FaultKind::Exhausted { budget: BudgetKind::StagedPayloadBytes, .. }
            )
        ));
        assert_eq!(cold.usage().work, 10);

        // Every ceiling except Work belongs to the key, so install that key directly.
        let policy = Limits {
            work: 20,
            output_bytes: 1,
            ..Limits::default()
        };
        let checked = CheckedRoot::prepare(
            &source,
            Limits { work: 0, ..policy },
            &mut Budget::new(Limits::default())?,
        )?;
        let cache = ScaleRoots::new();
        cache.publish(RootUse::Retained {
            checked: Arc::new(checked),
            reserved: 0,
            generation: Some(0),
        });
        let mut warm = Budget::new(policy)?;
        assert!(matches!(
            cache.prepare(&source, &mut warm),
            Err(UnitError::Arithmetic(fault)) if matches!(
                fault.kind,
                FaultKind::Exhausted { budget: BudgetKind::OutputBytes, .. }
            )
        ));
        assert_eq!(warm.usage().work, 7);
        Ok(())
    }

    /// Diagnostic observation does not alter warm or cold receipts.
    /// ´test:unit:scale-root-observation-equivalence´
    #[test]
    fn scale_root_observation_equivalence() -> Result<(), UnitError> {
        struct Enabled(Arc<AtomicUsize>);
        impl tracing::Subscriber for Enabled {
            fn enabled(&self, _: &tracing::Metadata<'_>) -> bool {
                true
            }
            fn new_span(&self, _: &tracing::span::Attributes<'_>) -> tracing::span::Id {
                tracing::span::Id::from_u64(1)
            }
            fn record(&self, _: &tracing::span::Id, _: &tracing::span::Record<'_>) {}
            fn record_follows_from(&self, _: &tracing::span::Id, _: &tracing::span::Id) {}
            fn event(&self, event: &tracing::Event<'_>) {
                if event.metadata().name() == "nrz.layout" {
                    self.0.fetch_add(1, Ordering::Relaxed);
                }
            }
            fn enter(&self, _: &tracing::span::Id) {}
            fn exit(&self, _: &tracing::span::Id) {}
        }
        let run = || -> Result<[u64; 6], UnitError> {
            let source = source()?;
            let cache = ScaleRoots::new();
            // A consumer that fails drops its root, so the next call is cold again.
            let mut abandoned = Budget::new(Limits::default())?;
            drop(cache.prepare(&source, &mut abandoned)?);
            let mut cold = Budget::new(Limits::default())?;
            let first = cache.prepare(&source, &mut cold)?;
            assert_eq!(abandoned.usage().work, cold.usage().work);
            // Both roots observed generation zero; only the first may publish.
            let mut rival = Budget::new(Limits::default())?;
            let stale = cache.prepare(&source, &mut rival)?;
            cache.publish(first);
            cache.publish(stale);
            let generation = cache
                .0
                .lock()
                .unwrap_or_else(PoisonError::into_inner)
                .generation;
            assert_eq!(generation, 1);
            let mut warm = Budget::new(Limits::default())?;
            cache.prepare(&source, &mut warm)?;
            let mut short = Budget::new(Limits {
                work: 6,
                ..Limits::default()
            })?;
            assert!(matches!(
                cache.prepare(&source, &mut short),
                Err(UnitError::Arithmetic(fault)) if matches!(
                    fault.kind,
                    FaultKind::Exhausted { budget: BudgetKind::Work, .. }
                )
            ));
            let mut storage = Budget::new(Limits {
                staged_payload_bytes: 1,
                ..Limits::default()
            })?;
            assert!(matches!(
                cache.prepare(&source, &mut storage),
                Err(UnitError::Arithmetic(fault)) if matches!(
                    fault.kind,
                    FaultKind::Exhausted { budget: BudgetKind::StagedPayloadBytes, .. }
                )
            ));
            Ok([&abandoned, &cold, &rival, &warm, &short, &storage]
                .map(|budget| budget.usage().work))
        };
        let events = Arc::new(AtomicUsize::new(0));
        let enabled = tracing::subscriber::with_default(Enabled(Arc::clone(&events)), || {
            tracing::callsite::rebuild_interest_cache();
            run()
        })?;
        assert!(events.load(Ordering::Relaxed) > 0);
        let disabled =
            tracing::subscriber::with_default(tracing::subscriber::NoSubscriber::new(), run)?;
        assert_eq!(enabled, disabled);
        Ok(())
    }
}
