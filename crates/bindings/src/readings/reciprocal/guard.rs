// SPDX-License-Identifier: AGPL-3.0-only
//! Original denominator obligations must follow from exactly the runtime positive input boxes.

use super::{CoordinateNormalization, ReadingError, ReciprocalMapDefinition, support};
use nrz_cas::{Cas, Handle, limits::Budget, syntax::Operator};

/// Traverse original syntax before reduction, including coefficients that later become zero.
pub(super) fn check(
    cas: &Cas,
    frame: &CoordinateNormalization,
    proposed: &ReciprocalMapDefinition,
    budget: &mut Budget,
) -> Result<(), ReadingError> {
    let mut visits = 0_u64;
    let result = (|| {
        let tariff = discovery_tariff(proposed.inputs.len(), budget)?;
        budget.work(tariff, support::AT)?;
        let mut pending = support::reserve(1, budget)?;
        pending.push(proposed.original.expression().clone());
        let mut cursor = 0;
        while cursor < pending.len() {
            visits = visits.saturating_add(1);
            let node = &pending[cursor];
            let retained = u64::try_from(
                pending
                    .len()
                    .checked_mul(std::mem::size_of::<Handle>())
                    .ok_or(ReadingError::Shape)?,
            )
            .map_err(|_| ReadingError::Shape)?;
            let (_, operator, operands, header) =
                budget.with_retained_payload(retained, support::AT, |budget| {
                    support::inspect(cas, node, budget)
                })?;
            if header != cas.context_header(frame.context(), budget)? {
                return Err(ReadingError::Definition);
            }
            admitted(cas, proposed, node, &operator, &operands, budget)?;
            for operand in operands {
                let known = pending.iter().any(|entry| {
                    visits = visits.saturating_add(1);
                    entry == &operand
                });
                if !known {
                    let count = pending.len().checked_add(1).ok_or(ReadingError::Shape)?;
                    support::capacity::<Handle>(count, budget)?;
                    pending
                        .try_reserve_exact(1)
                        .map_err(|_| nrz_cas::Fault::allocation(support::AT))?;
                    pending.push(operand);
                }
            }
            cursor += 1;
        }
        Ok(())
    })();
    tracing::event!(name: "nrz.layout", target: "nrz::work", tracing::Level::TRACE,
        family = "bindings.readings.reciprocal", operation = "guard discovery",
        tariff_revision = 1_u64, phase = "discovery", action = "handle-visit",
        count = visits, unit = "handles",
        outcome = if result.is_ok() { "completed" } else { "refused" },
        complete = true, loss = false);
    result
}

/// Compute the fixed discovery price before allocating a pending list.
fn discovery_tariff(inputs: usize, budget: &Budget) -> Result<u64, ReadingError> {
    u64::try_from(inputs)
        .ok()
        .and_then(|count| count.checked_add(1))
        .ok_or_else(|| work_overflow(budget).into())
}

/// Report an unrepresentable request-derived tariff on the Work ledger.
const fn work_overflow(budget: &Budget) -> nrz_cas::Fault {
    nrz_cas::Fault::exhausted(
        nrz_cas::limits::BudgetKind::Work,
        budget.limits().work,
        u64::MAX,
        support::AT,
    )
}
/// Only total arithmetic and reciprocals covered by the executable box guards may occur.
fn admitted(
    cas: &Cas,
    proposed: &ReciprocalMapDefinition,
    node: &Handle,
    operator: &Operator,
    operands: &[Handle],
    budget: &mut Budget,
) -> Result<(), ReadingError> {
    budget.work(
        u64::try_from(proposed.inputs.len()).map_err(|_| ReadingError::Shape)?,
        support::AT,
    )?;
    match operator {
        Operator::Rational(_)
        | Operator::Constant(_)
        | Operator::Neg
        | Operator::Add
        | Operator::Sub
        | Operator::Mul
        | Operator::Matrix { .. }
        | Operator::MatrixMultiply
        | Operator::Transpose => Ok(()),
        Operator::IntegerPower(power) if *power >= 0 => Ok(()),
        Operator::Free(_) if proposed.inputs.contains(node) => Ok(()),
        Operator::Div => denominator(
            cas,
            proposed,
            operands.get(1).ok_or(ReadingError::Definition)?,
            budget,
        ),
        _ => Err(ReadingError::Definition),
    }
}

/// A cancelled or zero-weighted original denominator cannot hide an additional domain condition.
fn denominator(
    cas: &Cas,
    proposed: &ReciprocalMapDefinition,
    value: &Handle,
    budget: &mut Budget,
) -> Result<(), ReadingError> {
    budget.work(
        u64::try_from(proposed.inputs.len()).map_err(|_| ReadingError::Shape)?,
        support::AT,
    )?;
    if proposed.inputs.contains(value) {
        return Ok(());
    }
    let (_, operator, _, _) = support::inspect(cas, value, budget)?;
    if matches!(operator, Operator::Rational(value) if !value.is_zero()) {
        Ok(())
    } else {
        Err(ReadingError::Definition)
    }
}
#[cfg(test)]
mod tariff_tests {
    use super::{ReadingError, discovery_tariff};
    use nrz_cas::{
        FaultKind,
        limits::{Budget, BudgetKind, Limits},
    };

    /// Guard admission spends its atomic tariff before reserving pending handles.
    /// ´test:unit:reciprocal-guard-entry-before-reservation´
    #[test]
    fn reciprocal_guard_entry_before_reservation() -> Result<(), ReadingError> {
        use super::{ReciprocalMapDefinition, check};
        use crate::readings::CoordinateNormalization;
        use nrz_cas::{
            Cas, Reference,
            domain::{AmbientDomain, ContextDraft, HeaderDraft, RegionDraft, RegionExpr},
            readings::AffineMap,
            syntax::{Draft, Environment},
        };
        let mut setup = Budget::new(Limits::default())?;
        let mut cas = Cas::new(Limits::default())?;
        let nodes = cas.admit(
            &[
                Draft::Header(HeaderDraft::Core(Environment::default())),
                Draft::Region(RegionDraft {
                    header: Reference::Local(0),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::Ambient,
                }),
                Draft::Context(ContextDraft::Root {
                    header: Reference::Local(0),
                    admissible: Reference::Local(1),
                    assumptions: Vec::new(),
                }),
            ],
            &mut setup,
        )?;
        let context = nodes[2].clone();
        let frame = CoordinateNormalization::new(&mut cas, &context, &[], &mut setup)?;
        let original = cas.exact_reading_map(&context, (0, 0), &[], &[], &mut setup)?;
        let proposed = ReciprocalMapDefinition {
            inputs: vec![context.clone(), context],
            shape: [0, 0],
            map: AffineMap::new(0, 0, Vec::new(), Vec::new(), &mut setup)?,
            original,
        };
        for (limit, spent) in [(19, 17), (20, 20)] {
            let mut budget = Budget::new(Limits {
                work: limit,
                ..Limits::default()
            })?;
            budget.work(17, super::support::AT)?;
            assert!(matches!(
                check(&cas, &frame, &proposed, &mut budget),
                Err(ReadingError::Algebra(fault))
                    if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, .. })
            ));
            assert_eq!(budget.usage().work, spent);
        }
        Ok(())
    }

    /// A formal-input price is atomic after earlier caller Work.
    /// ´test:unit:reciprocal-guard-atomic-tariff´
    #[test]
    fn reciprocal_guard_atomic_tariff() -> Result<(), ReadingError> {
        for (limit, expected) in [(19, 17), (20, 20)] {
            let mut budget = Budget::new(Limits {
                work: limit,
                ..Limits::default()
            })?;
            budget.work(17, super::support::AT)?;
            let result = budget.work(discovery_tariff(2, &budget)?, super::support::AT);
            assert_eq!(result.is_ok(), limit == 20);
            assert_eq!(budget.usage().work, expected);
        }
        assert!(matches!(
            discovery_tariff(usize::MAX, &Budget::new(Limits::default())?),
            Err(ReadingError::Algebra(fault))
                if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, .. })
        ));
        Ok(())
    }
}
