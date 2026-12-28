// SPDX-License-Identifier: AGPL-3.0-only
//! Exact derivatives retain physical identity beyond the portable mathematical key.

use super::{PositiveReciprocalMap, ReadingError, SourceJacobianUsage, support};
use nrz_cas::{
    Cas,
    jacobians::{SourceCoordinates, SourceJacobianKey},
    limits::{Budget, BudgetKind},
    syntax::Operator,
};

/// Prepared exact identity, built once before repeated derivative uses.
#[derive(Clone, Debug)]
pub struct ReciprocalJacobianKey {
    /// Original whole-family operator and complete physical input meanings.
    definition: PositiveReciprocalMap,
    /// Original syntax, context, declarations, guards, representation and proof revision.
    pub(crate) native: SourceJacobianKey,
    /// Each independent derivative column's position in the original physical inputs.
    positions: Vec<usize>,
    /// Complete key-construction usage including every earlier caller operation.
    usage: SourceJacobianUsage,
    /// Conservative retained operation, portable key and index storage.
    pub(crate) bytes: u64,
}

impl ReciprocalJacobianKey {
    /// Keep all unfixed formal inputs as sources in their original declared order.
    ///
    /// Fixed names must be distinct formal inputs. They remain physically checked,
    /// strictly positive and present in every original denominator; they add no column.
    /// # Errors
    /// Refuses foreign original evidence, unknown/repeated fixed names and cumulative limits.
    pub fn new(
        cas: &mut Cas,
        definition: &PositiveReciprocalMap,
        fixed: &[String],
        budget: &mut Budget,
    ) -> Result<Self, ReadingError> {
        let before = budget.usage();
        cas.validate_reuse_key(definition.reuse_key(), budget)?;
        let (coordinates, positions) = coordinates(cas, definition, fixed, budget)?;
        let native = budget.with_retained_payload(
            definition.retained_payload_bytes(),
            support::AT,
            |budget| {
                cas.source_jacobian_key(
                    definition.frame().context(),
                    definition.original().expression(),
                    &coordinates,
                    budget,
                )
            },
        )?;
        let key_bytes = u64::try_from(native.as_bytes().len()).map_err(|_| ReadingError::Shape)?;
        let bytes = definition
            .retained_payload_bytes()
            .checked_add(key_bytes.checked_mul(4).ok_or(ReadingError::Shape)?)
            .and_then(|value| value.checked_add(1024))
            .ok_or(ReadingError::Shape)?;
        budget.check(BudgetKind::StagedPayloadBytes, bytes, support::AT)?;
        budget.check(BudgetKind::OutputBytes, bytes, support::AT)?;
        Ok(Self {
            definition: definition.clone(),
            native,
            positions,
            usage: SourceJacobianUsage {
                before,
                after: budget.usage(),
            },
            bytes,
        })
    }

    /// Complete original typed definition retained before differentiating any zero.
    #[must_use]
    pub const fn definition(&self) -> &PositiveReciprocalMap {
        &self.definition
    }

    /// Portable mathematical identity, including ordered sources and fixed declarations.
    #[must_use]
    pub const fn native(&self) -> &SourceJacobianKey {
        &self.native
    }

    /// Original physical input index of each derivative column.
    #[must_use]
    pub fn positions(&self) -> &[usize] {
        &self.positions
    }

    /// Complete key-construction snapshots on the caller ledger.
    #[must_use]
    pub const fn usage(&self) -> SourceJacobianUsage {
        self.usage
    }

    /// Compare actual mathematical key bytes and physical identities, never stored proof payloads.
    pub(crate) fn same(&self, other: &Self) -> bool {
        if self.native != other.native
            || self.definition.inputs() != other.definition.inputs()
            || self.definition.reuse_key() != other.definition.reuse_key()
        {
            return false;
        }
        let left = self.definition.frame().entries();
        let right = other.definition.frame().entries();
        if left.len() != right.len() {
            return false;
        }
        for (first, second) in left.iter().zip(right) {
            if !first.shares_definition(second) && first != second {
                return false;
            }
        }
        true
    }
}

/// A fixed subset changes derivative columns, never original-domain validation.
fn coordinates(
    cas: &Cas,
    definition: &PositiveReciprocalMap,
    fixed: &[String],
    budget: &mut Budget,
) -> Result<(SourceCoordinates, Vec<usize>), ReadingError> {
    let mut visits = 0_u64;
    let result = (|| {
        let tariff = coordinate_tariff(definition.inputs().len(), fixed.len(), budget)?;
        budget.work(tariff, support::AT)?;
        let mut names = support::reserve(definition.inputs().len(), budget)?;
        for input in definition.inputs() {
            visits = visits.saturating_add(1);
            let (_, operator, _, _) = support::inspect(cas, input, budget)?;
            let Operator::Free(name) = operator else {
                return Err(ReadingError::Definition);
            };
            names.push(name);
        }
        for (index, name) in fixed.iter().enumerate() {
            let present = names.iter().any(|known| {
                visits = visits.saturating_add(1);
                known == name
            });
            let repeated = fixed[..index].iter().any(|previous| {
                visits = visits.saturating_add(1);
                previous == name
            });
            if !present || repeated {
                return Err(ReadingError::Definition);
            }
        }
        let mut sources = support::reserve(names.len(), budget)?;
        let mut positions = support::reserve(names.len(), budget)?;
        for (index, name) in names.into_iter().enumerate() {
            visits = visits.saturating_add(1);
            let fixed_name = fixed.iter().any(|known| {
                visits = visits.saturating_add(1);
                known == &name
            });
            if !fixed_name {
                sources.push(name);
                positions.push(index);
            }
        }
        Ok((
            SourceCoordinates {
                sources,
                fixed: fixed.to_vec(),
            },
            positions,
        ))
    })();
    tracing::event!(name: "nrz.layout", target: "nrz::work", tracing::Level::TRACE,
        family = "bindings.readings.reciprocal", operation = "jacobian coordinates",
        tariff_revision = 1_u64, phase = "selection", action = "name-visit",
        count = visits, unit = "names",
        outcome = if result.is_ok() { "completed" } else { "refused" },
        complete = true, loss = false);
    result
}

/// Compute a fixed coordinate price from supplied input and fixed-name counts.
fn coordinate_tariff(inputs: usize, fixed: usize, budget: &Budget) -> Result<u64, ReadingError> {
    u64::try_from(inputs)
        .ok()
        .zip(u64::try_from(fixed).ok())
        .and_then(|(inputs, fixed)| inputs.checked_add(fixed))
        .and_then(|sum| sum.checked_add(1))
        .ok_or_else(|| coordinate_overflow(budget).into())
}

/// Report an unrepresentable coordinate tariff on the Work ledger.
const fn coordinate_overflow(budget: &Budget) -> nrz_cas::Fault {
    nrz_cas::Fault::exhausted(
        BudgetKind::Work,
        budget.limits().work,
        u64::MAX,
        support::AT,
    )
}
#[cfg(test)]
mod tariff_tests {
    use super::{ReadingError, coordinate_tariff};
    use nrz_cas::{
        FaultKind,
        limits::{Budget, BudgetKind, Limits},
    };

    /// Coordinate prices include empty fixed-name lists and refuse atomically.
    /// ´test:unit:reciprocal-coordinate-atomic-tariff´
    #[test]
    fn reciprocal_coordinate_atomic_tariff() -> Result<(), ReadingError> {
        let unrestricted = Budget::new(Limits::default())?;
        assert_eq!(coordinate_tariff(2, 0, &unrestricted)?, 3);
        assert_eq!(coordinate_tariff(2, 1, &unrestricted)?, 4);
        assert_eq!(coordinate_tariff(2, 2, &unrestricted)?, 5);
        for (limit, expected) in [(21, 17), (22, 22)] {
            let mut budget = Budget::new(Limits {
                work: limit,
                ..Limits::default()
            })?;
            budget.work(17, super::support::AT)?;
            let tariff = coordinate_tariff(2, 2, &budget)?;
            let result = budget.work(tariff, super::support::AT);
            assert_eq!(result.is_ok(), limit == 22);
            assert_eq!(budget.usage().work, expected);
        }
        assert!(matches!(
            coordinate_tariff(usize::MAX, 1, &unrestricted),
            Err(ReadingError::Algebra(fault))
                if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, .. })
        ));
        Ok(())
    }
}
