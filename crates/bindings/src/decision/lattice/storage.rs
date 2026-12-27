// SPDX-License-Identifier: AGPL-3.0-only
//! Physical question metadata is bounded before traversal or result publication.

use super::{DecisionError, LatticeDecisionSpec, LatticeIndexKind, work_overflow};
use crate::{Kind, decision::storage};
use nrz_cas::limits::{Budget, BudgetKind};

/// Check ordered dimensions and prepay only newly owned names, vectors and index descriptors.
pub(super) fn specification(
    value: &LatticeDecisionSpec,
    budget: &mut Budget,
    visits: &mut u64,
) -> Result<u64, DecisionError> {
    budget.work(1, storage::AT)?;
    let dimension = u64::from(value.basis.dimension());
    let count = usize::try_from(dimension).map_err(|_| DecisionError::Capacity)?;
    if count == 0
        || value.axes.len() != count
        || value.indices.len() != count
        || value.frame.entries().len() != count
        || value.index.question().families.len() != count
    {
        return Err(DecisionError::LatticeShape);
    }
    let entries = dimension
        .checked_mul(dimension)
        .ok_or(DecisionError::Capacity)?;
    budget.check(BudgetKind::MatrixEntries, entries, storage::AT)?;
    let mut remainder = entries
        .checked_add(dimension.checked_mul(5).ok_or_else(work_overflow)?)
        .and_then(|amount| amount.checked_add(4))
        .ok_or_else(work_overflow)?;
    for axis in &value.axes {
        *visits = visits.saturating_add(1);
        remainder = remainder
            .checked_add(length(&axis.name).map_err(|_| work_overflow())?)
            .ok_or_else(work_overflow)?;
    }
    for kind in &value.indices {
        *visits = visits.saturating_add(1);
        remainder = remainder
            .checked_add(length(kind.name()).map_err(|_| work_overflow())?)
            .ok_or_else(work_overflow)?;
        if let LatticeIndexKind::Count(descriptor) = kind {
            remainder = remainder
                .checked_add(length(descriptor.measure().name()).map_err(|_| work_overflow())?)
                .ok_or_else(work_overflow)?;
            if let Kind::Count(_, domain) = descriptor.kind() {
                for endpoint in [domain.minimum, domain.maximum].into_iter().flatten() {
                    let bits = endpoint.unsigned_abs().checked_ilog2().map_or(0, |v| v + 1);
                    remainder = remainder
                        .checked_add(
                            u64::from(bits)
                                .div_ceil(8)
                                .checked_add(1)
                                .ok_or_else(work_overflow)?,
                        )
                        .ok_or_else(work_overflow)?;
                }
            }
        }
    }
    budget.work(remainder, storage::AT)?;
    let mut bytes = entries
        .checked_mul(64)
        .and_then(|size| size.checked_add(dimension.saturating_mul(256)))
        .and_then(|size| size.checked_add(512))
        .ok_or(DecisionError::Capacity)?;
    for (row, axis) in value.axes.iter().enumerate() {
        *visits = visits.saturating_add(1);
        if axis.basis.len() != count || axis.name.trim().is_empty() {
            return Err(DecisionError::LatticeShape);
        }
        let name = length(&axis.name)?;
        if value.axes[..row]
            .iter()
            .any(|earlier| earlier.name == axis.name)
        {
            return Err(DecisionError::LatticeShape);
        }
        bytes = bytes.checked_add(name).ok_or(DecisionError::Capacity)?;
    }
    for kind in &value.indices {
        *visits = visits.saturating_add(1);
        let name = length(kind.name())?;
        if kind.name().trim().is_empty() {
            return Err(DecisionError::LatticeIndexKind);
        }
        if let LatticeIndexKind::Count(descriptor) = kind {
            let Kind::Count(_, domain) = descriptor.kind() else {
                return Err(DecisionError::LatticeIndexKind);
            };
            if !domain.is_nonnegative() {
                return Err(DecisionError::LatticeIndexKind);
            }
            bytes = bytes.checked_add(2_048).ok_or(DecisionError::Capacity)?;
            bytes = bytes
                .checked_add(length(descriptor.measure().name())?)
                .ok_or(DecisionError::Capacity)?;
        }
        bytes = bytes.checked_add(name).ok_or(DecisionError::Capacity)?;
    }
    storage::retained(bytes, budget)?;
    Ok(bytes)
}

/// Checked metadata lengths never wrap or acquire an unbounded comparison allowance.
pub(super) fn length(value: &str) -> Result<u64, DecisionError> {
    u64::try_from(value.len()).map_err(|_| DecisionError::Capacity)
}
