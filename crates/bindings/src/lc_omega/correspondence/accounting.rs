// SPDX-License-Identifier: AGPL-3.0-only
//! Disjoint bindings allocations; CAS retains its existing logical graph tariffs.

use super::{AT, Result};
use crate::AdmissionError;
use nrz_cas::{
    Cas, Rational,
    limits::{Budget, BudgetKind},
};

/// Inline store plus its two initial Arc allocations, from graph/identity and graph/intern.
pub(super) const STORE: u64 = size_of::<Cas>() as u64 + 384;

/// Checked container bytes including its vector header.
pub(super) fn vector<T>(capacity: usize) -> Result<u64> {
    capacity
        .checked_mul(size_of::<T>())
        .and_then(|n| n.checked_add(size_of::<Vec<T>>()))
        .and_then(|n| u64::try_from(n).ok())
        .ok_or(AdmissionError::ResourceLimit)
}

/// Existing LC rational storage envelope, excluding the inline slot already in its container.
pub(super) fn rational(value: &Rational) -> u64 {
    let (n, d) = value.component_bits();
    128_u64
        .saturating_add(n.div_ceil(8))
        .saturating_add(d.div_ceil(8))
        .saturating_sub(size_of::<Rational>() as u64)
}

/// Every fallible reserve checks staged bytes before and after allocation.
pub(super) fn allocate<T>(capacity: usize, budget: &Budget) -> Result<Vec<T>> {
    budget.check(BudgetKind::StagedPayloadBytes, vector::<T>(capacity)?, AT)?;
    let mut values = Vec::new();
    values
        .try_reserve_exact(capacity)
        .map_err(|_| AdmissionError::ResourceLimit)?;
    budget.check(
        BudgetKind::StagedPayloadBytes,
        vector::<T>(values.capacity())?,
        AT,
    )?;
    Ok(values)
}
