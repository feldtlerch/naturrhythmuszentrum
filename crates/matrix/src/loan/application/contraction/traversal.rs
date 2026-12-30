// SPDX-License-Identifier: AGPL-3.0-only
//! Checked ordered incidence over pinned general channels.

use super::{Coefficient, Entry, LoanError, Row, affine, product};
use crate::loan::registry::{GeneralBundle, GeneralExternalUse};
use nrz_accuracy::Nonnegative;
use nrz_bindings::{ManagedRole, ManagedTarget};
use nrz_scalar::{ArithmeticContext, Scalar};

/// One pre-resolved numerical source, retaining its original channel order.
#[derive(Clone, Copy)]
pub(in crate::loan) struct Position {
    /// Ordinal of an authenticated external use on the detached core.
    pub(in crate::loan) parent: usize,
    /// Center, total, numerical error, in that order.
    pub(in crate::loan) channels: [usize; 3],
    /// Checked incidence can cross physical cells.
    pub(in crate::loan) cell: usize,
    /// Original gathered component.
    pub(in crate::loan) component: usize,
}

impl Position {
    /// Never replace an absent parent by the next present use.
    fn source(self, parents: &[GeneralExternalUse]) -> Result<&GeneralBundle, LoanError> {
        let Some(GeneralExternalUse::General(record)) = parents.get(self.parent) else {
            return Err(LoanError::TargetMismatch);
        };
        record.bundle.payload.get().ok_or(LoanError::WrongLoan)
    }

    /// Check all three addresses, even if an earlier companion is unavailable.
    pub(in crate::loan) fn available<P: Scalar + 'static>(
        self,
        parents: &[GeneralExternalUse],
    ) -> Result<bool, LoanError> {
        let source = self.source(parents)?;
        let mut available = true;
        let inventory = source.declaration.inventory().channels();
        let roles = [
            ManagedRole::Value,
            ManagedRole::DeterministicBound,
            ManagedRole::NumericalError,
        ];
        for (ordinal, role) in self.channels.into_iter().zip(roles) {
            let semantic = inventory.get(ordinal).ok_or(LoanError::TargetMismatch)?;
            if semantic.role() != role {
                return Err(LoanError::TargetMismatch);
            }
            available &= source.qualified_contains(ordinal, self.cell)?;
            let channel = source
                .channels
                .get(ordinal)
                .ok_or(LoanError::TargetMismatch)?;
            if channel.format != crate::storage::Format::of::<P>()
                || self.component >= channel.extent.columns()
            {
                return Err(LoanError::LayoutMismatch);
            }
            channel.layout.components.index(self.cell, self.component)?;
            let index = channel
                .extent
                .rows()
                .checked_mul(self.component)
                .and_then(|base| base.checked_add(self.cell))
                .ok_or(LoanError::CountOverflow)?;
            let targets = semantic
                .targets()
                .get(index)
                .ok_or(LoanError::TargetMismatch)?;
            match targets.as_slice() {
                [] if role == ManagedRole::Value => {}
                [ManagedTarget::Local { channel, entry }]
                    if *channel == self.channels[0] && *entry == index => {}
                _ => return Err(LoanError::TargetMismatch),
            }
        }
        Ok(available)
    }

    /// Load the three prepaid readings from the same immutable bundle as preflight.
    fn load<P: Scalar + 'static>(
        self,
        parents: &[GeneralExternalUse],
    ) -> Result<Entry<P>, LoanError> {
        #[cfg(test)]
        if self.cell == 0 {
            FIRST_CELL_LOADS.set(FIRST_CELL_LOADS.get() + 1);
        }
        let source = self.source(parents)?;
        let [center, total, error] = self
            .channels
            .map(|ordinal| source.read_component::<P>(ordinal, self.cell, self.component));
        Ok(Entry {
            center: center?,
            total: total?,
            error: error?,
        })
    }
}

/// One term of a prepared fixed row, including exact structural zeros.
pub(in crate::loan) struct Term<P: Scalar> {
    /// Original incidence.
    pub(in crate::loan) position: Position,
    /// Retained image of the original definition.
    pub(in crate::loan) coefficient: Coefficient<P>,
    /// Upper magnitude from the entire coefficient enclosure.
    pub(in crate::loan) magnitude: Nonnegative<P>,
}

/// Borrowed schedules cover exactly one complete cell in column-major output order.
pub(in crate::loan) enum Schedule<'a, P: Scalar> {
    /// One prepared offset per row followed by rectangular incidence.
    FixedAffine(&'a [Coefficient<P>], &'a [Term<P>]),
    /// Both positions are mandatory at every ordered term.
    OrderedContraction(&'a [(Position, Position)]),
}

impl<P: Scalar + 'static> Schedule<'_, P> {
    /// Validate every term before the first numerical read, including the final companion.
    pub(in crate::loan) fn preflight(
        &self,
        parents: &[GeneralExternalUse],
        rows: usize,
        inner: usize,
    ) -> Result<bool, LoanError> {
        let count = rows.checked_mul(inner).ok_or(LoanError::CountOverflow)?;
        let mut complete = true;
        match self {
            Self::FixedAffine(offsets, terms) => {
                if terms.len() != count || offsets.len() != rows {
                    return Err(LoanError::LayoutMismatch);
                }
                for term in *terms {
                    complete &= term.position.available::<P>(parents)?;
                }
            }
            Self::OrderedContraction(terms) => {
                if terms.len() != count {
                    return Err(LoanError::LayoutMismatch);
                }
                for (left, right) in *terms {
                    complete &= left.available::<P>(parents)?;
                    complete &= right.available::<P>(parents)?;
                }
            }
        }
        Ok(complete)
    }

    /// Prepay the entire rectangular row profile, preserving empty reductions.
    pub(in crate::loan) fn work(&self, rows: usize, inner: usize) -> Result<usize, LoanError> {
        if rows == 0 {
            return Ok(0);
        }
        let row = match self {
            Self::FixedAffine(offsets, _) => {
                Row::FixedAffine(*offsets.first().ok_or(LoanError::LayoutMismatch)?)
            }
            Self::OrderedContraction(..) => Row::<P>::OrderedContraction,
        };
        row.work(inner)?
            .checked_mul(rows)
            .ok_or(LoanError::CountOverflow)
    }

    /// Resolve terms in declared order without allocating a row-sized input buffer.
    /// A failed address remains a typed structural refusal even if a partial sum is finite.
    pub(in crate::loan) fn evaluate(
        &self,
        parents: &[GeneralExternalUse],
        row: usize,
        inner: usize,
        context: &ArithmeticContext,
    ) -> Result<Option<[P; 6]>, LoanError> {
        let start = row.checked_mul(inner).ok_or(LoanError::CountOverflow)?;
        let end = start.checked_add(inner).ok_or(LoanError::CountOverflow)?;
        let mut fault = None;
        let result = match self {
            Self::FixedAffine(offsets, terms) => {
                let offset = *offsets.get(row).ok_or(LoanError::LayoutMismatch)?;
                let selected = terms.get(start..end).ok_or(LoanError::LayoutMismatch)?;
                let inputs = selected.iter().map_while(|term| {
                    let entry = term
                        .position
                        .load(parents)
                        .map_err(|error| fault = Some(error))
                        .ok()?;
                    Some((term.coefficient, term.magnitude, entry))
                });
                affine(offset, inputs, context).map(|entry| (entry, [P::ZERO; 3]))
            }
            Self::OrderedContraction(terms) => {
                let selected = terms.get(start..end).ok_or(LoanError::LayoutMismatch)?;
                let inputs = selected.iter().map_while(|(left, right)| {
                    let pair = left
                        .load(parents)
                        .and_then(|a| right.load(parents).map(|b| (a, b)));
                    pair.map_err(|error| fault = Some(error)).ok()
                });
                product(inputs, context)
            }
        };
        if let Some(error) = fault {
            return Err(error);
        }
        Ok(result.ok().map(|(entry, [right, left, mixed])| {
            [entry.center, entry.total, entry.error, right, left, mixed]
        }))
    }
}

#[cfg(test)]
thread_local! {
    /// Actual selected gathers for the first native cell.
    pub(in crate::loan) static FIRST_CELL_LOADS:std::cell::Cell<usize>=const{std::cell::Cell::new(0)};
}
