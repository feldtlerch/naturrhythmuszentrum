// SPDX-License-Identifier: AGPL-3.0-only
//! Original positional dependencies settle before any selection can inspect masks.

use super::{
    drive::coverage::disposition,
    node::{Contract, State},
    owner::Owner,
};
use crate::loan::graph::walk::{Error, Handle};
use crate::{ExecutionAccount, Heap, LoanError};
use nrz_scalar::Scalar;

/// Producer readiness for a partial numerical selection, before inspecting any cell.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PartialNumerical {
    /// At least one original producer still owns a continuation.
    Waiting,
    /// All original positions published. Individual cells still require coverage checks.
    Settled,
    /// A required producer closed without a value and none refused.
    Missing,
    /// First refusing original position and its admitted graph slot.
    Refused {
        /// Zero-based declaration position, including repeated uses.
        position: usize,
        /// Producer slot in this graph.
        source: usize,
        /// Original settled state before dependency propagation.
        cause: State,
    },
}

impl<P: Scalar + 'static, const N: usize> Owner<'_, P, N> {
    /// Inspect all original omega producers without advancing the graph or borrowing a pin.
    ///
    /// # Errors
    /// Returns authentication, contract or cumulative Work failure.
    pub fn partial_numerical_producers(
        &self,
        handle: Handle,
        heap: &Heap,
        account: &mut ExecutionAccount,
    ) -> Result<PartialNumerical, Error> {
        self.state(handle, heap, account)?;
        let result =
            account
                .ledger
                .with_work_phase("matrix.graph", "partial producers", |budget| {
                    crate::loan::charge(budget, 1)?;
                    let Contract::Omega { sources, .. } = &self.backing.nodes[handle.slot].contract
                    else {
                        return Err(Error::InvalidPhase);
                    };
                    let mut waiting = false;
                    let mut refused = None;
                    let mut missing = false;
                    for (position, &source) in sources.iter().enumerate() {
                        // One manifest position and one graph node, even for a repeated source.
                        crate::loan::charge(budget, 2)?;
                        let cause = self
                            .backing
                            .nodes
                            .get(source)
                            .ok_or(LoanError::StaleOccupation)?
                            .state;
                        match disposition(cause, source) {
                            Err(Error::InvalidPhase) => waiting = true,
                            Err(error) => return Err(error),
                            Ok(Some(State::DependencyRefused(_))) => {
                                refused.get_or_insert(PartialNumerical::Refused {
                                    position,
                                    source,
                                    cause,
                                });
                            }
                            Ok(Some(State::MissingInput)) => missing = true,
                            Ok(Some(_)) => return Err(Error::InvalidPhase),
                            Ok(None) => {}
                        }
                    }
                    Ok(if waiting {
                        PartialNumerical::Waiting
                    } else if let Some(reason) = refused {
                        reason
                    } else if missing {
                        PartialNumerical::Missing
                    } else {
                        PartialNumerical::Settled
                    })
                });
        self.backing.gate.observe(&result);
        result
    }

    /// Return requested and participating bits for one original 64-cell word.
    /// The difference names requested holes. Neither word grants publication authority.
    ///
    /// # Errors
    /// Requires a live omega declaration and all mapped producers published.
    pub fn partial_numerical_word(
        &self,
        handle: Handle,
        word: usize,
        heap: &Heap,
        account: &mut ExecutionAccount,
    ) -> Result<(u64, u64), Error> {
        if self.partial_numerical_producers(handle, heap, account)? != PartialNumerical::Settled {
            return Err(Error::InvalidPhase);
        }
        let result = (|| {
            let node = &self.backing.nodes[handle.slot];
            let Contract::Omega {
                sources, demand, ..
            } = &node.contract
            else {
                return Err(Error::InvalidPhase);
            };
            if !matches!(
                node.native,
                Some(super::native::Native::OmegaDeclaration(_))
            ) {
                return Err(Error::InvalidPhase);
            }
            let mask = heap
                .mask(*demand, demand.layout())
                .map_err(LoanError::from)?;
            let capacity = mask.axis().capacity();
            if word >= capacity.div_ceil(64) {
                return Err(LoanError::LayoutMismatch.into());
            }
            crate::loan::charge(&mut account.ledger, N)?;
            let tiles = super::drive::coverage::members(&self.backing.nodes, sources)?;
            let readers = self.backing.inventory.readers(heap, &tiles, account)?;
            let mut requested = 0_u64;
            let mut complete = 0_u64;
            let first = word * 64;
            for cell in first..capacity.min(first.saturating_add(64)) {
                crate::loan::charge(&mut account.ledger, 1)?;
                if mask.contains(cell).map_err(LoanError::from)? {
                    let flag = 1_u64 << (cell - first);
                    requested |= flag;
                    let mut covered = true;
                    for position in 0..N {
                        let reader = readers.reader(position).ok_or(LoanError::WrongLoan)?;
                        covered &= reader.contains(cell, account)?;
                    }
                    if covered {
                        complete |= flag;
                    }
                }
            }
            let bound = readers.into_cells(account)?;
            let visits =
                usize::try_from(complete.count_ones()).map_err(|_| LoanError::CountOverflow)?;
            let addresses = visits
                .checked_mul(N)
                .and_then(|n| n.checked_mul(4))
                .ok_or(LoanError::CountOverflow)?;
            crate::loan::charge(&mut account.ledger, addresses)?;
            let mut pending = complete;
            while pending != 0 {
                let offset = usize::try_from(pending.trailing_zeros())
                    .map_err(|_| LoanError::CountOverflow)?;
                bound.preflight(first + offset)?;
                pending &= pending - 1;
            }
            Ok((requested, complete))
        })();
        self.backing.gate.observe(&result);
        result
    }
}

impl<P: Scalar + 'static, const N: usize> Owner<'_, P, N> {
    /// Preserve original typed causes before checking the captured closure at execution.
    pub(super) fn partial_readiness(
        &self,
        handle: Handle,
        heap: &Heap,
        account: &mut ExecutionAccount,
    ) -> Result<Option<State>, Error> {
        let node = &self.backing.nodes[handle.slot];
        if !matches!(node.contract, Contract::Omega { .. }) {
            return self.coverage(handle, heap, account);
        }
        if !matches!(
            node.native,
            Some(super::native::Native::OmegaDeclaration(_))
        ) {
            return Ok(None);
        }
        match self.partial_numerical_producers(handle, heap, account)? {
            PartialNumerical::Waiting => Err(Error::InvalidPhase),
            PartialNumerical::Settled => Ok(None),
            PartialNumerical::Missing => Ok(Some(State::MissingInput)),
            PartialNumerical::Refused { source, .. } => Ok(Some(State::DependencyRefused(source))),
        }
    }
}
