// SPDX-License-Identifier: AGPL-3.0-only
//! Only replay-derived incidence can earn immutable result evidence.

use super::{Demand, ExecutionAccount, LoanError, Outcome, OwnedGeneralLoan, Schedule, charge};
use crate::loan::application::contraction::traversal::Position;
use crate::loan::registry::GeneralExternalUse;
use crate::loan::{
    ContractionReplay, GeneralHandbackOutcome, GeneralLoanTicket, GeneralPublishedTile,
    NumericalErrorScope,
};
use nrz_bindings::{ManagedSymbol, QuantitySymbol};
use nrz_scalar::{ArithmeticContext, Scalar};

/// One set of production uses, in native input order. The graph declarations
/// and incidence scratch stay borrowed until a terminal decision.
#[derive(Debug)]
pub struct ContractionInputs<'a> {
    /// Original host companion contract. Selecting local coverage can only weaken
    /// the chain guarantee. A retained local result always forces local coverage.
    pub host_scope: NumericalErrorScope,
    /// Ordered payload channels and independent expected declarations per parent.
    pub channels: &'a [([usize; 3], [&'a QuantitySymbol; 3])],
    /// Original destination quantities, including contributions in declaration order.
    pub destination: &'a [ManagedSymbol],
    /// Counts of original versions and incidence edges per parent.
    pub inventory: &'a [(usize, usize)],
    /// Scratch covering every distinct reachable publication.
    pub scratch: &'a mut [Option<GeneralLoanTicket>],
    /// Actual completed coefficient result when the operator is computed.
    pub producer: Option<&'a ContractionPublication<'a>>,
    /// Original right reading producer, if this use consumes a computed reading.
    pub argument: Option<&'a ContractionPublication<'a>>,
}

/// Immutable computation evidence borrows the exact replay across historical reads.
#[derive(Debug)]
pub struct ContractionPublication<'a> {
    /// Published numerical owner including its original immutable ancestors.
    tile: GeneralPublishedTile,
    /// Charged resolution, execution and handback phases on this account.
    work: u64,
    /// Simultaneous typed staging of the numerical plan.
    staged: usize,
    /// Full authority of this exact output.
    replay: &'a ContractionReplay<'a, GeneralLoanTicket>,
    /// Retained numerical channel interpretation.
    scope: NumericalErrorScope,
}

impl<'a> ContractionPublication<'a> {
    /// Execution ledger delta from detached admission through terminal handback.
    #[must_use]
    pub const fn publication_work(&self) -> u64 {
        self.work
    }

    /// Peak incidence, offset and demand payload bytes in numerical preparation.
    #[must_use]
    pub const fn numerical_staging(&self) -> usize {
        self.staged
    }

    /// Original tile including qualified masks and retained versions.
    #[must_use]
    pub const fn tile(&self) -> &GeneralPublishedTile {
        &self.tile
    }

    /// Original result authority and exact logical output order.
    #[must_use]
    pub const fn replay(&self) -> &ContractionReplay<'a, GeneralLoanTicket> {
        self.replay
    }

    /// Scope of this publication's numerical error.
    #[must_use]
    pub const fn error_scope(&self) -> NumericalErrorScope {
        self.scope
    }
}

/// Immutable handback or the identical owner for a new attempt or cancellation.
#[must_use]
#[derive(Debug)]
pub enum ContractionAttempt<'a> {
    /// Every selected stored row was produced under the original operation.
    Published(ContractionPublication<'a>),
    /// No evidence escaped. A new attempt recomputes all numerical output.
    Repair(LoanError, OwnedGeneralLoan),
}

/// Borrowed original lowering owner and its independent exact limits.
#[derive(Debug)]
pub struct AffineLowering<'a, P: Scalar> {
    /// Original retained constant use.
    pub pi: &'a crate::PiConstant<P>,
    /// Original descriptor conversion ceiling.
    pub exact: &'a nrz_bindings::LimitsOverride,
    /// Original native parser limits.
    pub literals: nrz_scalar::LiteralLimits,
}

impl OwnedGeneralLoan {
    /// Borrow the sealed producer only for the precise computed operand.
    fn producer_version(
        replay: &ContractionReplay<'_, GeneralLoanTicket>,
        inputs: &ContractionInputs<'_>,
        account: &mut ExecutionAccount,
    ) -> Result<Option<GeneralLoanTicket>, LoanError> {
        let Some(upstream) = inputs.producer else {
            if replay
                .product()
                .is_some_and(|adapter| adapter.operation().operator().source_witness().is_some())
            {
                return Err(LoanError::TargetMismatch);
            }
            return Ok(None);
        };
        let product = replay.product().ok_or(LoanError::TargetMismatch)?;
        account
            .ledger
            .with_work_phase(crate::loan::FAMILY, "contraction producer", |budget| {
                let checked = if let Some(source) = upstream.replay.affine() {
                    product.check_affine_coefficients(source, budget)
                } else {
                    product.check_product_coefficients(
                        upstream.replay.product().ok_or(LoanError::TargetMismatch)?,
                        budget,
                    )
                };
                checked.map_err(|error| match error {
                    nrz_bindings::readings::ReadingOperationError::Algebra(fault) => {
                        LoanError::Budget(fault)
                    }
                    _ => LoanError::TargetMismatch,
                })?;
                Ok::<_, LoanError>(())
            })?;
        Ok(Some(upstream.tile.pin().ticket()?))
    }

    /// Prepare a fixed equation before any payload access.
    fn prepare_affine<P: Scalar + 'static>(
        &mut self,
        replay: &ContractionReplay<'_, GeneralLoanTicket>,
        inputs: &ContractionInputs<'_>,
        policy: &AffineLowering<'_, P>,
        context: &ArithmeticContext,
        account: &mut ExecutionAccount,
    ) -> Result<usize, LoanError> {
        use crate::kernels::lowering::{Coefficient, checked_definition};
        use crate::loan::application::contraction::traversal::Term;
        use nrz_accuracy::Nonnegative;
        let adapter = replay.affine().ok_or(LoanError::UnsupportedContract)?;
        let map = adapter.operation().map();
        let inner = usize::try_from(map.inputs()).map_err(|_| LoanError::CountOverflow)?;
        let total = usize::try_from(map.outputs()).map_err(|_| LoanError::CountOverflow)?;
        let channel = self
            .core
            .channels
            .first()
            .ok_or(LoanError::LayoutMismatch)?;
        let cells = channel.extent.rows();
        let width = channel.extent.columns();
        if cells.checked_mul(width) != Some(total) || inner != adapter.input().entries().len() {
            return Err(LoanError::LayoutMismatch);
        }
        let count = total.checked_mul(inner).ok_or(LoanError::CountOverflow)?;
        let stride = width.checked_mul(inner).ok_or(LoanError::CountOverflow)?;
        let (definitions, bias) = replay
            .definitions()
            .split_at_checked(count)
            .ok_or(LoanError::LayoutMismatch)?;
        if bias.len() != total {
            return Err(LoanError::LayoutMismatch);
        }
        let staged =
            account
                .ledger
                .with_work_phase(crate::loan::FAMILY, "fixed staging", |budget| {
                    let bytes = price::<Term<P>, Demand<'_, P>>(
                        count,
                        cells,
                        self.core.external.len(),
                        budget,
                        total
                            .checked_mul(size_of::<Coefficient<P>>())
                            .ok_or(LoanError::ByteOverflow)?,
                    )?;
                    charge(budget, total)?;
                    Ok::<_, LoanError>(bytes)
                })?;
        let mut terms = workspace::<Term<P>>(count)?;
        let mut offsets = workspace::<Coefficient<P>>(total)?;
        let mut demand = workspace::<Demand<'_, P>>(cells)?;
        account
            .ledger
            .with_work_phase(crate::loan::FAMILY, "fixed gathering", |budget| {
                for cell in 0..cells {
                    for component in 0..width {
                        let ordinal = cell + cells * component;
                        let shift = checked_definition(
                            &bias[ordinal],
                            policy.pi,
                            policy.exact,
                            policy.literals,
                            context,
                            budget,
                        )
                        .map_err(lowering_error)?;
                        offsets.push(shift);
                        for (term, source) in adapter.input().entries().iter().enumerate() {
                            let position = self.resolve_entry(source, inputs)?;
                            let coefficient = checked_definition(
                                &definitions[ordinal * inner + term],
                                policy.pi,
                                policy.exact,
                                policy.literals,
                                context,
                                budget,
                            )
                            .map_err(lowering_error)?;
                            let low = coefficient.enclosure.lower().get().abs();
                            let high = coefficient.enclosure.upper().get().abs();
                            let magnitude = Nonnegative::new(if low >= high { low } else { high })
                                .map_err(|_| LoanError::UnsupportedContract)?;
                            terms.push(Term {
                                position,
                                coefficient,
                                magnitude,
                            });
                        }
                    }
                }
                Ok::<_, LoanError>(())
            })?;
        for cell in 0..cells {
            demand.push(Demand {
                schedule: Schedule::FixedAffine(
                    &offsets[cell * width..(cell + 1) * width],
                    &terms[cell * stride..(cell + 1) * stride],
                ),
                outcome: Outcome::Outside,
            });
        }
        self.evaluate_contraction(&mut demand, inner, context, account)?;
        Ok(staged)
    }

    /// The complete crown is checked twice on the original detached owner.
    fn run_checked_operation<P: Scalar + 'static>(
        &mut self,
        heap: &crate::Heap,
        replay: &ContractionReplay<'_, GeneralLoanTicket>,
        inputs: &mut ContractionInputs<'_>,
        lowering: Option<&AffineLowering<'_, P>>,
        context: &ArithmeticContext,
        account: &mut ExecutionAccount,
    ) -> Result<usize, LoanError> {
        account.authenticate(self.core.identity.account)?;
        if !matches!(
            inputs.host_scope,
            NumericalErrorScope::LocalOperation | NumericalErrorScope::HostInput
        ) {
            return Err(LoanError::UnsupportedContract);
        }

        self.check_held_contraction_ancestry(heap, inputs.inventory, inputs.scratch, account)?;
        let operator = Self::producer_version(replay, inputs, account)?;
        let argument = if let Some(source) = inputs.argument {
            let target = if let Some(adapter) = replay.product() {
                adapter.input()
            } else {
                replay
                    .affine()
                    .ok_or(LoanError::UnsupportedContract)?
                    .input()
            };
            account.ledger.with_work_phase(
                crate::loan::FAMILY,
                "contraction reading source",
                |budget| {
                    charge(budget, 1)?;
                    charge(budget, target.entries().len())?;
                    if source.replay.node() != target.reading().node()
                        || source.replay.entries() != target.entries()
                    {
                        return Err(LoanError::TargetMismatch);
                    }
                    Ok::<_, LoanError>(())
                },
            )?;
            Some(source.tile.pin().ticket()?)
        } else {
            None
        };
        let source = [operator, argument];
        account.ledger.with_work_phase(
            crate::loan::FAMILY,
            "contraction physical result",
            |budget| {
                charge(budget, 1)?;
                let Some(ManagedSymbol::Quantity(selected)) = inputs.destination.first() else {
                    return Err(LoanError::TargetMismatch);
                };
                let meanings = if let Some(product) = replay.product() {
                    if selected.reading().is_some() {
                        return Err(LoanError::TargetMismatch);
                    }
                    product.operation().entries()
                } else {
                    let reading = replay
                        .affine()
                        .ok_or(LoanError::TargetMismatch)?
                        .output()
                        .reading();
                    if selected.reading().is_some() {
                        return Err(LoanError::TargetMismatch);
                    }
                    reading.entries()
                };
                charge(budget, meanings.len())?;
                if meanings.len() != replay.entries().len()
                    || meanings
                        .iter()
                        .any(|entry| entry.descriptor() != selected.descriptor())
                {
                    return Err(LoanError::TargetMismatch);
                }
                Ok::<_, LoanError>(())
            },
        )?;
        self.check_inventory_with_origin::<P>(
            replay,
            inputs.channels,
            inputs.destination,
            source,
            account,
        )?;
        let staged = match (replay.product(), lowering) {
            (Some(adapter), None) => {
                self.prepare_product::<P>(adapter, inputs, context, account)?
            }
            (None, Some(policy)) => {
                self.prepare_affine::<P>(replay, inputs, policy, context, account)?
            }
            _ => return Err(LoanError::UnsupportedContract),
        };
        self.check_held_contraction_ancestry(heap, inputs.inventory, inputs.scratch, account)?;
        self.check_contraction_destination::<P>(inputs.destination, replay.entries(), account)?;
        Ok(staged)
    }

    /// Execute a replayed rational law or product and consume its detached result through the original handback.
    ///
    /// The left coefficients and right coordinates come from the original ordered adapter.
    /// This route takes ownership of all output writes, including clears on suppressed cells.
    /// A repair outcome retains the caller's original cancellation and retry authority.
    pub fn publish_contraction<'a, P: Scalar + 'static>(
        mut self,
        heap: &mut crate::Heap,
        replay: &'a ContractionReplay<'a, GeneralLoanTicket>,
        mut inputs: ContractionInputs<'_>,
        lowering: Option<&AffineLowering<'_, P>>,
        context: &ArithmeticContext,
        account: &mut ExecutionAccount,
    ) -> ContractionAttempt<'a> {
        let start = account.usage().work;
        let reservation = match self.run_checked_operation::<P>(
            heap,
            replay,
            &mut inputs,
            lowering,
            context,
            account,
        ) {
            Ok(bytes) => bytes,
            Err(error) => return ContractionAttempt::Repair(error, self),
        };
        let scope = if matches!(
            inputs.host_scope,
            NumericalErrorScope::LocalOperation | NumericalErrorScope::PropagatedLocal
        ) || [inputs.producer, inputs.argument]
            .into_iter()
            .flatten()
            .any(|owner| {
                matches!(
                    owner.scope,
                    NumericalErrorScope::LocalOperation | NumericalErrorScope::PropagatedLocal
                )
            }) {
            NumericalErrorScope::PropagatedLocal
        } else {
            NumericalErrorScope::PropagatedInput
        };
        match heap.handback_general_loan(self, account) {
            GeneralHandbackOutcome::Published(tile) => {
                ContractionAttempt::Published(ContractionPublication {
                    tile,
                    replay,
                    scope,
                    work: account.usage().work - start,
                    staged: reservation,
                })
            }
            GeneralHandbackOutcome::Repair(error, loan) => ContractionAttempt::Repair(error, loan),
        }
    }

    /// Resolve a checked scalar ticket without loading a numerical payload.
    fn resolve_entry(
        &self,
        ticket: &crate::EntryTicket<GeneralLoanTicket>,
        inputs: &ContractionInputs<'_>,
    ) -> Result<Position, LoanError> {
        for (parent, source) in self.core.external.iter().enumerate() {
            let GeneralExternalUse::General(edge) = source else {
                return Err(LoanError::UnsupportedContract);
            };
            if edge.group != ticket.region.identity {
                continue;
            }
            let channels = inputs
                .channels
                .get(parent)
                .ok_or(LoanError::TargetMismatch)?
                .0;
            let bundle = edge.bundle.payload.get().ok_or(LoanError::WrongLoan)?;
            let rows = bundle
                .channels
                .get(channels[0])
                .ok_or(LoanError::TargetMismatch)?
                .extent
                .rows();
            let index = usize::try_from(ticket.index).map_err(|_| LoanError::CountOverflow)?;
            return Ok(Position {
                parent,
                channels,
                cell: index.checked_rem(rows).ok_or(LoanError::LayoutMismatch)?,
                component: index.checked_div(rows).ok_or(LoanError::LayoutMismatch)?,
            });
        }
        Err(LoanError::TargetMismatch)
    }

    /// Check axis cardinalities before stable column-major expansion.
    fn product_shape(
        adapter: &crate::OperatorAdapter<GeneralLoanTicket>,
    ) -> Result<(usize, usize, usize), LoanError> {
        let [rows, inner] = adapter
            .operation()
            .operator()
            .axes()
            .each_ref()
            .map(|axis| axis.order().len());
        let columns = adapter.operation().input().axes()[1].order().len();
        if rows.checked_mul(inner) != Some(adapter.coefficients().len())
            || inner.checked_mul(columns) != Some(adapter.input().entries().len())
            || rows.checked_mul(columns) != Some(adapter.result().len())
        {
            return Err(LoanError::LayoutMismatch);
        }
        Ok((rows, inner, columns))
    }

    /// Every position derives from an original ticket. No caller-supplied incidence survives.
    fn prepare_product<P: Scalar + 'static>(
        &mut self,
        adapter: &crate::OperatorAdapter<GeneralLoanTicket>,
        inputs: &ContractionInputs<'_>,
        context: &ArithmeticContext,
        account: &mut ExecutionAccount,
    ) -> Result<usize, LoanError> {
        let (rows, inner, columns) = Self::product_shape(adapter)?;
        let channel = self
            .core
            .channels
            .first()
            .ok_or(LoanError::LayoutMismatch)?;
        let cells = channel.extent.rows();
        let width = channel.extent.columns();
        let total = rows.checked_mul(columns).ok_or(LoanError::CountOverflow)?;
        if cells.checked_mul(width) != Some(total) {
            return Err(LoanError::LayoutMismatch);
        }
        let stride = width.checked_mul(inner).ok_or(LoanError::CountOverflow)?;
        let count = total.checked_mul(inner).ok_or(LoanError::CountOverflow)?;
        let retention = self.core.external.len();
        let staged =
            account
                .ledger
                .with_work_phase(crate::loan::FAMILY, "ordered staging", |budget| {
                    price::<(Position, Position), Demand<'_, P>>(count, cells, retention, budget, 0)
                })?;
        let mut terms = workspace::<(Position, Position)>(count)?;
        let mut demand = workspace::<Demand<'_, P>>(cells)?;
        account
            .ledger
            .with_work_phase(crate::loan::FAMILY, "ordered gathering", |budget| {
                charge(budget, 1)?;

                for cell in 0..cells {
                    for component in 0..width {
                        let ordinal = cell + cells * component;
                        let row = ordinal.checked_rem(rows).ok_or(LoanError::LayoutMismatch)?;
                        let column = ordinal.checked_div(rows).ok_or(LoanError::LayoutMismatch)?;
                        for term in 0..inner {
                            let left = self.resolve_entry(
                                &adapter.coefficients()[row + term * rows],
                                inputs,
                            )?;
                            let right = self.resolve_entry(
                                &adapter.input().entries()[term + inner * column],
                                inputs,
                            )?;
                            terms.push((left, right));
                        }
                    }
                }
                Ok::<_, LoanError>(())
            })?;
        for cell in 0..cells {
            demand.push(Demand {
                schedule: Schedule::OrderedContraction(&terms[cell * stride..(cell + 1) * stride]),
                outcome: Outcome::Outside,
            });
        }
        self.evaluate_contraction(&mut demand, inner, context, account)?;
        Ok(staged)
    }
}

/// All staging buffers are empty until the full preparation charge succeeds.
fn workspace<T>(count: usize) -> Result<Vec<T>, LoanError> {
    let mut buffer = Vec::new();
    #[cfg(test)]
    if count != 0 && size_of::<T>() != 0 {
        crate::loan::fault::before()?;
    }
    buffer
        .try_reserve_exact(count)
        .map_err(|_| LoanError::AllocationRefused)?;
    Ok(buffer)
}

/// Price each reservation, cleanup, use resolution and row demand before filling maps.
fn price<A, B>(
    count: usize,
    cells: usize,
    retained: usize,
    budget: &mut nrz_bindings::Budget,
    extra: usize,
) -> Result<usize, LoanError> {
    let bytes = count
        .checked_mul(size_of::<A>())
        .and_then(|v| v.checked_add(cells.checked_mul(size_of::<B>())?))
        .and_then(|v| v.checked_add(extra))
        .ok_or(LoanError::CountOverflow)?;
    budget.check(
        nrz_bindings::readings::algebra::limits::BudgetKind::StagedPayloadBytes,
        u64::try_from(bytes).map_err(|_| LoanError::CountOverflow)?,
        crate::loan::AT,
    )?;
    let per = retained
        .checked_add(1)
        .and_then(|v| v.checked_mul(2))
        .ok_or(LoanError::CountOverflow)?;
    charge(
        budget,
        count
            .checked_mul(per)
            .and_then(|v| v.checked_add(cells))
            .ok_or(LoanError::CountOverflow)?,
    )?;
    Ok(bytes)
}

/// Retain the exact ledger failure across numerical adaptation.
pub(super) fn lowering_error(error: crate::ConversionError) -> LoanError {
    match error {
        crate::ConversionError::Map(
            nrz_bindings::MapError::Algebra(fault)
            | nrz_bindings::MapError::Units(nrz_bindings::UnitError::Arithmetic(fault))
            | nrz_bindings::MapError::Pairing(nrz_bindings::PairingError::Units(
                nrz_bindings::UnitError::Arithmetic(fault),
            )),
        ) => LoanError::Budget(fault),
        _ => LoanError::UnsupportedContract,
    }
}
