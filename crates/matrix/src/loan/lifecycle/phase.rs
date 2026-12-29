// SPDX-License-Identifier: AGPL-3.0-only
//! Masked phase traversal retains original chart alternatives and parent outcomes.

use nrz_bindings::readings::algebra::Location;
use nrz_scalar::{ArithmeticContext, Scalar};

use super::{
    super::{
        ExecutionAccount, LoanError,
        payload::bit,
        registry::GeneralExternalUse,
        retained_phase::{
            RetainedPhase,
            application::{PhasePlan, PhasePublishedDependency, PhaseRowRequest},
            evaluation::{self, RowError},
            payload::{
                PhaseCellOutcome, PhaseRefusalCause, PhaseRetained, PhaseRowStatus, PhaseScratch,
            },
        },
        retained_sincos::payload::{NativeRecords, NativeScratch},
    },
    general::{GeneralLoanChannel, OwnedGeneralLoan, clear_entry_cell, store_entry_named_point},
};

/// Construct stack-only checked programs for one admitted scalar format.
type Prepare<P> = for<'a> fn(
    &'a RetainedPhase,
    &ArithmeticContext,
) -> Result<evaluation::PreparedEvaluator<'a, P>, LoanError>;

/// Reconstruct one parent once and require origin exclusion and row coverage.
fn checked_parent_source<P: Scalar + 'static>(
    prepared: &evaluation::PreparedEvaluator<'_, P>,
    dependencies: &[PhasePublishedDependency; 2],
    external: &[GeneralExternalUse],
    scratch: &mut PhaseScratch<P>,
    context: &ArithmeticContext,
    rows: &[Option<PhaseRowRequest<P>>],
) -> Result<(), RowError> {
    let source = prepared.source(dependencies, external, scratch, context)?;
    if evaluation::PreparedEvaluator::possible_origin(source) {
        return Err(RowError::Refused(PhaseRefusalCause::PossibleOrigin));
    }
    if !prepared.covered(source, rows) {
        return Err(RowError::Refused(PhaseRefusalCause::UnresolvedRow));
    }
    Ok(())
}

/// Check the retained parent and alternative tables before traversal.
fn traversal_shape<P: Scalar>(
    retained: &PhaseRetained<P>,
    channels: &[GeneralLoanChannel],
) -> Result<usize, LoanError> {
    let capacity = retained.outcomes.len();
    let per_parent = retained
        .components
        .checked_mul(retained.max_rows)
        .ok_or(LoanError::CountOverflow)?;
    if retained.rows.len()
        != capacity
            .checked_mul(per_parent)
            .ok_or(LoanError::CountOverflow)?
        || retained.status.len() != retained.rows.len()
        || retained.dependencies.len() != capacity
        || channels.len() != 4
    {
        return Err(LoanError::LayoutMismatch);
    }
    Ok(per_parent)
}

/// Complete one parent, clearing every alternative mask on its first refusal.
#[expect(
    clippy::too_many_arguments,
    reason = "all borrowed owners have distinct lifetimes"
)]
fn traverse<P: Scalar + 'static>(
    retained: &mut PhaseRetained<P>,
    demand: &[u64],
    ready: &[u64],
    scratch: &mut PhaseScratch<P>,
    law: &RetainedPhase,
    external: &[GeneralExternalUse],
    channels: &mut [GeneralLoanChannel],
    context: &ArithmeticContext,
    prepare: Prepare<P>,
    visited: &mut u64,
) -> Result<(), LoanError> {
    let capacity = retained.outcomes.len();
    let per_parent = traversal_shape(retained, channels)?;
    let prepared = prepare(law, context)?;
    for cell in 0..capacity {
        *visited = visited.checked_add(1).ok_or(LoanError::CountOverflow)?;
        if !bit(demand, cell) {
            continue;
        }
        if !bit(ready, cell) {
            retained.outcomes[cell] = PhaseCellOutcome::MissingInput;
            continue;
        }
        if retained.outcomes[cell] != PhaseCellOutcome::Pending {
            return Err(LoanError::UnsupportedContract);
        }
        let start = cell
            .checked_mul(per_parent)
            .ok_or(LoanError::CountOverflow)?;
        let end = start
            .checked_add(per_parent)
            .ok_or(LoanError::CountOverflow)?;
        let first_row = retained.rows[start..end]
            .iter()
            .find_map(Option::as_ref)
            .ok_or(LoanError::CoverageMismatch)?
            .ordinal;
        let mut failure = None;
        let source = match checked_parent_source(
            &prepared,
            &retained.dependencies[cell],
            external,
            scratch,
            context,
            &retained.rows[start..end],
        ) {
            Ok(()) => Some(()),
            Err(RowError::Refused(cause)) => {
                failure = Some((0, first_row, cause));
                None
            }
            Err(RowError::Loan(error)) => return Err(error),
        };
        if source.is_some() {
            for index in start..end {
                if retained.status[index] != PhaseRowStatus::Pending {
                    continue;
                }
                let component = (index - start) / retained.max_rows;
                let ordinal = retained.rows[index]
                    .as_ref()
                    .ok_or(LoanError::CoverageMismatch)?
                    .ordinal;
                let result = prepared.row(ordinal, context);
                let values = match result {
                    Ok(values) if values[2] <= retained.epsilon => values,
                    Ok(_) => {
                        failure = Some((component, ordinal, PhaseRefusalCause::Target));
                        break;
                    }
                    Err(RowError::Refused(cause)) => {
                        failure = Some((component, ordinal, cause));
                        break;
                    }
                    Err(RowError::Loan(error)) => return Err(error),
                };
                for (channel, value) in channels.iter_mut().zip(values) {
                    store_entry_named_point(channel, index, 0, value)?;
                }
                retained.status[index] = PhaseRowStatus::Complete;
            }
        }
        if let Some((component, row, cause)) = failure {
            for (offset, status) in retained.status[start..end].iter_mut().enumerate() {
                if *status != PhaseRowStatus::Inactive {
                    *status = PhaseRowStatus::Refused;
                }
                clear_entry_cell(channels, start + offset, 1);
            }
            retained.outcomes[cell] = PhaseCellOutcome::Refused {
                component,
                row,
                cause,
            };
        } else {
            retained.outcomes[cell] = PhaseCellOutcome::Complete;
        }
    }
    Ok(())
}

/// Check one terminal parent and its four jointly filled alternative channels.
fn terminal_parent<P: Scalar + 'static>(
    retained: &PhaseRetained<P>,
    cell: usize,
    demand: bool,
    ready: bool,
    channels: &[GeneralLoanChannel],
) -> Result<usize, LoanError> {
    let per_parent = retained
        .components
        .checked_mul(retained.max_rows)
        .ok_or(LoanError::CountOverflow)?;
    let start = cell
        .checked_mul(per_parent)
        .ok_or(LoanError::CountOverflow)?;
    let end = start
        .checked_add(per_parent)
        .ok_or(LoanError::CountOverflow)?;
    let outcome = *retained
        .outcomes
        .get(cell)
        .ok_or(LoanError::LayoutMismatch)?;
    let rows = retained
        .rows
        .get(start..end)
        .ok_or(LoanError::LayoutMismatch)?;
    let status = retained
        .status
        .get(start..end)
        .ok_or(LoanError::LayoutMismatch)?;
    let valid_outcome = match outcome {
        PhaseCellOutcome::NotRequested => !demand && !ready,
        PhaseCellOutcome::MissingInput => demand && !ready,
        PhaseCellOutcome::Refused { component, row, .. } => {
            demand
                && ready
                && component < retained.components
                && rows.iter().enumerate().any(|(offset, entry)| {
                    offset / retained.max_rows == component
                        && entry.as_ref().is_some_and(|entry| entry.ordinal == row)
                        && status[offset] == PhaseRowStatus::Refused
                })
        }
        PhaseCellOutcome::Complete => demand && ready,
        PhaseCellOutcome::Pending => false,
    };
    if !valid_outcome {
        return Err(LoanError::CoverageMismatch);
    }
    let mut completed = 0;
    for (offset, row_status) in status.iter().enumerate() {
        let index = start + offset;
        let active = rows[offset].is_some();
        let expected = match (active, outcome) {
            (false, _) | (true, PhaseCellOutcome::NotRequested) => PhaseRowStatus::Inactive,
            (true, PhaseCellOutcome::Complete) => PhaseRowStatus::Complete,
            (true, PhaseCellOutcome::Refused { .. }) => PhaseRowStatus::Refused,
            (true, PhaseCellOutcome::MissingInput | PhaseCellOutcome::Pending) => {
                PhaseRowStatus::Pending
            }
        };
        let correct_status = *row_status == expected;
        let selected =
            outcome == PhaseCellOutcome::Complete && *row_status == PhaseRowStatus::Complete;
        let flags = channels
            .iter()
            .map(|channel| bit(&channel.payload.components, index));
        if !correct_status || flags.clone().any(|flag| flag != selected) {
            return Err(LoanError::CoverageMismatch);
        }
        if selected {
            completed += 1;
            let load = |channel: &GeneralLoanChannel| -> Result<P, LoanError> {
                channel
                    .payload
                    .matrix
                    .read(channel.layout.components.index(index, 0)?)
            };
            let lower = load(&channels[0])?;
            let upper = load(&channels[1])?;
            let lower_error = load(&channels[2])?;
            let upper_error = load(&channels[3])?;
            if !lower.is_finite()
                || !upper.is_finite()
                || lower > upper
                || !lower_error.is_finite()
                || !upper_error.is_finite()
                || lower_error < P::ZERO
                || upper_error < P::ZERO
                || lower_error > retained.epsilon
                || upper_error > retained.epsilon
            {
                return Err(LoanError::CoverageMismatch);
            }
        }
    }
    Ok(completed)
}

/// Validate retained table dimensions against the four admitted destination slabs.
fn publication_shape(
    loan: &OwnedGeneralLoan,
    records: &NativeRecords,
    demand: &[u64],
    ready: &[u64],
) -> Result<(usize, usize), LoanError> {
    let (outcomes, status, rows, dependencies, components, max_rows) = match records {
        NativeRecords::Phase32(record) => (
            record.outcomes.len(),
            record.status.len(),
            record.rows.len(),
            record.dependencies.len(),
            record.components,
            record.max_rows,
        ),
        NativeRecords::Phase64(record) => (
            record.outcomes.len(),
            record.status.len(),
            record.rows.len(),
            record.dependencies.len(),
            record.components,
            record.max_rows,
        ),
        _ => return Err(LoanError::WrongLoan),
    };
    if loan.core.channels.len() != 4
        || dependencies != outcomes
        || status != rows
        || rows
            != outcomes
                .checked_mul(components)
                .and_then(|n| n.checked_mul(max_rows))
                .ok_or(LoanError::CountOverflow)?
        || demand.len() < outcomes.div_ceil(64)
        || ready.len() < outcomes.div_ceil(64)
    {
        return Err(LoanError::LayoutMismatch);
    }
    Ok((outcomes, rows))
}

/// Reauthenticate phase sources and terminal rows before the common atomic move.
pub(in crate::loan) fn validate_publication(
    loan: &OwnedGeneralLoan,
    account: &mut ExecutionAccount,
) -> Result<(), LoanError> {
    let detached = loan.sincos.as_ref().ok_or(LoanError::WrongLoan)?;
    let payload = loan.core.bundle.sincos.get().ok_or(LoanError::WrongLoan)?;
    let attachment = payload.law.phase()?;
    attachment.validate()?;
    let law = attachment.law();
    let records = payload
        .records
        .try_borrow()
        .map_err(|_| LoanError::WrongLoan)?;
    let (outcomes, rows) = publication_shape(loan, &records, &detached.demand, &detached.ready)?;
    let mut inspected = 0_u64;
    let result =
        account
            .ledger
            .with_work_phase(crate::loan::FAMILY, "phase masked publication", |budget| {
                let operation = match &*records {
                    NativeRecords::Phase32(record) => &record.operation,
                    NativeRecords::Phase64(record) => &record.operation,
                    _ => return Err(LoanError::WrongLoan),
                };
                operation.authenticate_for_evaluation(law, budget).map_err(
                    |error| match error {
                        crate::loan::retained_phase::RetainedPhaseError::Loan(error) => error,
                        _ => LoanError::TargetMismatch,
                    },
                )?;
                let dependencies = match &*records {
                    NativeRecords::Phase32(record) => &record.dependencies,
                    NativeRecords::Phase64(record) => &record.dependencies,
                    _ => return Err(LoanError::WrongLoan),
                };
                crate::loan::retained_phase::application::recheck_publication_sources(
                    law,
                    dependencies,
                    &loan.core.external,
                    loan.core.identity.account,
                    &detached.demand,
                    &detached.ready,
                    budget,
                    &mut inspected,
                )?;
                let complete = match &*records {
                    NativeRecords::Phase32(record) => record
                        .status
                        .iter()
                        .filter(|status| **status == PhaseRowStatus::Complete)
                        .count(),
                    NativeRecords::Phase64(record) => record
                        .status
                        .iter()
                        .filter(|status| **status == PhaseRowStatus::Complete)
                        .count(),
                    _ => return Err(LoanError::WrongLoan),
                };
                let visits = rows
                    .checked_add(rows.div_ceil(64))
                    .and_then(|n| n.checked_mul(4))
                    .and_then(|n| n.checked_add(outcomes))
                    .and_then(|n| n.checked_add(rows))
                    .and_then(|n| n.checked_add(complete.checked_mul(4)?))
                    .ok_or(LoanError::CountOverflow)?;
                crate::loan::charge(budget, visits)?;
                for channel in &loan.core.channels {
                    if channel.extent.rows() != rows || channel.extent.columns() != 1 {
                        return Err(LoanError::LayoutMismatch);
                    }
                }
                let mut observed = 0;
                for cell in 0..outcomes {
                    inspected += 1;
                    let demand = bit(&detached.demand, cell);
                    let ready = bit(&detached.ready, cell);
                    observed += match &*records {
                        NativeRecords::Phase32(record) => {
                            terminal_parent(record, cell, demand, ready, &loan.core.channels)?
                        }
                        NativeRecords::Phase64(record) => {
                            terminal_parent(record, cell, demand, ready, &loan.core.channels)?
                        }
                        _ => return Err(LoanError::WrongLoan),
                    };
                }
                if observed != complete {
                    return Err(LoanError::CoverageMismatch);
                }
                Ok(())
            });
    tracing::event!(name: "nrz.layout", target: "nrz::work", tracing::Level::TRACE,
        family = "matrix.loan", operation = "phase masked publication",
        tariff_revision = 1_u64, phase = "publication", action = "metadata-visit",
        count = inspected, unit = "records",
        outcome = if result.is_ok() { "completed" } else { "refused" },
        complete = true, loss = false);
    result
}

/// Require the common closure to preserve each phase parent's all-or-none mask.
pub(in crate::loan) fn validate_selected(
    loan: &OwnedGeneralLoan,
    selected: &[bool],
) -> Result<(), LoanError> {
    let payload = loan.core.bundle.sincos.get().ok_or(LoanError::WrongLoan)?;
    let records = payload
        .records
        .try_borrow()
        .map_err(|_| LoanError::WrongLoan)?;
    let (outcomes, status) = match &*records {
        NativeRecords::Phase32(record) => (&record.outcomes, &record.status),
        NativeRecords::Phase64(record) => (&record.outcomes, &record.status),
        _ => return Err(LoanError::WrongLoan),
    };
    if selected.len() != loan.core.roots.len()
        || loan.core.channels.len() != 4
        || outcomes.is_empty() && !status.is_empty()
        || !outcomes.is_empty() && status.len() % outcomes.len() != 0
    {
        return Err(LoanError::LayoutMismatch);
    }
    let per_parent = status.len() / outcomes.len().max(1);
    for (index, row_status) in status.iter().enumerate() {
        let parent = index / per_parent;
        let expected = outcomes[parent] == PhaseCellOutcome::Complete
            && *row_status == PhaseRowStatus::Complete;
        for channel in 0..4 {
            let vertex = loan.core.incidence.vertex(channel, index)?;
            if selected.get(vertex) != Some(&expected) {
                return Err(LoanError::CoverageMismatch);
            }
        }
    }
    Ok(())
}

/// A second evaluation must refuse before charging another traversal allowance.
fn has_repeated_parent(
    records: &NativeRecords,
    demand: &[u64],
    ready: &[u64],
    capacity: usize,
) -> bool {
    (0..capacity).any(|cell| {
        if !bit(demand, cell) || !bit(ready, cell) {
            return false;
        }
        match records {
            NativeRecords::Phase32(record) => record.outcomes[cell] != PhaseCellOutcome::Pending,
            NativeRecords::Phase64(record) => record.outcomes[cell] != PhaseCellOutcome::Pending,
            _ => true,
        }
    })
}

impl OwnedGeneralLoan {
    /// Evaluate each selected parent under its original checked phase rows.
    ///
    /// The work allowance is reserved before historical source loads. A refused
    /// row clears all four output masks for its parent while later parents proceed.
    ///
    /// # Errors
    /// Refuses a foreign owner, malformed retained member or exhausted Work.
    pub fn evaluate_masked_phase(
        &mut self,
        context: &ArithmeticContext,
        account: &mut ExecutionAccount,
    ) -> Result<(), LoanError> {
        account.authenticate(self.core.identity.account)?;
        let detached = self.sincos.as_mut().ok_or(LoanError::WrongLoan)?;
        let payload = self.core.bundle.sincos.get().ok_or(LoanError::WrongLoan)?;
        let attachment = payload.law.phase()?;
        attachment.validate()?;
        let law = attachment.law();
        let mut records = payload
            .records
            .try_borrow_mut()
            .map_err(|_| LoanError::WrongLoan)?;
        let (capacity, alternatives, components, rows, operation) = match &*records {
            NativeRecords::Phase32(record) => (
                record.outcomes.len(),
                record.rows.len(),
                record.components,
                record.max_rows,
                &record.operation,
            ),
            NativeRecords::Phase64(record) => (
                record.outcomes.len(),
                record.rows.len(),
                record.components,
                record.max_rows,
                &record.operation,
            ),
            _ => return Err(LoanError::WrongLoan),
        };
        let ready = (0..capacity)
            .filter(|cell| bit(&detached.demand, *cell) && bit(&detached.ready, *cell))
            .count();
        if has_repeated_parent(&records, &detached.demand, &detached.ready, capacity) {
            tracing::event!(name: "nrz.layout", target: "nrz::work", tracing::Level::TRACE,
                family = "matrix.loan", operation = "phase masked evaluation",
                tariff_revision = 1_u64, phase = "execution", action = "metadata-visit",
                count = 0_u64, unit = "records", outcome = "refused",
                complete = true, loss = false);
            return Err(LoanError::UnsupportedContract);
        }
        let plan = PhasePlan {
            capacity,
            alternatives,
            parent_words: capacity.div_ceil(64),
            declared_ready: capacity,
        };
        let degree = law.evaluation_degree()?;
        account.ledger.with_work_phase(
            crate::loan::FAMILY,
            "phase masked evaluation",
            |budget| {
                operation.authenticate_for_evaluation(law, budget).map_err(
                    |error| match error {
                        crate::loan::retained_phase::RetainedPhaseError::Loan(error) => error,
                        _ => LoanError::TargetMismatch,
                    },
                )?;
                let work = plan.evaluation_work(components, rows, degree, ready)?;
                budget.work(work, Location::new("masked phase evaluation"))?;
                Ok::<(), LoanError>(())
            },
        )?;
        let demand = &detached.demand;
        let ready_words = &detached.ready;
        let mut visited = 0_u64;
        let result = match (&mut *records, &mut detached.scratch) {
            (NativeRecords::Phase32(retained), NativeScratch::Phase32(scratch)) => traverse(
                retained,
                demand,
                ready_words,
                scratch,
                law,
                &self.core.external,
                &mut self.core.channels,
                context,
                evaluation::binary32,
                &mut visited,
            ),
            (NativeRecords::Phase64(retained), NativeScratch::Phase64(scratch)) => traverse(
                retained,
                demand,
                ready_words,
                scratch,
                law,
                &self.core.external,
                &mut self.core.channels,
                context,
                evaluation::binary64,
                &mut visited,
            ),
            _ => Err(LoanError::WrongLoan),
        };
        tracing::event!(name: "nrz.layout", target: "nrz::work", tracing::Level::TRACE,
            family = "matrix.loan", operation = "phase masked evaluation",
            tariff_revision = 1_u64, phase = "execution", action = "metadata-visit",
            count = visited, unit = "records",
            outcome = if result.is_ok() { "completed" } else { "refused" },
            complete = true, loss = false);
        result
    }
}

#[cfg(test)]
impl OwnedGeneralLoan {
    /// Exchange one parent's historical coordinates for a publication refusal.
    pub(in crate::loan) fn phase_swap_dependencies(&self, cell: usize) -> Result<(), LoanError> {
        let payload = self.core.bundle.sincos.get().ok_or(LoanError::WrongLoan)?;
        let mut records = payload
            .records
            .try_borrow_mut()
            .map_err(|_| LoanError::WrongLoan)?;
        let dependencies = match &mut *records {
            NativeRecords::Phase32(record) => &mut record.dependencies,
            NativeRecords::Phase64(record) => &mut record.dependencies,
            _ => return Err(LoanError::WrongLoan),
        };
        dependencies
            .get_mut(cell)
            .ok_or(LoanError::LayoutMismatch)?
            .swap(0, 1);
        Ok(())
    }

    /// Replace one terminal outcome while preserving the original row data.
    pub(in crate::loan) fn phase_replace_outcome(
        &self,
        cell: usize,
        next: PhaseCellOutcome,
    ) -> Result<PhaseCellOutcome, LoanError> {
        let payload = self.core.bundle.sincos.get().ok_or(LoanError::WrongLoan)?;
        let mut records = payload
            .records
            .try_borrow_mut()
            .map_err(|_| LoanError::WrongLoan)?;
        let outcomes = match &mut *records {
            NativeRecords::Phase32(record) => &mut record.outcomes,
            NativeRecords::Phase64(record) => &mut record.outcomes,
            _ => return Err(LoanError::WrongLoan),
        };
        let outcome = outcomes.get_mut(cell).ok_or(LoanError::LayoutMismatch)?;
        Ok(std::mem::replace(outcome, next))
    }

    /// Read one unreported endpoint after its selected flag was set.
    pub(in crate::loan) fn phase_value<P: Scalar + 'static>(
        &self,
        channel: usize,
        alternative: usize,
    ) -> Result<P, LoanError> {
        let role = self
            .core
            .channels
            .get(channel)
            .ok_or(LoanError::LayoutMismatch)?;
        if !bit(&role.payload.components, alternative) {
            return Err(LoanError::CoverageMismatch);
        }
        let address = role.layout.components.index(alternative, 0)?;
        role.payload.matrix.read::<P>(address)
    }

    /// Inspect one phase outcome in its unpublished owner during focused tests.
    pub(in crate::loan) fn phase_outcome(
        &self,
        cell: usize,
    ) -> Result<PhaseCellOutcome, LoanError> {
        let payload = self.core.bundle.sincos.get().ok_or(LoanError::WrongLoan)?;
        let records = payload
            .records
            .try_borrow()
            .map_err(|_| LoanError::WrongLoan)?;
        match &*records {
            NativeRecords::Phase32(rows) => rows.outcomes.get(cell).copied(),
            NativeRecords::Phase64(rows) => rows.outcomes.get(cell).copied(),
            _ => None,
        }
        .ok_or(LoanError::WrongLoan)
    }
}
