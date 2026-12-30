// SPDX-License-Identifier: AGPL-3.0-only
//! Whole-cell coverage is established before paying and executing centered schedules.

use super::{OwnedGeneralLoan, charge, clear_entry_cell, store_entry_named_point};
use crate::loan::{ExecutionAccount, LoanError, application::contraction::traversal::Schedule};
use nrz_scalar::{ArithmeticContext, Scalar};

mod seal;
pub use seal::{AffineLowering, ContractionAttempt, ContractionInputs, ContractionPublication};

#[cfg(test)]
mod tests;

/// Immutable per-cell plan. Preparation supplies one item for every original result cell.
pub(in crate::loan) struct Demand<'a, P: Scalar> {
    /// Original gathered roles in component order.
    pub(in crate::loan) schedule: Schedule<'a, P>,
    /// Pre-reserved private outcome, distinct from the original demand.
    pub(in crate::loan) outcome: Outcome,
}

/// Private completion states retain numerical refusal independently of missing input.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::loan) enum Outcome {
    /// No row requested.
    Outside,
    /// An original incidence is unavailable.
    MissingInput,
    /// Coverage preflight succeeded, with no numerical payload access.
    Selected,
    /// All components and contributions completed.
    Complete,
    /// First failed component of a suppressed cell.
    Refused(usize),
}

/// Authenticate output meaning and role edges before numerical access.
fn check_output(
    declaration: &crate::loan::GeneralTileDeclaration,
    count: usize,
    budget: &mut nrz_bindings::Budget,
) -> Result<(), LoanError> {
    use nrz_bindings::{ManagedRole, ManagedTarget, ProductContributionKind};
    let roles = [
        ManagedRole::Value,
        ManagedRole::DeterministicBound,
        ManagedRole::NumericalError,
        ManagedRole::ProductContribution(ProductContributionKind::RightLinear),
        ManagedRole::ProductContribution(ProductContributionKind::LeftLinear),
        ManagedRole::ProductContribution(ProductContributionKind::Interaction),
    ];
    let inventory = declaration.inventory().channels();
    if inventory.len() != count {
        return Err(LoanError::TargetMismatch);
    }
    for (ordinal, declared) in inventory.iter().enumerate() {
        if declared.role() != roles[ordinal] {
            return Err(LoanError::TargetMismatch);
        }
        if ordinal != 0 {
            charge(budget, declared.targets().len())?;
            for (entry, targets) in declared.targets().iter().enumerate() {
                if !matches!(targets.as_slice(), [ManagedTarget::Local {channel: 0, entry: selected}] if *selected == entry)
                {
                    return Err(LoanError::TargetMismatch);
                }
            }
        }
    }
    Ok(())
}

impl OwnedGeneralLoan {
    /// Resolve an exact adapter entry against this request's original gathered channels.
    ///
    /// The ticket selects a publication and a column-major entry within its value
    /// channel. The ordered quantities independently identify the value and both
    /// radius symbols. Coverage is deliberately separate so structural checks
    /// can still reach every operand of a masked cell.
    ///
    /// # Errors
    /// Refuses a foreign account, another publication, changed role, companion
    /// edge, graph identity, format, component or exhausted qualification Work.
    pub fn check_contraction_input<P: Scalar + 'static>(
        &self,
        parent: usize,
        channels: [usize; 3],
        symbols: [&nrz_bindings::QuantitySymbol; 3],
        ticket: &crate::EntryTicket<crate::loan::GeneralLoanTicket>,
        account: &mut ExecutionAccount,
    ) -> Result<bool, LoanError> {
        use crate::loan::application::contraction::traversal::Position;
        use crate::loan::registry::GeneralExternalUse;
        use nrz_bindings::ManagedSymbol;
        account.authenticate(self.core.identity.account)?;
        account.ledger.with_work_phase(
            crate::loan::FAMILY,
            "contraction input qualification",
            |budget| {
                charge(budget, 1)?;
                let Some(GeneralExternalUse::General(record)) = self.core.external.get(parent)
                else {
                    return Err(LoanError::TargetMismatch);
                };
                if record.group != ticket.region.identity
                    || record.account != self.core.identity.account
                {
                    return Err(LoanError::WrongLoan);
                }
                let source = record.bundle.payload.get().ok_or(LoanError::WrongLoan)?;
                if source.identity != record.group {
                    return Err(LoanError::WrongLoan);
                }
                charge(budget, 3)?;
                for (ordinal, expected) in channels.into_iter().zip(symbols) {
                    let Some(ManagedSymbol::Quantity(actual)) =
                        source.declaration.original().get(ordinal)
                    else {
                        return Err(LoanError::TargetMismatch);
                    };
                    if !actual.shares_graph(expected) || actual.node() != expected.node() {
                        return Err(LoanError::TargetMismatch);
                    }
                }
                let value = source
                    .channels
                    .get(channels[0])
                    .ok_or(LoanError::TargetMismatch)?;
                let rows = value.extent.rows();
                let index = usize::try_from(ticket.index).map_err(|_| LoanError::CountOverflow)?;
                let cell = index.checked_rem(rows).ok_or(LoanError::LayoutMismatch)?;
                let component = index.checked_div(rows).ok_or(LoanError::LayoutMismatch)?;
                charge(budget, 3)?;
                Position {
                    parent,
                    channels,
                    cell,
                    component,
                }
                .available::<P>(&self.core.external)
            },
        )
    }

    /// Match the exact result tickets and graph authorities before borrowing output slabs.
    ///
    /// The three or six symbols are supplied in original operation order. A scalar
    /// output occupies one role entry across every channel, independently of layout.
    ///
    /// # Errors
    /// Refuses another occupation, changed result order, radius target, graph,
    /// scalar partition, channel extent or insufficient Work.
    pub fn check_contraction_destination<P: Scalar + 'static>(
        &self,
        expected: &[nrz_bindings::ManagedSymbol],
        result: &[crate::EntryTicket<crate::loan::GeneralLoanTicket>],
        account: &mut ExecutionAccount,
    ) -> Result<(), LoanError> {
        use nrz_bindings::ManagedSymbol;
        account.authenticate(self.core.identity.account)?;
        let core = &self.core;
        let stamp = self.ticket();
        account.ledger.with_work_phase(
            crate::loan::FAMILY,
            "contraction result qualification",
            |budget| {
                charge(budget, 1)?;
                if !matches!(expected.len(), 3 | 6) || expected.len() != core.channels.len() {
                    return Err(LoanError::LayoutMismatch);
                }
                charge(budget, expected.len())?;
                check_output(&core.declaration, expected.len(), budget)?;
                let value = &core.channels[0];
                let entries = value
                    .extent
                    .rows()
                    .checked_mul(value.extent.columns())
                    .ok_or(LoanError::CountOverflow)?;
                if result.len() != entries {
                    return Err(LoanError::LayoutMismatch);
                }
                for ((channel, original), proposed) in core
                    .channels
                    .iter()
                    .zip(core.declaration.original())
                    .zip(expected)
                {
                    let (ManagedSymbol::Quantity(actual), ManagedSymbol::Quantity(selected)) =
                        (original, proposed)
                    else {
                        return Err(LoanError::TargetMismatch);
                    };
                    if !actual.shares_graph(selected) || actual.node() != selected.node() {
                        return Err(LoanError::TargetMismatch);
                    }
                    if channel.extent != value.extent
                        || channel.format != crate::storage::Format::of::<P>()
                    {
                        return Err(LoanError::LayoutMismatch);
                    }
                }
                charge(budget, entries)?;
                for (entry, planned) in result.iter().enumerate() {
                    if planned.region != stamp || usize::try_from(planned.index) != Ok(entry) {
                        return Err(LoanError::TargetMismatch);
                    }
                }
                Ok(())
            },
        )
    }

    /// Qualify every original adapter incidence, including structural zeros.
    ///
    /// The caller orders parents as retained by admission. One channel triple
    /// per use identifies its center, deterministic radius and numerical error.
    /// The operation supplies every version, destination and gathered ordinal.
    /// The returned count includes missing uses with multiplicity.
    ///
    /// # Errors
    /// Refuses a foreign owner, changed declaration or ticket, ambiguous use,
    /// unsupported companion, reordered target, format mismatch or exhausted Work.
    pub fn check_replayed_contraction<P: Scalar + 'static>(
        &self,
        replay: &crate::loan::ContractionReplay<'_, crate::loan::GeneralLoanTicket>,
        inputs: &[([usize; 3], [&nrz_bindings::QuantitySymbol; 3])],
        destination: &[nrz_bindings::ManagedSymbol],
        account: &mut ExecutionAccount,
    ) -> Result<usize, LoanError> {
        self.check_inventory_with_origin::<P>(replay, inputs, destination, [None, None], account)
    }

    /// The authenticated producer version is derived only from a sealed handback.
    fn check_inventory_with_origin<P: Scalar + 'static>(
        &self,
        replay: &crate::loan::ContractionReplay<'_, crate::loan::GeneralLoanTicket>,
        inputs: &[([usize; 3], [&nrz_bindings::QuantitySymbol; 3])],
        destination: &[nrz_bindings::ManagedSymbol],
        computed: [Option<crate::loan::GeneralLoanTicket>; 2],
        account: &mut ExecutionAccount,
    ) -> Result<usize, LoanError> {
        use crate::loan::registry::GeneralExternalUse;
        account.authenticate(self.core.identity.account)?;
        let parents = &self.core.external;
        let product = replay.product();
        if inputs.len() != parents.len()
            || destination.len() != if product.is_some() { 6 } else { 3 }
        {
            return Err(LoanError::LayoutMismatch);
        }
        self.check_contraction_destination::<P>(destination, replay.entries(), account)?;
        let primary = if let Some(adapter) = product {
            adapter.input().reading()
        } else {
            replay
                .affine()
                .ok_or(LoanError::UnsupportedContract)?
                .input()
                .reading()
        };
        let operands = if let Some(adapter) = product {
            [adapter.coefficients(), adapter.input().entries()]
        } else {
            let adapter = replay.affine().ok_or(LoanError::UnsupportedContract)?;
            [&[][..], adapter.input().entries()]
        };
        if computed[0].is_none() && !operands[0].is_empty() {
            let operator = product
                .ok_or(LoanError::UnsupportedContract)?
                .operation()
                .operator();
            if operator.source_witness().is_some() {
                return Err(LoanError::UnsupportedContract);
            }
            self.check_host_readings(operands[0], inputs, operator.node(), account)?;
        }
        let mut missing = 0_usize;
        for (role, entries) in operands.into_iter().enumerate() {
            for (position, ticket) in entries.iter().enumerate() {
                account.ledger.with_work_phase(
                    crate::loan::FAMILY,
                    "contraction operand resolution",
                    |budget| {
                        charge(budget, 1)?;
                        charge(budget, parents.len())
                    },
                )?;
                let mut selected = None;
                for (ordinal, parent) in parents.iter().enumerate() {
                    let GeneralExternalUse::General(record) = parent else {
                        return Err(LoanError::UnsupportedContract);
                    };
                    if record.group == ticket.region.identity && selected.replace(ordinal).is_some()
                    {
                        return Err(LoanError::TargetMismatch);
                    }
                }
                let index = selected.ok_or(LoanError::TargetMismatch)?;
                let (channels, original) = inputs[index];
                let value = original[0];
                if role == 1 {
                    if let Some(expected) = computed[1] {
                        if ticket.region != expected {
                            return Err(LoanError::TargetMismatch);
                        }
                    } else if value.node() != primary.node()
                        || usize::try_from(ticket.index) != Ok(position)
                    {
                        return Err(LoanError::TargetMismatch);
                    }
                } else {
                    if let Some(result) = computed[0] {
                        if ticket.region != result {
                            return Err(LoanError::TargetMismatch);
                        }
                    } else {
                        check_left_position(
                            value.reading().ok_or(LoanError::TargetMismatch)?,
                            ticket.index,
                            position,
                        )?;
                    }
                }
                if !self.check_contraction_input::<P>(index, channels, original, ticket, account)? {
                    missing = missing.checked_add(1).ok_or(LoanError::CountOverflow)?;
                }
            }
        }
        Ok(missing)
    }

    /// One parent can supply many left tickets in arbitrary interleaving.
    fn check_host_readings(
        &self,
        entries: &[crate::EntryTicket<crate::loan::GeneralLoanTicket>],
        inputs: &[([usize; 3], [&nrz_bindings::QuantitySymbol; 3])],
        node: &nrz_bindings::readings::algebra::Handle,
        account: &mut ExecutionAccount,
    ) -> Result<(), LoanError> {
        use crate::loan::registry::GeneralExternalUse;
        for (parent, (_, symbols)) in self.core.external.iter().zip(inputs) {
            let GeneralExternalUse::General(record) = parent else {
                return Err(LoanError::UnsupportedContract);
            };
            charge(&mut account.ledger, entries.len())?;
            if entries
                .iter()
                .any(|ticket| ticket.region.identity == record.group)
            {
                qualify_host_coefficient(
                    symbols[0].reading().ok_or(LoanError::TargetMismatch)?,
                    node,
                    account,
                )?;
            }
        }

        Ok(())
    }

    /// Authenticate the exact pins transferred into a detached native result.
    ///
    /// The inventories follow original use order. Each pair counts nodes and edges
    /// in that input's closure, including the input itself. This runs on the held
    /// numerical inputs so a caller cannot substitute a fresher set of pins.
    /// # Errors
    /// Refuses a foreign owner, fixed input, changed generation, insufficient
    /// inventory, short scratch or exhausted Work.
    pub fn check_held_contraction_ancestry(
        &self,
        heap: &crate::Heap,
        inventory: &[(usize, usize)],
        scratch: &mut [Option<crate::loan::GeneralLoanTicket>],
        account: &mut ExecutionAccount,
    ) -> Result<usize, LoanError> {
        account.authenticate(self.core.identity.account)?;
        let inputs = &self.core.external;
        if inputs.len() != inventory.len() {
            return Err(LoanError::LayoutMismatch);
        }
        let parents = inputs
            .iter()
            .zip(inventory)
            .map(|(input, &(nodes, edges))| {
                let crate::loan::registry::GeneralExternalUse::General(record) = input else {
                    return Err(LoanError::UnsupportedContract);
                };
                Ok((record.as_ref(), nodes, edges))
            });
        crate::loan::GeneralBundlePin::walk_contraction_ancestry(heap, parents, scratch, account)
    }
    /// Resolve one immutable demand and debit its complete numerical transfer before writes.
    pub(in crate::loan) fn evaluate_contraction<P: Scalar + 'static>(
        &mut self,
        demand: &mut [Demand<'_, P>],
        inner: usize,
        context: &ArithmeticContext,
        account: &mut ExecutionAccount,
    ) -> Result<(), LoanError> {
        account.authenticate(self.core.identity.account)?;
        if self.sincos.is_some() {
            return Err(LoanError::UnsupportedContract);
        }
        let core = &mut self.core;
        let first = core.channels.first().ok_or(LoanError::TargetMismatch)?;
        let rows = first.extent.columns();
        let cells = first.extent.rows();
        if cells != demand.len() || !matches!(core.channels.len(), 3 | 6) {
            return Err(LoanError::LayoutMismatch);
        }
        account
            .ledger
            .with_work_phase(crate::loan::FAMILY, "contraction selection", |budget| {
                charge(budget, 1)?;
                charge(budget, core.channels.len())?;
                check_output(&core.declaration, core.channels.len(), budget)?;
                for channel in &core.channels {
                    if channel.extent != first.extent
                        || channel.format != crate::storage::Format::of::<P>()
                    {
                        return Err(LoanError::LayoutMismatch);
                    }
                }
                let mut work = 0_usize;
                for (cell, plan) in demand.iter_mut().enumerate() {
                    charge(budget, 1)?;
                    let product = matches!(plan.schedule, Schedule::OrderedContraction(_));
                    if product != (core.channels.len() == 6) {
                        return Err(LoanError::TargetMismatch);
                    }
                    if !core
                        .roots
                        .get(cell)
                        .copied()
                        .ok_or(LoanError::LayoutMismatch)?
                    {
                        plan.outcome = Outcome::Outside;
                        continue;
                    }
                    let visits = rows
                        .checked_mul(inner)
                        .and_then(|terms| terms.checked_mul(if product { 6 } else { 3 }))
                        .ok_or(LoanError::CountOverflow)?;
                    charge(budget, visits)?;
                    if plan.schedule.preflight(&core.external, rows, inner)? {
                        plan.outcome = Outcome::Selected;
                        work = work
                            .checked_add(plan.schedule.work(rows, inner)?)
                            .ok_or(LoanError::CountOverflow)?;
                    } else {
                        plan.outcome = Outcome::MissingInput;
                    }
                }
                let cleanup = core
                    .channels
                    .len()
                    .checked_mul(rows)
                    .and_then(|width| width.checked_add(1))
                    .and_then(|cost| cost.checked_mul(cells))
                    .ok_or(LoanError::CountOverflow)?;
                charge(
                    budget,
                    work.checked_add(cleanup).ok_or(LoanError::CountOverflow)?,
                )
            })?;
        let walk = || self.walk_selected(demand, inner, context, rows);
        #[cfg(test)]
        return observe_rows(account, walk);
        #[cfg(not(test))]
        {
            let mut native = walk;
            native()
        }
    }
    /// Walk only prepaid native positions after the complete preflight.
    fn walk_selected<P: Scalar + 'static>(
        &mut self,
        demand: &mut [Demand<'_, P>],
        inner: usize,
        context: &ArithmeticContext,
        rows: usize,
    ) -> Result<(), LoanError> {
        let core = &mut self.core;
        for (cell, plan) in demand.iter_mut().enumerate() {
            clear_entry_cell(&mut core.channels, cell, rows);
            if plan.outcome != Outcome::Selected {
                continue;
            }
            let mut first_failure = None;
            for row in 0..rows {
                if let Some(values) = plan
                    .schedule
                    .evaluate(&core.external, row, inner, context)?
                {
                    for (channel, value) in core.channels.iter_mut().zip(values) {
                        store_entry_named_point(channel, cell, row, value)?;
                    }
                } else {
                    first_failure.get_or_insert(row);
                }
            }
            plan.outcome = if let Some(row) = first_failure {
                clear_entry_cell(&mut core.channels, cell, rows);
                Outcome::Refused(row)
            } else {
                Outcome::Complete
            };
        }

        Ok(())
    }
}

/// Keep dispatch setup and destruction outside the measured region.
#[cfg(test)]
fn observe_rows(
    account: &ExecutionAccount,
    walk: impl FnOnce() -> Result<(), LoanError>,
) -> Result<(), LoanError> {
    use crate::loan::fault::Injection;
    crate::observer_dispatch::with_observer(NativeOnly, || {
        let _guard = (!Injection::active()).then(|| Injection::after(0));
        let before = (
            account.usage().work,
            Injection::attempts(),
            Injection::kernel_allocations(),
        );
        let outcome = walk();
        assert_eq!(
            before,
            (
                account.usage().work,
                Injection::attempts(),
                Injection::kernel_allocations()
            )
        );
        outcome
    })
}

/// A selected native row may never enter an observed exact phase or CAS event.
#[cfg(test)]
struct NativeOnly;

#[cfg(test)]
impl tracing::Subscriber for NativeOnly {
    fn enabled(&self, meta: &tracing::Metadata<'_>) -> bool {
        meta.target() == "nrz::work"
            || meta
                .module_path()
                .is_some_and(|path| path.starts_with("nrz_cas::"))
    }
    fn new_span(&self, attrs: &tracing::span::Attributes<'_>) -> tracing::span::Id {
        panic!("exact phase in selected rows: {}", attrs.metadata().name())
    }
    fn record(&self, _: &tracing::span::Id, _: &tracing::span::Record<'_>) {}
    fn record_follows_from(&self, _: &tracing::span::Id, _: &tracing::span::Id) {}
    fn event(&self, event: &tracing::Event<'_>) {
        assert!(
            !self.enabled(event.metadata()),
            "exact event in selected rows"
        );
    }
    fn enter(&self, _: &tracing::span::Id) {}
    fn exit(&self, _: &tracing::span::Id) {}
}

/// Authenticate one declared coefficient against its source rectangle.
fn qualify_host_coefficient(
    reading: &nrz_bindings::readings::PhysicalReading,
    node: &nrz_bindings::readings::algebra::Handle,
    account: &mut ExecutionAccount,
) -> Result<(), LoanError> {
    let map = reading.map();
    account
        .ledger
        .with_work_phase(crate::loan::FAMILY, "host coefficient identity", |budget| {
            charge(budget, map.coefficients().len())?;
            charge(budget, map.offsets().len())?;
            let count = usize::try_from(map.inputs()).map_err(|_| LoanError::CountOverflow)?;
            let identity = map.inputs() == map.outputs()
                && count != 0
                && map
                    .coefficients()
                    .iter()
                    .enumerate()
                    .all(|(ordinal, term)| {
                        if ordinal / count == ordinal % count {
                            term == &nrz_bindings::readings::algebra::Rational::one()
                        } else {
                            term.is_zero()
                        }
                    })
                && map
                    .offsets()
                    .iter()
                    .all(nrz_bindings::readings::algebra::Rational::is_zero);
            if reading.family().node() != node || !identity {
                return Err(LoanError::TargetMismatch);
            }
            Ok::<_, LoanError>(())
        })
}

/// Each requested ticket must occupy its original logical column order.
fn check_left_position(
    reading: &nrz_bindings::readings::PhysicalReading,
    index: u64,
    position: usize,
) -> Result<(), LoanError> {
    let item = usize::try_from(index).map_err(|_| LoanError::CountOverflow)?;
    let entry = reading
        .selection()
        .indices()
        .get(item)
        .ok_or(LoanError::TargetMismatch)?;
    let rows =
        usize::try_from(reading.family().shape()[0]).map_err(|_| LoanError::CountOverflow)?;
    if rows == 0
        || usize::try_from(entry.row) != Ok(position % rows)
        || usize::try_from(entry.column) != Ok(position / rows)
    {
        return Err(LoanError::TargetMismatch);
    }
    Ok(())
}
