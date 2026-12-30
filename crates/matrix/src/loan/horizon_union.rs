// SPDX-License-Identifier: AGPL-3.0-only
//! Whole-family coverage with privately retained declaration dependencies.
//! Sources identify declarations and their immutable publications. Exact intervals
//! come from the original question, independently of numerical channel contents.

use super::{
    AT, ExecutionAccount, ExternalPinSelection, GeneralBundlePin, GeneralCancelOutcome,
    GeneralInputUse, GeneralLoanRequest, GeneralLoanTicket, GeneralNativeRequest,
    GeneralPublishedTile, GeneralTargetChannel, GeneralTileReader, LoanError, OwnedGeneralLoan,
    charge, registry::GeneralExternalUse,
};
use crate::{Heap, storage::Format};
use nrz_bindings::{
    LcJointOwnedVerdict, LcJointPortableConclusion, ManagedRole, ManagedSymbol, ManagedTarget,
    readings::algebra::limits::BudgetKind,
};
use nrz_scalar::{ArithmeticContext, LiteralLimits, Scalar};
use std::marker::PhantomData;

/// Exact meaning of a retained union conclusion.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u8)]
pub enum HorizonOutcome {
    /// The reference suffices for the stated assurance. Minimality is open.
    SufficientStart,
    /// A recurring outer gap rules out finite eventual coverage if inhabited.
    ConditionalInfinity,
    /// Retain the checked claim in its original domain.
    Symbolic,
}

/// State of the four native components for one question.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u8)]
pub enum HorizonStatus {
    /// Numerical rendering is outstanding.
    Pending,
    /// No numerical display is authorized.
    Symbolic,
    /// Both duration faces and their conversion bounds are ready.
    Ready,
    /// Numerical rendering refused while the exact judgment survived.
    Refused,
}

/// Sealed source and evidence edges transferred with the general use.
#[derive(Debug)]
struct Member<P> {
    /// One exact original per row.
    evidence: Vec<LcJointOwnedVerdict>,
    /// Ordered claim and export state.
    states: Vec<(HorizonOutcome, HorizonStatus)>,
    /// Qualified declaration edges in original order.
    dependencies: Vec<ExternalPinSelection>,
    /// Checked graph traversal ceiling.
    allowance: (usize, usize),
    /// Sealed native precision.
    marker: PhantomData<P>,
}

/// Four native channels and one sealed declaration correspondence per question.
#[derive(Debug)]
pub struct LcHorizonUnionRequest<P> {
    /// Requested native ownership.
    native: GeneralNativeRequest,
    /// Original ordered evidence.
    member: Member<P>,
}

impl<P> LcHorizonUnionRequest<P> {
    /// Name one moved general use per original occurrence in question order.
    /// The two duration channels precede their respective numerical errors.
    #[must_use]
    pub const fn new(
        native: GeneralNativeRequest,
        evidence: Vec<LcJointOwnedVerdict>,
        dependencies: Vec<ExternalPinSelection>,
        nodes: usize,
        edges: usize,
    ) -> Self {
        Self {
            native,
            member: Member {
                evidence,
                states: Vec::new(),
                dependencies,
                allowance: (nodes, edges),
                marker: PhantomData,
            },
        }
    }
    /// Recover the moved native request, evidence and locators after refusal.
    #[must_use]
    pub fn into_parts(
        self,
    ) -> (
        GeneralNativeRequest,
        Vec<LcJointOwnedVerdict>,
        Vec<ExternalPinSelection>,
    ) {
        (self.native, self.member.evidence, self.member.dependencies)
    }
}

/// Exclusive detached publication authority.
#[derive(Debug)]
pub struct HorizonLoan<P> {
    /// Detached scalar authority.
    native: OwnedGeneralLoan,
    /// Same original declarations through repair.
    member: Member<P>,
}

/// Admission retains every supplied use on refusal.
#[derive(Debug)]
#[expect(
    clippy::large_enum_variant,
    reason = "refusal must return the original funded native request"
)]
pub enum HorizonAdmission<P> {
    /// Detached numerical storage and evidence.
    Granted(HorizonLoan<P>),
    /// Original funded request.
    Refused(LoanError, LcHorizonUnionRequest<P>),
}

/// Terminal publication or repairable original candidate.
#[derive(Debug)]
pub enum HorizonHandback<P> {
    /// Atomic publication completed.
    Published(HorizonPublication<P>),
    /// Detached candidate still owns every source and its evidence.
    Repair(LoanError, HorizonLoan<P>),
}

/// Current root and its authenticated evidence.
#[derive(Debug)]
pub struct HorizonPublication<P> {
    /// Initial root use.
    tile: GeneralPublishedTile,
    /// Associated original evidence.
    member: Member<P>,
}

/// Retained historical authority over the exact question and its numerical use.
#[derive(Debug)]
pub struct HorizonPin<P> {
    /// Historical native publication.
    pin: GeneralBundlePin,
    /// Original evidence at this occupation.
    member: Member<P>,
}

/// Immutable view of one authenticated attachment.
#[derive(Debug)]
pub struct HorizonReader<'a, P> {
    /// Qualified native view.
    reader: GeneralTileReader<'a>,
    /// Matching immutable associations.
    member: &'a Member<P>,
}

impl<P> Member<P> {
    /// Check exact channel coverage and all live ancestors on the current ledger.
    fn authenticate<'a>(
        &self,
        heap: &Heap,
        parents: impl ExactSizeIterator<Item = Result<&'a super::registry::GeneralUseRecord, LoanError>>
        + Clone,
        scratch: &mut [Option<GeneralLoanTicket>],
        account: &mut ExecutionAccount,
    ) -> Result<(), LoanError> {
        let budget = &mut account.ledger;
        charge(budget, 1)?;
        let count = self.dependencies.len();
        if parents.len() != count || self.evidence.is_empty() {
            return Err(LoanError::TargetMismatch);
        }
        charge(budget, self.evidence.len())?;
        charge(
            budget,
            count.checked_mul(2).ok_or(LoanError::CountOverflow)?,
        )?;
        let mut sources = self.evidence.iter().flat_map(LcJointOwnedVerdict::sources);
        for (index, (parent, selection)) in parents.clone().zip(&self.dependencies).enumerate() {
            let source = sources.next().ok_or(LoanError::TargetMismatch)?;
            let GeneralTargetChannel::General(channel) = selection.channel() else {
                return Err(LoanError::UnsupportedContract);
            };
            if selection.use_ordinal() != index
                || !parent?.qualified_external(channel, &source.symbol, source.entry)?
            {
                return Err(LoanError::TargetMismatch);
            }
        }
        if sources.next().is_some() {
            return Err(LoanError::TargetMismatch);
        }
        let (nodes, edges) = self.allowance;
        GeneralBundlePin::walk_contraction_ancestry(
            heap,
            parents.enumerate().map(|(i, parent)| {
                Ok((
                    parent?,
                    if i == 0 { nodes } else { 0 },
                    if i == 0 { edges } else { 0 },
                ))
            }),
            scratch,
            account,
        )?;
        Ok(())
    }
}

/// Borrow a retained publication edge inside this native profile.
fn general(source: &GeneralExternalUse) -> Result<&super::registry::GeneralUseRecord, LoanError> {
    match source {
        GeneralExternalUse::General(record) => Ok(record),
        GeneralExternalUse::Fixed(_) => Err(LoanError::UnsupportedContract),
    }
}

impl<P: Scalar + 'static> LcHorizonUnionRequest<P> {
    /// Check ordered duration and error relations before native reservation.
    fn check_channels(
        &self,
        rows: usize,
        cells: usize,
        words: usize,
        budget: &mut nrz_bindings::Budget,
    ) -> Result<(), LoanError> {
        let native = &self.native;
        let member = &self.member;
        let channels = native.declaration.inventory().channels();
        let roles = [
            ManagedRole::Value,
            ManagedRole::Value,
            ManagedRole::NumericalError,
            ManagedRole::NumericalError,
        ];
        for (index, (geometry, role)) in native.geometry.iter().zip(roles).enumerate() {
            if geometry.format != Format::of::<P>()
                || geometry.axis.capacity() != rows
                || geometry.layout.extent().columns() != 1
                || channels[index].role() != role
                || geometry.axis != native.geometry[0].axis
            {
                return Err(LoanError::LayoutMismatch);
            }
        }
        let metadata = rows
            .checked_mul(10)
            .and_then(|v| v.checked_add(2 * words + 2 * rows + cells))
            .ok_or(LoanError::CountOverflow)?;
        charge(budget, metadata)?;
        for (index, channel) in channels.iter().enumerate() {
            let ManagedSymbol::Quantity(symbol) = channel.symbol() else {
                return Err(LoanError::TargetMismatch);
            };
            if symbol.shape()
                != [
                    u32::try_from(rows).map_err(|_| LoanError::CountOverflow)?,
                    1,
                ]
                || channel.targets().len() != rows
            {
                return Err(LoanError::LayoutMismatch);
            }
            if index < 2 {
                if !member
                    .evidence
                    .iter()
                    .all(|item| symbol.descriptor() == item.descriptor())
                {
                    return Err(LoanError::TargetMismatch);
                }
            } else {
                for (row, targets) in channel.targets().iter().enumerate() {
                    let [
                        ManagedTarget::Local {
                            channel: target,
                            entry,
                        },
                    ] = targets.as_slice()
                    else {
                        return Err(LoanError::TargetMismatch);
                    };
                    if *target != index - 2 || *entry != row {
                        return Err(LoanError::TargetMismatch);
                    }
                }
            }
        }
        Ok(())
    }

    /// Reserve the original owner while temporary ancestry rows coexist.
    fn admit_attachment(
        &self,
        budget: &nrz_bindings::Budget,
        scratch: &[Option<GeneralLoanTicket>],
    ) -> Result<(), LoanError> {
        let member = &self.member;
        let rows = member.evidence.len();
        let words = rows.div_ceil(64);
        let bytes = rows
            .checked_mul(size_of::<(HorizonOutcome, HorizonStatus)>())
            .and_then(|v| {
                v.checked_add(
                    member
                        .dependencies
                        .capacity()
                        .checked_mul(size_of::<ExternalPinSelection>())?,
                )
            })
            .and_then(|v| {
                v.checked_add(
                    member
                        .evidence
                        .capacity()
                        .checked_mul(size_of::<LcJointOwnedVerdict>())?,
                )
            })
            .ok_or(LoanError::CountOverflow)?;
        let owner_bytes = member
            .evidence
            .iter()
            .try_fold(bytes as u64, |total, item| {
                total
                    .checked_add(item.retained_payload_bytes())
                    .ok_or(LoanError::CountOverflow)
            })?;
        let native_bytes = crate::heap::resources::slab_bytes::<P>(rows)?
            .checked_mul(4)
            .and_then(|v| v.checked_add(112 * words))
            .ok_or(LoanError::CountOverflow)?;
        let payload = owner_bytes
            .checked_add(native_bytes as u64)
            .ok_or(LoanError::CountOverflow)?;
        budget.check(BudgetKind::OutputBytes, payload, AT)?;
        let scratch_bytes = size_of_val(scratch) as u64;
        budget.check(
            BudgetKind::StagedPayloadBytes,
            payload
                .checked_add(scratch_bytes)
                .ok_or(LoanError::CountOverflow)?,
            AT,
        )?;
        Ok(())
    }

    /// Admit four co-indexed duration channels on the original declaration.
    fn validate(
        &mut self,
        heap: &Heap,
        scratch: &mut [Option<GeneralLoanTicket>],
        account: &mut ExecutionAccount,
    ) -> Result<(), LoanError> {
        let native = &self.native;
        let rows = self.member.evidence.len();
        let budget = &mut account.ledger;
        charge(budget, 1)?;
        let cells = rows.checked_mul(4).ok_or(LoanError::CountOverflow)?;
        let words = rows.div_ceil(64);
        charge(budget, 4)?;
        if rows == 0
            || native.geometry.len() != 4
            || native.roots.len() != cells
            || !native.selections.is_empty()
            || native.sincos.is_some()
            || !native.phase.is_empty()
            || native.declaration.inventory().channels().len() != 4
        {
            return Err(LoanError::LayoutMismatch);
        }
        self.check_channels(rows, cells, words, budget)?;
        self.admit_attachment(budget, scratch)?;
        let member = &mut self.member;
        if member.states.is_empty() {
            charge(budget, 2)?;
            member
                .states
                .try_reserve_exact(rows)
                .map_err(|_| LoanError::CountOverflow)?;
            for evidence in &member.evidence {
                use LcJointPortableConclusion::{
                    GrowthRayOuterFull, GrowthRayPhysicalFull, RelativePeriodRecurringGap,
                };
                let state = match evidence.conclusion() {
                    GrowthRayOuterFull | GrowthRayPhysicalFull => {
                        (HorizonOutcome::SufficientStart, HorizonStatus::Pending)
                    }
                    RelativePeriodRecurringGap => {
                        (HorizonOutcome::ConditionalInfinity, HorizonStatus::Symbolic)
                    }
                    _ => (HorizonOutcome::Symbolic, HorizonStatus::Symbolic),
                };
                member.states.push(state);
            }
        }
        for channel in native.roots.chunks_exact(rows.max(1)) {
            if channel
                .iter()
                .zip(&member.states)
                .any(|(&root, state)| root != (state.0 == HorizonOutcome::SufficientStart))
            {
                return Err(LoanError::CoverageMismatch);
            }
        }
        member.authenticate(
            heap,
            native.external.iter().map(|source| match source {
                GeneralInputUse::General(pin) => Ok(pin.record.as_ref()),
                _ => Err(LoanError::UnsupportedContract),
            }),
            scratch,
            account,
        )
    }
}

impl Heap {
    /// Withdraw one qualified original publication when its producer supersedes it.
    /// The registry keeps the same owner through normal historical reclamation.
    ///
    /// # Errors
    /// Refuses foreign authority, expired publications and exhausted Work.
    pub fn supersede_horizon_source(
        &mut self,
        source: &GeneralBundlePin,
        account: &mut ExecutionAccount,
    ) -> Result<(), LoanError> {
        use super::registry::{GeneralState, GroupEntry};
        account.authenticate(source.record.account)?;
        charge(&mut account.ledger, 3)?;
        let identity = source.ticket()?.identity;
        let revision = self.loans.next_revision()?;
        let group = self
            .loans
            .groups
            .get_mut(identity.root.slot)
            .and_then(Option::as_mut)
            .and_then(GroupEntry::general_mut)
            .ok_or(LoanError::StaleOccupation)?;
        let GeneralState::Published(bundle) = &group.state else {
            return Err(LoanError::StaleOccupation);
        };
        if identity != group.identity || !std::rc::Rc::ptr_eq(bundle, &source.record.bundle) {
            return Err(LoanError::WrongLoan);
        }
        group.state = GeneralState::Historical(std::rc::Rc::clone(bundle));
        self.loans.revision = revision;
        Ok(())
    }

    /// Authenticate live declaration sources before moving their funded edges.
    pub fn request_horizon_union<P: Scalar + 'static>(
        &mut self,
        mut request: LcHorizonUnionRequest<P>,
        scratch: &mut [Option<GeneralLoanTicket>],
        account: &mut ExecutionAccount,
    ) -> HorizonAdmission<P> {
        if let Err(error) = request.validate(self, scratch, account) {
            return HorizonAdmission::Refused(error, request);
        }
        let member = request.member;
        match self.request_general_loan(request.native, account) {
            GeneralLoanRequest::Granted(native) => {
                HorizonAdmission::Granted(HorizonLoan { native, member })
            }
            GeneralLoanRequest::Refused(error, native) => {
                HorizonAdmission::Refused(error, LcHorizonUnionRequest { native, member })
            }
        }
    }

    /// Revalidate the immutable input versions before the native transaction.
    pub fn handback_horizon_union<P>(
        &mut self,
        loan: HorizonLoan<P>,
        scratch: &mut [Option<GeneralLoanTicket>],
        account: &mut ExecutionAccount,
    ) -> HorizonHandback<P> {
        use super::GeneralHandbackOutcome;
        let size = loan.member.states.len();
        let checks = size
            .checked_mul(6)
            .and_then(|v| v.checked_add(4 * size.div_ceil(64)))
            .ok_or(LoanError::CountOverflow);
        let result = checks
            .and_then(|visits| charge(&mut account.ledger, visits))
            .and_then(|()| {
                if loan
                    .member
                    .states
                    .iter()
                    .any(|(_, status)| *status == HorizonStatus::Pending)
                {
                    return Err(LoanError::CoverageMismatch);
                }
                loan.member.authenticate(
                    self,
                    loan.native.core.external.iter().map(general),
                    scratch,
                    account,
                )
            });
        if let Err(error) = result {
            return HorizonHandback::Repair(error, loan);
        }
        let member = loan.member;
        match self.handback_general_loan(loan.native, account) {
            GeneralHandbackOutcome::Published(tile) => {
                HorizonHandback::Published(HorizonPublication { tile, member })
            }
            GeneralHandbackOutcome::Repair(error, native) => {
                HorizonHandback::Repair(error, HorizonLoan { native, member })
            }
        }
    }

    /// Return the original candidate on foreign-account refusal.
    /// # Errors
    /// Retains every use and the same writable loan on authentication failure.
    #[expect(
        clippy::result_large_err,
        reason = "preserve the prepaid candidate on refusal"
    )]
    pub fn cancel_horizon_union<P>(
        &mut self,
        loan: HorizonLoan<P>,
        account: &mut ExecutionAccount,
    ) -> Result<GeneralLoanTicket, (LoanError, HorizonLoan<P>)> {
        match self.cancel_general_loan(loan.native, account) {
            GeneralCancelOutcome::Cancelled(ticket) => Ok(ticket),
            GeneralCancelOutcome::Rejected(error, native) => Err((
                error,
                HorizonLoan {
                    native,
                    member: loan.member,
                },
            )),
        }
    }
}

impl<P: Scalar + 'static> HorizonLoan<P> {
    /// Enclose the reference outward and bound each directed endpoint deviation
    /// from the exact reference by its own numerical error.
    /// # Errors
    /// Refuses exhausted caller resources and foreign accounts.
    pub fn export(
        &mut self,
        literals: LiteralLimits,
        context: &ArithmeticContext,
        account: &mut ExecutionAccount,
    ) -> Result<(), LoanError> {
        account.authenticate(self.native.core.identity.account)?;
        charge(&mut account.ledger, 1)?;
        for (row, (evidence, (_, status))) in self
            .member
            .evidence
            .iter()
            .zip(&mut self.member.states)
            .enumerate()
        {
            charge(&mut account.ledger, 1)?;
            if matches!(status, HorizonStatus::Ready | HorizonStatus::Symbolic) {
                continue;
            }
            let rendered = crate::lc_relation::sufficient_start::<P>(
                evidence,
                literals,
                context,
                &mut account.ledger,
            )
            .and_then(|value| {
                account.ledger.work(2, AT)?;
                Ok([
                    value.lower().get(),
                    value.upper().get(),
                    value.displacement_from(value.lower(), context)?.get(),
                    value.displacement_from(value.upper(), context)?.get(),
                ])
            });
            let values = match rendered {
                Ok(values) => values,
                Err(crate::LcProjectionError::Resources(error)) => return Err(error.into()),
                Err(_) => {
                    for channel in 0..4 {
                        self.native.clear_cell(channel, row, account)?;
                    }
                    *status = HorizonStatus::Refused;
                    continue;
                }
            };
            for (ordinal, value) in values.into_iter().enumerate() {
                self.native.write(ordinal, row, 0, value, account)?;
            }
            *status = HorizonStatus::Ready;
        }
        Ok(())
    }
}

impl<P> HorizonPublication<P> {
    /// Acquire a current reader only while every contributing occupation is live.
    /// # Errors
    /// Rejects supersession, changed coverage or resource refusal.
    pub fn reader<'a>(
        &'a self,
        heap: &'a Heap,
        scratch: &mut [Option<GeneralLoanTicket>],
        account: &mut ExecutionAccount,
    ) -> Result<HorizonReader<'a, P>, LoanError> {
        let reader = self.tile.reader(heap, account)?;
        let bundle = self
            .tile
            .pin
            .record
            .bundle
            .payload
            .get()
            .ok_or(LoanError::WrongLoan)?;
        self.member
            .authenticate(heap, bundle.external.iter().map(general), scratch, account)?;
        Ok(HorizonReader {
            reader,
            member: &self.member,
        })
    }

    /// Transfer the numerical use and evidence together.
    #[must_use]
    pub fn into_pin(self) -> HorizonPin<P> {
        HorizonPin {
            pin: self.tile.into_pin(),
            member: self.member,
        }
    }
}

impl<P> HorizonPin<P> {
    /// Borrow the immutable result after supersession or root retirement.
    /// # Errors
    /// Refuses a substituted use or foreign account.
    pub fn historical_reader(
        &self,
        account: &mut ExecutionAccount,
    ) -> Result<HorizonReader<'_, P>, LoanError> {
        Ok(HorizonReader {
            reader: self.pin.historical_reader(account)?,
            member: &self.member,
        })
    }
}

impl<'a, P: Scalar + 'static> HorizonReader<'a, P> {
    /// Read the exact assertion and independent display status by question ordinal.
    #[must_use]
    pub fn outcome(
        &self,
        row: usize,
    ) -> Option<(&'a LcJointOwnedVerdict, HorizonOutcome, HorizonStatus)> {
        let &(meaning, status) = self.member.states.get(row)?;
        Some((self.member.evidence.get(row)?, meaning, status))
    }

    /// Lower and upper duration followed by their numerical errors.
    /// # Errors
    /// Refuses missing rows, incomplete numerical attachments or foreign accounts.
    pub fn endpoints(
        &self,
        row: usize,
        account: &mut ExecutionAccount,
    ) -> Result<Option<[P; 4]>, LoanError> {
        let (_, _, status) = self.outcome(row).ok_or(LoanError::TargetMismatch)?;
        if status != HorizonStatus::Ready {
            return Ok(None);
        }
        let read = |ordinal, account: &mut ExecutionAccount| {
            self.reader.read_component(ordinal, row, 0, account)
        };
        Ok(Some([
            read(0, account)?,
            read(1, account)?,
            read(2, account)?,
            read(3, account)?,
        ]))
    }
}

#[cfg(test)]
mod tests;
