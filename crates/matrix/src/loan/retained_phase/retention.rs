// SPDX-License-Identifier: AGPL-3.0-only
//! Each additional phase use prepays its own header and retaining edge.

#![allow(
    clippy::missing_docs_in_private_items,
    reason = "sealed owner internals are documented by their enclosing records"
)]

use std::rc::Rc;

use super::{Binding, PreparedPhaseUseRecord, RetainedPhase, admission::Plan};
use crate::{
    Heap,
    loan::{
        ExecutionAccount, LoanError, charge, rc_bytes,
        registry::{AllocationKind, Debit, DebitOwner, Token},
    },
};

/// Authenticate owner, use, heap, account, tokens and expiration witnesses.
pub(super) fn authenticate(heap: &Heap, law: &RetainedPhase) -> Result<(), LoanError> {
    let owner = law.owner()?;
    if owner.identity.scope != heap.scope {
        return Err(LoanError::ForeignOwner);
    }
    let frozen = law.frozen()?;
    if frozen.seal() != law.record.binding.seal || Binding::of(law)? != law.record.binding {
        return Err(LoanError::WrongLoan);
    }
    let record = &law.record;
    let owner_debit = heap
        .loans
        .debits
        .get(owner.token.slot)
        .and_then(Option::as_ref)
        .ok_or(LoanError::WrongLoan)?;
    let use_debit = heap
        .loans
        .debits
        .get(record.token.slot)
        .and_then(Option::as_ref)
        .ok_or(LoanError::WrongLoan)?;
    if owner_debit.owner != DebitOwner::Phase(owner.identity)
        || use_debit.owner != DebitOwner::Phase(owner.identity)
        || owner_debit.key != owner.token.key
        || owner.token.key != owner.identity.owner
        || use_debit.key != record.token.key
        || owner.token.receipt != owner.cleanup.identity
        || record.token.receipt != record.cleanup.identity
    {
        return Err(LoanError::WrongLoan);
    }
    let AllocationKind::PhaseOwner { witness, allowance } = &owner_debit.kind else {
        return Err(LoanError::WrongLoan);
    };
    if *allowance != owner.evidence {
        return Err(LoanError::WrongLoan);
    }
    let edge = record.owner.as_ref().ok_or(LoanError::WrongLoan)?;
    if !witness.ptr_eq(&Rc::downgrade(edge)) {
        return Err(LoanError::WrongLoan);
    }
    let AllocationKind::PhaseUse(witness) = &use_debit.kind else {
        return Err(LoanError::WrongLoan);
    };
    if !witness.ptr_eq(&Rc::downgrade(record)) {
        return Err(LoanError::WrongLoan);
    }
    Ok(())
}

impl Heap {
    /// Acquire another separately funded use of one immutable phase owner.
    ///
    /// # Errors
    /// Refuses a foreign account, stale use or resource exhaustion.
    pub fn retain_retained_phase(
        &mut self,
        law: &RetainedPhase,
        account: &mut ExecutionAccount,
    ) -> Result<RetainedPhase, LoanError> {
        let owner = law.owner()?;
        account.authenticate(owner.identity.account)?;
        account
            .ledger
            .with_work_phase(crate::loan::FAMILY, "retain phase law", |budget| {
                acquire(self, law, account.identity, budget)
            })
    }

    /// Consume one use, returning it intact on authentication refusal.
    ///
    /// # Errors
    /// A rejected release returns the funded use and retains its spent prefix.
    pub fn release_retained_phase(
        &mut self,
        law: RetainedPhase,
        account: &mut ExecutionAccount,
    ) -> Result<(), (LoanError, RetainedPhase)> {
        let result = law.owner().and_then(|owner| {
            account.authenticate(owner.identity.account)?;
            authenticate(self, &law)
        });
        if let Err(error) = result {
            let charged = account.ledger.with_work_phase(
                crate::loan::FAMILY,
                "rejected phase release",
                |budget| charge(budget, 1),
            );
            return Err((charged.err().unwrap_or(error), law));
        }
        let result =
            account
                .ledger
                .with_work_phase(crate::loan::FAMILY, "prepaid phase release", |_| {
                    drop(law);
                    Ok::<(), std::convert::Infallible>(())
                });
        match result {
            Ok(()) => Ok(()),
            Err(never) => match never {},
        }
    }
}

fn acquire(
    heap: &mut Heap,
    law: &RetainedPhase,
    account: u64,
    budget: &mut nrz_bindings::Budget,
) -> Result<RetainedPhase, LoanError> {
    let owner = law.owner()?;
    charge(budget, 4)?;
    authenticate(heap, law)?;
    let key = super::identity()?;
    let receipt = super::identity()?;
    let plan = Plan::new(heap, account, None, receipt, budget)?;
    let (mut guard, slots, revision) = plan.allocate(heap, account)?;
    #[cfg(test)]
    crate::loan::fault::before()?;
    let mut record = Rc::new(PreparedPhaseUseRecord {
        owner: None,
        binding: Binding {
            identity: owner.identity,
            use_identity: key,
            seal: law.frozen()?.seal(),
        },
        token: Token {
            slot: slots[0],
            key,
            receipt,
        },
        cleanup: crate::loan::registry::CleanupReceipt::empty(receipt),
    });
    guard.acquired(false)?;
    let cleanup = guard.finish()?;
    let shell = Rc::get_mut(&mut record).ok_or(LoanError::WrongLoan)?;
    shell.cleanup = cleanup;
    shell.owner = Some(Rc::clone(
        law.record.owner.as_ref().ok_or(LoanError::WrongLoan)?,
    ));
    install_use(heap, &record, owner.identity);
    heap.loans.revision = revision;
    Ok(RetainedPhase { record })
}

/// Install the non-upgradeable weak use witness.
pub(super) fn install_use(
    heap: &mut Heap,
    record: &Rc<PreparedPhaseUseRecord>,
    identity: super::super::retained_expm1::LawIdentity,
) {
    heap.loans.install(
        record.token.slot,
        Debit {
            kind: AllocationKind::PhaseUse(Rc::downgrade(record)),
            owner: DebitOwner::Phase(identity),
            key: record.token.key,
            elements: 0,
            bytes: rc_bytes::<PreparedPhaseUseRecord>(),
        },
    );
}
