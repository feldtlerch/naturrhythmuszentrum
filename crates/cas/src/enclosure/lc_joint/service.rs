// SPDX-License-Identifier: AGPL-3.0-only
//! Independently checked relation claims and durable graph receipts.
#![expect(
    clippy::redundant_pub_crate,
    reason = "crate-private relation receipts do not provide public law registration"
)]

use super::{
    AT, Authority, Direction, Form, JointOwner, Question, Relation, checked_relation_owned, wire,
};
use crate::budget::{Budget, BudgetKind};
use crate::{Cas, Fault, Handle, InvalidCode};
use std::sync::Arc;

/// A checked implication bound to one live graph and its exact original question.
#[derive(Clone, Debug)]
pub(crate) struct Receipt {
    /// Durable checked graph judgment.
    judgment: Handle,
    /// Exact graph owner for foreign-store refusal.
    owner: Arc<()>,
}

impl Receipt {
    /// Graph identity that another checked LC owner can cite as a dependency.
    pub(crate) const fn judgment(&self) -> &Handle {
        &self.judgment
    }

    /// Check the receipt's graph owner before using its judgment handle.
    fn authenticate(&self, cas: &Cas) -> Result<(), Fault> {
        if Arc::ptr_eq(&self.owner, &cas.memo_owner) {
            Ok(())
        } else {
            Err(Fault::invalid(InvalidCode::ForeignHandle, AT))
        }
    }

    /// Return the independently expected root, checked implication and retained cover.
    pub(crate) fn claim<'a>(
        &self,
        cas: &'a Cas,
        budget: &mut Budget,
    ) -> Result<(&'a Question, Direction, &'a Relation), Fault> {
        self.authenticate(cas)?;
        cas.lc_joint_claim(&self.judgment, budget)
    }

    /// Borrow the authenticated transcript length without exporting it.
    /// # Errors
    /// Refuses a foreign or stale receipt or exhausted caller resources.
    pub(crate) fn authenticated_transcript_byte_len(
        &self,
        cas: &Cas,
        budget: &mut Budget,
    ) -> Result<u64, Fault> {
        self.authenticate(cas)?;
        let length = cas.lc_joint_wire(&self.judgment, budget)?.len();
        u64::try_from(length).map_err(|_| Fault::capacity(BudgetKind::Work, AT))
    }

    /// Export the bounded proposal associated with the checked graph claim.
    pub(crate) fn certificate(&self, cas: &Cas, budget: &mut Budget) -> Result<Vec<u8>, Fault> {
        self.authenticate(cas)?;
        let bytes = cas.lc_joint_wire(&self.judgment, budget)?;
        budget.check(BudgetKind::StagedPayloadBytes, bytes.len() as u64, AT)?;
        budget.work((bytes.len() as u64).saturating_add(2), AT)?;
        let mut copy = Vec::new();
        copy.try_reserve_exact(bytes.len())
            .map_err(|_| Fault::allocation(AT))?;
        copy.extend_from_slice(bytes);
        Ok(copy)
    }
}

impl Cas {
    /// Replay one proposed implication against the caller's independent expected root.
    ///
    /// Only the checked direction is published. A refusal leaves spent caller Work intact.
    pub(crate) fn check_lc_joint(
        &mut self,
        question: &Question,
        authorities: &[Authority<'_>],
        forms: &[Form],
        max_expansion: u64,
        budget: &mut Budget,
    ) -> Result<Receipt, Fault> {
        let measure = super::intake::typed(self, question, authorities, forms, budget)?;
        measure.debit_remainder(budget)?;
        let relation = checked_relation_owned(
            self,
            question,
            authorities,
            forms,
            max_expansion,
            budget,
            JointOwner::Lent,
        )?;
        let scope = wire::scope_with_owner(self, question, budget, JointOwner::Lent)?;
        let encoded = wire::encode(&scope, forms, budget)?;
        let count = question.handles().count();
        let clone_bytes = (count as u64)
            .saturating_mul(size_of::<Handle>() as u64)
            .saturating_add((forms.len() as u64).saturating_mul(size_of::<Form>() as u64))
            .saturating_add(encoded.len() as u64);
        budget.check(BudgetKind::StagedPayloadBytes, clone_bytes, AT)?;
        let mut dependencies = Vec::new();
        dependencies
            .try_reserve_exact(authorities.len())
            .map_err(|_| Fault::allocation(AT))?;
        for authority in authorities {
            dependencies.push(match authority {
                Authority::SourceSubstitution(receipt) => receipt.root.judgment.clone(),
                Authority::SolveTransport { witness, .. }
                | Authority::FamilyCoverage { witness, .. }
                | Authority::SolveMembership { witness, .. }
                | Authority::EmptyCoverage(witness) => witness.proof().clone(),
                Authority::ScaleBand { root, .. } => root.judgment.clone(),
                Authority::ScaleInterval { source, .. } => source.judgment().clone(),
            });
        }
        let judgment = self.retain_lc_joint_with_owner(
            question.clone(),
            forms.to_vec(),
            relation,
            &dependencies,
            &encoded,
            budget,
            JointOwner::Lent,
        )?;
        Ok(Receipt {
            judgment,
            owner: Arc::clone(&self.memo_owner),
        })
    }

    /// Decode portable nodes, then apply the same independent root and child replay.
    pub(crate) fn check_lc_joint_certificate(
        &mut self,
        question: &Question,
        authorities: &[Authority<'_>],
        certificate: &[u8],
        max_expansion: u64,
        budget: &mut Budget,
    ) -> Result<Receipt, Fault> {
        super::intake::portable(certificate, budget)?;
        let scope = wire::scope_with_owner(self, question, budget, super::JointOwner::Lent)?;
        let forms = wire::decode(certificate, &scope, budget)?;
        self.check_lc_joint(question, authorities, &forms, max_expansion, budget)
    }
}
