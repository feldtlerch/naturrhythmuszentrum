// SPDX-License-Identifier: AGPL-3.0-only
//! A qualified phase read retains its original chart and face support.

use nrz_bindings::{
    CheckedPhaseSupport,
    readings::algebra::{CheckedPhaseChart, PhaseChart},
};
use nrz_scalar::Scalar;

use super::{
    FrozenPhase, RetainedPhase, application,
    payload::{PhaseCellOutcome, PhaseRetained, PhaseRowStatus},
};
use crate::loan::{
    ExecutionAccount, LoanError, charge,
    registry::{GeneralBundle, GeneralBundleOwner},
    retained_sincos::payload::{NativeRecords, RetainedPayload},
};

/// Four separately qualified endpoint/error values of one original chart row.
#[derive(Debug)]
pub struct PhaseAlternative<'a, P: Scalar> {
    /// Lower and upper angle endpoints followed by their numerical errors.
    values: [P; 4],
    /// Checked original sign chart, including its proof roots.
    chart: &'a CheckedPhaseChart,
    /// Original conditional rectangle and its face ownership.
    face: &'a CheckedPhaseSupport,
}

impl<P: Scalar> PhaseAlternative<'_, P> {
    /// Ordered lower, upper, lower-error and upper-error values.
    #[must_use]
    pub const fn values(&self) -> [P; 4] {
        self.values
    }

    /// Original sign chart owning this alternative.
    #[must_use]
    pub const fn chart(&self) -> PhaseChart {
        self.chart.chart()
    }

    /// Checked chart authority and proof roots.
    #[must_use]
    pub const fn chart_authority(&self) -> &CheckedPhaseChart {
        self.chart
    }

    /// Original conditional support, including the owned rectangle faces.
    #[must_use]
    pub const fn face_support(&self) -> &CheckedPhaseSupport {
        self.face
    }
}

/// A borrowed, account-authenticated view of one published phase family.
#[derive(Debug)]
pub struct PhaseAlternativeReader<'a> {
    /// Published four-channel payload and qualified masks.
    bundle: &'a GeneralBundle,
    /// Retained checked law, row map and source pair.
    payload: &'a RetainedPayload,
    /// Original funded reader account.
    account: u64,
}

impl<'a> PhaseAlternativeReader<'a> {
    /// Construct only from a checked current or historical general reader.
    pub(in crate::loan) fn new(
        owner: &'a GeneralBundleOwner,
        bundle: &'a GeneralBundle,
        account: u64,
    ) -> Result<Self, LoanError> {
        let payload = owner.sincos.get().ok_or(LoanError::WrongLoan)?;
        let records = payload
            .records
            .try_borrow()
            .map_err(|_| LoanError::WrongLoan)?;
        let phase = matches!(
            &*records,
            NativeRecords::Phase32(_) | NativeRecords::Phase64(_)
        );
        if !phase || bundle.channels.len() != 4 {
            return Err(LoanError::WrongLoan);
        }
        Ok(Self {
            bundle,
            payload,
            account,
        })
    }

    /// Read one binary32 row in original parent/component/chart order.
    /// # Errors
    /// Refuses a hole, incomplete parent, foreign account, changed source or Work.
    pub fn read_f32(
        &self,
        parent: usize,
        component: usize,
        original_row: usize,
        account: &mut ExecutionAccount,
    ) -> Result<PhaseAlternative<'_, f32>, LoanError> {
        let records = self
            .payload
            .records
            .try_borrow()
            .map_err(|_| LoanError::WrongLoan)?;
        let NativeRecords::Phase32(record) = &*records else {
            return Err(LoanError::LayoutMismatch);
        };
        let law = self.payload.law.phase()?;
        law.validate()?;
        let super::FrozenLaw::Binary32(frozen) = law.law().frozen()? else {
            return Err(LoanError::WrongLoan);
        };
        self.read(
            record,
            frozen,
            law.law(),
            parent,
            component,
            original_row,
            account,
        )
    }

    /// Read one binary64 row in original parent/component/chart order.
    /// # Errors
    /// Refuses a hole, incomplete parent, foreign account, changed source or Work.
    pub fn read_f64(
        &self,
        parent: usize,
        component: usize,
        original_row: usize,
        account: &mut ExecutionAccount,
    ) -> Result<PhaseAlternative<'_, f64>, LoanError> {
        let records = self
            .payload
            .records
            .try_borrow()
            .map_err(|_| LoanError::WrongLoan)?;
        let NativeRecords::Phase64(record) = &*records else {
            return Err(LoanError::LayoutMismatch);
        };
        let law = self.payload.law.phase()?;
        law.validate()?;
        let super::FrozenLaw::Binary64(frozen) = law.law().frozen()? else {
            return Err(LoanError::WrongLoan);
        };
        self.read(
            record,
            frozen,
            law.law(),
            parent,
            component,
            original_row,
            account,
        )
    }

    /// Authenticate one terminal slot before loading all four qualified channels.
    #[expect(
        clippy::too_many_arguments,
        reason = "the source and slot identities are distinct"
    )]
    fn read<'b, P: Scalar + 'static>(
        &self,
        record: &PhaseRetained<P>,
        frozen: &'b FrozenPhase<P>,
        law: &RetainedPhase,
        parent: usize,
        component: usize,
        original_row: usize,
        account: &mut ExecutionAccount,
    ) -> Result<PhaseAlternative<'b, P>, LoanError> {
        account.authenticate(self.account)?;
        if record.outcomes.get(parent) != Some(&PhaseCellOutcome::Complete)
            || component >= record.components
        {
            return Err(LoanError::CoverageMismatch);
        }
        let base = parent
            .checked_mul(record.components)
            .and_then(|n| n.checked_add(component))
            .and_then(|n| n.checked_mul(record.max_rows))
            .ok_or(LoanError::CountOverflow)?;
        let offset = (0..record.max_rows)
            .find(|offset| {
                record
                    .rows
                    .get(base + offset)
                    .and_then(Option::as_ref)
                    .is_some_and(|row| row.ordinal == original_row)
            })
            .ok_or(LoanError::CoverageMismatch)?;
        let index = base + offset;
        if record.status.get(index) != Some(&PhaseRowStatus::Complete) {
            return Err(LoanError::CoverageMismatch);
        }
        let dependencies = record
            .dependencies
            .get(parent)
            .ok_or(LoanError::CoverageMismatch)?;
        let row = frozen
            .preparation
            .rows()
            .get(original_row)
            .ok_or(LoanError::CoverageMismatch)?;
        let values = account.ledger.with_work_phase(
            crate::loan::FAMILY,
            "phase alternative read",
            |budget| {
                charge(budget, 4)?;
                application::recheck_reader_source(
                    law,
                    dependencies,
                    &self.bundle.external,
                    self.account,
                    budget,
                )?;
                Ok::<[P; 4], LoanError>([
                    self.bundle.read_component::<P>(0, index, 0)?,
                    self.bundle.read_component::<P>(1, index, 0)?,
                    self.bundle.read_component::<P>(2, index, 0)?,
                    self.bundle.read_component::<P>(3, index, 0)?,
                ])
            },
        )?;
        Ok(PhaseAlternative {
            values,
            chart: &row.chart,
            face: &row.support,
        })
    }
}
