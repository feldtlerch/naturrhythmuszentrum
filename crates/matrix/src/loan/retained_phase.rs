// SPDX-License-Identifier: AGPL-3.0-only
//! A checked phase preparation is retained by separately funded uses.

#![allow(
    clippy::missing_docs_in_private_items,
    reason = "sealed owner internals are documented by their enclosing records"
)]

mod admission;
pub(in crate::loan) mod application;
pub(in crate::loan) mod evaluation;
pub(crate) mod operation;
pub(super) mod payload;
mod reader;
mod retention;
#[cfg(test)]
mod tests;

use std::rc::Rc;

use nrz_bindings::{
    CheckedComplexPhaseComponents, CheckedDeclarations, CheckedExpression,
    CheckedNumericalInputSources, CheckedPhasePreparation, CheckedPhasePreparationAuthority,
    LcWaveformBinding, PhasePreparationRequest, readings::PhysicalReading,
};
use nrz_scalar::Scalar;

use super::{
    LoanError,
    registry::{CleanupReceipt, Token},
};
use crate::{NumericalInputEnvelope, PreparedPublishedNumericalInput};

pub use application::{PhaseApplicationRequest, PhasePublishedDependency};
pub use operation::PreparedPhaseOperation;
pub use reader::{PhaseAlternative, PhaseAlternativeReader};

/// One ordered preparation-time source, without live pin selections.
#[derive(Debug)]
pub enum PhaseSourceSpec<'a, P: Scalar> {
    /// Two direct published leaves in their original component order.
    RealPair {
        /// Producing physical declarations.
        owner: &'a Rc<CheckedDeclarations>,
        /// Original phase components.
        coordinates: [&'a Rc<CheckedExpression>; 2],
        /// Checked direct-leaf source rows.
        semantic: [&'a Rc<CheckedNumericalInputSources>; 2],
        /// Each component's one-leaf schedule.
        bindings: [&'a [LcWaveformBinding]; 2],
        /// Each component's preparation-time physical envelope.
        envelopes: [&'a [NumericalInputEnvelope<P>]; 2],
    },
    /// A Complex target with two checked numerical component readings.
    ComplexComponents {
        /// Original Complex target reading.
        reading: &'a Rc<PhysicalReading>,
        /// Checked Real and Imag numerical declarations.
        components: &'a Rc<CheckedComplexPhaseComponents>,
        /// Preparation-time numerical ranges in component order.
        envelopes: [NumericalInputEnvelope<P>; 2],
    },
    /// A Complex target and its checked projections.
    ComplexReading {
        /// Original Complex reading.
        reading: &'a Rc<PhysicalReading>,
    },
}

/// A closed format choice carrying only preparation-time evidence.
#[derive(Debug)]
pub enum PhasePreparationSpec<'a> {
    /// Binary32 rows and their original source.
    Binary32 {
        /// Finite phase search request.
        request: PhasePreparationRequest<'a, f32>,
        /// Original source schedule.
        source: PhaseSourceSpec<'a, f32>,
    },
    /// Binary64 rows and their original source.
    Binary64 {
        /// Finite phase search request.
        request: PhasePreparationRequest<'a, f64>,
        /// Original source schedule.
        source: PhaseSourceSpec<'a, f64>,
    },
}

/// A failed phase admission retains the reached child ledger.
#[derive(Debug, thiserror::Error)]
pub enum RetainedPhaseError {
    /// Managed owner or use refused.
    #[error(transparent)]
    Loan(#[from] LoanError),
    /// Original chart, source or candidate refused.
    #[error(transparent)]
    Phase(#[from] nrz_bindings::PhaseCorrespondenceError),
    /// Published schedule refused.
    #[error(transparent)]
    Numerical(#[from] crate::NumericalInputFailure),
}

/// Frozen original source association, without a sampled publication version.
#[derive(Debug)]
enum OriginalSource<P: Scalar> {
    /// Ordered physical pair and owner identity.
    RealPair {
        owner: Rc<CheckedDeclarations>,
        coordinates: [Rc<CheckedExpression>; 2],
    },
    /// Producing Complex reading identity.
    ComplexReading(Rc<PhysicalReading>),
    /// Original Complex target and checked ordered numerical components.
    ComplexComponents {
        reading: Rc<PhysicalReading>,
        components: Rc<CheckedComplexPhaseComponents>,
        /// The two checked component envelopes only exist for this source.
        envelopes: Box<[NumericalInputEnvelope<P>; 2]>,
    },
}

/// Frozen checked program and optional pair of immutable source schedules.
#[derive(Debug)]
struct FrozenPhase<P: Scalar> {
    preparation: CheckedPhasePreparation<P>,
    maps: Option<[PreparedPublishedNumericalInput<P>; 2]>,
    original: OriginalSource<P>,
}

/// Only the admitted scalar formats can be retained.
#[derive(Debug)]
#[expect(
    clippy::large_enum_variant,
    reason = "both fixed checked formats share one managed owner preflight"
)]
enum FrozenLaw {
    Binary32(FrozenPhase<f32>),
    Binary64(FrozenPhase<f64>),
}

impl FrozenLaw {
    const fn authority(&self) -> &Rc<CheckedPhasePreparationAuthority> {
        match self {
            Self::Binary32(law) => law.preparation.authority(),
            Self::Binary64(law) => law.preparation.authority(),
        }
    }

    fn seal(&self) -> Seal {
        match self {
            Self::Binary32(law) => Seal::new(32, &law.preparation),
            Self::Binary64(law) => Seal::new(64, &law.preparation),
        }
    }

    fn evidence_bytes(&self) -> Result<usize, LoanError> {
        fn bytes<P: Scalar + 'static>(law: &FrozenPhase<P>) -> Result<usize, LoanError> {
            let maps = law.maps.as_ref().map_or(Ok(0_u64), |maps| {
                maps.iter().try_fold(0_u64, |total, map| {
                    total
                        .checked_add(map.direct_bytes())
                        .ok_or(LoanError::ByteOverflow)
                })
            })?;
            let components = match &law.original {
                OriginalSource::ComplexComponents {
                    components,
                    envelopes,
                    ..
                } => components
                    .direct_bytes()
                    .checked_add(
                        u64::try_from(std::mem::size_of_val(envelopes.as_ref()))
                            .map_err(|_| LoanError::ByteOverflow)?,
                    )
                    .ok_or(LoanError::ByteOverflow)?,
                OriginalSource::RealPair { .. } | OriginalSource::ComplexReading(_) => 0,
            };
            let inline = u64::try_from(std::mem::size_of::<CheckedPhasePreparation<P>>())
                .map_err(|_| LoanError::ByteOverflow)?;
            let map_inline = u64::try_from(
                law.maps.as_ref().map_or(0, |maps| maps.len())
                    * std::mem::size_of::<PreparedPublishedNumericalInput<P>>(),
            )
            .map_err(|_| LoanError::ByteOverflow)?;
            let total = law
                .preparation
                .direct_bytes()
                .checked_add(maps)
                .and_then(|bytes| bytes.checked_add(components))
                .and_then(|bytes| bytes.checked_sub(inline))
                .and_then(|bytes| bytes.checked_sub(map_inline))
                .ok_or(LoanError::ByteOverflow)?;
            usize::try_from(total).map_err(|_| LoanError::ByteOverflow)
        }
        match self {
            Self::Binary32(law) => bytes(law),
            Self::Binary64(law) => bytes(law),
        }
    }
}

/// Immutable format and schedule metadata.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Seal {
    format: u8,
    rows: usize,
    revisions: [u32; 2],
}

impl Seal {
    fn new<P: Scalar>(format: u8, preparation: &CheckedPhasePreparation<P>) -> Self {
        Self {
            format,
            rows: preparation.rows().len(),
            revisions: [
                preparation.candidate().pi().revision(),
                preparation.arithmetic_revision(),
            ],
        }
    }
}

/// Owner and use identity cannot be inferred from equal numerical values.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::loan) struct Binding {
    identity: super::retained_expm1::LawIdentity,
    use_identity: u64,
    seal: Seal,
}

impl Binding {
    pub(in crate::loan) fn of(law: &RetainedPhase) -> Result<Self, LoanError> {
        Ok(Self {
            identity: law.owner()?.identity,
            use_identity: law.record.token.key,
            seal: law.frozen()?.seal(),
        })
    }
}

/// One shared checked phase owner, installed only after complete admission.
#[derive(Debug)]
pub(in crate::loan) struct PreparedPhaseOwner {
    payload: Option<FrozenLaw>,
    identity: super::retained_expm1::LawIdentity,
    evidence: usize,
    token: Token,
    cleanup: CleanupReceipt,
}

/// One separately funded noncloneable owner edge.
#[derive(Debug)]
pub(in crate::loan) struct PreparedPhaseUseRecord {
    owner: Option<Rc<PreparedPhaseOwner>>,
    binding: Binding,
    token: Token,
    cleanup: CleanupReceipt,
}

/// Noncloneable funded use of one checked phase preparation.
#[derive(Debug)]
pub struct RetainedPhase {
    record: Rc<PreparedPhaseUseRecord>,
}

impl RetainedPhase {
    fn owner(&self) -> Result<&PreparedPhaseOwner, LoanError> {
        self.record.owner.as_deref().ok_or(LoanError::WrongLoan)
    }

    fn frozen(&self) -> Result<&FrozenLaw, LoanError> {
        self.owner()?.payload.as_ref().ok_or(LoanError::WrongLoan)
    }

    /// Degree of the frozen native coefficient schedule.
    pub(in crate::loan) fn evaluation_degree(&self) -> Result<usize, LoanError> {
        Ok(match self.frozen()? {
            FrozenLaw::Binary32(law) => law.preparation.candidate().degree(),
            FrozenLaw::Binary64(law) => law.preparation.candidate().degree(),
        })
    }

    /// Match the exact original account without borrowing its mutable ledger.
    pub(in crate::loan) fn authenticate_account_id(&self, account: u64) -> Result<(), LoanError> {
        if self.owner()?.identity.account == account {
            Ok(())
        } else {
            Err(LoanError::ForeignAccount)
        }
    }

    /// Recheck the retained funded use and owner registry.
    pub(in crate::loan) fn authenticate_current(
        &self,
        heap: &crate::Heap,
    ) -> Result<(), LoanError> {
        retention::authenticate(heap, self)
    }

    /// The admitted scalar format.
    ///
    /// # Errors
    /// Refuses an incomplete private owner shell.
    pub fn format(&self) -> Result<u8, LoanError> {
        Ok(self.frozen()?.seal().format)
    }

    #[allow(dead_code, reason = "the application constructor consumes this check")]
    /// Authenticate this law's account before a later application.
    ///
    /// # Errors
    /// Refuses a foreign account or incomplete owner.
    pub(in crate::loan) fn authenticate_account(
        &self,
        account: &super::ExecutionAccount,
    ) -> Result<(), LoanError> {
        account.authenticate(self.owner()?.identity.account)
    }
}

/// Private application shell holds precisely one funded phase use.
#[derive(Debug)]
pub(in crate::loan) struct Attachment {
    law: RetainedPhase,
}

impl Attachment {
    pub(in crate::loan) const WORK: usize = 3;

    #[allow(dead_code, reason = "the application constructor transfers this use")]
    pub(in crate::loan) const fn prepared(law: RetainedPhase) -> Self {
        Self { law }
    }

    #[allow(dead_code, reason = "the application constructor borrows this use")]
    pub(in crate::loan) const fn law(&self) -> &RetainedPhase {
        &self.law
    }

    pub(in crate::loan) fn validate_binding(&self, binding: Binding) -> Result<(), LoanError> {
        if Binding::of(&self.law)? != binding {
            return Err(LoanError::WrongLoan);
        }
        Ok(())
    }

    pub(in crate::loan) fn validate(&self) -> Result<(), LoanError> {
        self.validate_binding(self.law.record.binding)
    }

    pub(in crate::loan) fn validate_current(&self, heap: &crate::Heap) -> Result<(), LoanError> {
        retention::authenticate(heap, &self.law)
    }

    pub(in crate::loan) fn owner_identity(&self) -> u64 {
        self.law.record.binding.identity.owner
    }
}

fn identity() -> Result<u64, LoanError> {
    Ok(crate::heap::identity::identity()?)
}
