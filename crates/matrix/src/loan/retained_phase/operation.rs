// SPDX-License-Identifier: AGPL-3.0-only
//! A consumer operation is sealed to one funded phase use.

#![allow(
    clippy::missing_docs_in_private_items,
    reason = "sealed owner internals are documented by their enclosing records"
)]

use std::rc::Rc;

use nrz_bindings::{
    Budget, CheckedDeclarations, CheckedExpression, Descriptor,
    readings::{PhysicalReading, algebra::Location},
};
use nrz_scalar::ArithmeticContext;

use super::{Binding, OriginalSource, RetainedPhase, RetainedPhaseError};
use crate::loan::LoanError;

const AT: Location = Location::new("retained phase operation correspondence");

/// Original receiving source supplied by the phase consumer.
#[derive(Debug)]
pub enum PhaseOperationSource<'a> {
    /// Ordered original Real components and their declaration owner.
    RealPair {
        /// Producing physical owner.
        owner: &'a Rc<CheckedDeclarations>,
        /// The two original coordinates.
        coordinates: [&'a Rc<CheckedExpression>; 2],
    },
    /// Original Complex target reading.
    ComplexReading(&'a Rc<PhysicalReading>),
}

/// One original phase operation bound to a specific funded use.
#[derive(Debug)]
pub struct PreparedPhaseOperation {
    binding: Binding,
    angle: Descriptor,
}

/// Recheck the retained source in its original producing authority.
fn check_original<P: nrz_scalar::Scalar>(
    original: &OriginalSource<P>,
    source: PhaseOperationSource<'_>,
    authority: &nrz_bindings::CheckedPhasePreparationAuthority,
    budget: &mut Budget,
) -> Result<(), RetainedPhaseError> {
    match (original, source) {
        (
            OriginalSource::RealPair {
                owner: retained,
                coordinates: old,
            },
            PhaseOperationSource::RealPair { owner, coordinates },
        ) if Rc::ptr_eq(retained, owner)
            && old.iter().zip(coordinates).all(|(a, b)| Rc::ptr_eq(a, b)) =>
        {
            authority
                .input()
                .meaning()
                .correspondence()
                .check_expected_real(owner, coordinates[0], coordinates[1], budget)?;
        }
        (
            OriginalSource::ComplexComponents {
                reading: retained,
                components,
                ..
            },
            PhaseOperationSource::ComplexReading(reading),
        ) if Rc::ptr_eq(retained, reading) => {
            components.check_expected(authority, reading, budget)?;
        }
        (
            OriginalSource::ComplexReading(retained),
            PhaseOperationSource::ComplexReading(reading),
        ) if Rc::ptr_eq(retained, reading) => {
            authority.check_expected_complex_reading(reading, budget)?;
        }
        _ => return Err(LoanError::TargetMismatch.into()),
    }
    Ok(())
}

impl PreparedPhaseOperation {
    /// Return the sealed consumer angle descriptor.
    pub(super) const fn angle(&self) -> &Descriptor {
        &self.angle
    }

    /// Authenticate this funded use against its producing angle.
    pub(in crate::loan) fn authenticate_for_evaluation(
        &self,
        law: &RetainedPhase,
        budget: &mut Budget,
    ) -> Result<(), RetainedPhaseError> {
        let authority = law.frozen()?.authority();
        self.authenticate(law, authority.input().meaning().angle(), budget)
    }

    /// Reauthenticate the original source and requested angle before sealing a use.
    ///
    /// # Errors
    /// Refuses a substituted owner, coordinate, reading, angle or environment.
    pub fn new(
        law: &RetainedPhase,
        source: PhaseOperationSource<'_>,
        angle: &Descriptor,
        context: &ArithmeticContext,
        budget: &mut Budget,
    ) -> Result<Self, RetainedPhaseError> {
        budget.work(1, AT).map_err(LoanError::from)?;
        let frozen = law.frozen()?;
        let authority = frozen.authority();
        if angle != authority.input().meaning().angle() {
            return Err(LoanError::TargetMismatch.into());
        }
        match frozen {
            super::FrozenLaw::Binary32(law) => {
                check_original(&law.original, source, authority, budget)?;
            }
            super::FrozenLaw::Binary64(law) => {
                check_original(&law.original, source, authority, budget)?;
            }
        }
        match frozen {
            super::FrozenLaw::Binary32(law) => law.preparation.check_expected(
                authority,
                authority.input().meaning(),
                context,
                budget,
            )?,
            super::FrozenLaw::Binary64(law) => law.preparation.check_expected(
                authority,
                authority.input().meaning(),
                context,
                budget,
            )?,
        }
        Ok(Self {
            binding: Binding::of(law)?,
            angle: angle.clone(),
        })
    }

    /// Check the exact use seal before later application admission.
    ///
    /// # Errors
    /// Refuses a substituted funded use or angle.
    pub fn authenticate(
        &self,
        law: &RetainedPhase,
        angle: &Descriptor,
        budget: &mut Budget,
    ) -> Result<(), RetainedPhaseError> {
        budget.work(1, AT).map_err(LoanError::from)?;
        if self.binding != Binding::of(law)? || &self.angle != angle {
            return Err(LoanError::TargetMismatch.into());
        }
        Ok(())
    }
}
