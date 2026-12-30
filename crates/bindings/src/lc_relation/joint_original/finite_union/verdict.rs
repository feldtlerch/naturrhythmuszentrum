// SPDX-License-Identifier: AGPL-3.0-only
//! Physical correspondence for scoped whole-family coverage.

use super::{AT, LcJointFiniteUnion, LcJointOriginal, LcJointOriginalError};
use crate::lc_relation::storage;
use crate::{Budget, Descriptor, LcHorizonCoordinate, LcQuantity, LcRelationError, LcSampleTimes};
use nrz_cas::enclosure::{
    CheckedRelativeConclusion, CheckedRelativeRay, CheckedUnionGap, CheckedUnionRay,
    CheckedUnionWindow, CheckedUnionWindowConclusion, UnionGapSelector, UnionGrowthClaim,
    UnionGrowthProposal, UnionRelativeClaim, UnionRelativePeriodProposal, UnionWindowClaim,
    UnionWindowProposal, lc_affine_fibre::PiAffine,
};
use nrz_cas::{Fault, Handle, limits::BudgetKind};

/// Required assurance for every Full face.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LcJointUnionScope {
    /// Coverage by the complete outer image.
    Outer,
    /// Coverage with original witnesses throughout.
    Physical,
}

/// Requested closed-window evidence.
#[derive(Clone, Copy, Debug)]
pub enum LcJointWindowClaim {
    /// Coverage of all phases at every time.
    Full(LcJointUnionScope),
    /// Complete outer exclusion at a proposed face.
    Gap(UnionGapSelector),
}

/// Requested relative-period evidence.
#[derive(Clone, Copy, Debug)]
pub enum LcJointRelativeClaim {
    /// Coverage on the entire repeated ray.
    Full(LcJointUnionScope),
    /// An exclusion at arbitrarily late times.
    RecurringGap(UnionGapSelector),
}

/// A recurring exclusion leaves original feasibility open.
#[derive(Clone, Copy, Debug)]
pub enum LcJointRelativeOutcome<'a> {
    /// All phases covered from the reference.
    Full(LcJointUnionScope),
    /// No finite sufficient start if the original family is inhabited.
    RecurringGap(&'a CheckedUnionGap),
}

/// Original inventory and coherent elapsed-time authority.
#[derive(Debug)]
pub(super) struct Coordinate<'a> {
    /// Borrowed allocation and authenticated graph context.
    pub(super) inventory: &'a LcJointFiniteUnion,
    /// Checked duration difference for this original.
    pub(super) descriptor: Descriptor,
}

/// Closed finite coverage or exclusion for one authenticated source.
#[derive(Debug)]
pub struct LcJointWindowVerdict<'a> {
    /// Source and elapsed-time coordinate.
    frame: Coordinate<'a>,
    /// Exact owned conclusion from the receiving store.
    evidence: CheckedUnionWindow,
}

impl<'a> LcJointWindowVerdict<'a> {
    /// Complete authenticated source and branch inventory.
    #[must_use]
    pub const fn inventory(&self) -> &'a LcJointFiniteUnion {
        self.frame.inventory
    }
    /// Physical declaration with the original epoch.
    #[must_use]
    pub const fn source(&self) -> &'a LcSampleTimes {
        &self.inventory().source
    }
    /// Elapsed actual time from the retained epoch.
    #[must_use]
    pub const fn coordinate(&self) -> LcHorizonCoordinate {
        LcHorizonCoordinate::ActualTime
    }
    /// Coherent difference descriptor for every time value in this view.
    #[must_use]
    pub const fn descriptor(&self) -> &Descriptor {
        &self.frame.descriptor
    }
    /// Exact checked closed endpoints and face conclusion.
    #[must_use]
    pub const fn checked(&self) -> &CheckedUnionWindow {
        &self.evidence
    }
}

/// Sufficient growth ray with included join for one authenticated source.
#[derive(Debug)]
pub struct LcJointGrowthVerdict<'a> {
    /// Source and elapsed-time coordinate.
    frame: Coordinate<'a>,
    /// Exact owned conclusion from the receiving store.
    evidence: CheckedUnionRay,
}

impl<'a> LcJointGrowthVerdict<'a> {
    /// Complete authenticated source and branch inventory.
    #[must_use]
    pub const fn inventory(&self) -> &'a LcJointFiniteUnion {
        self.frame.inventory
    }
    /// Physical declaration with the original epoch.
    #[must_use]
    pub const fn source(&self) -> &'a LcSampleTimes {
        &self.inventory().source
    }
    /// Elapsed actual time from the retained epoch.
    #[must_use]
    pub const fn coordinate(&self) -> LcHorizonCoordinate {
        LcHorizonCoordinate::ActualTime
    }
    /// Coherent difference descriptor for every time value in this view.
    #[must_use]
    pub const fn descriptor(&self) -> &Descriptor {
        &self.frame.descriptor
    }
    /// Exact checked sufficient start, included join and assurance.
    #[must_use]
    pub const fn checked(&self) -> &CheckedUnionRay {
        &self.evidence
    }
}

/// Repeated coverage or recurring outer exclusion for one authenticated source.
#[derive(Debug)]
pub struct LcJointRelativeVerdict<'a> {
    /// Source and elapsed-time coordinate.
    frame: Coordinate<'a>,
    /// Exact owned conclusion from the receiving store.
    evidence: CheckedRelativeRay,
}

impl<'a> LcJointRelativeVerdict<'a> {
    /// Complete authenticated source and branch inventory.
    #[must_use]
    pub const fn inventory(&self) -> &'a LcJointFiniteUnion {
        self.frame.inventory
    }
    /// Physical declaration with the original epoch.
    #[must_use]
    pub const fn source(&self) -> &'a LcSampleTimes {
        &self.inventory().source
    }
    /// Elapsed actual time from the retained epoch.
    #[must_use]
    pub const fn coordinate(&self) -> LcHorizonCoordinate {
        LcHorizonCoordinate::ActualTime
    }
    /// Coherent difference descriptor for every time value in this view.
    #[must_use]
    pub const fn descriptor(&self) -> &Descriptor {
        &self.frame.descriptor
    }
    /// Included sufficient reference for Full, or origin of the recurring law.
    #[must_use]
    pub const fn start(&self) -> &PiAffine {
        &self.evidence.start
    }
    /// Repetition duration in the same coherent measure.
    #[must_use]
    pub const fn period(&self) -> &PiAffine {
        &self.evidence.period
    }
    /// A checked outer exclusion alone supplies no original feasibility witness.
    #[must_use]
    pub const fn outcome(&self) -> LcJointRelativeOutcome<'_> {
        match &self.evidence.conclusion {
            CheckedRelativeConclusion::OuterFullRay => {
                LcJointRelativeOutcome::Full(LcJointUnionScope::Outer)
            }
            CheckedRelativeConclusion::PhysicalFullRay => {
                LcJointRelativeOutcome::Full(LcJointUnionScope::Physical)
            }
            CheckedRelativeConclusion::InfinitePhysicalHorizon(gap) => {
                LcJointRelativeOutcome::RecurringGap(gap)
            }
        }
    }
}

/// Owned rational limbs of an exact time or phase.
fn literal(value: &PiAffine) -> u64 {
    storage::rational(&value.base).saturating_add(storage::rational(&value.pi))
}

/// Retained literals of a checked exclusion.
fn gap_bytes(gap: &CheckedUnionGap) -> u64 {
    match gap {
        CheckedUnionGap::Singleton { at, phase } => literal(at).saturating_add(literal(phase)),
        CheckedUnionGap::Open {
            start,
            end,
            phase_intercept,
            phase_slope,
        } => literal(start)
            .saturating_add(literal(end))
            .saturating_add(literal(phase_intercept))
            .saturating_add(storage::rational(phase_slope)),
    }
}

/// Inline evidence with its two owned time literals.
fn endpoints<T>(start: &PiAffine, end: &PiAffine) -> u64 {
    (size_of::<T>() as u64)
        .saturating_add(literal(start))
        .saturating_add(literal(end))
}

/// Closed endpoints and any excluded phase law.
fn window_bytes(value: &CheckedUnionWindow) -> u64 {
    let extra = match &value.conclusion {
        CheckedUnionWindowConclusion::OuterGap(gap) => gap_bytes(gap),
        CheckedUnionWindowConclusion::OuterFull | CheckedUnionWindowConclusion::PhysicalFull => 0,
    };
    endpoints::<CheckedUnionWindow>(&value.start, &value.end).saturating_add(extra)
}

/// Full ray with the exact closed join.
fn growth_bytes(value: &CheckedUnionRay) -> u64 {
    endpoints::<CheckedUnionRay>(&value.start, &value.join)
}

/// Reference, duration and any repeating exclusion.
fn relative_bytes(value: &CheckedRelativeRay) -> u64 {
    let extra = match &value.conclusion {
        CheckedRelativeConclusion::InfinitePhysicalHorizon(gap) => gap_bytes(gap),
        CheckedRelativeConclusion::OuterFullRay | CheckedRelativeConclusion::PhysicalFullRay => 0,
    };
    endpoints::<CheckedRelativeRay>(&value.start, &value.period).saturating_add(extra)
}

impl LcJointFiniteUnion {
    /// Authenticate before inspecting the requested assurance and retain all scratch across replay.
    pub(super) fn verify<'a, T>(
        &'a self,
        original: &mut LcJointOriginal,
        operation: &'static str,
        physical: bool,
        budget: &mut Budget,
        extent: Option<fn(&T) -> u64>,
        check: impl FnOnce(&mut nrz_cas::Cas, &[Handle], &mut Budget) -> Result<T, Fault>,
    ) -> Result<(Coordinate<'a>, T), LcJointOriginalError> {
        let mut visited = 0_u64;
        let result = (|| {
            self.check_owner(original, budget)?;
            visited += 1;
            budget.work(1, AT)?;
            let count = if physical { self.lifting.len() } else { 0 };
            let bytes = (count as u64).saturating_mul(size_of::<Handle>() as u64);
            budget.work((count as u64).saturating_add(u64::from(physical) * 2), AT)?;
            let descriptor = LcQuantity::NaturalTime
                .descriptor()
                .map_err(LcRelationError::from)?;
            let evidence = budget.with_retained_payload(
                bytes,
                AT,
                |ledger| -> Result<T, LcJointOriginalError> {
                    let mut lifts = Vec::new();
                    lifts
                        .try_reserve_exact(count)
                        .map_err(|_| Fault::allocation(AT))?;
                    for item in self.lifting.iter().take(count) {
                        let proof = item.as_ref().ok_or(LcJointOriginalError::Mismatch)?;
                        lifts.push(proof.judgment().clone());
                        visited += 1;
                    }
                    let value = check(&mut original.cas, &lifts, ledger)?;
                    visited += 1;
                    Ok(value)
                },
            )?;
            if let Some(extent) = extent {
                budget.check(
                    BudgetKind::OutputBytes,
                    (size_of::<Coordinate<'_>>() as u64)
                        .saturating_add(2_048)
                        .saturating_add(extent(&evidence)),
                    AT,
                )?;
            }
            Ok((
                Coordinate {
                    inventory: self,
                    descriptor,
                },
                evidence,
            ))
        })();
        observe(operation, visited, result.is_ok());
        result
    }

    /// Authenticate the exact window in the original elapsed-time coordinate.
    ///
    /// # Errors
    /// Refuses foreign identity, incomplete physical evidence, invalid proposals or exhausted limits.
    pub fn check_window<'a>(
        &'a self,
        original: &mut LcJointOriginal,
        proposal: &UnionWindowProposal,
        claim: LcJointWindowClaim,
        budget: &mut Budget,
    ) -> Result<LcJointWindowVerdict<'a>, LcJointOriginalError> {
        let (frame, evidence) = self.verify(
            original,
            "check union window",
            matches!(claim, LcJointWindowClaim::Full(LcJointUnionScope::Physical)),
            budget,
            Some(window_bytes),
            |cas, lifts, ledger| {
                let requested = match claim {
                    LcJointWindowClaim::Full(LcJointUnionScope::Outer) => {
                        UnionWindowClaim::OuterFull
                    }
                    LcJointWindowClaim::Full(LcJointUnionScope::Physical) => {
                        UnionWindowClaim::PhysicalFull { lifts }
                    }
                    LcJointWindowClaim::Gap(witness) => UnionWindowClaim::OuterGap { witness },
                };
                cas.check_lc_future_union_window(
                    &self.receipt,
                    &self.expected,
                    proposal,
                    requested,
                    ledger,
                )
            },
        )?;
        Ok(LcJointWindowVerdict { frame, evidence })
    }

    /// Authenticate the exact growth ray in the original elapsed-time coordinate.
    ///
    /// # Errors
    /// Refuses foreign identity, incomplete physical evidence, invalid proposals or exhausted limits.
    pub fn check_growth_ray<'a>(
        &'a self,
        original: &mut LcJointOriginal,
        proposal: &UnionGrowthProposal,
        claim: LcJointUnionScope,
        budget: &mut Budget,
    ) -> Result<LcJointGrowthVerdict<'a>, LcJointOriginalError> {
        let (frame, evidence) = self.verify(
            original,
            "check union growth ray",
            matches!(claim, LcJointUnionScope::Physical),
            budget,
            Some(growth_bytes),
            |cas, lifts, ledger| {
                let requested = match claim {
                    LcJointUnionScope::Outer => UnionGrowthClaim::OuterFullRay,
                    LcJointUnionScope::Physical => UnionGrowthClaim::PhysicalFullRay { lifts },
                };
                cas.check_lc_future_union_growth_ray(
                    &self.receipt,
                    &self.expected,
                    proposal,
                    requested,
                    ledger,
                )
            },
        )?;
        Ok(LcJointGrowthVerdict { frame, evidence })
    }

    /// Authenticate the exact relative period in the original elapsed-time coordinate.
    ///
    /// # Errors
    /// Refuses foreign identity, incomplete physical evidence, invalid proposals or exhausted limits.
    pub fn check_relative_period<'a>(
        &'a self,
        original: &mut LcJointOriginal,
        proposal: &UnionRelativePeriodProposal,
        claim: LcJointRelativeClaim,
        budget: &mut Budget,
    ) -> Result<LcJointRelativeVerdict<'a>, LcJointOriginalError> {
        let (frame, evidence) = self.verify(
            original,
            "check union relative period",
            matches!(
                claim,
                LcJointRelativeClaim::Full(LcJointUnionScope::Physical)
            ),
            budget,
            Some(relative_bytes),
            |cas, lifts, ledger| {
                let requested = match claim {
                    LcJointRelativeClaim::Full(LcJointUnionScope::Outer) => {
                        UnionRelativeClaim::OuterFullRay
                    }
                    LcJointRelativeClaim::Full(LcJointUnionScope::Physical) => {
                        UnionRelativeClaim::PhysicalFullRay { lifts }
                    }
                    LcJointRelativeClaim::RecurringGap(witness) => {
                        UnionRelativeClaim::RecurringOuterGap { witness }
                    }
                };
                cas.check_lc_future_union_relative_period(
                    &self.receipt,
                    &self.expected,
                    proposal,
                    requested,
                    ledger,
                )
            },
        )?;
        Ok(LcJointRelativeVerdict { frame, evidence })
    }
}

/// Report the inspected prefix once, including refusal.
pub(super) fn observe(operation: &'static str, visited: u64, completed: bool) {
    tracing::event!(
        name: "nrz.layout",
        target: "nrz::work",
        tracing::Level::TRACE,
        family = "bindings.lc-joint-finite-union",
        operation = operation,
        tariff_revision = 1_u64,
        phase = "check",
        action = "record-visit",
        count = visited,
        unit = "records",
        outcome = if completed { "completed" } else { "refused" },
        complete = true,
        loss = false
    );
}
