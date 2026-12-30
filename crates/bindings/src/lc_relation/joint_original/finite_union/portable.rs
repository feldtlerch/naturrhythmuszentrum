// SPDX-License-Identifier: AGPL-3.0-only
//! Portable checked conclusions in the receiving original's coordinate.

use super::verdict::Coordinate;
use super::{
    LcJointFiniteUnion, LcJointOriginal, LcJointOriginalError, LcJointRelativeClaim,
    LcJointUnionScope, LcJointWindowClaim,
};
use crate::{Budget, Descriptor, LcHorizonCoordinate, LcSampleTimes};
use nrz_cas::Handle;
use nrz_cas::enclosure::{
    FutureUnionVerdictReceipt, UnionGrowthClaim, UnionGrowthProposal, UnionRelativeClaim,
    UnionRelativePeriodProposal, UnionVerdictRequest, UnionWindowClaim, UnionWindowProposal,
};

/// Independently supplied proposal and requested assurance in the original frame.
#[derive(Clone, Copy, Debug)]
pub enum LcJointVerdictRequest<'a> {
    /// Closed faces with coverage or a selected exclusion.
    Window(&'a UnionWindowProposal, LcJointWindowClaim),
    /// Closed prefix with an included sufficient join.
    GrowthRay(&'a UnionGrowthProposal, LcJointUnionScope),
    /// Repeated coverage or a recurring exclusion, leaving feasibility open.
    RelativePeriod(&'a UnionRelativePeriodProposal, LcJointRelativeClaim),
}

impl<'a> LcJointVerdictRequest<'a> {
    /// Only physical coverage needs the receiver's total reverse maps.
    const fn physical(self) -> bool {
        matches!(
            self,
            Self::Window(_, LcJointWindowClaim::Full(LcJointUnionScope::Physical))
                | Self::GrowthRay(_, LcJointUnionScope::Physical)
                | Self::RelativePeriod(_, LcJointRelativeClaim::Full(LcJointUnionScope::Physical))
        )
    }

    /// Keep the exact proposal borrowed through authenticated publication.
    const fn request<'b>(self, lifts: &'b [Handle]) -> UnionVerdictRequest<'b>
    where
        'a: 'b,
    {
        match self {
            Self::Window(proposal, claim) => UnionVerdictRequest::Window(
                proposal,
                match claim {
                    LcJointWindowClaim::Full(LcJointUnionScope::Outer) => {
                        UnionWindowClaim::OuterFull
                    }
                    LcJointWindowClaim::Full(LcJointUnionScope::Physical) => {
                        UnionWindowClaim::PhysicalFull { lifts }
                    }
                    LcJointWindowClaim::Gap(witness) => UnionWindowClaim::OuterGap { witness },
                },
            ),
            Self::GrowthRay(proposal, scope) => UnionVerdictRequest::GrowthRay(
                proposal,
                match scope {
                    LcJointUnionScope::Outer => UnionGrowthClaim::OuterFullRay,
                    LcJointUnionScope::Physical => UnionGrowthClaim::PhysicalFullRay { lifts },
                },
            ),
            Self::RelativePeriod(proposal, claim) => UnionVerdictRequest::RelativePeriod(
                proposal,
                match claim {
                    LcJointRelativeClaim::Full(LcJointUnionScope::Outer) => {
                        UnionRelativeClaim::OuterFullRay
                    }
                    LcJointRelativeClaim::Full(LcJointUnionScope::Physical) => {
                        UnionRelativeClaim::PhysicalFullRay { lifts }
                    }
                    LcJointRelativeClaim::RecurringGap(witness) => {
                        UnionRelativeClaim::RecurringOuterGap { witness }
                    }
                },
            ),
        }
    }
}

/// Proof used to establish a portable conclusion.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LcJointPortableRoute {
    /// Closed finite window.
    Window,
    /// Finite prefix and growing tail.
    GrowthRay,
    /// Fundamental window and relative recurrence.
    RelativePeriod,
}

/// Time domain of the checked statement.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LcJointPortableScope {
    /// Closed finite window.
    Window,
    /// Entire future ray from the reference.
    Ray,
}

/// Evidence supplied by the checked family.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LcJointPortableAssurance {
    /// Coverage by the complete outer image.
    OuterFull,
    /// Coverage with original witnesses.
    PhysicalFull,
    /// An exclusion from the complete outer image.
    OuterGap,
}

/// Authenticated coverage or exclusion in the receiving frame.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(u8)]
pub enum LcJointPortableConclusion {
    /// Outer coverage throughout the closed window.
    WindowOuterFull,
    /// Physical coverage throughout the closed window.
    WindowPhysicalFull,
    /// A phase excluded at a checked window face.
    WindowGap,
    /// Outer coverage from the reference through the growing tail.
    GrowthRayOuterFull,
    /// Physical coverage from the reference through the growing tail.
    GrowthRayPhysicalFull,
    /// Outer coverage repeated over the future ray.
    RelativePeriodOuterFull,
    /// Physical coverage repeated over the future ray.
    RelativePeriodPhysicalFull,
    /// Arbitrarily late exclusions, with original feasibility open.
    RelativePeriodRecurringGap,
}

impl LcJointPortableConclusion {
    /// Checked proof strategy.
    #[must_use]
    pub const fn route(self) -> LcJointPortableRoute {
        match self {
            Self::WindowOuterFull | Self::WindowPhysicalFull | Self::WindowGap => {
                LcJointPortableRoute::Window
            }
            Self::GrowthRayOuterFull | Self::GrowthRayPhysicalFull => {
                LcJointPortableRoute::GrowthRay
            }
            Self::RelativePeriodOuterFull
            | Self::RelativePeriodPhysicalFull
            | Self::RelativePeriodRecurringGap => LcJointPortableRoute::RelativePeriod,
        }
    }

    /// Time domain over which coverage or the gap law was checked.
    #[must_use]
    pub const fn scope(self) -> LcJointPortableScope {
        match self.route() {
            LcJointPortableRoute::Window => LcJointPortableScope::Window,
            LcJointPortableRoute::GrowthRay | LcJointPortableRoute::RelativePeriod => {
                LcJointPortableScope::Ray
            }
        }
    }

    /// Strength of coverage or exclusion, independent of the proof strategy.
    #[must_use]
    pub const fn assurance(self) -> LcJointPortableAssurance {
        match self {
            Self::WindowOuterFull | Self::GrowthRayOuterFull | Self::RelativePeriodOuterFull => {
                LcJointPortableAssurance::OuterFull
            }
            Self::WindowPhysicalFull
            | Self::GrowthRayPhysicalFull
            | Self::RelativePeriodPhysicalFull => LcJointPortableAssurance::PhysicalFull,
            Self::WindowGap | Self::RelativePeriodRecurringGap => {
                LcJointPortableAssurance::OuterGap
            }
        }
    }

    /// Classify the independent request after its exact claim has passed.
    const fn authenticated(request: LcJointVerdictRequest<'_>) -> Self {
        use LcJointUnionScope::{Outer, Physical};
        use LcJointVerdictRequest::{GrowthRay, RelativePeriod, Window};

        match request {
            Window(_, LcJointWindowClaim::Full(Outer)) => Self::WindowOuterFull,
            Window(_, LcJointWindowClaim::Full(Physical)) => Self::WindowPhysicalFull,
            Window(_, LcJointWindowClaim::Gap(_)) => Self::WindowGap,
            GrowthRay(_, Outer) => Self::GrowthRayOuterFull,
            GrowthRay(_, Physical) => Self::GrowthRayPhysicalFull,
            RelativePeriod(_, LcJointRelativeClaim::Full(Outer)) => Self::RelativePeriodOuterFull,
            RelativePeriod(_, LcJointRelativeClaim::Full(Physical)) => {
                Self::RelativePeriodPhysicalFull
            }
            RelativePeriod(_, LcJointRelativeClaim::RecurringGap(_)) => {
                Self::RelativePeriodRecurringGap
            }
        }
    }
}

/// Checked portable evidence tied to one receiving inventory and original clock.
///
/// A recurring gap implies an infinite eventual physical horizon if the original
/// family is inhabited. Original feasibility remains open.
#[derive(Debug)]
pub struct LcJointPortableVerdict<'a> {
    /// Physical authority retained independently of the transport.
    frame: Coordinate<'a>,
    /// Conclusion authenticated alongside the graph receipt.
    conclusion: LcJointPortableConclusion,
    /// Graph-owned canonical judgment.
    receipt: FutureUnionVerdictReceipt,
}

impl<'a> LcJointPortableVerdict<'a> {
    /// Read the checked claim in constant time without decoding the export.
    #[must_use]
    pub const fn conclusion(&self) -> LcJointPortableConclusion {
        self.conclusion
    }

    /// Authenticated complete inventory.
    #[must_use]
    pub const fn inventory(&self) -> &'a LcJointFiniteUnion {
        self.frame.inventory
    }

    /// Original source including its epoch.
    #[must_use]
    pub const fn source(&self) -> &'a LcSampleTimes {
        &self.inventory().source
    }

    /// Actual elapsed time from the original epoch.
    #[must_use]
    pub const fn coordinate(&self) -> LcHorizonCoordinate {
        LcHorizonCoordinate::ActualTime
    }

    /// Coherent duration difference descriptor.
    #[must_use]
    pub const fn descriptor(&self) -> &Descriptor {
        &self.frame.descriptor
    }

    /// Export the canonical judgment through its original owner.
    ///
    /// # Errors
    /// Refuses foreign or stale evidence and exhausted limits.
    pub fn export(
        &self,
        original: &LcJointOriginal,
        budget: &mut Budget,
    ) -> Result<Vec<u8>, LcJointOriginalError> {
        let mut visited = 0_u64;
        let result = (|| {
            self.inventory().check_owner(original, budget)?;
            visited += 1;
            let bytes = original
                .store()
                .export_lc_future_union_verdict(&self.receipt, budget)?;
            visited += 1;
            Ok(bytes)
        })();
        super::verdict::observe("export union verdict", visited, result.is_ok());
        result
    }
}

impl LcJointFiniteUnion {
    /// Construct a portable judgment from local inventory and ordered evidence.
    ///
    /// # Errors
    /// Refuses foreign owners, invalid claims, missing Lifts and exhausted limits.
    pub fn construct_verdict(
        &self,
        original: &mut LcJointOriginal,
        request: LcJointVerdictRequest<'_>,
        budget: &mut Budget,
    ) -> Result<LcJointPortableVerdict<'_>, LcJointOriginalError> {
        self.publish(original, request, None, budget)
    }

    /// Replay against this receiving inventory and an independent typed request.
    ///
    /// # Errors
    /// Refuses altered bytes, mismatched requests, invalid owners or exhausted limits.
    pub fn replay_verdict(
        &self,
        original: &mut LcJointOriginal,
        request: LcJointVerdictRequest<'_>,
        wire: &[u8],
        budget: &mut Budget,
    ) -> Result<LcJointPortableVerdict<'_>, LcJointOriginalError> {
        self.publish(original, request, Some(wire), budget)
    }

    /// Admit the fixed descriptor backing before entering the publishing transaction.
    fn publish(
        &self,
        original: &mut LcJointOriginal,
        request: LcJointVerdictRequest<'_>,
        candidate: Option<&[u8]>,
        budget: &mut Budget,
    ) -> Result<LcJointPortableVerdict<'_>, LcJointOriginalError> {
        let operation = if candidate.is_some() {
            "replay union verdict"
        } else {
            "construct union verdict"
        };
        let (frame, receipt) = self.verify(
            original,
            operation,
            request.physical(),
            budget,
            None,
            |cas, lifts, ledger| {
                let wrapper_output_bytes =
                    (size_of::<LcJointPortableVerdict<'_>>() as u64).saturating_add(2_048);
                let typed = request.request(lifts);
                match candidate {
                    Some(bytes) => cas.check_lc_future_union_verdict(
                        &self.expected,
                        typed,
                        bytes,
                        wrapper_output_bytes,
                        ledger,
                    ),
                    None => cas.construct_lc_future_union_verdict(
                        &self.receipt,
                        &self.expected,
                        typed,
                        wrapper_output_bytes,
                        ledger,
                    ),
                }
            },
        )?;
        Ok(LcJointPortableVerdict {
            frame,
            receipt,
            conclusion: LcJointPortableConclusion::authenticated(request),
        })
    }
}
