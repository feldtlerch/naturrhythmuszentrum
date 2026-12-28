// SPDX-License-Identifier: AGPL-3.0-only
//! Typed phase records remain beside the shared masked-member law attachment.

use nrz_scalar::{Enclosure, Scalar};

use super::{PreparedPhaseOperation, application::PhaseRowRequest};

/// One parent cell's terminal numerical outcome.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::loan) enum PhaseCellOutcome {
    /// The original parent was not requested.
    NotRequested,
    /// Admission reserved the cell but native evaluation has not run.
    Pending,
    /// A required historical numerical source is not filled.
    MissingInput,
    /// The parent failed a required source or row.
    #[expect(
        dead_code,
        reason = "terminal row refusal is installed by phase evaluation"
    )]
    Refused,
    /// Every required row was completed.
    #[expect(
        dead_code,
        reason = "terminal completion is installed by phase evaluation"
    )]
    Complete,
}

/// One original alternative slot's numerical status.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::loan) enum PhaseRowStatus {
    /// The slot is not a member of the original chart cover.
    Inactive,
    /// The original row is reserved but has no native result.
    Pending,
    /// The original row refused native evaluation.
    #[expect(
        dead_code,
        reason = "terminal row refusal is installed by phase evaluation"
    )]
    Refused,
    /// The original row has four checked endpoint/error values.
    #[expect(
        dead_code,
        reason = "terminal completion is installed by phase evaluation"
    )]
    Complete,
}

/// Bundle-grouped typed phase application and its retained historical pins.
#[expect(
    dead_code,
    reason = "the retained rows are consumed by the phase traversal"
)]
#[derive(Debug)]
pub(in crate::loan) struct PhaseRetained<P: Scalar> {
    /// Exact use and consumer angle correspondence.
    pub(in crate::loan) operation: PreparedPhaseOperation,
    /// Original parent/component/chart map, including inactive holes.
    pub(in crate::loan) rows: Vec<Option<PhaseRowRequest<P>>>,
    /// Parent outcomes are committed only after all required rows agree.
    pub(in crate::loan) outcomes: Vec<PhaseCellOutcome>,
    /// One status per reserved alternative slot.
    pub(in crate::loan) status: Vec<PhaseRowStatus>,
    /// Ordered direct dependencies retained beside their historical uses.
    pub(in crate::loan) dependencies: [super::application::PhasePublishedDependency; 2],
    /// Required maximum outward error for each row.
    pub(in crate::loan) epsilon: P,
}

/// Core-grouped scratch for four guarded corners and two source maps.
#[expect(
    dead_code,
    reason = "the reserved scratch is consumed by the phase traversal"
)]
#[derive(Debug)]
pub(in crate::loan) struct PhaseScratch<P: Scalar> {
    /// Reused source-map and closure-corner slots.
    pub(in crate::loan) values: Vec<Enclosure<P>>,
}
