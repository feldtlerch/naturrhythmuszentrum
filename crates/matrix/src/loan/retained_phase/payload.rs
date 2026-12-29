// SPDX-License-Identifier: AGPL-3.0-only
//! Typed phase records remain beside the shared masked-member law attachment.

use nrz_scalar::{Enclosure, Scalar};

use super::{PreparedPhaseOperation, application::PhaseRowRequest};

/// First reason a required original phase row could not publish.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::loan) enum PhaseRefusalCause {
    /// A source enclosure may contain the phase origin.
    PossibleOrigin,
    /// The original chart or a row guard did not resolve.
    UnresolvedRow,
    /// A live source refused its frozen numerical envelope.
    UnsupportedInput,
    /// The arithmetic revision no longer matches the preparation.
    Environment,
    /// A finite outward arithmetic stage refused.
    Arithmetic,
    /// The row exceeded its frozen error target.
    Target,
    /// A retained pi import or fixed stage budget refused.
    Resource,
    /// A guarded native row refused its numerical enclosure.
    Numerical,
}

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
    Refused {
        /// First component whose required row refused.
        component: usize,
        /// Original chart row ordinal of that refusal.
        row: usize,
        /// First specific numerical or guard failure.
        cause: PhaseRefusalCause,
    },
    /// Every required row was completed.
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
    Refused,
    /// The original row has four checked endpoint/error values.
    Complete,
}

/// Bundle-grouped typed phase application and its retained historical pins.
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
    pub(in crate::loan) dependencies: Vec<[super::application::PhasePublishedDependency; 2]>,
    /// Positive component count retained for original alternative indexing.
    pub(in crate::loan) components: usize,
    /// Original chart row stride, including inactive trailing slots.
    pub(in crate::loan) max_rows: usize,
    /// Required maximum outward error for each row.
    pub(in crate::loan) epsilon: P,
}

/// Core-grouped scratch for four guarded corners and two source maps.
#[derive(Debug)]
pub(in crate::loan) struct PhaseScratch<P: Scalar> {
    /// Reused source-map and closure-corner slots.
    pub(in crate::loan) values: Vec<Enclosure<P>>,
}
