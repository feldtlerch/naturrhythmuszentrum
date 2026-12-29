// SPDX-License-Identifier: AGPL-3.0-only
//! Complete floor-cell images of the supported positive independent LC rectangle.

mod arc;
pub use arc::{LcForwardArc, LcPhaseEndpoint};
mod box_coverage;
mod rectangle;
pub use box_coverage::LcBoxForwardCover;

use super::{AT, LcInput, LcQuantity, LcRelation, LcRelationError, LcValues, LcWitness, storage};
use crate::{Budget, ExactConstant};
pub use nrz_cas::lattice::{
    ForwardArcEndpoint, ForwardCutDisposition, ForwardCutEnd, ForwardCutRelation,
    ForwardEndpointCut, ReciprocalRootEndpoint,
};
use nrz_cas::{
    Rational,
    lattice::{PiForwardCutCover, PiIntervalCover},
    limits::BudgetUsage,
    pi_bounds::{CheckedPiBounds, PiBoundCertificate},
};
use rectangle::Rectangle;
use std::rc::Rc;

/// Structural information is separate from the certainty of its evidence.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LcDeterminacy {
    /// A named continuous physical direction remains unconstrained.
    Underdetermined,
    /// An exact contradiction excludes every original branch.
    Impossible,
    /// The supported observation map determines the projection within declared uncertainty.
    DeterminedFinite,
    /// The observed projection retains a complete infinite discrete alias family.
    DeterminedInfinite,
}

/// Numerical certainty is not inferred from structural determination.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LcCertainty {
    /// Complete coverage, nonemptiness and the stated structural class are established.
    Certified,
    /// A covering result retains unresolved proof obligations.
    Undecided,
}

/// Complete finite candidates for the exact positive rectangle and signed time query.
///
/// Every integer in the inclusive cycle range is retained, without materializing a prefix.
/// The continuous rectangle map attains the interval between the original expressions.
/// A retained outer candidate may still be empty. No live heap input is authenticated.
#[derive(Clone, Debug)]
pub struct LcForwardCover(Rc<ForwardData>);

/// Exact coverage and existence data are shared independently of numerical rendering.
#[derive(Debug)]
struct ForwardData {
    /// Original simultaneous constraints, all checked for this adapter's supported domain.
    relation: LcRelation,
    /// Intersected positive element and phase bounds with a positive admissible energy.
    rectangle: Rectangle,
    /// Original deterministic duration query relative to the same epoch.
    time: LcInput,
    /// CAS-owned complete floor cover and independently checked Machin certificate.
    mathematical: Mathematical,
    /// Before/after checking counters on the caller's cumulative ledger.
    usage: [BudgetUsage; 2],
    /// Conservative new exact ownership, excluding the shared original relation.
    bytes: u64,
}

/// Only nonsquare products need sparse comparisons and proposal evidence.
#[derive(Debug)]
#[expect(
    clippy::large_enum_variant,
    reason = "square queries retain their affine evidence inline and avoid a second allocation"
)]
enum Mathematical {
    /// A rational floor cover with its original signed substitutions.
    Rational {
        /// Exact rational floor evidence.
        cover: PiIntervalCover,
        /// Attained signed extrema with proved simplifications.
        endpoints: [ReciprocalRootEndpoint; 2],
    },
    /// A complete candidate family with sparse exact cut evidence.
    Cuts(Box<PiForwardCutCover>),
}

impl Mathematical {
    /// Retain the rational route even for a loose caller bracket.
    fn check(
        rectangle: &Rectangle,
        times: &[Rational; 2],
        cycles: [Rational; 2],
        bracket: [Rational; 2],
        pi: &PiBoundCertificate,
        max_proposals: u32,
        budget: &mut Budget,
    ) -> Result<Self, LcRelationError> {
        let endpoints = rectangle.lifted(times, budget)?;
        let [first, last] = &endpoints;
        if let (Some(a), Some(b)) = (first.rational(), last.rational())
            && rectangle.product[0].square_root_exact(budget)?.is_some()
            && rectangle.product[1].square_root_exact(budget)?.is_some()
        {
            box_coverage::validate(&rectangle.product, &bracket, budget)?;
            let cover = PiIntervalCover::check([a.clone(), b.clone()], cycles, pi, budget)?;
            return Ok(Self::Rational { cover, endpoints });
        }
        // Division precedes CAS authentication. Reject inadmissible divisors first.
        if bracket
            .iter()
            .any(|root| root.is_negative() || root.is_zero())
        {
            return Err(LcRelationError::Projection);
        }
        let (_, outer) = box_coverage::signed_bounds(&rectangle.phase, times, &bracket, budget)?;
        let cuts = PiForwardCutCover::check(
            endpoints,
            rectangle.product.clone(),
            [bracket.clone(), bracket],
            outer,
            cycles,
            pi,
            max_proposals,
            budget,
        )?;
        Ok(Self::Cuts(Box::new(cuts)))
    }

    /// Count retained endpoint limbs outside the delegated rational cover.
    fn bytes(&self) -> u64 {
        match self {
            Self::Rational { cover, endpoints } => {
                endpoints
                    .iter()
                    .fold(cover.retained_payload_bytes(), |bytes, endpoint| {
                        let (alpha, time, product) = endpoint.parts();
                        bytes
                            .saturating_add(storage::rational(alpha))
                            .saturating_add(storage::rational(time))
                            .saturating_add(storage::rational(product))
                            .saturating_add(endpoint.rational().map_or(0, storage::rational))
                    })
            }
            Self::Cuts(cuts) => cuts.retained_payload_bytes(),
        }
    }
}

impl LcRelation {
    /// Check the complete forward phase image of independent positive element boxes.
    ///
    /// This closed adapter accepts finite rational L/C/initial-phase boxes, optional
    /// positive rational energy boxes, no observations, and signed rational time.
    /// The supplied positive bracket must enclose both extremal product roots.
    /// Proposed first/last floor indices are checked against the derived endpoints;
    /// they are not search bounds. Every intermediate index remains in the answer.
    /// # Errors
    /// Refuses unsupported or empty constraints, unproved endpoint cells, malformed
    /// pi evidence and exhausted caller resources. No omitted-constraint answer is returned.
    pub fn forward_cover(
        &self,
        time: LcInput,
        cycles: [Rational; 2],
        bracket: [Rational; 2],
        pi: &PiBoundCertificate,
        max_proposals: u32,
        budget: &mut Budget,
    ) -> Result<LcForwardCover, LcRelationError> {
        let before = budget.usage();
        let rectangle = Rectangle::check(self, budget)?;
        if time.quantity() != LcQuantity::Time(0) {
            return Err(LcRelationError::Meaning);
        }
        let times = rectangle::bounds(time.interval(), budget)?;
        // Original inputs, intersected rectangle and query remain live through CAS
        // validation. The adapter allowance includes the endpoint and corner records.
        let live = self
            .retained_payload_bytes()
            .saturating_add(rectangle.bytes())
            .saturating_add(time.interval().bytes())
            .saturating_add(4_096);
        let mathematical = budget.with_retained_payload(live, AT, |budget| {
            Mathematical::check(
                &rectangle,
                &times,
                cycles,
                bracket,
                pi,
                max_proposals,
                budget,
            )
        })?;
        self.publish_forward(rectangle, time, mathematical, &before, budget)
    }

    /// Publish only after all simultaneous declarations and the checked family fit.
    fn publish_forward(
        &self,
        rectangle: Rectangle,
        time: LcInput,
        mathematical: Mathematical,
        before: &BudgetUsage,
        budget: &Budget,
    ) -> Result<LcForwardCover, LcRelationError> {
        let mut bytes = rectangle.bytes().saturating_add(time.interval().bytes());
        bytes = bytes
            .saturating_add(mathematical.bytes())
            .saturating_add(4_096);
        storage::retained(bytes.saturating_add(self.retained_payload_bytes()), budget)?;
        Ok(LcForwardCover(Rc::new(ForwardData {
            relation: self.clone(),
            rectangle,
            time,
            mathematical,
            usage: [*before, budget.usage()],
            bytes,
        })))
    }
}

impl LcForwardCover {
    /// Exact immutable question identity, including query and branch cover.
    #[must_use]
    pub fn shares_allocation(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }

    /// Complete original relation; no constraint has been silently dropped.
    #[must_use]
    pub fn relation(&self) -> &LcRelation {
        &self.0.relation
    }

    /// Original time support, relative to the retained relation's epoch.
    #[must_use]
    pub fn time(&self) -> &LcInput {
        &self.0.time
    }

    /// Signed endpoint substitutions. The rectangle attains every intermediate phase.
    #[must_use]
    pub fn lifted(&self) -> &[ReciprocalRootEndpoint; 2] {
        match &self.0.mathematical {
            Mathematical::Rational { endpoints, .. } => endpoints,
            Mathematical::Cuts(cuts) => cuts.endpoints(),
        }
    }

    /// Rational outer evidence can exceed the tight candidate range. For product
    /// in `[4, 5]`, zero phase, time `[-10, 10]` and bracket `[1, 3]`, these
    /// bounds are `[-10, 10]`. Use `lifted()` for the attained endpoints.
    #[must_use]
    pub fn outer_lifted(&self) -> &[Rational; 2] {
        match &self.0.mathematical {
            Mathematical::Rational { cover, .. } => cover.interval(),
            Mathematical::Cuts(cuts) => cuts.outer_lifted(),
        }
    }

    /// Sparse face comparisons, including any unresolved frontier.
    #[must_use]
    pub fn cuts(&self) -> &[ForwardEndpointCut] {
        match &self.0.mathematical {
            Mathematical::Rational { .. } => &[],
            Mathematical::Cuts(cuts) => cuts.cuts(),
        }
    }

    /// Whether numerical allocation must allow for boxed reciprocal-root evidence.
    #[must_use]
    pub fn uses_root_cuts(&self) -> bool {
        matches!(self.0.mathematical, Mathematical::Cuts(_))
    }

    /// Inclusive first/last indices of the complete integer family.
    #[must_use]
    pub fn cycles(&self) -> &[Rational; 2] {
        match &self.0.mathematical {
            Mathematical::Rational { cover, .. } => cover.indices(),
            Mathematical::Cuts(cuts) => cuts.candidate_cycles(),
        }
    }

    /// Structural determination of this phase projection within the supplied uncertainty.
    #[must_use]
    pub const fn determinacy(&self) -> LcDeterminacy {
        LcDeterminacy::DeterminedFinite
    }

    /// Exact covering and continuous-image existence are both checked for this restricted domain.
    #[must_use]
    pub fn certainty(&self) -> LcCertainty {
        match &self.0.mathematical {
            Mathematical::Cuts(cuts) if !cuts.all_cuts_resolved() => LcCertainty::Undecided,
            _ => LcCertainty::Certified,
        }
    }

    /// Exact pi evidence retained with the floor-cell cover.
    #[must_use]
    pub fn pi_bounds(&self) -> &CheckedPiBounds {
        match &self.0.mathematical {
            Mathematical::Rational { cover, .. } => cover.pi_bounds(),
            Mathematical::Cuts(cuts) => cuts.pi_bounds(),
        }
    }

    /// Materialize one candidate after checking membership in the complete index range.
    /// # Errors
    /// Refuses nonintegers, out-of-range indices or exhausted caller resources.
    pub fn arc(
        &self,
        index: Rational,
        budget: &mut Budget,
    ) -> Result<LcForwardArc, LcRelationError> {
        Ok(match &self.0.mathematical {
            Mathematical::Rational { cover, .. } => LcForwardArc::affine(cover.arc(index, budget)?),
            Mathematical::Cuts(cuts) => LcForwardArc::cut(cuts.arc(index, budget)?),
        })
    }

    /// Recheck replacement evidence while retaining the complete original candidate range.
    /// # Errors
    /// Malformed evidence and exhausted resources leave this owner available.
    pub fn refine(
        &self,
        bracket: [Rational; 2],
        pi: &PiBoundCertificate,
        max_proposals: u32,
        budget: &mut Budget,
    ) -> Result<Self, LcRelationError> {
        let before = budget.usage();
        let data = &self.0;
        budget.with_retained_payload(data.bytes, AT, |budget| match &data.mathematical {
            Mathematical::Rational { .. } => data.relation.forward_cover(
                data.time.clone(),
                self.cycles().clone(),
                bracket,
                pi,
                max_proposals,
                budget,
            ),
            Mathematical::Cuts(cuts) => {
                let next = cuts.refine([bracket.clone(), bracket], pi, max_proposals, budget)?;
                data.relation.publish_forward(
                    data.rectangle.clone(),
                    data.time.clone(),
                    Mathematical::Cuts(Box::new(next)),
                    &before,
                    budget,
                )
            }
        })
    }

    /// Check an exact parameter instance of the retained positive rectangle map.
    ///
    /// For `P=1/a²` choose `L=max(L_min,P/C_max)`, `C=P/L` and amplitudes from the
    /// retained positive energy. The resulting tuple is checked against all original inputs.
    /// # Errors
    /// Refuses parameters outside the original rectangle or unsupported exact arithmetic.
    pub fn witness(
        &self,
        rate: Rational,
        phase: Rational,
        budget: &mut Budget,
    ) -> Result<LcWitness, LcRelationError> {
        let values = self.0.rectangle.values(rate, phase, budget)?;
        self.0.relation.check_witness(values, budget)
    }

    /// Original exact checking snapshots, independent of later numerical lowering.
    #[must_use]
    pub fn usage(&self) -> [BudgetUsage; 2] {
        self.0.usage
    }

    /// Conservative new exact metadata ownership.
    #[must_use]
    pub fn retained_payload_bytes(&self) -> u64 {
        self.0.bytes
    }
}
