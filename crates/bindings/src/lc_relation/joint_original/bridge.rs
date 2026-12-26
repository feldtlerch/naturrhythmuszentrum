// SPDX-License-Identifier: AGPL-3.0-only
//! Sealed preparation of one checked plain-timing branch bridge.

use super::{LcJointOriginal, LcJointOriginalError, LcJointOriginalRequest, storage};
use crate::Budget;
use nrz_cas::domain::{AmbientDomain, HeaderDraft, RegionDraft, RegionExpr};
use nrz_cas::enclosure::{
    BridgeFrame, CheckedFutureRay, StagedBridgeProposal, UnionBridgeClaim, UnionBridgeCoordinates,
    UnionBridgeObservation,
    lc_affine_fibre::PiAffine,
    lc_future_ray::{FutureRayBranch, FutureRayForm, FutureRayRequest, FutureRaySource},
};
use nrz_cas::limits::BudgetKind;
use nrz_cas::syntax::{
    AtomicSort, Branch, Declaration, Draft, Environment, ExpressionDraft, Field, Operator,
    PredicateKind, Sort,
};
use nrz_cas::{Handle, Location, Rational, Reference};

/// Resource site for branch preparation.
const AT: Location = Location::new("LC joint branch bridge");

/// Requested direction of a later original-to-child bridge proof.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LcJointBridgeDirection {
    /// Request the proof that every original branch tuple maps into the child.
    Forward,
    /// Request the proof that child tuples restore the original source constraints.
    Lifting,
}

/// One selected plain-timing branch under an unchanged physical original.
#[derive(Debug)]
pub struct LcJointBranchBridgeRequest<'a> {
    /// Complete current original correspondence.
    pub original: &'a LcJointOriginalRequest<'a>,
    /// One selected turn per original observation.
    pub branch_turns: &'a [i64],
    /// Stable branch identity.
    pub branch_id: u32,
    /// Requested bridge direction.
    pub direction: LcJointBridgeDirection,
}

/// Store-qualified checked child and its independently derived bridge frame.
#[derive(Debug)]
pub struct LcJointBranchBridge {
    /// Store-qualified checked child.
    child: CheckedFutureRay,
    /// Derived bridge claim.
    claim: UnionBridgeClaim,
    /// Checker-derived bridge frame.
    frame: BridgeFrame,
    /// Stable branch identity.
    branch_id: u32,
    /// Requested direction, not yet proved.
    direction: LcJointBridgeDirection,
    /// Original receiving context identity.
    context: Handle,
    /// Retained physical allocation identity.
    source: super::LcSampleTimes,
}

impl LcJointBranchBridge {
    /// The checked child in the owner's receiving store.
    #[must_use]
    pub const fn child(&self) -> &CheckedFutureRay {
        &self.child
    }
    /// The derived bridge claim; its direction is not proved.
    #[must_use]
    pub const fn claim(&self) -> &UnionBridgeClaim {
        &self.claim
    }
    /// The checker-derived graph frame.
    #[must_use]
    pub const fn frame(&self) -> &BridgeFrame {
        &self.frame
    }
    /// The selected branch identity.
    #[must_use]
    pub const fn branch_id(&self) -> u32 {
        self.branch_id
    }
    /// The requested direction, not yet proved.
    #[must_use]
    pub const fn direction(&self) -> LcJointBridgeDirection {
        self.direction
    }

    /// Recheck that this sealed result belongs to the retained original store.
    ///
    /// # Errors
    /// Refuses another physical owner or a changed graph question.
    pub fn check_owner(
        &self,
        original: &LcJointOriginal,
        budget: &mut Budget,
    ) -> Result<(), LcJointOriginalError> {
        budget.work(1, AT)?;
        if !self.source.shares_allocation(&original.source)
            || self.context != original.question.context
        {
            return Err(LcJointOriginalError::Mismatch);
        }
        original.check_graph(original.store(), original.question(), budget)
    }
}

/// Closed Real value sort.
const fn real() -> Sort {
    Sort::Value(AtomicSort::Scalar(Field::Real))
}
/// Closed Integer value sort.
const fn integer() -> Sort {
    Sort::Value(AtomicSort::Integer)
}
/// Closed Boolean value sort.
const fn boolean() -> Sort {
    Sort::Value(AtomicSort::Boolean)
}

/// One child-before-parent expression draft.
const fn expression(operator: Operator, sort: Sort, operands: Vec<Reference>) -> Draft {
    Draft::Expression(ExpressionDraft {
        space: None,
        operator,
        sort,
        header: Reference::Local(0),
        scope: Vec::new(),
        binding: None,
        operands,
    })
}

/// Convert one bounded position to the CAS graph index width.
fn position(value: usize) -> Result<u32, LcJointOriginalError> {
    u32::try_from(value).map_err(|_| LcJointOriginalError::Unsupported)
}

impl LcJointOriginal {
    /// Prepare one checked plain-timing child and its original branch frame.
    ///
    /// # Errors
    /// Refuses changed originals, invalid turns, unsupported rays or resource limits.
    #[expect(
        clippy::too_many_lines,
        reason = "the staged branch must retain its ordered maps"
    )]
    pub fn prepare_branch_bridge(
        &mut self,
        request: &LcJointBranchBridgeRequest<'_>,
        budget: &mut Budget,
    ) -> Result<LcJointBranchBridge, LcJointOriginalError> {
        budget.work(1, AT)?;
        let n = request.branch_turns.len() as u64;
        let sources = self.timing.source_order.len() as u64;
        let records = n.saturating_mul(2).saturating_add(5);
        let visits = n.saturating_mul(4).saturating_add(sources);
        let copied = storage::literal_bytes(&self.timing, &self.reference)
            .saturating_add(n.saturating_mul(8));
        let allocations = n.saturating_mul(3).saturating_add(5);
        let edges = n.saturating_mul(2).saturating_add(sources);
        let work = records
            .saturating_add(visits)
            .saturating_add(copied)
            .saturating_add(allocations.saturating_mul(2))
            .saturating_add(edges.saturating_mul(2));
        budget.work(work, AT)?;
        let output_bytes = records
            .saturating_mul(256)
            .saturating_add(sources.saturating_mul(256))
            .saturating_add(4096);
        let staged_bytes = output_bytes.saturating_add(copied.saturating_mul(4));
        budget.check(BudgetKind::StagedPayloadBytes, staged_bytes, AT)?;
        budget.check(BudgetKind::OutputBytes, output_bytes, AT)?;
        self.check_expected(request.original, budget)?;
        if request.branch_turns.len() != self.timing.observations.len()
            || request
                .branch_turns
                .iter()
                .zip(&self.timing.observations)
                .any(|(&turn, row)| turn < row.lift_domain[0] || turn > row.lift_domain[1])
        {
            return Err(LcJointOriginalError::Mismatch);
        }
        budget.with_retained_payload(staged_bytes, AT, |budget| {
            let mut branch_timing = self.timing.clone();
            for (row, &turn) in branch_timing
                .observations
                .iter_mut()
                .zip(request.branch_turns)
            {
                row.lift = turn;
                row.lift_domain = [turn, turn];
            }
            let cas = &mut self.cas;
            let receipt = cas.construct_lc_affine_timing(&branch_timing, budget)?;
            budget.with_retained_payload(receipt.retained_payload_bytes(), AT, |budget| {
                let certificate = receipt.certificate(cas, budget)?;
                let sources = FutureRayRequest {
                    form: FutureRayForm::Plain,
                    reference: self.reference.clone(),
                    safe_reference: PiAffine::rational(self.reference.clone()),
                    narrowed: false,
                    epoch: self.timing.epoch.clone(),
                    branches: vec![FutureRayBranch {
                        id: u64::from(request.branch_id),
                        shift: 0,
                        source: FutureRaySource::Timing(branch_timing, certificate),
                    }],
                };
                let ray = cas.construct_lc_future_ray(&sources, budget)?;
                let mut names = vec![("a".to_owned(), real()), ("alpha".to_owned(), real())];
                for i in 0..request.branch_turns.len() {
                    names.push((format!("t_{i}"), real()));
                    names.push((format!("k_{i}"), integer()));
                }
                names.push(("r".to_owned(), real()));
                let declarations = names
                    .into_iter()
                    .map(|(key, sort)| Declaration {
                        display_name: key.clone(),
                        key,
                        sort,
                    })
                    .collect();
                let mut drafts = vec![Draft::Header(HeaderDraft::Core(Environment {
                    field: Field::Real,
                    branch: Branch::StrictReal,
                    declarations,
                }))];
                drafts.push(expression(
                    Operator::Free("r".to_owned()),
                    real(),
                    Vec::new(),
                ));
                drafts.push(Draft::Region(RegionDraft {
                    header: Reference::Local(0),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::Ambient,
                }));
                let future_time_draft = 1;
                let mut domain = 2_u32;
                for i in 0..request.branch_turns.len() {
                    let range =
                        self.question.constraints[1 + 2 * self.occurrences.len() + i].clone();
                    let next = u32::try_from(drafts.len())
                        .map_err(|_| LcJointOriginalError::Unsupported)?;
                    drafts.push(Draft::Region(RegionDraft {
                        header: Reference::Local(0),
                        scope: Vec::new(),
                        ambient: AmbientDomain::Assignments,
                        expression: RegionExpr::GuardTrue {
                            base: Reference::Local(domain),
                            predicate: Reference::Existing(range),
                        },
                    }));
                    domain = next;
                }
                for (i, &turn) in request.branch_turns.iter().enumerate() {
                    let literal = u32::try_from(drafts.len())
                        .map_err(|_| LcJointOriginalError::Unsupported)?;
                    drafts.push(expression(
                        Operator::Rational(Rational::from_ratio(turn, 1, budget)?),
                        integer(),
                        Vec::new(),
                    ));
                    let equal = u32::try_from(drafts.len())
                        .map_err(|_| LcJointOriginalError::Unsupported)?;
                    drafts.push(expression(
                        Operator::Predicate(PredicateKind::Equal),
                        boolean(),
                        vec![
                            Reference::Existing(self.question.variables[3 + 2 * i].clone()),
                            Reference::Local(literal),
                        ],
                    ));
                    let next = u32::try_from(drafts.len())
                        .map_err(|_| LcJointOriginalError::Unsupported)?;
                    drafts.push(Draft::Region(RegionDraft {
                        header: Reference::Local(0),
                        scope: Vec::new(),
                        ambient: AmbientDomain::Assignments,
                        expression: RegionExpr::GuardTrue {
                            base: Reference::Local(domain),
                            predicate: Reference::Local(equal),
                        },
                    }));
                    domain = next;
                }
                let coordinates = UnionBridgeCoordinates {
                    rate: self.question.variables[0].clone(),
                    initial: self.question.variables[1].clone(),
                    clock: None,
                    offset: None,
                    observations: (0..request.branch_turns.len())
                        .map(|i| UnionBridgeObservation {
                            time: Some(self.question.variables[2 + 2 * i].clone()),
                            error: None,
                            turn: self.question.variables[3 + 2 * i].clone(),
                        })
                        .collect(),
                };
                let mut occurrences: Vec<[u32; 2]> = self
                    .occurrences
                    .iter()
                    .map(|item| Ok([position(item.lower)?, position(item.upper)?]))
                    .collect::<Result<_, LcJointOriginalError>>()?;
                let leaf_guards = (0..request.branch_turns.len())
                    .map(|i| {
                        occurrences.push([u32::MAX, position(1 + 2 * self.occurrences.len() + i)?]);
                        Ok([
                            position(self.occurrences.len() + i)?,
                            position(request.branch_turns.len() - 1 - i)?,
                        ])
                    })
                    .collect::<Result<Vec<_>, LcJointOriginalError>>()?;
                let role_count = position(self.question.variables.len())?;
                let (child, claim, frame) = cas.prepare_staged_lc_future_union_bridge(
                    StagedBridgeProposal {
                        question: &self.question,
                        sources: &sources,
                        ray,
                        drafts: &drafts,
                        cell_draft: domain as usize,
                        future_time_draft,
                        coordinates,
                        roles: (0..role_count).collect(),
                        occurrences,
                        leaf_guards,
                        branch: [0, 0],
                        start: PiAffine::rational(self.reference.clone()),
                        direction: match request.direction {
                            LcJointBridgeDirection::Forward => 0,
                            LcJointBridgeDirection::Lifting => 1,
                        },
                        wrapper_output_bytes: output_bytes,
                    },
                    budget,
                )?;
                Ok(LcJointBranchBridge {
                    child,
                    claim,
                    frame,
                    branch_id: request.branch_id,
                    direction: request.direction,
                    context: self.question.context.clone(),
                    source: self.source.clone(),
                })
            })
        })
    }
}
