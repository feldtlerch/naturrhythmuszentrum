// SPDX-License-Identifier: AGPL-3.0-only
//! Sealed preparation of one checked plain-timing branch bridge.

use super::{LcJointOriginal, LcJointOriginalError, LcJointOriginalRequest, storage};
use crate::Budget;
use nrz_cas::domain::{AmbientDomain, HeaderDraft, RegionDraft, RegionExpr};
use nrz_cas::enclosure::{
    BridgeFrame, BridgePath, BridgeProposal, CheckedFutureRay, ProducedBridge,
    StagedBridgeProofProposal, StagedBridgeProposal, UnionBridgeClaim, UnionBridgeCoordinates,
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
    /// Exact selected turns retained for proof-request comparison.
    branch_turns: Vec<i64>,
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

/// Store-qualified checked proof for one selected branch direction.
#[derive(Debug)]
pub struct LcJointProvedBranchBridge {
    /// The constructed direction proof.
    produced: ProducedBridge,
    /// The checked child ray.
    child: CheckedFutureRay,
    /// The retained bridge claim.
    claim: UnionBridgeClaim,
    /// The selected branch identifier.
    branch_id: u32,
    /// The proved direction.
    direction: LcJointBridgeDirection,
    /// The receiving question context.
    context: Handle,
    /// The physical source allocation.
    source: super::LcSampleTimes,
}

impl LcJointProvedBranchBridge {
    /// Checked direction judgment and canonical bridge evidence.
    #[must_use]
    pub const fn produced(&self) -> &ProducedBridge {
        &self.produced
    }
    /// Retained future child of this proved bridge.
    #[must_use]
    pub const fn child(&self) -> &CheckedFutureRay {
        &self.child
    }
    /// Exact proved branch claim.
    #[must_use]
    pub const fn claim(&self) -> &UnionBridgeClaim {
        &self.claim
    }
    /// Selected branch identity.
    #[must_use]
    pub const fn branch_id(&self) -> u32 {
        self.branch_id
    }
    /// Proved direction.
    #[must_use]
    pub const fn direction(&self) -> LcJointBridgeDirection {
        self.direction
    }

    /// Check the retained physical and receiving-store owner.
    ///
    /// # Errors
    /// Refuses a foreign physical allocation or graph store.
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
    /// Prove one prepared branch direction against the retained original.
    ///
    /// # Errors
    /// Refuses changed physical identity, mismatched child evidence or failed proof.
    #[expect(
        clippy::too_many_lines,
        reason = "Keep proof preparation and accounting in one scope."
    )]
    pub fn prove_branch_bridge(
        &mut self,
        prepared: &LcJointBranchBridge,
        request: &LcJointBranchBridgeRequest<'_>,
        budget: &mut Budget,
    ) -> Result<LcJointProvedBranchBridge, LcJointOriginalError> {
        budget.work(1, AT)?;
        let n = request.branch_turns.len() as u64;
        let sources = self.timing.source_order.len() as u64;
        let records = n
            .saturating_mul(2)
            .saturating_add(sources)
            .saturating_add(5);
        let visits = records.saturating_mul(2);
        let copied = storage::literal_bytes(&self.timing, &self.reference)
            .saturating_add(n.saturating_mul(8));
        let allocations = n.saturating_add(6);
        let edges = records.saturating_mul(2);
        budget.work(
            records
                .saturating_add(visits)
                .saturating_add(copied)
                .saturating_add(allocations.saturating_mul(2))
                .saturating_add(edges.saturating_mul(2)),
            AT,
        )?;
        let output_bytes = records
            .saturating_mul(256)
            .saturating_add(sources.saturating_mul(256))
            .saturating_add(4096);
        let staged_bytes = output_bytes.saturating_add(copied.saturating_mul(4));
        budget.check(BudgetKind::StagedPayloadBytes, staged_bytes, AT)?;
        budget.check(BudgetKind::OutputBytes, output_bytes, AT)?;
        prepared.check_owner(self, budget)?;
        self.check_expected(request.original, budget)?;
        if prepared.branch_id != request.branch_id
            || prepared.branch_turns != request.branch_turns
            || prepared.direction != request.direction
            || prepared.claim.direction
                != match request.direction {
                    LcJointBridgeDirection::Forward => 0,
                    LcJointBridgeDirection::Lifting => 1,
                }
            || request.branch_turns.len() != self.timing.observations.len()
            || request
                .branch_turns
                .iter()
                .zip(&self.timing.observations)
                .any(|(&turn, row)| turn < row.lift_domain[0] || turn > row.lift_domain[1])
        {
            return Err(LcJointOriginalError::Mismatch);
        }
        budget.with_retained_payload(staged_bytes, AT, |budget| {
            let mut timing = self.timing.clone();
            for (row, &turn) in timing.observations.iter_mut().zip(request.branch_turns) {
                row.lift = turn;
                row.lift_domain = [turn, turn];
            }
            let receipt = self.cas.construct_lc_affine_timing(&timing, budget)?;
            budget.with_retained_payload(receipt.retained_payload_bytes(), AT, |budget| {
                let certificate = receipt.certificate(&self.cas, budget)?;
                let expected = FutureRayRequest {
                    form: FutureRayForm::Plain,
                    reference: self.reference.clone(),
                    safe_reference: PiAffine::rational(self.reference.clone()),
                    narrowed: false,
                    epoch: self.timing.epoch.clone(),
                    branches: vec![FutureRayBranch {
                        id: u64::from(request.branch_id),
                        shift: 0,
                        source: FutureRaySource::Timing(timing, certificate),
                    }],
                };
                let root = if request.direction == LcJointBridgeDirection::Forward {
                    Vec::new()
                } else {
                    let mut source = vec![self.question.constraints[0].clone()];
                    for pair in prepared.frame.child_occurrences() {
                        source.extend(pair.iter().cloned());
                    }
                    source.push(
                        prepared
                            .frame
                            .child_targets()
                            .first()
                            .ok_or(LcJointOriginalError::Unsupported)?
                            .clone(),
                    );
                    prepared
                        .frame
                        .root_targets()
                        .iter()
                        .map(|target| {
                            let fixed = matches!(
                                self.cas.expression(target, budget)?.0,
                                Operator::Predicate(PredicateKind::IntegerRange)
                            );
                            let source = if fixed {
                                0
                            } else {
                                source
                                    .iter()
                                    .position(|item| item == target)
                                    .map(position)
                                    .transpose()?
                                    .ok_or(LcJointOriginalError::Unsupported)?
                            };
                            Ok(BridgePath {
                                source,
                                links: Vec::new(),
                            })
                        })
                        .collect::<Result<Vec<_>, LcJointOriginalError>>()?
                };
                let produced = self.cas.construct_staged_lc_future_union_bridge(
                    StagedBridgeProofProposal {
                        bridge: BridgeProposal {
                            question: &self.question,
                            sources: &expected,
                            child: &prepared.child,
                            claim: &prepared.claim,
                            local: &[],
                            root: &[],
                        },
                        root,
                        frame: &prepared.frame,
                        scales: &[],
                        wrapper_output_bytes: output_bytes,
                    },
                    budget,
                )?;
                Ok(LcJointProvedBranchBridge {
                    produced,
                    child: prepared.child.clone(),
                    claim: prepared.claim.clone(),
                    branch_id: prepared.branch_id,
                    direction: prepared.direction,
                    context: self.question.context.clone(),
                    source: self.source.clone(),
                })
            })
        })
    }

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
            let branch_turns = request.branch_turns.to_vec();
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
                        restrictions: Vec::new(),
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
                    branch_turns,
                    direction: request.direction,
                    context: self.question.context.clone(),
                    source: self.source.clone(),
                })
            })
        })
    }
}
