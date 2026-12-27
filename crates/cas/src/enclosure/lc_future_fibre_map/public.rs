// SPDX-License-Identifier: AGPL-3.0-only
//! Owned public proposals for checked original-to-child bridge evidence.

use super::{
    AT, Coordinates, ExpectedAttachment, InitialRestriction, LeafGuardRef, ObservationCoordinates,
    direction, invalid, linear_order, steps, wire,
};
use crate::budget::{Budget, BudgetKind};
use crate::enclosure::lc_affine_fibre::PiAffine;
use crate::enclosure::lc_future_ray::{FutureRayReceipt, FutureRayRequest};
use crate::enclosure::lc_joint::Question;
use crate::graph::CheckedFutureRay;
use crate::graph::Draft;
use crate::pi_bounds::PiBoundCertificate;
use crate::proof_model::VerifiedWitness;
use crate::wire_build::UnionBridgeClaim;
use crate::wire_build::UnionBridgeCoordinates;
use crate::wire_build::UnionInitialRestriction;
use crate::{Cas, Fault, Handle, Rational};

/// One exact guard combination for a closed order implication.
#[derive(Clone, Debug)]
pub struct BridgePremise {
    /// Source predicate occurrence.
    pub predicate: Handle,
    /// Guard ordinal on the implication domain.
    pub ordinal: u32,
    /// Nonnegative exact multiplier.
    pub multiplier: Rational,
    /// Checked scaling authority when the rate multiplies this guard.
    pub scaled: Option<(Handle, VerifiedWitness)>,
}

/// One selected Integer turn on a checked true face.
#[derive(Clone, Debug)]
pub struct BridgeTurn {
    /// Original turn coordinate.
    pub coordinate: Handle,
    /// Exact selected value.
    pub literal: Rational,
    /// Checked equality occurrence.
    pub equality: Handle,
    /// Guard ordinal.
    pub ordinal: u32,
}

/// Bounded closed order proposal.
#[derive(Clone, Debug)]
pub struct BridgeLinearOrder {
    /// Physical rate.
    pub rate: Handle,
    /// Complete original frame.
    pub coordinates: Vec<Handle>,
    /// Optional selected turn.
    pub turn: Option<BridgeTurn>,
    /// Exact guard premises.
    pub premises: Vec<BridgePremise>,
    /// Optional checked mathematical pi bounds.
    pub pi: Option<PiBoundCertificate>,
}

/// Closed bridge step vocabulary admitted by this producer.
#[derive(Clone, Debug)]
pub enum BridgeStep {
    /// The same predicate occurrence.
    SameOccurrence,
    /// Checked region inclusion.
    RegionMeet(VerifiedWitness),
    /// Checked operand equality.
    EqualityTransport(VerifiedWitness),
    /// Strict comparison weakened to inclusive comparison.
    StrictWeakening,
    /// Checked positive multiplication.
    PositiveScale(Handle, VerifiedWitness),
    /// Checked positive division.
    PositiveDivide(Handle, VerifiedWitness),
    /// Checked common translation.
    CommonTranslation(VerifiedWitness),
    /// Integer value proved by an exact-domain fact.
    FixedFact(Handle, Rational, VerifiedWitness),
    /// Exact nonnegative guard combination.
    LinearOrder(Box<BridgeLinearOrder>),
    /// A path form outside this producer vocabulary.
    Unsupported,
}

/// One exact implication and its checked step.
#[derive(Clone, Debug)]
pub struct BridgeLink {
    /// Source predicate.
    pub source: Handle,
    /// Target predicate.
    pub target: Handle,
    /// Whole guarded domain.
    pub domain: Handle,
    /// Closed implication step.
    pub step: BridgeStep,
}

/// Ordered path from one source occurrence.
#[derive(Clone, Debug)]
pub struct BridgePath {
    /// Source occurrence position.
    pub source: u32,
    /// Ordered closed implications.
    pub links: Vec<BridgeLink>,
}

/// Typed original-to-child bridge proposal.
#[derive(Clone, Copy, Debug)]
pub struct BridgeProposal<'a> {
    /// Independently supplied original graph question.
    pub question: &'a Question,
    /// Complete original source and time scope.
    pub sources: &'a FutureRayRequest,
    /// Graph-owned checked child.
    pub child: &'a CheckedFutureRay,
    /// Complete expected claim, including the direction tag.
    pub claim: &'a UnionBridgeClaim,
    /// Ordered local paths.
    pub local: &'a [BridgePath],
    /// Ordered original-root paths.
    pub root: &'a [BridgePath],
}

/// Typed staging of one original branch bridge, without a caller callback.
#[derive(Debug)]
pub struct StagedBridgeProposal<'a> {
    /// Independently authenticated original question.
    pub question: &'a Question,
    /// Complete child source request.
    pub sources: &'a FutureRayRequest,
    /// Checked but not yet graph-retained ray.
    pub ray: FutureRayReceipt,
    /// Ordered branch syntax batch.
    pub drafts: &'a [Draft],
    /// Final branch cell draft position.
    pub cell_draft: usize,
    /// Future coordinate draft position.
    pub future_time_draft: usize,
    /// Original source coordinate roles.
    pub coordinates: UnionBridgeCoordinates,
    /// Ordered role positions.
    pub roles: Vec<u32>,
    /// Ordered declaration and turn occurrences.
    pub occurrences: Vec<[u32; 2]>,
    /// Selected turn guards.
    pub leaf_guards: Vec<[u32; 2]>,
    /// Ordered initial-interval restrictions.
    pub restrictions: Vec<UnionInitialRestriction>,
    /// Original and child branch positions.
    pub branch: [u32; 2],
    /// Exact requested start.
    pub start: PiAffine,
    /// Requested bridge direction tag; only 0 and 1 are admitted.
    pub direction: u8,
    /// Retained wrapper bytes included in the atomic output check.
    pub wrapper_output_bytes: u64,
}

/// One staged positive-rate scaling premise in a root bridge path.
#[derive(Clone, Debug)]
pub struct StagedBridgeScale {
    /// Root path containing the time-bound premise.
    pub path: usize,
    /// Link containing the time-bound premise.
    pub link: usize,
    /// Premise to receive the scaled predicate and positive-rate witness.
    pub premise: usize,
    /// Original time-bound comparison.
    pub time_bound: Handle,
    /// Original positive-rate coordinate.
    pub rate: Handle,
}

/// Callback-free staged proof proposal for one checked branch direction.
#[derive(Clone, Debug)]
pub struct StagedBridgeProofProposal<'a> {
    /// Fully retained original, child and claim.
    pub bridge: BridgeProposal<'a>,
    /// Owned root paths, admitted without a caller-controlled transaction callback.
    pub root: Vec<BridgePath>,
    /// Checked root and child frame.
    pub frame: &'a BridgeFrame,
    /// Scale premises to build inside the bridge transaction.
    pub scales: &'a [StagedBridgeScale],
    /// Retained bindings wrapper output ceiling.
    pub wrapper_output_bytes: u64,
}

/// Complete checked bridge, transcript, and ordered graph references.
#[derive(Clone, Debug)]
pub struct ProducedBridge {
    /// Graph-owned direction judgment.
    judgment: Handle,
    /// Independently compared complete claim.
    claim: UnionBridgeClaim,
    /// Canonical direction transcript.
    transcript: Vec<u8>,
    /// Ordered graph objects and proof roots.
    references: Vec<Handle>,
}

impl ProducedBridge {
    /// Graph-owned checked direction judgment.
    #[must_use]
    pub const fn judgment(&self) -> &Handle {
        &self.judgment
    }

    /// Exact checked claim.
    #[must_use]
    pub const fn claim(&self) -> &UnionBridgeClaim {
        &self.claim
    }

    /// Canonical bridge transcript.
    #[must_use]
    pub fn transcript(&self) -> &[u8] {
        &self.transcript
    }

    /// Ordered graph objects and proof roots in transcript key order.
    #[must_use]
    pub fn references(&self) -> &[Handle] {
        &self.references
    }
}

/// Borrowed linear-order records held while paths are checked.
struct OrderScratch<'a> {
    /// Selected true-face turn.
    turn: Option<linear_order::Turn<'a>>,
    /// Exact guard premises.
    premises: Vec<linear_order::Premise<'a>>,
}

/// Charge bounded path and link visits while acquiring their symbolic count.
fn count(paths: &[BridgePath], budget: &mut Budget) -> Result<u64, Fault> {
    let mut total = 0_u64;
    for path in paths {
        budget.work(1, AT)?;
        total = total.checked_add(1).ok_or_else(invalid)?;
        for link in &path.links {
            budget.work(1, AT)?;
            let extra = match &link.step {
                BridgeStep::LinearOrder(order) => 1_u64
                    .checked_add(order.coordinates.len() as u64)
                    .and_then(|n| n.checked_add(order.premises.len() as u64))
                    .and_then(|n| n.checked_add(u64::from(order.turn.is_some())))
                    .ok_or_else(invalid)?,
                BridgeStep::Unsupported => return Err(invalid()),
                _ => 1,
            };
            total = total
                .checked_add(4)
                .and_then(|n| n.checked_add(extra))
                .ok_or_else(invalid)?;
        }
    }
    Ok(total)
}

/// Bytes of one copy of the claim's listed records.
fn claim_bytes(claim: &UnionBridgeClaim) -> u64 {
    use std::mem::size_of;
    [
        (claim.roles.len(), size_of::<u32>()),
        (claim.occurrences.len(), size_of::<[u32; 2]>()),
        (claim.leaf_guards.len(), size_of::<[u32; 2]>()),
        (
            claim.restrictions.len(),
            size_of::<crate::wire_build::UnionInitialRestriction>(),
        ),
        (
            claim.coordinates.observations.len(),
            size_of::<crate::wire_build::UnionBridgeObservation>(),
        ),
    ]
    .into_iter()
    .fold(0_u64, |sum, (count, width)| {
        sum.saturating_add((count as u64).saturating_mul(width as u64))
    })
}

/// Authenticate every caller-supplied graph and proof reference before checking.
fn authenticate_paths(cas: &Cas, paths: &[BridgePath], budget: &mut Budget) -> Result<(), Fault> {
    for path in paths {
        for link in &path.links {
            for handle in [&link.source, &link.target, &link.domain] {
                cas.checked(handle, budget)?;
            }
            match &link.step {
                BridgeStep::SameOccurrence | BridgeStep::StrictWeakening => {}
                BridgeStep::RegionMeet(proof)
                | BridgeStep::EqualityTransport(proof)
                | BridgeStep::CommonTranslation(proof) => {
                    cas.checked(proof.proof(), budget)?;
                }
                BridgeStep::PositiveScale(rate, proof)
                | BridgeStep::PositiveDivide(rate, proof) => {
                    cas.checked(rate, budget)?;
                    cas.checked(proof.proof(), budget)?;
                }
                BridgeStep::FixedFact(coordinate, _, proof) => {
                    cas.checked(coordinate, budget)?;
                    cas.checked(proof.proof(), budget)?;
                }
                BridgeStep::LinearOrder(order) => {
                    cas.checked(&order.rate, budget)?;
                    for coordinate in &order.coordinates {
                        cas.checked(coordinate, budget)?;
                    }
                    if let Some(turn) = &order.turn {
                        cas.checked(&turn.coordinate, budget)?;
                        cas.checked(&turn.equality, budget)?;
                    }
                    for premise in &order.premises {
                        cas.checked(&premise.predicate, budget)?;
                        if let Some((rate, proof)) = &premise.scaled {
                            cas.checked(rate, budget)?;
                            cas.checked(proof.proof(), budget)?;
                        }
                    }
                }
                BridgeStep::Unsupported => return Err(invalid()),
            }
        }
    }
    Ok(())
}

/// Borrow the scalar records needed by closed order steps.
fn scratch(paths: &[BridgePath]) -> Vec<Vec<Option<OrderScratch<'_>>>> {
    paths
        .iter()
        .map(|path| {
            path.links
                .iter()
                .map(|link| {
                    let BridgeStep::LinearOrder(order) = &link.step else {
                        return None;
                    };
                    Some(OrderScratch {
                        turn: order.turn.as_ref().map(|turn| linear_order::Turn {
                            coordinate: &turn.coordinate,
                            literal: &turn.literal,
                            equality: &turn.equality,
                            ordinal: turn.ordinal,
                        }),
                        premises: order
                            .premises
                            .iter()
                            .map(|premise| linear_order::Premise {
                                predicate: &premise.predicate,
                                ordinal: premise.ordinal,
                                multiplier: &premise.multiplier,
                                scaled: premise.scaled.as_ref().map(|(rate, proof)| (rate, proof)),
                            })
                            .collect(),
                    })
                })
                .collect()
        })
        .collect()
}

/// Convert owned public paths to the existing closed checked vocabulary.
fn borrowed<'a>(
    paths: &'a [BridgePath],
    slots: &'a [Vec<Option<OrderScratch<'a>>>],
) -> Result<Vec<direction::OccurrencePath<'a>>, Fault> {
    paths
        .iter()
        .zip(slots)
        .map(|(path, slots)| {
            let links = path
                .links
                .iter()
                .zip(slots)
                .map(|(link, slot)| {
                    let step = match &link.step {
                        BridgeStep::SameOccurrence => steps::Step::SameOccurrence,
                        BridgeStep::RegionMeet(subset) => steps::Step::RegionMeet { subset },
                        BridgeStep::EqualityTransport(equality) => {
                            steps::Step::EqualityTransport { equality }
                        }
                        BridgeStep::StrictWeakening => steps::Step::StrictWeakening,
                        BridgeStep::PositiveScale(rate, positive) => {
                            steps::Step::PositiveScale { rate, positive }
                        }
                        BridgeStep::PositiveDivide(rate, positive) => {
                            steps::Step::PositiveDivide { rate, positive }
                        }
                        BridgeStep::CommonTranslation(equality) => {
                            steps::Step::CommonTranslation { equality }
                        }
                        BridgeStep::FixedFact(coordinate, value, fact) => {
                            steps::Step::FixedInteger {
                                coordinate,
                                value,
                                authority: steps::FixedIntegerAuthority::Fact(fact),
                            }
                        }
                        BridgeStep::LinearOrder(order) => {
                            let slot = slot.as_ref().ok_or_else(invalid)?;
                            steps::Step::LinearOrder {
                                rate: &order.rate,
                                coordinates: &order.coordinates,
                                turn: slot.turn.as_ref(),
                                premises: &slot.premises,
                                pi: order.pi.as_ref(),
                            }
                        }
                        BridgeStep::Unsupported => return Err(invalid()),
                    };
                    Ok(steps::Link {
                        implication: steps::Implication {
                            source: link.source.clone(),
                            target: link.target.clone(),
                            domain: link.domain.clone(),
                        },
                        step,
                    })
                })
                .collect::<Result<Vec<_>, Fault>>()?;
            Ok(direction::OccurrencePath {
                source: path.source,
                links,
            })
        })
        .collect()
}

/// Checked graph view needed to propose exact bridge paths.
#[derive(Clone, Debug)]
pub struct BridgeFrame {
    /// Complete original guarded domain.
    root_domain: Handle,
    /// Exact original true-face targets.
    root_targets: Vec<Handle>,
    /// Checked positive-rate region.
    positive_region: Handle,
    /// Complete checked child domain.
    child_domain: Handle,
    /// Exact child true-face targets.
    child_targets: Vec<Handle>,
    /// Original frame coordinates rebuilt by the checker.
    child_coordinates: Vec<Handle>,
    /// Checker-derived child source strips.
    child_occurrences: Vec<[Handle; 2]>,
}

impl BridgeFrame {
    /// Complete original guarded source domain.
    #[must_use]
    pub const fn root_domain(&self) -> &Handle {
        &self.root_domain
    }
    /// True guards in exact ordinal order.
    #[must_use]
    pub fn root_targets(&self) -> &[Handle] {
        &self.root_targets
    }
    /// Checked positive-rate guard region.
    #[must_use]
    pub const fn positive_region(&self) -> &Handle {
        &self.positive_region
    }
    /// Complete checked child source domain.
    #[must_use]
    pub const fn child_domain(&self) -> &Handle {
        &self.child_domain
    }
    /// Child true guards in exact ordinal order.
    #[must_use]
    pub fn child_targets(&self) -> &[Handle] {
        &self.child_targets
    }
    /// Checker-derived original coordinates in the child frame.
    #[must_use]
    pub fn child_coordinates(&self) -> &[Handle] {
        &self.child_coordinates
    }
    /// Checker-derived child source strips.
    #[must_use]
    pub fn child_occurrences(&self) -> &[[Handle; 2]] {
        &self.child_occurrences
    }
}

/// Owned request fields held across the checked bridge call.
struct AttachmentInput {
    /// Authenticated child request.
    child: FutureRayRequest,
    /// Original coordinate association.
    coordinates: Coordinates,
    /// Selected turn occurrences and ordinals.
    leaf_guards: Vec<LeafGuardRef>,
    /// Exact initial associations.
    restrictions: Vec<InitialRestriction>,
}

impl AttachmentInput {
    /// Authenticate and copy the independently expected attachment fields.
    fn new(
        cas: &Cas,
        proposal: &BridgeProposal<'_>,
        staged: u64,
        budget: &mut Budget,
    ) -> Result<Self, Fault> {
        let (_, child, _, _) = cas.checked_future_ray(proposal.child, budget)?;
        budget.check(
            BudgetKind::StagedPayloadBytes,
            staged.saturating_add(crate::enclosure::lc_future_ray::request_heap_storage(child)),
            AT,
        )?;
        let child = child.clone();
        let claim = proposal.claim;
        let coordinates = Coordinates {
            rate: claim.coordinates.rate.clone(),
            initial: claim.coordinates.initial.clone(),
            clock: claim.coordinates.clock.clone(),
            offset: claim.coordinates.offset.clone(),
            observations: claim
                .coordinates
                .observations
                .iter()
                .map(|item| ObservationCoordinates {
                    time: item.time.clone(),
                    error: item.error.clone(),
                    turn: item.turn.clone(),
                })
                .collect(),
        };
        let leaf_guards = claim
            .leaf_guards
            .iter()
            .map(|pair| LeafGuardRef {
                occurrence: pair[0],
                ordinal: pair[1],
            })
            .collect();
        let restrictions = claim
            .restrictions
            .iter()
            .map(|item| InitialRestriction {
                source_position: item.source_position,
                source_version: item.source_version,
                initial_role: item.initial_role,
                declaration: item.declaration,
                root: item.root,
                child_occurrence: item.child_occurrence,
            })
            .collect();
        Ok(Self {
            child,
            coordinates,
            leaf_guards,
            restrictions,
        })
    }

    /// Borrow the complete attachment from the owned fields.
    fn expected<'a>(&'a self, proposal: &'a BridgeProposal<'_>) -> ExpectedAttachment<'a> {
        let claim = proposal.claim;
        ExpectedAttachment {
            question: proposal.question,
            cell: &claim.cell,
            sources: proposal.sources,
            coordinates: &self.coordinates,
            roles: &claim.roles,
            occurrences: &claim.occurrences,
            leaf_guards: &self.leaf_guards,
            initial_restrictions: &self.restrictions,
            branch: claim.branch,
            future_time: &claim.future_time,
            child: &self.child,
            checked: proposal.child,
            start: &claim.start,
        }
    }
}

impl Cas {
    /// Rebuild the checked attachment and expose only handles needed to propose paths.
    ///
    /// # Errors
    /// Refuses a foreign child, changed original claim, or exhausted resources.
    pub fn prepare_lc_future_union_bridge(
        &mut self,
        proposal: &BridgeProposal<'_>,
        budget: &mut Budget,
    ) -> Result<BridgeFrame, Fault> {
        budget.work(1, AT)?;
        self.transaction(budget, |cas, budget| {
            cas.prepare_union_bridge_inner(proposal, budget)
        })
    }

    /// Retain the checked child, syntax, and checked bridge frame atomically.
    ///
    /// # Errors
    /// Refuses malformed drafts, foreign evidence, or exhausted resources.
    pub fn prepare_staged_lc_future_union_bridge(
        &mut self,
        proposal: StagedBridgeProposal<'_>,
        budget: &mut Budget,
    ) -> Result<(CheckedFutureRay, UnionBridgeClaim, BridgeFrame), Fault> {
        budget.work(1, AT)?;
        self.transaction(budget, |cas, budget| {
            if proposal.cell_draft >= proposal.drafts.len()
                || proposal.future_time_draft >= proposal.drafts.len()
                || proposal.direction > 1
            {
                return Err(Fault::invalid(
                    crate::InvalidCode::UnsupportedCertificate,
                    AT,
                ));
            }
            let child =
                cas.retain_checked_future_ray(proposal.ray, &proposal.question.context, budget)?;
            let admitted = cas.admit(proposal.drafts, budget)?;
            let claim = UnionBridgeClaim {
                cell: admitted[proposal.cell_draft].clone(),
                future_time: admitted[proposal.future_time_draft].clone(),
                coordinates: proposal.coordinates,
                roles: proposal.roles,
                occurrences: proposal.occurrences,
                leaf_guards: proposal.leaf_guards,
                restrictions: proposal.restrictions,
                branch: proposal.branch,
                start: proposal.start,
                direction: proposal.direction,
            };
            let frame = cas.prepare_union_bridge_inner(
                &BridgeProposal {
                    question: proposal.question,
                    sources: proposal.sources,
                    child: &child,
                    claim: &claim,
                    local: &[],
                    root: &[],
                },
                budget,
            )?;
            budget.check(
                BudgetKind::OutputBytes,
                proposal
                    .wrapper_output_bytes
                    .saturating_add(cas.counts().payload_bytes),
                AT,
            )?;
            Ok((child, claim, frame))
        })
    }

    /// Admit scaling evidence and publish one bridge atomically.
    ///
    /// # Errors
    /// Refuses malformed path positions, foreign graph evidence and exhausted limits.
    #[expect(
        clippy::too_many_lines,
        reason = "Keep all bridge mutations in one atomic scope."
    )]
    pub fn construct_staged_lc_future_union_bridge(
        &mut self,
        proposal: StagedBridgeProofProposal<'_>,
        budget: &mut Budget,
    ) -> Result<ProducedBridge, Fault> {
        use crate::Reference;
        use crate::domain_model::ContextDraft;
        use crate::graph::ExpressionDraft;
        use crate::model::{AtomicSort, Field, Operator, Sort};
        use crate::proof_model::{ApplicationDraft, Certificate, ConstructorLaw, Statement};
        use crate::rule::Primitive;

        budget.work(1, AT)?;
        self.transaction(budget, |cas, budget| {
            let bridge = proposal.bridge;
            if bridge.claim.direction > 1 || !bridge.root.is_empty() {
                return Err(invalid());
            }
            let scale_count = proposal.scales.len() as u64;
            budget.work(scale_count.saturating_mul(4), AT)?;
            budget.check(
                BudgetKind::StagedVertices,
                scale_count.saturating_mul(5),
                AT,
            )?;
            let mut root = proposal.root;
            for scale in proposal.scales {
                let premise = root
                    .get(scale.path)
                    .and_then(|path| path.links.get(scale.link))
                    .and_then(|link| match &link.step {
                        BridgeStep::LinearOrder(order) => order.premises.get(scale.premise),
                        _ => None,
                    })
                    .ok_or_else(invalid)?;
                if premise.scaled.is_some() || premise.predicate != scale.time_bound {
                    return Err(invalid());
                }
            }
            let context_id = cas.checked(&bridge.question.context, budget)?;
            let header_id = cas.state.context(context_id, budget)?.header_id;
            let header = cas.handle(header_id);
            let proof = if proposal.scales.is_empty() {
                None
            } else {
                let proof_context = cas
                    .admit(
                        &[Draft::Context(ContextDraft::Root {
                            header: Reference::Existing(header.clone()),
                            admissible: Reference::Existing(proposal.frame.root_domain.clone()),
                            assumptions: Vec::new(),
                        })],
                        budget,
                    )?
                    .pop()
                    .ok_or_else(invalid)?;
                Some(cas.check_proof(
                    &proof_context,
                    &[ApplicationDraft {
                        rule: Primitive::RegionConstruct,
                        context: proof_context.clone(),
                        conclusion: Statement::Constructor {
                            region: proposal.frame.positive_region.clone(),
                            law: ConstructorLaw::Membership,
                        },
                        premises: Vec::new(),
                        substitutions: Vec::new(),
                        certificate: Certificate::None,
                    }],
                    budget,
                )?)
            };
            for scale in proposal.scales {
                let premise = root
                    .get_mut(scale.path)
                    .and_then(|path| path.links.get_mut(scale.link))
                    .and_then(|link| match &mut link.step {
                        BridgeStep::LinearOrder(order) => order.premises.get_mut(scale.premise),
                        _ => None,
                    })
                    .ok_or_else(invalid)?;
                if premise.scaled.is_some() || premise.predicate != scale.time_bound {
                    return Err(invalid());
                }
                let (kind, left, right, _) = steps::comparison(cas, &scale.time_bound, budget)?;
                let left = cas.handle(left);
                let right = cas.handle(right);
                let real = Sort::Value(AtomicSort::Scalar(Field::Real));
                let boolean = Sort::Value(AtomicSort::Boolean);
                let expression = |operator, sort, operands| {
                    Draft::Expression(ExpressionDraft {
                        space: None,
                        operator,
                        sort,
                        header: Reference::Existing(header.clone()),
                        scope: Vec::new(),
                        binding: None,
                        operands,
                    })
                };
                let admitted = cas.admit(
                    &[
                        expression(
                            Operator::Mul,
                            real.clone(),
                            vec![
                                Reference::Existing(scale.rate.clone()),
                                Reference::Existing(left),
                            ],
                        ),
                        expression(
                            Operator::Mul,
                            real.clone(),
                            vec![
                                Reference::Existing(scale.rate.clone()),
                                Reference::Existing(right),
                            ],
                        ),
                        expression(
                            Operator::Sub,
                            real,
                            vec![Reference::Local(0), Reference::Local(1)],
                        ),
                        expression(
                            Operator::Predicate(kind),
                            boolean,
                            vec![Reference::Local(2)],
                        ),
                    ],
                    budget,
                )?;
                premise.scaled = Some((
                    admitted.get(3).ok_or_else(invalid)?.clone(),
                    proof.as_ref().ok_or_else(invalid)?.clone(),
                ));
            }
            let checked = cas.finish_lc_future_union_bridge(
                &BridgeProposal {
                    root: &root,
                    ..bridge
                },
                budget,
            )?;
            let produced_bytes = (checked.transcript().len() as u64)
                .saturating_add((checked.references().len() as u64).saturating_mul(32));
            budget.check(
                BudgetKind::OutputBytes,
                proposal
                    .wrapper_output_bytes
                    .saturating_add(produced_bytes)
                    .saturating_add(cas.counts().payload_bytes),
                AT,
            )?;
            Ok(checked)
        })
    }

    /// Check one complete bridge view inside an already active transaction.
    fn prepare_union_bridge_inner(
        &mut self,
        proposal: &BridgeProposal<'_>,
        budget: &mut Budget,
    ) -> Result<BridgeFrame, Fault> {
        let claim = proposal.claim;
        let units = 1_u64
            .saturating_add(claim.roles.len() as u64)
            .saturating_add(claim.occurrences.len() as u64)
            .saturating_add(claim.leaf_guards.len() as u64)
            .saturating_add(claim.restrictions.len() as u64)
            .saturating_add(claim.coordinates.observations.len() as u64);
        budget.check(BudgetKind::StagedVertices, units, AT)?;
        budget.work(units, AT)?;
        let input = AttachmentInput::new(self, proposal, claim_bytes(claim), budget)?;
        let expected = input.expected(proposal);
        let attachment = super::check_pending_attachment(self, &expected, budget)?;
        let context_id = self.checked(&proposal.question.context, budget)?;
        let header_id = self.state.context(context_id, budget)?.header_id;
        let header = self.handle(header_id);
        let root_targets =
            super::domain::true_guard_targets(self, &header, &attachment.root_domain, budget)?;
        let positive = super::domain::positive_chain(
            self,
            &header,
            &attachment.root_domain,
            &input.coordinates.rate,
            budget,
        )?;
        let child = attachment.child.as_ref().ok_or_else(invalid)?;
        let child_domain = attachment.child_domain.as_ref().ok_or_else(invalid)?;
        let child_header = attachment
            .frame
            .as_ref()
            .map_or(&header, |frame| &frame.header);
        let child_targets =
            super::domain::true_guard_targets(self, child_header, child_domain, budget)?;
        let copied = child
            .original
            .coordinates
            .len()
            .saturating_add(child.original.occurrences.len().saturating_mul(2))
            as u64;
        budget.work(copied, AT)?;
        budget.check(
            BudgetKind::StagedPayloadBytes,
            copied.saturating_mul(std::mem::size_of::<Handle>() as u64),
            AT,
        )?;
        Ok(BridgeFrame {
            root_domain: attachment.root_domain,
            root_targets,
            positive_region: positive.positive_region,
            child_domain: child_domain.clone(),
            child_targets,
            child_coordinates: child.original.coordinates.clone(),
            child_occurrences: child
                .original
                .occurrences
                .iter()
                .map(|item| [item.lower.clone(), item.upper.clone()])
                .collect(),
        })
    }

    /// Produce one checked direction and its canonical ordered bridge references.
    ///
    /// # Errors
    /// Refuses unsupported paths, foreign or mismatched evidence, and exhausted limits.
    pub fn construct_lc_future_union_bridge(
        &mut self,
        proposal: &BridgeProposal<'_>,
        budget: &mut Budget,
    ) -> Result<ProducedBridge, Fault> {
        budget.work(1, AT)?;
        self.transaction(budget, |cas, budget| {
            cas.finish_lc_future_union_bridge(proposal, budget)
        })
    }

    /// Convert and publish within the enclosing atomic graph transaction.
    fn finish_lc_future_union_bridge(
        &mut self,
        proposal: &BridgeProposal<'_>,
        budget: &mut Budget,
    ) -> Result<ProducedBridge, Fault> {
        let units = count(proposal.local, budget)?
            .checked_add(count(proposal.root, budget)?)
            .and_then(|n| n.checked_add(proposal.claim.roles.len() as u64))
            .and_then(|n| n.checked_add(proposal.claim.occurrences.len() as u64))
            .and_then(|n| n.checked_add(proposal.claim.leaf_guards.len() as u64))
            .and_then(|n| n.checked_add(proposal.claim.restrictions.len() as u64))
            .and_then(|n| n.checked_add(proposal.claim.coordinates.observations.len() as u64))
            .ok_or_else(invalid)?;
        budget.check(BudgetKind::StagedVertices, units, AT)?;
        let path_count = proposal.local.len().saturating_add(proposal.root.len()) as u64;
        let link_count = proposal
            .local
            .iter()
            .chain(proposal.root)
            .fold(0_u64, |sum, path| {
                sum.saturating_add(path.links.len() as u64)
            });
        let staged = path_count
            .saturating_mul(std::mem::size_of::<direction::OccurrencePath<'_>>() as u64)
            .saturating_add(
                link_count.saturating_mul(std::mem::size_of::<steps::Link<'_>>() as u64),
            )
            .saturating_add(
                link_count.saturating_mul(std::mem::size_of::<Option<OrderScratch<'_>>>() as u64),
            )
            .saturating_add(
                units.saturating_mul(std::mem::size_of::<linear_order::Premise<'_>>() as u64),
            )
            .saturating_add(claim_bytes(proposal.claim).saturating_mul(2));
        budget.check(BudgetKind::StagedPayloadBytes, staged, AT)?;
        budget.work(units, AT)?;
        authenticate_paths(self, proposal.local, budget)?;
        authenticate_paths(self, proposal.root, budget)?;
        let direction = match proposal.claim.direction {
            0 => direction::Direction::Forward,
            1 => direction::Direction::Lifting,
            _ => return Err(invalid()),
        };
        let input = AttachmentInput::new(self, proposal, staged, budget)?;
        let expected = input.expected(proposal);
        let claim = proposal.claim;
        let local_slots = scratch(proposal.local);
        let root_slots = scratch(proposal.root);
        let local = borrowed(proposal.local, &local_slots)?;
        let root = borrowed(proposal.root, &root_slots)?;
        let checked =
            self.check_lc_future_fibre_map(&expected, direction, &local, &root, budget)?;
        let output = self
            .lc_future_fibre_map_wire(checked.judgment(), budget)?
            .len() as u64;
        budget.check(BudgetKind::OutputBytes, output, AT)?;
        let transcript = checked.certificate(self, budget)?;
        let references = wire::typed_references(&expected, &local, &root, budget)?;
        for handle in &references {
            self.checked(handle, budget)?;
        }
        Ok(ProducedBridge {
            judgment: checked.judgment().clone(),
            claim: claim.clone(),
            transcript,
            references,
        })
    }
}
