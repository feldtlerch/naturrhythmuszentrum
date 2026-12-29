// SPDX-License-Identifier: AGPL-3.0-only
//! Complete finite turn inventory for one plain-timing union branch.

use super::bridge::LcJointBridgeDirection;
use super::storage;
use super::{LcJointOriginal, LcJointOriginalError, LcJointOriginalRequest};
use crate::Budget;
use nrz_cas::domain::{AmbientDomain, HeaderDraft, RegionDraft, RegionExpr};
use nrz_cas::enclosure::{
    BridgeFrame, BridgeLinearOrder, BridgeLink, BridgePath, BridgePremise, BridgeProposal,
    BridgeStep, BridgeTurn, CheckedFutureRay, ProducedBridge, StagedBridgeProofProposal,
    StagedBridgeProposal, StagedBridgeScale, UnionBridgeClaim, UnionBridgeCoordinates,
    UnionBridgeObservation, UnionInitialRestriction, UnionQuestion,
    lc_affine_fibre::{PiAffine, TimingRequest, TimingSourceKind},
    lc_future_ray::{FutureRayBranch, FutureRayForm, FutureRayRequest, FutureRaySource},
};
use nrz_cas::limits::BudgetKind;
use nrz_cas::syntax::{
    AtomicSort, Branch, Declaration, Draft, Environment, ExpressionDraft, Field, Operator,
    PredicateKind, Sort,
};
use nrz_cas::{Handle, Location, Rational, Reference};
use std::cmp::Ordering;

/// Resource site for complete-root branch inventory.
const AT: Location = Location::new("LC joint complete-root branch");

/// Check the finite Cartesian inventory before any tuple is allocated.
pub(super) fn turn_inventory(
    request: &LcJointOriginalRequest<'_>,
    selected: &[i64],
    budget: &Budget,
) -> Result<(u32, u32), LcJointOriginalError> {
    if request.turn_domains.len() < 2 || request.turn_domains.len() != selected.len() {
        return Err(LcJointOriginalError::Mismatch);
    }
    let mut count = 1_u64;
    let mut index = 0_u64;
    for (&[low, high], &turn) in request.turn_domains.iter().zip(selected) {
        let width = i128::from(high)
            .checked_sub(i128::from(low))
            .and_then(|value| value.checked_add(1))
            .filter(|&value| value > 0)
            .ok_or(LcJointOriginalError::Unsupported)?;
        let Ok(span) = u64::try_from(width) else {
            budget.check(BudgetKind::MatrixEntries, u64::MAX, AT)?;
            return Err(LcJointOriginalError::Unsupported);
        };
        if turn < low || turn > high {
            return Err(LcJointOriginalError::Mismatch);
        }
        let offset = u64::try_from(i128::from(turn) - i128::from(low))
            .map_err(|_| LcJointOriginalError::Unsupported)?;
        let Some(next_count) = count.checked_mul(span) else {
            budget.check(BudgetKind::MatrixEntries, u64::MAX, AT)?;
            return Err(LcJointOriginalError::Unsupported);
        };
        count = next_count;
        budget.check(BudgetKind::MatrixEntries, count, AT)?;
        index = index
            .checked_mul(span)
            .and_then(|value| value.checked_add(offset))
            .ok_or(LcJointOriginalError::Unsupported)?;
    }
    budget.check(BudgetKind::MatrixEntries, count, AT)?;
    Ok((
        u32::try_from(count).map_err(|_| LcJointOriginalError::Unsupported)?,
        u32::try_from(index).map_err(|_| LcJointOriginalError::Unsupported)?,
    ))
}

/// Decode a row-major branch index into one signed turn per observation.
pub(super) fn turn_tuple(
    mut index: u32,
    domains: &[[i64; 2]],
) -> Result<Vec<i64>, LcJointOriginalError> {
    let mut turns = vec![0_i64; domains.len()];
    for (turn, &[low, high]) in turns.iter_mut().zip(domains).rev() {
        let span = u32::try_from(i128::from(high) - i128::from(low) + 1)
            .map_err(|_| LcJointOriginalError::Unsupported)?;
        let offset = index % span;
        index /= span;
        *turn = i64::try_from(i128::from(low) + i128::from(offset))
            .map_err(|_| LcJointOriginalError::Unsupported)?;
    }
    if index != 0 {
        return Err(LcJointOriginalError::Unsupported);
    }
    Ok(turns)
}

/// A conservative unsplit interval and the observations deriving its endpoints.
pub(super) struct ProjectedInitial {
    /// Derived closed initial interval.
    pub(super) interval: [Rational; 2],
    /// Observation supporting each narrowed endpoint.
    pub(super) witness: [Option<usize>; 2],
}

/// Bound the selected integer multiple of two pi.
fn shifted_pi(
    timing: &TimingRequest,
    turn: i64,
    upper: bool,
    budget: &mut Budget,
) -> Result<Rational, LcJointOriginalError> {
    let factor =
        Rational::from_ratio(turn, 1, budget)?.mul(&Rational::from_ratio(2, 1, budget)?, budget)?;
    let pi = if upper == (turn >= 0) {
        &timing.pi.upper
    } else {
        &timing.pi.lower
    };
    Ok(factor.mul(pi, budget)?)
}

/// Bound rate times one observation time over four corners.
fn product_bounds(
    timing: &TimingRequest,
    observation: usize,
    budget: &mut Budget,
) -> Result<[Rational; 2], LcJointOriginalError> {
    let row = &timing.observations[observation];
    let mut products = timing
        .rate
        .iter()
        .flat_map(|rate| row.time.iter().map(move |time| (rate, time)));
    let (rate, time) = products.next().ok_or(LcJointOriginalError::Unsupported)?;
    let first = rate.mul(time, budget)?;
    let mut low = first.clone();
    let mut high = first;
    for (rate, time) in products {
        let product = rate.mul(time, budget)?;
        if product.compare(&low, budget)? == Ordering::Less {
            low = product.clone();
        }
        if product.compare(&high, budget)? == Ordering::Greater {
            high = product;
        }
    }
    Ok([low, high])
}

/// Refuse an empty or unseparated singleton branch before touching the store.
#[expect(
    clippy::too_many_lines,
    reason = "Both projection and separation inspect every observation."
)]
pub(super) fn project_initial(
    timing: &TimingRequest,
    selected: &[i64],
    budget: &mut Budget,
) -> Result<ProjectedInitial, LcJointOriginalError> {
    if selected.len() != timing.observations.len() {
        return Err(LcJointOriginalError::Mismatch);
    }
    let mut interval = timing.initial.clone();
    let mut witness = [None, None];
    for (index, (&turn, row)) in selected.iter().zip(&timing.observations).enumerate() {
        let [product_low, product_high] = product_bounds(timing, index, budget)?;
        let projection_low = row.phase[0]
            .add(&shifted_pi(timing, turn, false, budget)?, budget)?
            .sub(&product_high, budget)?;
        let projection_high = row.phase[1]
            .add(&shifted_pi(timing, turn, true, budget)?, budget)?
            .sub(&product_low, budget)?;
        if projection_low.compare(&interval[0], budget)? == Ordering::Greater {
            interval[0] = projection_low;
            witness[0] = Some(index);
        }
        if projection_high.compare(&interval[1], budget)? == Ordering::Less {
            interval[1] = projection_high;
            witness[1] = Some(index);
        }
        if interval[0].compare(&interval[1], budget)? == Ordering::Greater {
            return Err(LcJointOriginalError::Unsupported);
        }
    }
    let mut lower_threshold: Option<Rational> = None;
    let mut upper_threshold: Option<Rational> = None;
    for (index, (&turn, row)) in selected.iter().zip(&timing.observations).enumerate() {
        let below = turn
            .checked_sub(1)
            .ok_or(LcJointOriginalError::Unsupported)?;
        let above = turn
            .checked_add(1)
            .ok_or(LcJointOriginalError::Unsupported)?;
        let [product_low, product_high] = product_bounds(timing, index, budget)?;
        let below_limit = row.phase[1]
            .add(&shifted_pi(timing, below, true, budget)?, budget)?
            .sub(&product_low, budget)?;
        let above_limit = row.phase[0]
            .add(&shifted_pi(timing, above, false, budget)?, budget)?
            .sub(&product_high, budget)?;
        let raise_lower = match &lower_threshold {
            Some(old) => below_limit.compare(old, budget)? == Ordering::Greater,
            None => true,
        };
        if raise_lower {
            lower_threshold = Some(below_limit);
        }
        let lower_upper = match &upper_threshold {
            Some(old) => above_limit.compare(old, budget)? == Ordering::Less,
            None => true,
        };
        if lower_upper {
            upper_threshold = Some(above_limit);
        }
    }
    let lower_threshold = lower_threshold.ok_or(LcJointOriginalError::Unsupported)?;
    let upper_threshold = upper_threshold.ok_or(LcJointOriginalError::Unsupported)?;
    let two = Rational::from_ratio(2, 1, budget)?;
    if witness[0].is_some() {
        if interval[0].compare(&lower_threshold, budget)? != Ordering::Greater {
            return Err(LcJointOriginalError::Unsupported);
        }
        let slack = interval[0]
            .add(&lower_threshold, budget)?
            .div(&two, budget)?;
        if slack.compare(&timing.initial[0], budget)? == Ordering::Greater {
            interval[0] = slack;
        } else {
            interval[0] = timing.initial[0].clone();
            witness[0] = None;
        }
    }
    if witness[1].is_some() {
        if interval[1].compare(&upper_threshold, budget)? != Ordering::Less {
            return Err(LcJointOriginalError::Unsupported);
        }
        let slack = interval[1]
            .add(&upper_threshold, budget)?
            .div(&two, budget)?;
        if slack.compare(&timing.initial[1], budget)? == Ordering::Less {
            interval[1] = slack;
        } else {
            interval[1] = timing.initial[1].clone();
            witness[1] = None;
        }
    }
    for (index, (&turn, row)) in selected.iter().zip(&timing.observations).enumerate() {
        let below = turn
            .checked_sub(1)
            .ok_or(LcJointOriginalError::Unsupported)?;
        let above = turn
            .checked_add(1)
            .ok_or(LcJointOriginalError::Unsupported)?;
        let [product_low, product_high] = product_bounds(timing, index, budget)?;
        let image_low = interval[0].add(&product_low, budget)?;
        let image_high = interval[1].add(&product_high, budget)?;
        let below_high = row.phase[1].add(&shifted_pi(timing, below, true, budget)?, budget)?;
        let above_low = row.phase[0].add(&shifted_pi(timing, above, false, budget)?, budget)?;
        if image_low.compare(&below_high, budget)? != Ordering::Greater
            || image_high.compare(&above_low, budget)? != Ordering::Less
        {
            return Err(LcJointOriginalError::Unsupported);
        }
    }
    Ok(ProjectedInitial { interval, witness })
}

/// One turn tuple selected from the complete plain-timing root inventory.
#[derive(Debug)]
pub struct LcJointUnionBranchRequest<'a> {
    /// Retained physical original and its exact request fields.
    pub original: &'a LcJointOriginalRequest<'a>,
    /// One in-domain turn for every observation.
    pub selected_turns: &'a [i64],
    /// Requested direction of this one branch proof.
    pub direction: LcJointBridgeDirection,
}

/// Prepared complete-root bridge for one selected child and direction.
#[derive(Debug)]
pub struct LcJointUnionBranchBridge {
    /// Checked singleton child.
    child: CheckedFutureRay,
    /// Derived selected-branch claim.
    claim: UnionBridgeClaim,
    /// Checker frame for the selected direction.
    frame: BridgeFrame,
    /// Complete finite root source inventory.
    pub(super) sources: FutureRayRequest,
    /// Restricted singleton child request.
    pub(super) child_request: FutureRayRequest,
    /// Selected turn tuple in observation order.
    pub(super) selected_turns: Vec<i64>,
    /// Original graph header used by the selector tree.
    pub(super) selector_header: Handle,
    /// Ambient region preceding all range guards.
    pub(super) selector_base: Handle,
    /// Complete original range predicates in observation order.
    pub(super) selector_ranges: Vec<Handle>,
    /// Selected equality predicates in observation order.
    pub(super) selector_equalities: Vec<Handle>,
    /// Observation supporting each narrowed initial endpoint.
    witness: [Option<usize>; 2],
    /// Selected bridge direction.
    direction: LcJointBridgeDirection,
    /// Receiving store question context.
    context: Handle,
    /// Retained physical source allocation.
    source: super::LcSampleTimes,
}

impl LcJointUnionBranchBridge {
    /// Checked singleton child of the complete finite root inventory.
    #[must_use]
    pub const fn child(&self) -> &CheckedFutureRay {
        &self.child
    }
    /// Derived claim for the selected root branch and child zero.
    #[must_use]
    pub const fn claim(&self) -> &UnionBridgeClaim {
        &self.claim
    }
    /// Checked bridge frame for the requested direction.
    #[must_use]
    pub const fn frame(&self) -> &BridgeFrame {
        &self.frame
    }
    /// Lexicographic position in the complete root inventory.
    #[must_use]
    pub const fn root_index(&self) -> u32 {
        self.claim.branch[0]
    }
    /// Requested direction, not yet proved.
    #[must_use]
    pub const fn direction(&self) -> LcJointBridgeDirection {
        self.direction
    }
    /// Recheck physical and receiving-store ownership.
    ///
    /// # Errors
    /// Refuses a foreign physical allocation, graph context or exhausted ledger.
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

/// Proved direction for one selected branch of a complete finite root.
#[derive(Debug)]
pub struct LcJointProvedUnionBranchBridge {
    /// Checked direction judgment.
    produced: ProducedBridge,
    /// Checked singleton child.
    child: CheckedFutureRay,
    /// Derived selected-branch claim.
    claim: UnionBridgeClaim,
    /// Selected bridge direction.
    direction: LcJointBridgeDirection,
    /// Receiving store question context.
    context: Handle,
    /// Retained physical source allocation.
    source: super::LcSampleTimes,
}

impl LcJointProvedUnionBranchBridge {
    /// Checked direction judgment and canonical bridge evidence.
    #[must_use]
    pub const fn produced(&self) -> &ProducedBridge {
        &self.produced
    }
    /// Checked singleton child.
    #[must_use]
    pub const fn child(&self) -> &CheckedFutureRay {
        &self.child
    }
    /// Retained selected-branch claim.
    #[must_use]
    pub const fn claim(&self) -> &UnionBridgeClaim {
        &self.claim
    }
    /// Selected root branch index.
    #[must_use]
    pub const fn root_index(&self) -> u32 {
        self.claim.branch[0]
    }
    /// Proved direction for this branch only.
    #[must_use]
    pub const fn direction(&self) -> LcJointBridgeDirection {
        self.direction
    }
    /// Recheck physical and receiving-store ownership.
    ///
    /// # Errors
    /// Refuses a foreign physical allocation, graph context or exhausted ledger.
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

/// Real scalar draft sort.
const fn real() -> Sort {
    Sort::Value(AtomicSort::Scalar(Field::Real))
}
/// Integer draft sort.
const fn integer() -> Sort {
    Sort::Value(AtomicSort::Integer)
}
/// Boolean draft sort.
const fn boolean() -> Sort {
    Sort::Value(AtomicSort::Boolean)
}
/// Expression draft with the local complete-root header.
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
/// Convert a bounded vector position into a graph ordinal.
fn position(value: usize) -> Result<u32, LcJointOriginalError> {
    u32::try_from(value).map_err(|_| LcJointOriginalError::Unsupported)
}

/// Child-before-parent drafts and positional bridge maps.
struct SyntaxBatch {
    /// Ordered drafts admitted as one batch.
    drafts: Vec<Draft>,
    /// Final guarded cell draft position.
    cell: usize,
    /// Free future-time draft position.
    future_time: usize,
    /// Rate, initial and observation coordinate handles.
    coordinates: UnionBridgeCoordinates,
    /// Ordered question variable roles.
    roles: Vec<u32>,
    /// Ordered source and turn-bound occurrence positions.
    occurrences: Vec<[u32; 2]>,
    /// Selected turn equality guard positions.
    leaf_guards: Vec<[u32; 2]>,
}

/// Preserve every original declaration and create one guard per selected turn.
#[expect(
    clippy::too_many_lines,
    reason = "A child-before-parent draft chain and maps share one pass."
)]
fn syntax_batch(
    original: &LcJointOriginal,
    selected: &[i64],
    budget: &mut Budget,
) -> Result<SyntaxBatch, LcJointOriginalError> {
    let question: &UnionQuestion = &original.question;
    let mut names = vec![("a".to_owned(), real()), ("alpha".to_owned(), real())];
    for index in 0..selected.len() {
        names.push((format!("t_{index}"), real()));
        names.push((format!("k_{index}"), integer()));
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
    let future_time = 1;
    let mut domain = 2_u32;
    for index in 0..selected.len() {
        let range = question.constraints[1 + 2 * original.occurrences.len() + index].clone();
        let next = position(drafts.len())?;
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
    for (index, &turn) in selected.iter().enumerate() {
        let literal = position(drafts.len())?;
        drafts.push(expression(
            Operator::Rational(Rational::from_ratio(turn, 1, budget)?),
            integer(),
            Vec::new(),
        ));
        let equal = position(drafts.len())?;
        drafts.push(expression(
            Operator::Predicate(PredicateKind::Equal),
            boolean(),
            vec![
                Reference::Existing(question.variables[3 + 2 * index].clone()),
                Reference::Local(literal),
            ],
        ));
        let next = position(drafts.len())?;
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
        rate: question.variables[0].clone(),
        initial: question.variables[1].clone(),
        clock: None,
        offset: None,
        observations: (0..selected.len())
            .map(|index| UnionBridgeObservation {
                time: Some(question.variables[2 + 2 * index].clone()),
                error: None,
                turn: question.variables[3 + 2 * index].clone(),
            })
            .collect(),
    };
    let mut occurrences: Vec<[u32; 2]> = original
        .occurrences
        .iter()
        .map(|item| Ok([position(item.lower)?, position(item.upper)?]))
        .collect::<Result<_, LcJointOriginalError>>()?;
    let leaf_guards = (0..selected.len())
        .map(|index| {
            occurrences.push([
                u32::MAX,
                position(1 + 2 * original.occurrences.len() + index)?,
            ]);
            Ok([
                position(original.occurrences.len() + index)?,
                position(selected.len() - 1 - index)?,
            ])
        })
        .collect::<Result<Vec<_>, LcJointOriginalError>>()?;
    let role_count = position(question.variables.len())?;
    Ok(SyntaxBatch {
        drafts,
        cell: domain as usize,
        future_time,
        coordinates,
        roles: (0..role_count).collect(),
        occurrences,
        leaf_guards,
    })
}

impl LcJointOriginal {
    /// Prepare one selected branch against a complete finite Cartesian root.
    ///
    /// An in-domain tuple refuses when its projected initial fibre is empty or
    /// no single derived interval separates every singleton turn. This route
    /// prepares one direction; it does not prove complete union coverage.
    ///
    /// # Errors
    /// Refuses changed originals, unseparable tuples or exhausted resources.
    #[expect(
        clippy::too_many_lines,
        reason = "The complete root and child share one budget scope."
    )]
    pub fn prepare_union_branch_bridge(
        &mut self,
        request: &LcJointUnionBranchRequest<'_>,
        budget: &mut Budget,
    ) -> Result<LcJointUnionBranchBridge, LcJointOriginalError> {
        budget.work(1, AT)?;
        budget.work((request.selected_turns.len() as u64).saturating_mul(2), AT)?;
        let (count, root_index) = turn_inventory(request.original, request.selected_turns, budget)?;
        let n = request.selected_turns.len() as u64;
        let k = u64::from(count);
        let source_count = self.timing.source_order.len() as u64;
        let selector_handles = n.saturating_mul(2).saturating_add(2);
        let records = k
            .saturating_mul(
                n.saturating_mul(3)
                    .saturating_add(source_count)
                    .saturating_add(8),
            )
            .saturating_add(selector_handles);
        let visits = records.saturating_mul(2);
        let copied = storage::literal_bytes(&self.timing, &self.reference)
            .saturating_mul(k.saturating_add(1))
            .saturating_add(n.saturating_mul(8));
        let allocations = k.saturating_mul(n.saturating_add(8));
        let edges = records.saturating_mul(2);
        let wrapper_work = records
            .saturating_add(visits)
            .saturating_add(copied)
            .saturating_add(allocations.saturating_mul(2))
            .saturating_add(edges.saturating_mul(2));
        budget.work(wrapper_work, AT)?;
        let output_bytes = records
            .saturating_mul(256)
            .saturating_add(source_count.saturating_mul(256))
            .saturating_add(4096);
        let staged_bytes = output_bytes.saturating_add(copied.saturating_mul(4));
        budget.check(BudgetKind::StagedPayloadBytes, staged_bytes, AT)?;
        budget.check(BudgetKind::OutputBytes, output_bytes, AT)?;
        self.check_expected(request.original, budget)?;
        let projected = project_initial(&self.timing, request.selected_turns, budget)?;
        let syntax = syntax_batch(self, request.selected_turns, budget)?;
        let selector_ranges: Vec<_> = (0..request.selected_turns.len())
            .map(|index| self.question.constraints[1 + 2 * self.occurrences.len() + index].clone())
            .collect();
        budget.with_retained_payload(staged_bytes, AT, |budget| {
            let selector_prelude = self.cas.admit(&syntax.drafts[..3], budget)?;
            let selector_header = selector_prelude[0].clone();
            let selector_base = selector_prelude[2].clone();
            let mut branches = Vec::new();
            branches
                .try_reserve_exact(count as usize)
                .map_err(|_| LcJointOriginalError::Unsupported)?;
            for index in 0..count {
                let mut timing = self.timing.clone();
                let tuple = turn_tuple(index, request.original.turn_domains)?;
                for (row, turn) in timing.observations.iter_mut().zip(tuple) {
                    row.lift = turn;
                }
                let receipt = self.cas.construct_lc_affine_timing(&timing, budget)?;
                let certificate = budget.with_retained_payload(
                    receipt.retained_payload_bytes(),
                    AT,
                    |budget| {
                        receipt
                            .certificate(&self.cas, budget)
                            .map_err(LcJointOriginalError::from)
                    },
                )?;
                branches.push(FutureRayBranch {
                    id: u64::from(index),
                    shift: 0,
                    source: FutureRaySource::Timing(timing, certificate),
                });
            }
            let sources = FutureRayRequest {
                form: FutureRayForm::Plain,
                reference: self.reference.clone(),
                safe_reference: PiAffine::rational(self.reference.clone()),
                narrowed: false,
                epoch: self.timing.epoch.clone(),
                branches,
            };
            let mut timing = self.timing.clone();
            for (row, &turn) in timing.observations.iter_mut().zip(request.selected_turns) {
                row.lift = turn;
                row.lift_domain = [turn, turn];
            }
            let mut restrictions = Vec::new();
            for (source_position, slot) in timing.source_order.iter().enumerate() {
                let TimingSourceKind::Initial = slot.kind else {
                    continue;
                };
                let pair = timing
                    .initial_declarations
                    .get_mut(slot.declaration)
                    .ok_or(LcJointOriginalError::Unsupported)?;
                let old = pair.clone();
                if projected.witness[0].is_some()
                    && projected.interval[0].compare(&pair[0], budget)? == Ordering::Greater
                {
                    pair[0] = projected.interval[0].clone();
                }
                if projected.witness[1].is_some()
                    && projected.interval[1].compare(&pair[1], budget)? == Ordering::Less
                {
                    pair[1] = projected.interval[1].clone();
                }
                if pair[0].compare(&pair[1], budget)? == Ordering::Greater {
                    return Err(LcJointOriginalError::Unsupported);
                }
                if *pair != old {
                    let occurrence = &self.occurrences[source_position];
                    restrictions.push(UnionInitialRestriction {
                        source_position: position(source_position)?,
                        source_version: timing.source_versions[source_position],
                        initial_role: 1,
                        declaration: position(slot.declaration)?,
                        root: [position(occurrence.lower)?, position(occurrence.upper)?],
                        child_occurrence: position(source_position)?,
                    });
                }
            }
            timing.initial.clone_from(&projected.interval);
            let receipt = self.cas.construct_lc_affine_timing(&timing, budget)?;
            budget.with_retained_payload(receipt.retained_payload_bytes(), AT, |budget| {
                let certificate = receipt.certificate(&self.cas, budget)?;
                let child_request = FutureRayRequest {
                    form: FutureRayForm::Plain,
                    reference: self.reference.clone(),
                    safe_reference: PiAffine::rational(self.reference.clone()),
                    narrowed: false,
                    epoch: self.timing.epoch.clone(),
                    branches: vec![FutureRayBranch {
                        id: u64::from(root_index),
                        shift: 0,
                        source: FutureRaySource::Timing(timing, certificate),
                    }],
                };
                let ray = self.cas.construct_lc_future_ray(&child_request, budget)?;
                let (child, claim, frame) = self.cas.prepare_staged_lc_future_union_bridge(
                    StagedBridgeProposal {
                        question: &self.question,
                        sources: &sources,
                        ray,
                        drafts: &syntax.drafts,
                        cell_draft: syntax.cell,
                        future_time_draft: syntax.future_time,
                        coordinates: syntax.coordinates,
                        roles: syntax.roles,
                        occurrences: syntax.occurrences,
                        leaf_guards: syntax.leaf_guards,
                        restrictions,
                        branch: [root_index, 0],
                        start: PiAffine::rational(self.reference.clone()),
                        direction: match request.direction {
                            LcJointBridgeDirection::Forward => 0,
                            LcJointBridgeDirection::Lifting => 1,
                        },
                        wrapper_output_bytes: output_bytes,
                    },
                    budget,
                )?;
                let mut equalities = Vec::new();
                for target in frame.root_targets() {
                    if matches!(
                        self.cas.expression(target, budget)?.0,
                        Operator::Predicate(PredicateKind::Equal)
                    ) {
                        equalities.push(target.clone());
                    }
                }
                if equalities.len() != request.selected_turns.len() {
                    return Err(LcJointOriginalError::Unsupported);
                }
                let selector_equalities = equalities.into_iter().rev().collect();
                Ok(LcJointUnionBranchBridge {
                    child,
                    claim,
                    frame,
                    sources,
                    child_request,
                    selected_turns: request.selected_turns.to_vec(),
                    selector_header,
                    selector_base,
                    selector_ranges,
                    selector_equalities,
                    witness: projected.witness,
                    direction: request.direction,
                    context: self.question.context.clone(),
                    source: self.source.clone(),
                })
            })
        })
    }
}

/// Find an original bound occurrence for one effective endpoint.
fn bound_source(
    timing: &TimingRequest,
    kind: TimingSourceKind,
    endpoint: usize,
) -> Result<usize, LcJointOriginalError> {
    timing
        .source_order
        .iter()
        .enumerate()
        .find_map(|(position, slot)| {
            if slot.kind != kind {
                return None;
            }
            let pair = match kind {
                TimingSourceKind::Rate => timing.rate_declarations.get(slot.declaration),
                TimingSourceKind::Initial => timing.initial_declarations.get(slot.declaration),
                TimingSourceKind::Time(index) => timing
                    .observations
                    .get(index)?
                    .time_declarations
                    .get(slot.declaration),
                TimingSourceKind::Phase(index) => timing
                    .observations
                    .get(index)?
                    .phase_declarations
                    .get(slot.declaration),
            }?;
            let effective = match kind {
                TimingSourceKind::Rate => &timing.rate,
                TimingSourceKind::Initial => &timing.initial,
                TimingSourceKind::Time(index) => &timing.observations.get(index)?.time,
                TimingSourceKind::Phase(index) => &timing.observations.get(index)?.phase,
            };
            (pair[endpoint] == effective[endpoint]).then_some(position)
        })
        .ok_or(LcJointOriginalError::Unsupported)
}

/// Locate a retained predicate in the frame target order.
fn ordinal(targets: &[Handle], handle: &Handle) -> Result<u32, LcJointOriginalError> {
    targets
        .iter()
        .position(|item| item == handle)
        .map(position)
        .transpose()?
        .ok_or(LcJointOriginalError::Unsupported)
}

impl LcJointOriginal {
    /// Prove one selected branch direction against the complete finite root.
    ///
    /// An empty projected initial fibre or an unseparable singleton child
    /// refuses during preparation. This proof grants no whole-union coverage.
    ///
    /// # Errors
    /// Refuses changed owners, branch tuples, directions, proof paths or limits.
    #[expect(
        clippy::too_many_lines,
        reason = "The closed direction paths share one accounted staging scope."
    )]
    pub fn prove_union_branch_bridge(
        &mut self,
        prepared: &LcJointUnionBranchBridge,
        request: &LcJointUnionBranchRequest<'_>,
        budget: &mut Budget,
    ) -> Result<LcJointProvedUnionBranchBridge, LcJointOriginalError> {
        budget.work(1, AT)?;
        let n = request.selected_turns.len() as u64;
        let s = self.timing.source_order.len() as u64;
        let r = n
            .saturating_mul(4)
            .saturating_add(s.saturating_mul(2))
            .saturating_add(8);
        let copied = storage::literal_bytes(&self.timing, &self.reference)
            .saturating_add(n.saturating_mul(8));
        budget.work(
            r.saturating_mul(7)
                .saturating_add(copied)
                .saturating_add(n.saturating_mul(2)),
            AT,
        )?;
        let output_bytes = r
            .saturating_mul(256)
            .saturating_add(s.saturating_mul(256))
            .saturating_add(4096);
        let staged_bytes = output_bytes.saturating_add(copied.saturating_mul(4));
        budget.check(BudgetKind::StagedPayloadBytes, staged_bytes, AT)?;
        budget.check(BudgetKind::OutputBytes, output_bytes, AT)?;
        prepared.check_owner(self, budget)?;
        self.check_expected(request.original, budget)?;
        let (_, root_index) = turn_inventory(request.original, request.selected_turns, budget)?;
        if prepared.claim.branch != [root_index, 0]
            || prepared.selected_turns != request.selected_turns
            || prepared.direction != request.direction
            || prepared.claim.direction
                != match request.direction {
                    LcJointBridgeDirection::Forward => 0,
                    LcJointBridgeDirection::Lifting => 1,
                }
        {
            return Err(LcJointOriginalError::Mismatch);
        }
        budget.with_retained_payload(staged_bytes, AT, |budget| {
            let mut paths = Vec::new();
            let mut scales = Vec::new();
            match request.direction {
                LcJointBridgeDirection::Forward => {
                    let one = Rational::one();
                    for restriction in &prepared.claim.restrictions {
                        let source_position = restriction.source_position as usize;
                        let pair = prepared
                            .frame
                            .child_occurrences()
                            .get(source_position)
                            .ok_or(LcJointOriginalError::Unsupported)?;
                        for (endpoint, target) in pair.iter().enumerate() {
                            let old = &self.timing.initial_declarations
                                [restriction.declaration as usize][endpoint];
                            let FutureRaySource::Timing(child_timing, _) =
                                &prepared.child_request.branches[0].source
                            else {
                                return Err(LcJointOriginalError::Unsupported);
                            };
                            let new = child_timing.initial_declarations
                                [restriction.declaration as usize][endpoint]
                                .clone();
                            if *old == new {
                                continue;
                            }
                            let observation = prepared.witness[endpoint]
                                .ok_or(LcJointOriginalError::Unsupported)?;
                            // The rate bound cancels `a*t_end`, so its multiplier is `|t_end|`
                            // and its side follows the sign of that time endpoint.
                            let time_end = 1 - endpoint;
                            let time_value = &self.timing.observations[observation].time[time_end];
                            let (rate_end, rate_multiplier) = if time_value.is_negative() {
                                (endpoint, time_value.negated(budget)?)
                            } else {
                                (1 - endpoint, time_value.clone())
                            };
                            let phase_position = bound_source(
                                &self.timing,
                                TimingSourceKind::Phase(observation),
                                endpoint,
                            )?;
                            let time_position = bound_source(
                                &self.timing,
                                TimingSourceKind::Time(observation),
                                time_end,
                            )?;
                            let rate_position =
                                bound_source(&self.timing, TimingSourceKind::Rate, rate_end)?;
                            let phase = self.question.constraints[if endpoint == 0 {
                                self.occurrences[phase_position].lower
                            } else {
                                self.occurrences[phase_position].upper
                            }]
                            .clone();
                            let time_bound = self.question.constraints[if time_end == 0 {
                                self.occurrences[time_position].lower
                            } else {
                                self.occurrences[time_position].upper
                            }]
                            .clone();
                            let rate_bound = self.question.constraints[if rate_end == 0 {
                                self.occurrences[rate_position].lower
                            } else {
                                self.occurrences[rate_position].upper
                            }]
                            .clone();
                            let mut equalities = Vec::new();
                            for target in prepared.frame.root_targets() {
                                if matches!(
                                    self.cas.expression(target, budget)?.0,
                                    Operator::Predicate(PredicateKind::Equal)
                                ) {
                                    equalities.push(target.clone());
                                }
                            }
                            let equality = equalities
                                .get(request.selected_turns.len() - 1 - observation)
                                .ok_or(LcJointOriginalError::Unsupported)?
                                .clone();
                            let premises = [
                                (phase.clone(), one.clone()),
                                (time_bound.clone(), one.clone()),
                                (rate_bound, rate_multiplier),
                            ];
                            let premises = premises
                                .iter()
                                .map(|(predicate, multiplier)| {
                                    Ok(BridgePremise {
                                        predicate: predicate.clone(),
                                        ordinal: ordinal(prepared.frame.root_targets(), predicate)?,
                                        multiplier: multiplier.clone(),
                                        scaled: None,
                                    })
                                })
                                .collect::<Result<Vec<_>, LcJointOriginalError>>()?;
                            let path = paths.len();
                            paths.push(BridgePath {
                                source: position(source_position * 2 + endpoint + 1)?,
                                links: vec![BridgeLink {
                                    source: phase,
                                    target: target.clone(),
                                    domain: prepared.frame.root_domain().clone(),
                                    step: BridgeStep::LinearOrder(Box::new(BridgeLinearOrder {
                                        rate: self.question.variables[0].clone(),
                                        coordinates: prepared.frame.child_coordinates().to_vec(),
                                        turn: Some(BridgeTurn {
                                            coordinate: self.question.variables
                                                [3 + 2 * observation]
                                                .clone(),
                                            literal: Rational::from_ratio(
                                                request.selected_turns[observation],
                                                1,
                                                budget,
                                            )?,
                                            ordinal: ordinal(
                                                prepared.frame.root_targets(),
                                                &equality,
                                            )?,
                                            equality,
                                        }),
                                        premises,
                                        pi: Some(self.timing.pi.clone()),
                                    })),
                                }],
                            });
                            scales.push(StagedBridgeScale {
                                path,
                                link: 0,
                                premise: 1,
                                time_bound,
                                rate: self.question.variables[0].clone(),
                            });
                        }
                    }
                }
                LcJointBridgeDirection::Lifting => {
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
                    // Equal repeated declarations share one predicate, so match guard positions.
                    let last =
                        self.question.denominators.len() + self.question.constraints.len() - 1;
                    for (target_ordinal, target) in prepared.frame.root_targets().iter().enumerate()
                    {
                        let mut restricted = None;
                        for item in &prepared.claim.restrictions {
                            for (endpoint, root_position) in item.root.iter().enumerate() {
                                if last - *root_position as usize == target_ordinal
                                    && prepared.frame.child_occurrences()
                                        [item.child_occurrence as usize][endpoint]
                                        != *target
                                {
                                    restricted = Some((item.child_occurrence as usize, endpoint));
                                }
                            }
                        }
                        if let Some((source_position, endpoint)) = restricted {
                            let child_endpoint =
                                &prepared.frame.child_occurrences()[source_position][endpoint];
                            paths.push(BridgePath {
                                source: position(source_position * 2 + endpoint + 1)?,
                                links: vec![BridgeLink {
                                    source: child_endpoint.clone(),
                                    target: target.clone(),
                                    domain: prepared.frame.child_domain().clone(),
                                    step: BridgeStep::LinearOrder(Box::new(BridgeLinearOrder {
                                        rate: self.question.variables[0].clone(),
                                        coordinates: prepared.frame.child_coordinates().to_vec(),
                                        turn: None,
                                        premises: vec![BridgePremise {
                                            predicate: child_endpoint.clone(),
                                            ordinal: ordinal(
                                                prepared.frame.child_targets(),
                                                child_endpoint,
                                            )?,
                                            multiplier: Rational::one(),
                                            scaled: None,
                                        }],
                                        pi: None,
                                    })),
                                }],
                            });
                        } else {
                            let fixed = matches!(
                                self.cas.expression(target, budget)?.0,
                                Operator::Predicate(PredicateKind::IntegerRange)
                            );
                            paths.push(BridgePath {
                                source: if fixed { 0 } else { ordinal(&source, target)? },
                                links: Vec::new(),
                            });
                        }
                    }
                }
            }
            let produced = self.cas.construct_staged_lc_future_union_bridge(
                StagedBridgeProofProposal {
                    bridge: BridgeProposal {
                        question: &self.question,
                        sources: &prepared.sources,
                        child: &prepared.child,
                        claim: &prepared.claim,
                        local: &[],
                        root: &[],
                    },
                    root: paths,
                    frame: &prepared.frame,
                    scales: &scales,
                    wrapper_output_bytes: output_bytes,
                },
                budget,
            )?;
            Ok(LcJointProvedUnionBranchBridge {
                produced,
                child: prepared.child.clone(),
                claim: prepared.claim.clone(),
                direction: prepared.direction,
                context: self.question.context.clone(),
                source: self.source.clone(),
            })
        })
    }
}
