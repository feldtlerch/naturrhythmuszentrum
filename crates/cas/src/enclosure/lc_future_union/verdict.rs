// SPDX-License-Identifier: AGPL-3.0-only
//! Scoped finite verdicts over a checked original union inventory.

use super::{AT, attachment, faces, growth, inventory, relative, service, window, wire};
use crate::budget::{Budget, BudgetKind};
use crate::enclosure::lc_affine_fibre::PiAffine;
use crate::enclosure::lc_future_fibre_map::relation::Conclusion;
use crate::enclosure::lc_future_ray::FutureRaySource;
use crate::pi_bounds::CheckedPiBounds;
use crate::{Cas, Fault, Handle, InvalidCode, Rational};
use std::cmp::Ordering;
use std::mem::size_of;

/// Caller-supplied closed time window and exhaustive wrap/crossing proposals.
#[derive(Clone, Debug)]
pub struct UnionWindowProposal {
    /// First original future time.
    pub start: PiAffine,
    /// Included last original future time.
    pub end: PiAffine,
    /// Proposed bands in checked child order.
    pub wraps: Vec<faces::WrapRange>,
    /// Complete crossing and boundary times.
    pub cuts: Vec<PiAffine>,
    /// Maximum total wrap copies.
    pub max_copies: u32,
}

/// A position in the independently checked gap transcript.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnionGapSelector {
    /// Gap on an exact time face.
    Singleton(u32),
    /// Affine gap throughout an open time stratum.
    Open(u32),
}

/// Requested assurance and conclusion on the closed finite window.
#[derive(Clone, Copy, Debug)]
pub enum UnionWindowClaim<'a> {
    /// Every angular face has an outer image.
    OuterFull,
    /// Every image that supplies a face has a total original Lift.
    PhysicalFull {
        /// Total original Lift for each reached future leaf.
        lifts: &'a [Handle],
    },
    /// A checked gap excludes one phase from the complete outer union.
    OuterGap {
        /// Position in the checked gap transcript.
        witness: UnionGapSelector,
    },
}

/// Checked exact gap, with the original time and phase law retained.
#[derive(Clone, Debug, Eq, PartialEq)]
#[expect(
    clippy::large_enum_variant,
    reason = "scoped exact gap laws stay inline"
)]
pub enum CheckedUnionGap {
    /// Exclusion at one original time.
    Singleton {
        /// Exact original time.
        at: PiAffine,
        /// Excluded circular phase.
        phase: PiAffine,
    },
    /// Exclusion on every time strictly between the two bounds.
    Open {
        /// Excluded open stratum's lower time.
        start: PiAffine,
        /// Excluded open stratum's upper time.
        end: PiAffine,
        /// Excluded phase law at time zero.
        phase_intercept: PiAffine,
        /// Rational phase rate in the open stratum.
        phase_slope: Rational,
    },
}

/// Scoped conclusion derived from an authenticated union inventory.
#[derive(Clone, Debug, Eq, PartialEq)]
#[expect(
    clippy::large_enum_variant,
    reason = "the checked gap stays with its scoped verdict"
)]
pub enum CheckedUnionWindowConclusion {
    /// Complete outer coverage of the closed window.
    OuterFull,
    /// Original source witnesses for every phase and time in the window.
    PhysicalFull,
    /// Exclusion from the complete original family.
    OuterGap(CheckedUnionGap),
}

/// A checked conclusion retaining its exact closed original time scope.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedUnionWindow {
    /// First checked original time.
    pub start: PiAffine,
    /// Last checked original time, included.
    pub end: PiAffine,
    /// Checked assurance and face conclusion.
    pub conclusion: CheckedUnionWindowConclusion,
}

/// Refuse an unsupported or inconsistent finite verdict.
const fn invalid() -> Fault {
    Fault::invalid(InvalidCode::UnsupportedCertificate, AT)
}

/// Authenticate the shared exact pi authority from the first child.
fn pi_authority(
    expected: &service::ExpectedUnionRequest,
    budget: &mut Budget,
) -> Result<CheckedPiBounds, Fault> {
    let source = &expected
        .children
        .first()
        .and_then(|child| child.branches.first())
        .ok_or_else(invalid)?
        .source;
    let certificate = match source {
        FutureRaySource::Timing(request, _) => &request.pi,
        FutureRaySource::ClockPhase(request, _) => &request.pi,
        FutureRaySource::TimingClockPhase(request, _) => &request.pi,
    };
    certificate.check(budget)
}

/// Logical retained size of one exact rational.
fn rational_bytes(value: &Rational) -> u64 {
    crate::enclosure::lc_future_ray::rational_storage(value)
}

/// Logical retained size of one affine pi endpoint.
fn endpoint_bytes(value: &PiAffine) -> u64 {
    rational_bytes(&value.base).saturating_add(rational_bytes(&value.pi))
}

/// Bound the selected exact gap before copying its output.
fn gap_bytes(faces: &faces::PieceFaces, selector: UnionGapSelector) -> Result<u64, Fault> {
    match selector {
        UnionGapSelector::Singleton(index) => {
            let gap = faces
                .singleton_gaps
                .get(index as usize)
                .ok_or_else(invalid)?;
            Ok(endpoint_bytes(&gap.at).saturating_add(endpoint_bytes(&gap.gap.phase)))
        }
        UnionGapSelector::Open(index) => {
            let gap = faces.open_gaps.get(index as usize).ok_or_else(invalid)?;
            Ok(endpoint_bytes(&gap.start)
                .saturating_add(endpoint_bytes(&gap.end))
                .saturating_add(endpoint_bytes(&gap.phase.intercept))
                .saturating_add(rational_bytes(&gap.phase.slope)))
        }
    }
}

/// Copy one gap only after its face and output capacity are checked.
fn checked_gap(
    faces: &faces::PieceFaces,
    selector: UnionGapSelector,
) -> Result<CheckedUnionGap, Fault> {
    match selector {
        UnionGapSelector::Singleton(index) => {
            let gap = faces
                .singleton_gaps
                .get(index as usize)
                .ok_or_else(invalid)?;
            Ok(CheckedUnionGap::Singleton {
                at: gap.at.clone(),
                phase: gap.gap.phase.clone(),
            })
        }
        UnionGapSelector::Open(index) => {
            let gap = faces.open_gaps.get(index as usize).ok_or_else(invalid)?;
            Ok(CheckedUnionGap::Open {
                start: gap.start.clone(),
                end: gap.end.clone(),
                phase_intercept: gap.phase.intercept.clone(),
                phase_slope: gap.phase.slope.clone(),
            })
        }
    }
}

impl Cas {
    /// Check a finite circular verdict against one complete original inventory.
    ///
    /// The result is scoped, store-local evidence; it is not a portable verdict
    /// receipt or a claim about times outside the requested closed window.
    ///
    /// # Errors
    /// Refuses a changed inventory, incomplete faces, missing Lift, false gap,
    /// or an exhausted caller Work or byte limit.
    #[expect(
        clippy::too_many_lines,
        reason = "one charged entry owns replay, faces and conclusion"
    )]
    pub fn check_lc_future_union_window(
        &mut self,
        receipt: &service::Receipt,
        expected: &service::ExpectedUnionRequest,
        proposal: &UnionWindowProposal,
        claim: UnionWindowClaim<'_>,
        budget: &mut Budget,
    ) -> Result<CheckedUnionWindow, Fault> {
        let mut visited = 0_u64;
        let result = (|| {
            budget.work(1, AT)?;
            if proposal.start != expected.start {
                return Err(invalid());
            }
            let pi = pi_authority(expected, budget)?;
            if proposal.start.compare(&proposal.end, &pi, budget)? != Ordering::Less {
                return Err(invalid());
            }
            let records = proposal
                .wraps
                .len()
                .checked_add(proposal.cuts.len())
                .and_then(|n| n.checked_add(expected.children.len()))
                .ok_or_else(invalid)?;
            budget.check(BudgetKind::StagedVertices, records as u64, AT)?;
            budget.work(records as u64, AT)?;
            let output = (size_of::<CheckedUnionWindow>() as u64)
                .saturating_add(endpoint_bytes(&proposal.start))
                .saturating_add(endpoint_bytes(&proposal.end));
            budget.check(BudgetKind::OutputBytes, output, AT)?;
            receipt.claim(self, budget)?;
            let wire = self.lc_future_union_wire(receipt.judgment(), budget)?;
            budget.check(BudgetKind::StagedPayloadBytes, wire.len() as u64, AT)?;
            budget.work(wire.len() as u64 + 1, AT)?;
            budget.work(2, AT)?;
            let mut owned = Vec::new();
            owned
                .try_reserve_exact(wire.len())
                .map_err(|_| Fault::allocation(AT))?;
            owned.extend_from_slice(wire);
            let replayed = budget.with_retained_payload(owned.len() as u64, AT, |budget| {
                wire::replay_inventory(self, &expected.borrowed(), &owned, budget)
            })?;
            drop(owned);
            // A refusal inside a stage reports only earlier completed stages.
            visited = replayed.children.len() as u64;
            let view = replayed.checked.view_parts(
                &replayed.children,
                &replayed.nodes,
                &expected.branches,
            );
            let finite = faces::PieceWindow {
                wraps: &proposal.wraps,
                start: &proposal.start,
                end: &proposal.end,
                cuts: &proposal.cuts,
                max_copies: proposal.max_copies,
            };
            let faces = inventory::checked_inventory_faces(&view, &finite, &pi, budget)?;
            visited = records as u64;
            let conclusion = match claim {
                UnionWindowClaim::OuterFull => {
                    window::check_all_faces_full(&faces, budget)?;
                    CheckedUnionWindowConclusion::OuterFull
                }
                UnionWindowClaim::PhysicalFull { lifts } => {
                    window::check_all_faces_full(&faces, budget)?;
                    budget.work(view.leaf_count() as u64 + 1, AT)?;
                    if lifts.len() != view.leaf_count()
                        || expected
                            .children
                            .iter()
                            .any(|child| child.branches.len() != 1)
                    {
                        return Err(invalid());
                    }
                    for (index, lift) in lifts.iter().enumerate() {
                        let (node, child, branch) = view.leaf_binding(index)?;
                        attachment::check_replayed_leaf_bridge(
                            self,
                            &expected.question,
                            &node.domain,
                            lift,
                            child,
                            branch,
                            Conclusion::Lifting,
                            budget,
                        )?;
                    }
                    CheckedUnionWindowConclusion::PhysicalFull
                }
                UnionWindowClaim::OuterGap { witness } => {
                    if expected.rest.is_some() || view.has_rest() {
                        return Err(invalid());
                    }
                    let gap_bytes = gap_bytes(&faces, witness)?;
                    budget.check(
                        BudgetKind::OutputBytes,
                        output.saturating_add(gap_bytes),
                        AT,
                    )?;
                    budget.work(gap_bytes.saturating_add(8), AT)?;
                    CheckedUnionWindowConclusion::OuterGap(checked_gap(&faces, witness)?)
                }
            };
            budget.work(
                endpoint_bytes(&proposal.start)
                    .saturating_add(endpoint_bytes(&proposal.end))
                    .saturating_add(8),
                AT,
            )?;
            Ok(CheckedUnionWindow {
                start: proposal.start.clone(),
                end: proposal.end.clone(),
                conclusion,
            })
        })();
        tracing::event!(
            name: "nrz.layout",
            target: "nrz::work",
            tracing::Level::TRACE,
            family = "cas.future-union",
            operation = "check finite union window",
            tariff_revision = 1_u64,
            phase = "faces",
            action = "record-visit",
            count = visited,
            unit = "records",
            outcome = if result.is_ok() { "completed" } else { "refused" },
            complete = true,
            loss = false
        );
        result
    }
}

/// One checked closed prefix and its selected sufficient growing child.
#[derive(Clone, Debug)]
pub struct UnionGrowthProposal {
    /// Exhaustive finite prefix beginning at the original reference.
    pub window: UnionWindowProposal,
    /// Reached future leaf whose sole child branch supplies the tail.
    pub tail_leaf: u32,
}

/// Requested assurance for a growing-image whole-ray conclusion.
#[derive(Clone, Copy, Debug)]
pub enum UnionGrowthClaim<'a> {
    /// Outer coverage on the entire original future ray.
    OuterFullRay,
    /// Original witnesses on the entire original future ray.
    PhysicalFullRay {
        /// Total original Lift for every reached finite leaf.
        lifts: &'a [Handle],
    },
}

/// Assurance proved on the complete original future ray.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CheckedUnionRayConclusion {
    /// Outer images cover every phase at every future time.
    OuterFullRay,
    /// Original sources witness every phase at every future time.
    PhysicalFullRay,
}

/// A checked growing-image ray with an exact closed prefix and join.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedUnionRay {
    /// Original future reference and attained earliest boundary.
    pub start: PiAffine,
    /// Closed join to a sufficient growing tail.
    pub join: PiAffine,
    /// Assurance of the whole-ray conclusion.
    pub conclusion: CheckedUnionRayConclusion,
}

/// A complete constant-width union with one proposed relative period.
#[derive(Clone, Debug)]
pub struct UnionRelativePeriodProposal {
    /// Complete closed fundamental window including both seam times.
    pub fundamental: UnionWindowProposal,
    /// Exact positive period in the original time coordinate.
    pub period: PiAffine,
    /// Common exact phase drift per unit original time.
    pub drift: PiAffine,
    /// Ordered exact integer windings for every represented child.
    pub windings: Vec<Rational>,
}

/// Requested whole-ray outcome under a common relative period.
#[derive(Clone, Copy, Debug)]
pub enum UnionRelativeClaim<'a> {
    /// Outer Full on every fundamental and repeated time.
    OuterFullRay,
    /// Lifted physical Full on every fundamental and repeated time.
    PhysicalFullRay {
        /// Total original Lift for every represented future leaf.
        lifts: &'a [Handle],
    },
    /// A complete outer gap recurring arbitrarily late.
    RecurringOuterGap {
        /// Checked gap position in the closed fundamental window.
        witness: UnionGapSelector,
    },
}

/// Periodic whole-ray assurance or unbounded physical exclusion.
#[derive(Clone, Debug, Eq, PartialEq)]
#[expect(
    clippy::large_enum_variant,
    reason = "the exact checked gap stays with its conclusion"
)]
pub enum CheckedRelativeConclusion {
    /// Outer union is Full on the whole original ray.
    OuterFullRay,
    /// Physical union is Full on the whole original ray.
    PhysicalFullRay,
    /// Checked outer gaps recur, so no finite physical sufficient start exists.
    InfinitePhysicalHorizon(CheckedUnionGap),
}

/// A checked relative-period law scoped to one original future ray.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedRelativeRay {
    /// Original future reference.
    pub start: PiAffine,
    /// Exact positive common period.
    pub period: PiAffine,
    /// Whole-ray conclusion.
    pub conclusion: CheckedRelativeConclusion,
}

/// Price the two endpoint clones and fixed conclusion assembly.
fn growth_copy_work(start_bytes: u64, end_bytes: u64) -> Result<u64, Fault> {
    start_bytes
        .checked_add(end_bytes)
        .and_then(|bytes| bytes.checked_add(4))
        .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))
}

/// Admit concrete storage before charging the logical copy on the caller ledger.
fn admit_growth_copy(start_bytes: u64, end_bytes: u64, budget: &mut Budget) -> Result<(), Fault> {
    let output = (size_of::<CheckedUnionRay>() as u64)
        .checked_add(start_bytes)
        .and_then(|bytes| bytes.checked_add(end_bytes))
        .ok_or_else(|| Fault::capacity(BudgetKind::OutputBytes, AT))?;
    budget.check(BudgetKind::OutputBytes, output, AT)?;
    budget.work(growth_copy_work(start_bytes, end_bytes)?, AT)
}

/// Replay only the authenticated complete inventory needed by a ray law.
fn replay_for_ray(
    cas: &mut Cas,
    receipt: &service::Receipt,
    expected: &service::ExpectedUnionRequest,
    budget: &mut Budget,
) -> Result<wire::ReplayedInventory, Fault> {
    budget.work(1, AT)?;
    receipt.claim(cas, budget)?;
    let encoded = cas.lc_future_union_wire(receipt.judgment(), budget)?;
    budget.check(BudgetKind::StagedPayloadBytes, encoded.len() as u64, AT)?;
    budget.work(
        (encoded.len() as u64).checked_add(3).ok_or_else(invalid)?,
        AT,
    )?;
    let mut owned = Vec::new();
    owned
        .try_reserve_exact(encoded.len())
        .map_err(|_| Fault::allocation(AT))?;
    owned.extend_from_slice(encoded);
    budget.with_retained_payload(owned.len() as u64, AT, |budget| {
        wire::replay_inventory(cas, &expected.borrowed(), &owned, budget)
    })
}

/// Logical output size of an already checked gap.
fn checked_gap_bytes(gap: &CheckedUnionGap) -> u64 {
    match gap {
        CheckedUnionGap::Singleton { at, phase } => {
            endpoint_bytes(at).saturating_add(endpoint_bytes(phase))
        }
        CheckedUnionGap::Open {
            start,
            end,
            phase_intercept,
            phase_slope,
        } => endpoint_bytes(start)
            .saturating_add(endpoint_bytes(end))
            .saturating_add(endpoint_bytes(phase_intercept))
            .saturating_add(rational_bytes(phase_slope)),
    }
}

impl Cas {
    /// Join complete finite Full faces to one checked growing-image tail.
    ///
    /// The finite and tail checks meet at the same included original time.
    /// A physical conclusion also checks total original Lifts on every finite
    /// image and on the selected one-branch tail.
    ///
    /// # Errors
    /// Refuses a gap, missing Lift, foreign child, discontinuous join,
    /// narrowing tail or an exhausted caller resource limit.
    pub fn check_lc_future_union_growth_ray(
        &mut self,
        receipt: &service::Receipt,
        expected: &service::ExpectedUnionRequest,
        proposal: &UnionGrowthProposal,
        claim: UnionGrowthClaim<'_>,
        budget: &mut Budget,
    ) -> Result<CheckedUnionRay, Fault> {
        let mut visited = 0_u64;
        let result = (|| {
            budget.work(1, AT)?;
            let finite_claim = match claim {
                UnionGrowthClaim::OuterFullRay => UnionWindowClaim::OuterFull,
                UnionGrowthClaim::PhysicalFullRay { lifts } => {
                    UnionWindowClaim::PhysicalFull { lifts }
                }
            };
            self.check_lc_future_union_window(
                receipt,
                expected,
                &proposal.window,
                finite_claim,
                budget,
            )?;
            let replayed = replay_for_ray(self, receipt, expected, budget)?;
            let pi = pi_authority(expected, budget)?;
            let view = replayed.checked.view_parts(
                &replayed.children,
                &replayed.nodes,
                &expected.branches,
            );
            let (_, child, branch) = view.leaf_binding(proposal.tail_leaf as usize)?;
            visited = 1;
            if branch[1] != 0 {
                return Err(invalid());
            }
            budget.work(replayed.children.len() as u64, AT)?;
            let position = replayed
                .children
                .iter()
                .position(|candidate| candidate.handle() == child.handle())
                .ok_or_else(invalid)?;
            let request = expected.children.get(position).ok_or_else(invalid)?;
            let tail = growth::check_outer_growth_tail_from_lines(
                request,
                child,
                &proposal.window.end,
                view.child_lines(position)?,
                &pi,
                budget,
            )?;
            window::check_join_times(
                &proposal.window.start,
                &proposal.window.end,
                &tail,
                &expected.start,
                &pi,
                budget,
            )?;
            admit_growth_copy(
                endpoint_bytes(&proposal.window.start),
                endpoint_bytes(&proposal.window.end),
                budget,
            )?;
            Ok(CheckedUnionRay {
                start: proposal.window.start.clone(),
                join: proposal.window.end.clone(),
                conclusion: match claim {
                    UnionGrowthClaim::OuterFullRay => CheckedUnionRayConclusion::OuterFullRay,
                    UnionGrowthClaim::PhysicalFullRay { .. } => {
                        CheckedUnionRayConclusion::PhysicalFullRay
                    }
                },
            })
        })();
        tracing::event!(
            name: "nrz.layout",
            target: "nrz::work",
            tracing::Level::TRACE,
            family = "cas.future-union",
            operation = "check growing union ray",
            tariff_revision = 1_u64,
            phase = "tail",
            action = "record-visit",
            count = visited,
            unit = "records",
            outcome = if result.is_ok() { "completed" } else { "refused" },
            complete = true,
            loss = false
        );
        result
    }

    /// Check a complete constant-width relative-period whole-ray law.
    ///
    /// A recurring checked outer gap excludes phases at unbounded original
    /// times. Physical Full requires a total original Lift for each leaf.
    ///
    /// # Errors
    /// Refuses an unproved period identity, changed seam, incomplete face,
    /// missing Lift or exhausted caller resources.
    pub fn check_lc_future_union_relative_period(
        &mut self,
        receipt: &service::Receipt,
        expected: &service::ExpectedUnionRequest,
        proposal: &UnionRelativePeriodProposal,
        claim: UnionRelativeClaim<'_>,
        budget: &mut Budget,
    ) -> Result<CheckedRelativeRay, Fault> {
        let mut visited = 0_u64;
        let result = (|| {
            budget.work(1, AT)?;
            let end = {
                let replayed = replay_for_ray(self, receipt, expected, budget)?;
                let pi = pi_authority(expected, budget)?;
                if expected
                    .children
                    .iter()
                    .any(|child| child.branches.len() != 1)
                {
                    return Err(invalid());
                }
                let view = replayed.checked.view_parts(
                    &replayed.children,
                    &replayed.nodes,
                    &expected.branches,
                );
                relative::check_relative_period(
                    view.lines(),
                    &expected.start,
                    &proposal.period,
                    &proposal.drift,
                    &proposal.windings,
                    &pi,
                    budget,
                )?
            };
            visited = proposal.windings.len() as u64;
            if proposal.fundamental.start != expected.start || proposal.fundamental.end != end {
                return Err(invalid());
            }
            let finite_claim = match claim {
                UnionRelativeClaim::OuterFullRay => UnionWindowClaim::OuterFull,
                UnionRelativeClaim::PhysicalFullRay { lifts } => {
                    UnionWindowClaim::PhysicalFull { lifts }
                }
                UnionRelativeClaim::RecurringOuterGap { witness } => {
                    UnionWindowClaim::OuterGap { witness }
                }
            };
            let finite = self.check_lc_future_union_window(
                receipt,
                expected,
                &proposal.fundamental,
                finite_claim,
                budget,
            )?;
            let conclusion = match (claim, finite.conclusion) {
                (UnionRelativeClaim::OuterFullRay, CheckedUnionWindowConclusion::OuterFull) => {
                    CheckedRelativeConclusion::OuterFullRay
                }
                (
                    UnionRelativeClaim::PhysicalFullRay { .. },
                    CheckedUnionWindowConclusion::PhysicalFull,
                ) => CheckedRelativeConclusion::PhysicalFullRay,
                (
                    UnionRelativeClaim::RecurringOuterGap { .. },
                    CheckedUnionWindowConclusion::OuterGap(gap),
                ) => CheckedRelativeConclusion::InfinitePhysicalHorizon(gap),
                _ => return Err(invalid()),
            };
            let gap = match &conclusion {
                CheckedRelativeConclusion::InfinitePhysicalHorizon(gap) => checked_gap_bytes(gap),
                _ => 0,
            };
            let output = (size_of::<CheckedRelativeRay>() as u64)
                .saturating_add(endpoint_bytes(&proposal.fundamental.start))
                .saturating_add(endpoint_bytes(&proposal.period))
                .saturating_add(gap);
            budget.check(BudgetKind::OutputBytes, output, AT)?;
            budget.work(
                endpoint_bytes(&proposal.fundamental.start)
                    .saturating_add(endpoint_bytes(&proposal.period))
                    .saturating_add(4),
                AT,
            )?;
            Ok(CheckedRelativeRay {
                start: proposal.fundamental.start.clone(),
                period: proposal.period.clone(),
                conclusion,
            })
        })();
        tracing::event!(
            name: "nrz.layout",
            target: "nrz::work",
            tracing::Level::TRACE,
            family = "cas.future-union",
            operation = "check relative union ray",
            tariff_revision = 1_u64,
            phase = "period",
            action = "record-visit",
            count = visited,
            unit = "records",
            outcome = if result.is_ok() { "completed" } else { "refused" },
            complete = true,
            loss = false
        );
        result
    }
}

/// Exercise lengths beyond the range admitted by the preceding window.
#[cfg(test)]
mod tests {
    use super::{
        AT, Budget, BudgetKind, CheckedUnionRay, Fault, admit_growth_copy, growth_copy_work,
    };
    use crate::budget::Limits;
    use std::mem::size_of;

    /// Each checked sum refuses arithmetic overflow on its own account.
    /// ´test:unit:lc-future-union-growth-copy-overflow´
    #[test]
    fn growth_copy_overflow() -> Result<(), Fault> {
        let mut budget = Budget::new(Limits::blind_cubic())?;
        budget.work(17, AT)?;
        let layout = size_of::<CheckedUnionRay>() as u64;
        for start in [u64::MAX, u64::MAX - layout] {
            assert_eq!(
                admit_growth_copy(start, 1, &mut budget),
                Err(Fault::capacity(BudgetKind::OutputBytes, AT))
            );
        }
        assert_eq!(growth_copy_work(u64::MAX - 5, 1)?, u64::MAX);
        for start in [u64::MAX, u64::MAX - 4] {
            assert_eq!(
                growth_copy_work(start, 1),
                Err(Fault::capacity(BudgetKind::Work, AT))
            );
        }
        assert_eq!(budget.usage().work, 17);
        Ok(())
    }

    /// Output admission precedes cumulative Work even with observation enabled.
    /// ´test:unit:lc-future-union-growth-copy-admission´
    #[test]
    fn growth_copy_admission() -> Result<(), Fault> {
        use crate::testing::work_trace::{observed, without_observation};

        let output = size_of::<CheckedUnionRay>() as u64 + 12;
        for (limit, work, expected) in [
            (
                output - 1,
                32,
                Err(Fault::exhausted(
                    BudgetKind::OutputBytes,
                    output - 1,
                    output,
                    AT,
                )),
            ),
            (
                output,
                32,
                Err(Fault::exhausted(BudgetKind::Work, 32, 33, AT)),
            ),
            (output, 33, Ok(())),
        ] {
            let attempt = || {
                let mut budget = Budget::new(Limits {
                    output_bytes: limit,
                    work,
                    ..Limits::blind_cubic()
                })?;
                budget.work(17, AT)?;
                let result = admit_growth_copy(5, 7, &mut budget);
                Ok::<_, Fault>((result, budget.usage().work))
            };
            let plain = without_observation(attempt)?;
            let (traced, _) = observed(32, attempt);
            assert_eq!(plain, traced?);
            assert_eq!(plain.1, if expected.is_ok() { 33 } else { 17 });
            assert_eq!(plain.0, expected);
        }
        Ok(())
    }
}
