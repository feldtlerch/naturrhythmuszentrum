// SPDX-License-Identifier: AGPL-3.0-only
//! Portable verdicts use caller-owned typed proposals for canonical replay.
//! Only the inventory frame needs decoding. Re-encoding every field rejects
//! alternate encodings and trailing bytes without a second proposal parser.

use super::{
    AT, ExpectedUnionRequest, PiAffine,
    dependencies::{self, Role},
    invalid,
    service::Receipt,
    verdict::{
        CheckedRelativeConclusion, CheckedUnionGap, CheckedUnionRayConclusion,
        CheckedUnionWindowConclusion, UnionGapSelector, UnionGrowthClaim, UnionGrowthProposal,
        UnionRelativeClaim, UnionRelativePeriodProposal, UnionWindowClaim, UnionWindowProposal,
    },
};
use crate::budget::{Budget, BudgetKind};
use crate::encoding::Encoder;
use crate::graph::Handle;
use crate::{Cas, Fault};
use std::mem::size_of;

/// Independent mathematical request and receiving-store evidence.
#[derive(Clone, Copy, Debug)]
pub enum UnionVerdictRequest<'a> {
    /// Closed finite faces.
    Window(&'a UnionWindowProposal, UnionWindowClaim<'a>),
    /// Complete prefix and sufficient growing tail.
    GrowthRay(&'a UnionGrowthProposal, UnionGrowthClaim<'a>),
    /// Exact recurrence and closed fundamental window.
    RelativePeriod(&'a UnionRelativePeriodProposal, UnionRelativeClaim<'a>),
}

/// Store-authenticated verdict with its graph-owned portable conclusion.
#[derive(Clone, Debug)]
pub struct FutureUnionVerdictReceipt {
    /// Retained checked verdict.
    judgment: Handle,
}

impl FutureUnionVerdictReceipt {
    /// Return the checked verdict handle.
    #[must_use]
    pub const fn judgment(&self) -> &Handle {
        &self.judgment
    }
}

/// Versioned portable envelope.
const MAGIC: &[u8; 8] = b"NRZLFUV1";

/// Encode exact affine coefficients in fixed order.
fn endpoint(out: &mut Encoder<'_>, value: &PiAffine) -> Result<(), Fault> {
    out.number(&value.base)?;
    out.number(&value.pi)
}

/// Encode a checked time stratum and its exact exclusion law.
fn exclusion(out: &mut Encoder<'_>, gap: &CheckedUnionGap) -> Result<(), Fault> {
    match gap {
        CheckedUnionGap::Singleton { at, phase } => {
            out.byte(0)?;
            endpoint(out, at)?;
            endpoint(out, phase)
        }
        CheckedUnionGap::Open {
            start,
            end,
            phase_intercept,
            phase_slope,
        } => {
            out.byte(1)?;
            endpoint(out, start)?;
            endpoint(out, end)?;
            endpoint(out, phase_intercept)?;
            out.number(phase_slope)
        }
    }
}

/// Encode complete finite proposals including the resource cap.
fn window(out: &mut Encoder<'_>, p: &UnionWindowProposal) -> Result<(), Fault> {
    endpoint(out, &p.start)?;
    endpoint(out, &p.end)?;
    out.count(p.wraps.len())?;
    for band in &p.wraps {
        out.number(&band.first)?;
        out.number(&band.last)?;
    }
    out.count(p.cuts.len())?;
    for cut in &p.cuts {
        endpoint(out, cut)?;
    }
    out.unsigned(u64::from(p.max_copies))
}

/// Bind the gap request separately from its computed phase.
fn selector(out: &mut Encoder<'_>, w: UnionGapSelector) -> Result<(), Fault> {
    let (tag, index) = match w {
        UnionGapSelector::Singleton(i) => (0, i),
        UnionGapSelector::Open(i) => (1, i),
    };
    out.byte(tag)?;
    out.unsigned(u64::from(index))
}

impl<'a> UnionVerdictRequest<'a> {
    /// Only physical coverage consumes total lifting evidence.
    const fn lifts(self) -> &'a [Handle] {
        match self {
            Self::Window(_, UnionWindowClaim::PhysicalFull { lifts })
            | Self::GrowthRay(_, UnionGrowthClaim::PhysicalFullRay { lifts })
            | Self::RelativePeriod(_, UnionRelativeClaim::PhysicalFullRay { lifts }) => lifts,
            _ => &[],
        }
    }

    /// Run the owning checker and encode the resulting scoped mathematical law.
    fn prove(
        self,
        cas: &mut Cas,
        receipt: &Receipt,
        expected: &ExpectedUnionRequest,
        out: &mut Encoder<'_>,
    ) -> Result<(), Fault> {
        match self {
            Self::Window(p, c) => {
                out.byte(0)?;
                window(out, p)?;
                if let UnionWindowClaim::OuterGap { witness } = c {
                    out.byte(2)?;
                    selector(out, witness)?;
                } else {
                    out.byte(u8::from(matches!(c, UnionWindowClaim::PhysicalFull { .. })))?;
                }
                let held = out.capacity() as u64;
                let v = out.budget().with_retained_payload(held, AT, |budget| {
                    cas.check_lc_future_union_window(receipt, expected, p, c, budget)
                })?;
                endpoint(out, &v.start)?;
                endpoint(out, &v.end)?;
                match &v.conclusion {
                    CheckedUnionWindowConclusion::OuterFull => out.byte(0),
                    CheckedUnionWindowConclusion::PhysicalFull => out.byte(1),
                    CheckedUnionWindowConclusion::OuterGap(gap) => {
                        out.byte(2)?;
                        exclusion(out, gap)
                    }
                }
            }
            Self::GrowthRay(p, c) => {
                out.byte(1)?;
                window(out, &p.window)?;
                out.unsigned(u64::from(p.tail_leaf))?;
                out.byte(u8::from(matches!(
                    c,
                    UnionGrowthClaim::PhysicalFullRay { .. }
                )))?;
                let held = out.capacity() as u64;
                let v = out.budget().with_retained_payload(held, AT, |budget| {
                    cas.check_lc_future_union_growth_ray(receipt, expected, p, c, budget)
                })?;
                endpoint(out, &v.start)?;
                endpoint(out, &v.join)?;
                out.byte(u8::from(
                    v.conclusion == CheckedUnionRayConclusion::PhysicalFullRay,
                ))
            }
            Self::RelativePeriod(p, c) => {
                out.byte(2)?;
                window(out, &p.fundamental)?;
                endpoint(out, &p.period)?;
                endpoint(out, &p.drift)?;
                out.count(p.windings.len())?;
                for winding in &p.windings {
                    out.number(winding)?;
                }
                if let UnionRelativeClaim::RecurringOuterGap { witness } = c {
                    out.byte(2)?;
                    selector(out, witness)?;
                } else {
                    out.byte(u8::from(matches!(
                        c,
                        UnionRelativeClaim::PhysicalFullRay { .. }
                    )))?;
                }
                let held = out.capacity() as u64;
                let v = out.budget().with_retained_payload(held, AT, |budget| {
                    cas.check_lc_future_union_relative_period(receipt, expected, p, c, budget)
                })?;
                endpoint(out, &v.start)?;
                endpoint(out, &v.period)?;
                match &v.conclusion {
                    CheckedRelativeConclusion::OuterFullRay => out.byte(0),
                    CheckedRelativeConclusion::PhysicalFullRay => out.byte(1),
                    CheckedRelativeConclusion::InfinitePhysicalHorizon(gap) => {
                        // Tag 3 means infinite eventual physical horizon if the original
                        // family is inhabited. Original feasibility remains open.
                        out.byte(3)?;
                        exclusion(out, gap)
                    }
                }
            }
        }
    }
}

/// Reconstruct canonical ordered Lift references using the bridge owner.
fn lift_wire(cas: &Cas, lifts: &[Handle], budget: &mut Budget) -> Result<Vec<u8>, Fault> {
    let n = lifts.len() as u64;
    budget.work(2 + n * 2, AT)?;
    budget.with_retained_payload(n * size_of::<(Role, &Handle)>() as u64, AT, |budget| {
        let mut refs = Vec::new();
        refs.try_reserve_exact(lifts.len())
            .map_err(|_| Fault::allocation(AT))?;
        refs.extend(lifts.iter().map(|h| (Role::Lift, h)));
        dependencies::encode(cas, &refs, budget)
    })
}

/// Read the only producer-sized child frame. The independent request supplies
/// every subsequent field and the complete ordered Lift keys.
fn inventory<'a>(bytes: &'a [u8], budget: &mut Budget) -> Result<&'a [u8], Fault> {
    budget.check(BudgetKind::WitnessBytes, bytes.len() as u64, AT)?;
    budget.work(16, AT)?;
    if !bytes.starts_with(MAGIC) {
        return Err(Fault::invalid(crate::InvalidCode::UnsupportedVersion, AT));
    }
    let n = u64::from_le_bytes(
        bytes
            .get(8..16)
            .ok_or_else(invalid)?
            .try_into()
            .map_err(|_| invalid())?,
    );
    let end = 16_usize
        .checked_add(usize::try_from(n).map_err(|_| invalid())?)
        .ok_or_else(invalid)?;
    bytes.get(16..end).ok_or_else(invalid)
}

impl Cas {
    /// Construct a checked portable verdict from local authenticated evidence.
    ///
    /// Include concurrent caller-owned result storage in publication admission via `wrapper_output_bytes`.
    ///
    /// # Errors
    /// Refuses inconsistent requests, invalid evidence and resource exhaustion.
    pub fn construct_lc_future_union_verdict(
        &mut self,
        receipt: &Receipt,
        expected: &ExpectedUnionRequest,
        request: UnionVerdictRequest<'_>,
        wrapper_output_bytes: u64,
        budget: &mut Budget,
    ) -> Result<FutureUnionVerdictReceipt, Fault> {
        observe("construct portable verdict", budget, |budget, visited| {
            let verdict = self.transaction(budget, |cas, budget| {
                cas.publish_verdict(
                    receipt,
                    expected,
                    request,
                    None,
                    wrapper_output_bytes,
                    budget,
                )
            })?;
            *visited = 1;
            Ok(verdict)
        })
    }

    /// Export the authenticated canonical verdict and all portable inputs.
    ///
    /// # Errors
    /// Refuses foreign or stale judgments and insufficient resources.
    pub fn export_lc_future_union_verdict(
        &self,
        receipt: &FutureUnionVerdictReceipt,
        budget: &mut Budget,
    ) -> Result<Vec<u8>, Fault> {
        observe("export portable verdict", budget, |budget, visited| {
            budget.work(1, AT)?;
            let wire = self.verdict_wire(receipt.judgment(), budget)?;
            *visited = 1;
            let n = wire.len() as u64;
            budget.check(
                BudgetKind::OutputBytes,
                self.lc_future_union_output_bytes(n),
                AT,
            )?;
            budget.check(BudgetKind::StagedPayloadBytes, n, AT)?;
            budget.work(n + 2, AT)?;
            let mut copy = Vec::new();
            copy.try_reserve_exact(wire.len())
                .map_err(|_| Fault::allocation(AT))?;
            copy.extend_from_slice(wire);
            Ok(copy)
        })
    }

    /// Replay the inventory and compare canonical evidence in the receiving store.
    /// Reserve `wrapper_output_bytes` alongside the published judgment.
    /// Physical requests supply receiving-store checked Lifts in reached leaf order.
    ///
    /// # Errors
    /// Refuses malformed evidence, mismatched requests and insufficient resources.
    pub fn check_lc_future_union_verdict(
        &mut self,
        expected: &ExpectedUnionRequest,
        request: UnionVerdictRequest<'_>,
        wire: &[u8],
        wrapper_output_bytes: u64,
        budget: &mut Budget,
    ) -> Result<FutureUnionVerdictReceipt, Fault> {
        observe("replay portable verdict", budget, |budget, visited| {
            budget.work(1, AT)?;
            let child = inventory(wire, budget)?;
            *visited = 1;
            self.transaction(budget, |cas, budget| {
                let receipt = cas.check_lc_future_union(expected, child, budget)?;
                cas.publish_verdict(
                    &receipt,
                    expected,
                    request,
                    Some(wire),
                    wrapper_output_bytes,
                    budget,
                )
            })
        })
    }

    /// Keep inventory, ordered proof bytes and replay scratch simultaneously bounded.
    fn publish_verdict(
        &mut self,
        receipt: &Receipt,
        expected: &ExpectedUnionRequest,
        request: UnionVerdictRequest<'_>,
        candidate: Option<&[u8]>,
        wrapper_output_bytes: u64,
        budget: &mut Budget,
    ) -> Result<FutureUnionVerdictReceipt, Fault> {
        budget.work(1, AT)?;
        let child = receipt.certificate(self, budget)?;
        budget.with_retained_payload(child.capacity() as u64, AT, |budget| {
            let proofs = lift_wire(self, request.lifts(), budget)?;
            budget.with_retained_payload(proofs.capacity() as u64, AT, |budget| {
                let mut out = Encoder::witness(budget, AT);
                out.raw(MAGIC)?;
                out.raw(&(child.len() as u64).to_le_bytes())?;
                out.raw(&child)?;
                out.count(proofs.len())?;
                out.raw(&proofs)?;
                let held = out.len() as u64;
                out.budget().work(7, AT)?;
                let prefix = out.finish();
                budget.with_retained_payload(prefix.capacity() as u64, AT, |budget| {
                    let mut fields = Encoder::witness(budget, AT);
                    request.prove(self, receipt, expected, &mut fields)?;
                    let suffix = fields.finish();
                    budget.with_retained_payload(suffix.capacity() as u64, AT, |budget| {
                        let mut full = Encoder::witness(budget, AT);
                        full.raw(&prefix)?;
                        full.raw(&suffix)?;
                        let wire = full.finish();
                        budget.work(held + suffix.len() as u64 + 4, AT)?;
                        if candidate.is_some_and(|bytes| bytes != wire) {
                            return Err(invalid());
                        }
                        let judgment =
                            budget.with_retained_payload(wire.capacity() as u64, AT, |budget| {
                                self.retain_lc_future_union_verdict(
                                    &expected.question.context,
                                    &wire,
                                    receipt.judgment(),
                                    request.lifts(),
                                    wrapper_output_bytes,
                                    budget,
                                )
                            })?;
                        Ok(FutureUnionVerdictReceipt { judgment })
                    })
                })
            })
        })
    }
}

/// Report one verdict record only after its inspection succeeded.
fn observe<T>(
    operation: &'static str,
    budget: &mut Budget,
    run: impl FnOnce(&mut Budget, &mut u64) -> Result<T, Fault>,
) -> Result<T, Fault> {
    let mut visited = 0_u64;
    let result = budget.with_work_phase("future union", operation, |budget| {
        run(budget, &mut visited)
    });
    tracing::event!(
        name:"nrz.layout",
        target:"nrz::work",
        tracing::Level::TRACE,
        family="cas.future-union",
        operation=operation,
        tariff_revision=1_u64,
        phase="portable",
        action="record-visit",
        count = visited,
        unit="records",
        outcome=if result.is_ok(){"completed"}else{"refused"},
        complete=true,
        loss=false
    );
    result
}
