// SPDX-License-Identifier: AGPL-3.0-only
//! Complete finite outer inventory from retained plain-timing branch proofs.

mod portable;
mod verdict;
pub use portable::{
    LcJointPortableAssurance, LcJointPortableConclusion, LcJointPortableDomain,
    LcJointPortableRoute, LcJointPortableVerdict, LcJointVerdictRequest,
};
pub use verdict::{
    LcJointGrowthVerdict, LcJointRelativeClaim, LcJointRelativeOutcome, LcJointRelativeVerdict,
    LcJointUnionScope, LcJointWindowClaim, LcJointWindowVerdict,
};

use super::bridge::LcJointBridgeDirection;
use super::storage;
use super::union_bridge::{
    LcJointProvedUnionBranchBridge, LcJointUnionBranchBridge, turn_inventory, turn_tuple,
};
use super::{LcJointOriginal, LcJointOriginalError, LcJointOriginalRequest, LcSampleTimes};
use crate::Budget;
use nrz_cas::enclosure::{
    ExpectedUnionRequest, LcFutureUnionReceipt, StagedSelectorLevel, StagedSelectorTree,
    StagedUnionConstructionRequest, UnionBridgeEvidence, UnionRootBranchBinding,
    lc_affine_fibre::PiAffine, lc_future_ray::FutureRaySource,
};
use nrz_cas::limits::BudgetKind;
use nrz_cas::{Handle, Location, Rational};

/// Resource site for the finite physical inventory.
const AT: Location = Location::new("LC joint finite union");

/// One leaf in row-major order, with a proved forward bridge.
#[derive(Clone, Copy, Debug)]
pub struct LcJointFiniteUnionBranch<'a> {
    /// Complete selected turn tuple.
    pub turns: &'a [i64],
    /// Checked bridge preparation for this leaf.
    pub prepared: &'a LcJointUnionBranchBridge,
    /// Proved original-to-child direction.
    pub forward: &'a LcJointProvedUnionBranchBridge,
    /// Optional proved child-to-original direction.
    pub lifting: Option<&'a LcJointProvedUnionBranchBridge>,
}

/// Complete ordered finite branch proposal.
#[derive(Debug)]
pub struct LcJointFiniteUnionRequest<'a> {
    /// Retained physical original request.
    pub original: &'a LcJointOriginalRequest<'a>,
    /// Every Cartesian leaf in row-major order.
    pub branches: &'a [LcJointFiniteUnionBranch<'a>],
}

/// Sealed checked complete finite outer inventory.
#[derive(Debug)]
pub struct LcJointFiniteUnion {
    /// Retained physical source allocation.
    source: LcSampleTimes,
    /// Receiving store question context.
    context: Handle,
    /// Independent expected mathematical inventory.
    expected: ExpectedUnionRequest,
    /// Store-qualified checked union receipt.
    receipt: LcFutureUnionReceipt,
    /// Optional proved reverse bridges in leaf order.
    lifting: Vec<Option<nrz_cas::enclosure::ProducedBridge>>,
    /// Preflighted direct owner allowance, excluding the physical source.
    bytes: u64,
}

/// Authenticated exact ray lines for one original finite-union leaf.
#[derive(Clone, Copy, Debug)]
pub struct LcJointFiniteUnionRay<'a> {
    /// Ordered Integer selector values for this leaf.
    pub turns: &'a [nrz_cas::Rational],
    /// Original future coordinate form.
    pub form: nrz_cas::enclosure::lc_future_ray::FutureRayForm,
    /// Rational beginning of this child's certified ray.
    pub reference: &'a nrz_cas::Rational,
    /// Exact affine-pi safe reference.
    pub safe_reference: &'a PiAffine,
    /// Lower rate and intercept.
    pub lower: &'a [PiAffine; 2],
    /// Upper rate and intercept.
    pub upper: &'a [PiAffine; 2],
    /// A proved reverse direction is retained for this leaf.
    pub lifting: bool,
}

impl LcJointFiniteUnion {
    /// Independently expected finite inventory claim.
    #[must_use]
    pub const fn expected(&self) -> &ExpectedUnionRequest {
        &self.expected
    }

    /// Store-qualified checked union receipt.
    #[must_use]
    pub const fn receipt(&self) -> &LcFutureUnionReceipt {
        &self.receipt
    }

    /// Optional proved reverse directions in leaf order.
    #[must_use]
    pub fn lifting(&self) -> &[Option<nrz_cas::enclosure::ProducedBridge>] {
        &self.lifting
    }

    /// Conservative direct retained owner allowance, excluding the physical source.
    #[must_use]
    pub fn retained_payload_bytes(&self) -> u64 {
        self.bytes
            .saturating_add(size_of::<Self>() as u64)
            .saturating_add(self.expected.heap_bytes())
    }

    /// Conservative physical source ownership for downstream numerical lowering.
    #[must_use]
    pub fn source_payload_bytes(&self) -> u64 {
        self.source.retained_payload_bytes()
    }

    /// Borrow one checked child ray after authenticating the physical owner and graph.
    /// # Errors
    /// Refuses a foreign owner, invalid child or exhausted caller ledger.
    pub fn branch_ray<'a>(
        &'a self,
        original: &'a LcJointOriginal,
        index: usize,
        budget: &mut Budget,
    ) -> Result<LcJointFiniteUnionRay<'a>, LcJointOriginalError> {
        self.check_owner(original, budget)?;
        let (request, proposal) = self.receipt.child_ray(original.store(), index, budget)?;
        let low = proposal
            .vertices
            .get(proposal.low as usize)
            .ok_or(LcJointOriginalError::Mismatch)?;
        let high = proposal
            .vertices
            .get(proposal.high as usize)
            .ok_or(LcJointOriginalError::Mismatch)?;
        let width = self.expected.selectors.len();
        let start = index
            .checked_mul(width)
            .ok_or(LcJointOriginalError::Mismatch)?;
        let end = start
            .checked_add(width)
            .ok_or(LcJointOriginalError::Mismatch)?;
        let turns = self
            .expected
            .values
            .get(start..end)
            .ok_or(LcJointOriginalError::Mismatch)?;
        Ok(LcJointFiniteUnionRay {
            turns,
            form: request.form,
            reference: &request.reference,
            safe_reference: &request.safe_reference,
            lower: &low.point,
            upper: &high.point,
            lifting: self.lifting.get(index).and_then(Option::as_ref).is_some(),
        })
    }

    /// Authenticate this finite inventory against its original and receiving store.
    ///
    /// # Errors
    /// Refuses a foreign physical allocation, changed graph, or exhausted ledger.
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
        original.check_graph(original.store(), original.question(), budget)?;
        if self.receipt.claim(original.store(), budget)? != &self.expected {
            return Err(LcJointOriginalError::Mismatch);
        }
        Ok(())
    }

    /// Replay portable evidence against this owner's independent expected claim.
    ///
    /// # Errors
    /// Refuses a foreign owner, changed claim, malformed wire, or exhausted ledger.
    pub fn replay_certificate(
        &self,
        original: &mut LcJointOriginal,
        bytes: &[u8],
        budget: &mut Budget,
    ) -> Result<LcFutureUnionReceipt, LcJointOriginalError> {
        self.check_owner(original, budget)?;
        Ok(original
            .cas
            .check_lc_future_union(&self.expected, bytes, budget)?)
    }

    /// Export the canonical portable finite inventory certificate.
    ///
    /// # Errors
    /// Refuses a foreign owner or exhausted export limits.
    pub fn certificate(
        &self,
        original: &LcJointOriginal,
        budget: &mut Budget,
    ) -> Result<Vec<u8>, LcJointOriginalError> {
        self.check_owner(original, budget)?;
        Ok(original
            .store()
            .export_lc_future_union(&self.receipt, budget)?)
    }
}

/// Check the prepared and proved direction evidence before mutation.
fn check_branch(
    original: &LcJointOriginal,
    item: &LcJointFiniteUnionBranch<'_>,
    index: u32,
    budget: &mut Budget,
) -> Result<(), LcJointOriginalError> {
    item.prepared.check_owner(original, budget)?;
    item.forward.check_owner(original, budget)?;
    let forward = item.forward.direction() == LcJointBridgeDirection::Forward;
    let positions =
        item.prepared.claim().branch == [index, 0] && item.forward.claim().branch == [index, 0];
    let child = item.prepared.child().handle() == item.forward.child().handle();
    if !forward
        || !positions
        || !child
        || item.prepared.direction() != LcJointBridgeDirection::Forward
        || item.prepared.claim() != item.forward.claim()
        || item.prepared.selected_turns != item.turns
    {
        return Err(LcJointOriginalError::Mismatch);
    }
    if let Some(lifting) = item.lifting {
        lifting.check_owner(original, budget)?;
        let mut claim = item.forward.claim().clone();
        claim.direction = 1;
        if lifting.direction() != LcJointBridgeDirection::Lifting
            || lifting.claim() != &claim
            || lifting.child().handle() != item.forward.child().handle()
            || lifting.root_index() != index
        {
            return Err(LcJointOriginalError::Mismatch);
        }
    }
    Ok(())
}

impl LcJointOriginal {
    /// Construct a checked complete finite outer branch inventory.
    ///
    /// This does not establish physical Full status or an eventual horizon.
    /// Each required unsplit turn tuple must have a proved forward direction.
    ///
    /// # Errors
    /// Refuses incomplete or foreign evidence and exhausted caller limits.
    pub fn construct_finite_union(
        &mut self,
        request: &LcJointFiniteUnionRequest<'_>,
        budget: &mut Budget,
    ) -> Result<LcJointFiniteUnion, LcJointOriginalError> {
        let mut visited = 0_u64;
        let result = match budget.work(1, AT) {
            Ok(()) => self.construct_finite_union_inner(request, &mut visited, budget),
            Err(error) => Err(error.into()),
        };
        tracing::event!(
            name: "nrz.layout",
            target: "nrz::work",
            tracing::Level::TRACE,
            family = "bindings.lc-joint-finite-union",
            operation = "construct finite union",
            tariff_revision = 1_u64,
            phase = "build",
            action = "record-visit",
            count = visited,
            unit = "records",
            outcome = if result.is_ok() { "completed" } else { "refused" },
            complete = true,
            loss = false
        );
        result
    }

    /// Preflight physical ownership, exact leaf order, and wrapper resources.
    #[expect(
        clippy::too_many_lines,
        reason = "The complete checked leaf inventory is one route."
    )]
    fn construct_finite_union_inner(
        &mut self,
        request: &LcJointFiniteUnionRequest<'_>,
        visited: &mut u64,
        budget: &mut Budget,
    ) -> Result<LcJointFiniteUnion, LcJointOriginalError> {
        self.check_expected(request.original, budget)?;
        let first = request
            .branches
            .first()
            .ok_or(LcJointOriginalError::Mismatch)?;
        let (count, _) = turn_inventory(request.original, first.turns, budget)?;
        if request.branches.len() != count as usize {
            return Err(LcJointOriginalError::Mismatch);
        }
        let k = u64::from(count);
        let m = request.original.turn_domains.len() as u64;
        let source_count = self.timing.source_order.len() as u64;
        let records = k.saturating_mul(
            m.saturating_mul(7)
                .saturating_add(source_count)
                .saturating_add(12),
        );
        let copied = storage::literal_bytes(&self.timing, &self.reference)
            .saturating_mul(k.saturating_add(1))
            .saturating_add(k.saturating_mul(m).saturating_mul(8));
        let allocations = k.saturating_mul(8).saturating_add(m.saturating_mul(3));
        let edges = k.saturating_mul(m.saturating_add(4));
        let (lifting_visits, lifting_bytes) = request
            .branches
            .iter()
            .filter_map(|item| item.lifting)
            .fold((0_u64, 0_u64), |(visits, bytes), proof| {
                let transcript = proof.produced().transcript().len() as u64;
                let references = proof.produced().references().len() as u64;
                let handles = references.saturating_mul(std::mem::size_of::<Handle>() as u64);
                (
                    visits.saturating_add(transcript).saturating_add(references),
                    bytes.saturating_add(transcript).saturating_add(handles),
                )
            });
        let work = records
            .saturating_add(records.saturating_mul(2))
            .saturating_add(copied)
            .saturating_add(allocations.saturating_mul(2))
            .saturating_add(edges.saturating_mul(2))
            .saturating_add(lifting_visits);
        budget.work(work, AT)?;
        let output_bytes = records
            .saturating_mul(512)
            .saturating_add(copied.saturating_mul(2))
            .saturating_add(8192)
            .saturating_add(lifting_bytes);
        let staged_bytes = output_bytes.saturating_add(copied.saturating_mul(4));
        budget.check(BudgetKind::StagedPayloadBytes, staged_bytes, AT)?;
        budget.check(BudgetKind::OutputBytes, output_bytes, AT)?;
        budget.with_retained_payload(staged_bytes, AT, |budget| {
            let mut levels = Vec::new();
            let mut children = Vec::new();
            let mut bridges = Vec::new();
            let mut lifting = Vec::new();
            let mut values = Vec::new();
            let mut branches = Vec::new();
            for (index, item) in request.branches.iter().enumerate() {
                let index = u32::try_from(index).map_err(|_| LcJointOriginalError::Unsupported)?;
                let tuple = turn_tuple(index, request.original.turn_domains)?;
                if item.turns != tuple {
                    return Err(LcJointOriginalError::Mismatch);
                }
                check_branch(self, item, index, budget)?;
                if item.prepared.sources != first.prepared.sources {
                    return Err(LcJointOriginalError::Mismatch);
                }
                children.push(item.prepared.child_request.clone());
                bridges.push(item.forward.claim().clone());
                values.extend(
                    tuple
                        .into_iter()
                        .map(|turn| Rational::from_ratio(turn, 1, budget))
                        .collect::<Result<Vec<_>, _>>()?,
                );
                branches.push([index, 0]);
                lifting.push(item.lifting.map(|proof| proof.produced().clone()));
                *visited += 1;
            }
            for (observation, &[low, high]) in request.original.turn_domains.iter().enumerate() {
                let mut equalities = Vec::new();
                for turn in low..=high {
                    let item = request
                        .branches
                        .iter()
                        .find(|item| item.turns[observation] == turn)
                        .ok_or(LcJointOriginalError::Mismatch)?;
                    equalities.push(item.prepared.selector_equalities[observation].clone());
                }
                levels.push(StagedSelectorLevel {
                    selector: self.question.variables[3 + 2 * observation].clone(),
                    lower: Rational::from_ratio(low, 1, budget)?,
                    upper: Rational::from_ratio(high, 1, budget)?,
                    range: first.prepared.selector_ranges[observation].clone(),
                    equalities,
                });
                *visited += 1;
            }
            let source_root = &first.prepared.sources;
            if source_root.branches.len() != count as usize
                || source_root.epoch != self.timing.epoch
                || source_root.reference != self.reference
            {
                return Err(LcJointOriginalError::Mismatch);
            }
            for (index, branch) in source_root.branches.iter().enumerate() {
                let index = u32::try_from(index).map_err(|_| LcJointOriginalError::Unsupported)?;
                let tuple = turn_tuple(index, request.original.turn_domains)?;
                let mut timing = self.timing.clone();
                for (row, turn) in timing.observations.iter_mut().zip(tuple) {
                    row.lift = turn;
                }
                let FutureRaySource::Timing(actual, _) = &branch.source else {
                    return Err(LcJointOriginalError::Mismatch);
                };
                if branch.id != u64::from(index) || branch.shift != 0 || actual != &timing {
                    return Err(LcJointOriginalError::Mismatch);
                }
            }
            let expected = ExpectedUnionRequest {
                question: self.question.clone(),
                sources: first.prepared.sources.clone(),
                domain: self.cas.admissible_region(&self.question.context, budget)?,
                rest: None,
                selectors: levels.iter().map(|level| level.selector.clone()).collect(),
                children,
                bridges,
                values,
                branches,
                start: PiAffine::rational(self.reference.clone()),
            };
            let tree = StagedSelectorTree {
                header: first.prepared.selector_header.clone(),
                base: first.prepared.selector_base.clone(),
                levels,
            };
            let root_certificates: Vec<Vec<u8>> = expected
                .sources
                .branches
                .iter()
                .map(|branch| {
                    let FutureRaySource::Timing(_, certificate) = &branch.source else {
                        return Err(LcJointOriginalError::Unsupported);
                    };
                    Ok(certificate.to_bytes(budget)?)
                })
                .collect::<Result<_, LcJointOriginalError>>()?;
            let root_bindings: Vec<_> = root_certificates
                .iter()
                .map(|bytes| UnionRootBranchBinding::Own(bytes.as_slice()))
                .collect();
            let evidence: Vec<_> = request
                .branches
                .iter()
                .enumerate()
                .map(|(index, item)| {
                    Ok(UnionBridgeEvidence {
                        child: u32::try_from(index)
                            .map_err(|_| LcJointOriginalError::Unsupported)?,
                        claim: item.forward.claim().clone(),
                        transcript: item.forward.produced().transcript(),
                        paths: item.forward.produced().references(),
                    })
                })
                .collect::<Result<_, LcJointOriginalError>>()?;
            let handles: Vec<_> = request
                .branches
                .iter()
                .map(|item| item.forward.child().handle().clone())
                .collect();
            let receipt = self.cas.construct_staged_lc_future_union(
                &StagedUnionConstructionRequest {
                    expected: &expected,
                    children: &handles,
                    root_bindings: &root_bindings,
                    bridges: &evidence,
                    cover: &[],
                    selector_tree: Some(&tree),
                    drafts: &[],
                    existing_proofs: &[],
                    proofs: &[],
                    cover_authorities: &[],
                    selector_facts: &[],
                    wrapper_output_bytes: output_bytes,
                },
                budget,
            )?;
            Ok(LcJointFiniteUnion {
                source: self.source.clone(),
                context: self.question.context.clone(),
                expected,
                receipt,
                lifting,
                bytes: output_bytes,
            })
        })
    }
}
