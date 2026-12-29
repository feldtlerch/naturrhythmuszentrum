// SPDX-License-Identifier: AGPL-3.0-only
//! Checked reciprocal-root forward cuts beside the rational pi floor cover.

mod arc;
mod cuts;
mod endpoints;

pub use arc::{ForwardArcEndpoint, PiForwardCutArc};
pub use endpoints::ReciprocalRootEndpoint;

use super::PiIntervalCover;
use crate::limits::{Budget, BudgetKind};
use crate::pi_bounds::{CheckedPiBounds, PiBoundCertificate};
use crate::{Fault, InvalidCode, Location, Rational};
use std::cmp::Ordering;

/// Diagnostic boundary for the exact cut owner.
const AT: Location = Location::new("reciprocal-root pi forward cut");

/// Exact comparison of a lifted endpoint with a candidate full-turn face.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ForwardCutRelation {
    /// The lifted endpoint is strictly below the face.
    Below,
    /// The lifted endpoint coincides with the face.
    On,
    /// The lifted endpoint is strictly above the face.
    Above,
}

/// A proved comparison or a retained obligation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ForwardCutDisposition {
    /// The face relation follows from exact evidence.
    Resolved(ForwardCutRelation),
    /// The current finite evidence does not separate the face.
    Unresolved,
}

/// Which original lifted endpoint is being compared.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ForwardCutEnd {
    /// Lower original endpoint.
    Lower,
    /// Upper original endpoint.
    Upper,
}

/// One sparse endpoint-to-face comparison, never a per-cycle arc.
#[derive(Clone, Debug)]
pub struct ForwardEndpointCut {
    /// Original endpoint selected for this comparison.
    end: ForwardCutEnd,
    /// Signed integer face index.
    face: Rational,
    /// Proved relation or unresolved obligation.
    disposition: ForwardCutDisposition,
}

impl ForwardEndpointCut {
    /// Original endpoint selected for this comparison.
    #[must_use]
    pub const fn end(&self) -> ForwardCutEnd {
        self.end
    }

    /// Exact integer index of the face at two pi times this index.
    #[must_use]
    pub const fn face(&self) -> &Rational {
        &self.face
    }

    /// Checked relation or unresolved obligation.
    #[must_use]
    pub const fn disposition(&self) -> ForwardCutDisposition {
        self.disposition
    }
}

/// An exact expression owner and complete rational outer candidate family.
#[derive(Clone, Debug)]
pub struct PiForwardCutCover {
    /// Original exact lifted endpoint expressions.
    endpoints: [ReciprocalRootEndpoint; 2],
    /// Original positive product enclosure.
    product_bounds: [Rational; 2],
    /// Checked positive root brackets over the whole product enclosure.
    brackets: [[Rational; 2]; 2],
    /// Tightest checked root bounds for each endpoint product.
    tightened_brackets: [[Rational; 2]; 2],
    /// Caller supplied outer lifted interval.
    outer_lifted: [Rational; 2],
    /// Complete candidate integer range.
    candidate_cycles: [Rational; 2],
    /// Checked rational outer floor cover.
    outer: PiIntervalCover,
    /// Sparse endpoint face obligations.
    cuts: Vec<ForwardEndpointCut>,
    /// Whether all relevant endpoint faces were decided.
    complete: bool,
    /// Whether the original lower expression is proved no greater than the upper.
    ordered: bool,
    /// Conservative retained ownership.
    bytes: u64,
}

impl PiForwardCutCover {
    /// Check original expressions, squared root evidence, outer containment and pi.
    ///
    /// Work charges each validation, sparse face decision and attempted root proposal;
    /// exact rational operations charge their own arithmetic ledger. The caller observes
    /// failed proposals on the same cumulative ledger, as specified by
    /// (`dec:nrz:lc-forward-nonsquare-resources`) and
    /// (`dec:nrz:work-observation-choice-record`).
    /// # Errors
    /// Refuses malformed evidence, incomplete candidate ranges and exhausted resources.
    #[expect(
        clippy::too_many_lines,
        reason = "validation and staged ownership share one admission"
    )]
    #[expect(
        clippy::too_many_arguments,
        reason = "complete original cut evidence enters one checker"
    )]
    pub fn check(
        endpoints: [ReciprocalRootEndpoint; 2],
        product_bounds: [Rational; 2],
        brackets: [[Rational; 2]; 2],
        outer_lifted: [Rational; 2],
        candidate_cycles: [Rational; 2],
        pi: &PiBoundCertificate,
        max_proposals: u32,
        budget: &mut Budget,
    ) -> Result<Self, Fault> {
        budget.work(1, AT)?;
        for value in product_bounds
            .iter()
            .chain(brackets.iter().flatten())
            .chain(&outer_lifted)
            .chain(&candidate_cycles)
        {
            value.check(budget, AT)?;
            budget.work(1, AT)?;
        }
        if product_bounds[0].is_negative()
            || product_bounds[0].is_zero()
            || product_bounds[0].compare(&product_bounds[1], budget)? == Ordering::Greater
            || outer_lifted[0].compare(&outer_lifted[1], budget)? == Ordering::Greater
        {
            return Err(invalid(InvalidCode::DecisionBox));
        }
        for (endpoint, bracket) in endpoints.iter().zip(&brackets) {
            let product = endpoint.parts().2;
            if bracket[0].is_negative()
                || bracket[0].is_zero()
                || bracket[0].compare(&bracket[1], budget)? == Ordering::Greater
                || bracket[0]
                    .pow(2, budget)?
                    .compare(&product_bounds[0], budget)?
                    == Ordering::Greater
                || product_bounds[1].compare(&bracket[1].pow(2, budget)?, budget)?
                    == Ordering::Greater
                || product.compare(&product_bounds[0], budget)? == Ordering::Less
                || product.compare(&product_bounds[1], budget)? == Ordering::Greater
            {
                return Err(invalid(InvalidCode::DecisionBox));
            }
            let bounds = if let Some(value) = endpoint.rational() {
                [value.clone(), value.clone()]
            } else {
                endpoint.bounds(bracket, budget)?
            };
            if bounds[0].compare(&outer_lifted[0], budget)? == Ordering::Less
                || bounds[1].compare(&outer_lifted[1], budget)? == Ordering::Greater
            {
                return Err(invalid(InvalidCode::EndpointMismatch));
            }
        }
        let rational = match (endpoints[0].rational(), endpoints[1].rational()) {
            (Some(lower), Some(upper)) => Some([lower.clone(), upper.clone()]),
            _ => None,
        };
        if let Some(exact) = &rational
            && exact[0].compare(&exact[1], budget)? == Ordering::Greater
        {
            return Err(invalid(InvalidCode::DecisionBox));
        }
        let ordered = endpoint_order(&endpoints, &brackets, rational.is_some(), budget)?;
        let interval = rational.unwrap_or_else(|| outer_lifted.clone());
        let mut owned_preflight = 512_u64;
        for value in endpoints
            .iter()
            .flat_map(|endpoint| {
                let (alpha, time, product) = endpoint.parts();
                let values: [&Rational; 3] = (alpha, time, product).into();
                values.into_iter().chain(endpoint.rational())
            })
            .chain(product_bounds.iter())
            .chain(brackets.iter().flatten())
            .chain(&outer_lifted)
            .chain(&candidate_cycles)
        {
            owned_preflight = owned_preflight.saturating_add(rational_bytes(value));
        }
        let root_limb_limit = budget
            .limits()
            .component_bits
            .div_ceil(8)
            .saturating_mul(2)
            .saturating_add(128);
        owned_preflight = owned_preflight.saturating_add(root_limb_limit.saturating_mul(4));
        budget.check(BudgetKind::StagedPayloadBytes, owned_preflight, AT)?;
        let outer = budget.with_retained_payload(owned_preflight, AT, |budget| {
            PiIntervalCover::check(interval, candidate_cycles.clone(), pi, budget)
        })?;
        let (cuts, tightened, cuts_complete) = budget.with_retained_payload(
            owned_preflight.saturating_add(outer.retained_payload_bytes()),
            AT,
            |budget| {
                cuts::collect(
                    &endpoints,
                    &brackets,
                    &candidate_cycles,
                    outer.pi_bounds(),
                    max_proposals,
                    budget,
                )
            },
        )?;
        let mut bytes = outer.retained_payload_bytes().saturating_add(512);
        for value in endpoints
            .iter()
            .flat_map(|endpoint| {
                let (alpha, time, product) = endpoint.parts();
                let values: [&Rational; 3] = (alpha, time, product).into();
                values.into_iter().chain(endpoint.rational())
            })
            .chain(product_bounds.iter())
            .chain(brackets.iter().flatten())
            .chain(tightened.iter().flatten())
            .chain(&outer_lifted)
            .chain(&candidate_cycles)
            .chain(cuts.iter().map(ForwardEndpointCut::face))
        {
            bytes = bytes.saturating_add(rational_bytes(value));
        }
        bytes = bytes.saturating_add((cuts.len() as u64).saturating_mul(64));
        budget.check(BudgetKind::OutputBytes, bytes, AT)?;
        budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
        Ok(Self {
            endpoints,
            product_bounds,
            brackets,
            tightened_brackets: tightened,
            outer_lifted,
            candidate_cycles,
            outer,
            cuts,
            complete: cuts_complete && ordered,
            ordered,
            bytes,
        })
    }

    /// Replace only evidence after full checking; failure cannot modify this cover.
    /// # Errors
    /// Refuses false new brackets, pi evidence or exhausted caller resources.
    pub fn refine(
        &self,
        brackets: [[Rational; 2]; 2],
        pi: &PiBoundCertificate,
        max_proposals: u32,
        budget: &mut Budget,
    ) -> Result<Self, Fault> {
        for (next, previous) in brackets.iter().zip(&self.brackets) {
            budget.work(1, AT)?;
            if next[0].compare(&previous[0], budget)? == Ordering::Less
                || next[1].compare(&previous[1], budget)? == Ordering::Greater
            {
                return Err(invalid(InvalidCode::DecisionBox));
            }
        }
        Self::check(
            self.endpoints.clone(),
            self.product_bounds.clone(),
            brackets,
            self.outer_lifted.clone(),
            self.candidate_cycles.clone(),
            pi,
            max_proposals,
            budget,
        )
    }

    /// Materialize one indexed candidate, preserving unresolved intersection status.
    /// # Errors
    /// Refuses invalid indices or exhausted caller resources.
    #[expect(
        clippy::needless_pass_by_value,
        reason = "matches the rational outer cover API"
    )]
    pub fn arc(&self, index: Rational, budget: &mut Budget) -> Result<PiForwardCutArc, Fault> {
        arc::materialize(self, &index, budget)
    }

    /// Whether endpoint floors and their mutual order are fully proved.
    #[must_use]
    pub const fn all_cuts_resolved(&self) -> bool {
        self.complete
    }
    /// Original exact expressions, not rational approximations.
    #[must_use]
    pub const fn endpoints(&self) -> &[ReciprocalRootEndpoint; 2] {
        &self.endpoints
    }
    /// Original product enclosure checked against both selected products.
    #[must_use]
    pub const fn product_bounds(&self) -> &[Rational; 2] {
        &self.product_bounds
    }
    /// Supplied root evidence covering the whole product enclosure.
    #[must_use]
    pub const fn brackets(&self) -> &[[Rational; 2]; 2] {
        &self.brackets
    }
    /// Tightest checked root bounds retained for the endpoint products.
    #[must_use]
    pub const fn tightened_brackets(&self) -> &[[Rational; 2]; 2] {
        &self.tightened_brackets
    }
    /// Caller-supplied outer lifted bounds.
    #[must_use]
    pub const fn outer_lifted(&self) -> &[Rational; 2] {
        &self.outer_lifted
    }
    /// Inclusive complete outer candidate cycle range.
    #[must_use]
    pub const fn candidate_cycles(&self) -> &[Rational; 2] {
        &self.candidate_cycles
    }
    /// Sparse checked comparisons and unresolved obligations. A gap between the
    /// two records for one endpoint leaves all intervening faces unresolved.
    #[must_use]
    pub fn cuts(&self) -> &[ForwardEndpointCut] {
        &self.cuts
    }
    /// Checked constant evidence used for candidate enumeration and cuts.
    #[must_use]
    pub const fn pi_bounds(&self) -> &CheckedPiBounds {
        self.outer.pi_bounds()
    }
    /// Conservative retained payload including the delegated rational cover.
    #[must_use]
    pub const fn retained_payload_bytes(&self) -> u64 {
        self.bytes
    }
}

/// Reject proved reversed endpoints and retain uncertainty when order is not proved.
fn endpoint_order(
    endpoints: &[ReciprocalRootEndpoint; 2],
    brackets: &[[Rational; 2]; 2],
    both_rational: bool,
    budget: &mut Budget,
) -> Result<bool, Fault> {
    let lower = if let Some(value) = endpoints[0].rational() {
        [value.clone(), value.clone()]
    } else {
        endpoints[0].bounds(&brackets[0], budget)?
    };
    let upper = if let Some(value) = endpoints[1].rational() {
        [value.clone(), value.clone()]
    } else {
        endpoints[1].bounds(&brackets[1], budget)?
    };
    if lower[0].compare(&upper[1], budget)? == Ordering::Greater {
        return Err(invalid(InvalidCode::DecisionBox));
    }
    Ok(both_rational
        || endpoints[0].parts() == endpoints[1].parts()
        || lower[1].compare(&upper[0], budget)? != Ordering::Greater
        || termwise_order(endpoints, budget)?)
}

/// Compare phase offsets and signed reciprocal-root terms without rounding.
fn termwise_order(
    endpoints: &[ReciprocalRootEndpoint; 2],
    budget: &mut Budget,
) -> Result<bool, Fault> {
    let (a0, t0, p0) = endpoints[0].parts();
    let (a1, t1, p1) = endpoints[1].parts();
    if a0.compare(a1, budget)? == Ordering::Greater {
        return Ok(false);
    }
    let zero = Rational::zero();
    let s0 = t0.compare(&zero, budget)?;
    let s1 = t1.compare(&zero, budget)?;
    if s0 != Ordering::Greater && s1 != Ordering::Less {
        return Ok(true);
    }
    if s0 != s1 {
        return Ok(false);
    }
    let left = t0.mul(t0, budget)?.mul(p1, budget)?;
    let right = t1.mul(t1, budget)?.mul(p0, budget)?;
    let order = left.compare(&right, budget)?;
    Ok(if s0 == Ordering::Less {
        order != Ordering::Less
    } else {
        order != Ordering::Greater
    })
}

/// Conservative limb ownership for one exact rational.
fn rational_bytes(value: &Rational) -> u64 {
    let (numerator, denominator) = value.component_bits();
    numerator
        .div_ceil(8)
        .saturating_add(denominator.div_ceil(8))
        .saturating_add(128)
}

/// Refuse malformed exact evidence without manufacturing a cut.
const fn invalid(code: InvalidCode) -> Fault {
    Fault::invalid(code, AT)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::limits::Limits;

    fn budget() -> Result<Budget, Fault> {
        Budget::new(Limits::default())
    }
    fn r(text: &str, budget: &mut Budget) -> Result<Rational, Fault> {
        Rational::parse(text, budget)
    }
    fn endpoint(
        alpha: &str,
        time: &str,
        product: &str,
        budget: &mut Budget,
    ) -> Result<ReciprocalRootEndpoint, Fault> {
        ReciprocalRootEndpoint::check(
            r(alpha, budget)?,
            r(time, budget)?,
            r(product, budget)?,
            budget,
        )
    }

    /// Decides a zero face from exact squared endpoint arithmetic.
    /// ´test:unit:pi-forward-cut-zero-face-squared-comparison´
    #[test]
    fn zero_face_uses_squared_exact_comparison() -> Result<(), Fault> {
        let mut b = budget()?;
        for (alpha, time, order) in [
            ("1", "-1", Ordering::Greater),
            ("1", "-2", Ordering::Less),
            ("-1", "1", Ordering::Less),
            ("-1", "2", Ordering::Greater),
        ] {
            assert_eq!(
                endpoint(alpha, time, "2", &mut b)?.zero_relation(&mut b)?,
                order
            );
        }
        Ok(())
    }
}
