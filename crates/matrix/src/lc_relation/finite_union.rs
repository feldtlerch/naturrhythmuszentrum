// SPDX-License-Identifier: AGPL-3.0-only
//! Numerical rays retain a checked complete finite original inventory.

use super::{AT, LcProjectionError, lower};
use crate::PiConstant;
use nrz_bindings::readings::algebra::{
    Rational,
    enclosure::{lc_affine_fibre::PiAffine, lc_future_ray::FutureRayForm},
    limits::{BudgetKind, BudgetUsage},
};
use nrz_bindings::{Budget, LcJointFiniteUnion, LcJointOriginal};
use nrz_scalar::{ArithmeticContext, Enclosure, LiteralLimits, Scalar};
use std::{cmp::Ordering, rc::Rc};

/// Which direction evidence is retained for one original cell.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LcFiniteUnionAssurance {
    /// Original-to-child coverage only; this is an outer image.
    ForwardOnly,
    /// A proved child-to-original map is also retained for this cell.
    Lifted,
}

/// One original cell with separate lower and upper numerical ray lines.
#[derive(Clone, Debug)]
pub struct LcNumericalFiniteUnionBranch<P: Scalar> {
    /// Ordered Integer selections.
    turns: Vec<Rational>,
    /// Exact future-coordinate form.
    form: FutureRayForm,
    /// Admitted rational future start.
    reference: Rational,
    /// Exact safe start for the checked ray.
    safe_reference: PiAffine,
    /// Exact lower rate and intercept.
    lower: [PiAffine; 2],
    /// Exact upper rate and intercept.
    upper: [PiAffine; 2],
    /// Separate numerical rate bounds.
    rates: [Enclosure<P>; 2],
    /// Separate numerical intercept bounds.
    intercepts: [Enclosure<P>; 2],
    /// Outward rational-start enclosure.
    reference_box: Enclosure<P>,
    /// Outward affine-pi safe-start enclosure.
    safe_reference_box: Enclosure<P>,
    /// Retained direction evidence.
    assurance: LcFiniteUnionAssurance,
}

impl<P: Scalar> LcNumericalFiniteUnionBranch<P> {
    /// Ordered original Integer selections.
    #[must_use]
    pub fn turns(&self) -> &[Rational] {
        &self.turns
    }
    /// The child's exact future-coordinate form.
    #[must_use]
    pub const fn form(&self) -> FutureRayForm {
        self.form
    }
    /// The exact admitted rational ray start.
    #[must_use]
    pub const fn reference(&self) -> &Rational {
        &self.reference
    }
    /// Exact affine-pi safe start.
    #[must_use]
    pub const fn safe_reference(&self) -> &PiAffine {
        &self.safe_reference
    }
    /// Exact lower and upper rate/intercept lines.
    #[must_use]
    pub const fn lines(&self) -> (&[PiAffine; 2], &[PiAffine; 2]) {
        (&self.lower, &self.upper)
    }
    /// Numerical rate endpoints in lower/upper line order.
    #[must_use]
    pub const fn rates(&self) -> &[Enclosure<P>; 2] {
        &self.rates
    }
    /// Numerical intercept endpoints in lower/upper line order.
    #[must_use]
    pub const fn intercepts(&self) -> &[Enclosure<P>; 2] {
        &self.intercepts
    }
    /// Independently enclosed rational and affine-pi starts.
    #[must_use]
    pub const fn references(&self) -> [Enclosure<P>; 2] {
        [self.reference_box, self.safe_reference_box]
    }
    /// Retained direction evidence, without a whole-circle Full conclusion.
    #[must_use]
    pub const fn assurance(&self) -> LcFiniteUnionAssurance {
        self.assurance
    }
}

#[derive(Debug)]
/// Shared immutable numerical owner.
struct Data<P: Scalar> {
    /// The complete checked exact inventory.
    union: LcJointFiniteUnion,
    /// One shared numerical circle authority.
    pi: PiConstant<P>,
    /// Every admitted original leaf.
    branches: Vec<LcNumericalFiniteUnionBranch<P>>,
    /// Arithmetic revision of the native enclosures.
    revision: u32,
    /// Caller-ledger snapshots.
    usage: [BudgetUsage; 2],
    /// Direct newly owned numerical allowance.
    bytes: u64,
}

/// Immutable numerical rendering of every checked finite original leaf.
#[derive(Clone, Debug)]
pub struct LcJointFiniteUnionProjection<P: Scalar>(Rc<Data<P>>);

impl<P: Scalar + 'static> LcJointFiniteUnionProjection<P> {
    /// Authenticate and lower every ray without inferring circular Full or a horizon.
    /// # Errors
    /// Refuses foreign owners, revision changes, resource exhaustion or failed lowering.
    pub fn new(
        original: &LcJointOriginal,
        union: LcJointFiniteUnion,
        pi: PiConstant<P>,
        literals: LiteralLimits,
        context: &ArithmeticContext,
        budget: &mut Budget,
    ) -> Result<Self, LcProjectionError> {
        let mut visited = 0_u64;
        let result = Self::build(original, union, pi, literals, context, budget, &mut visited);
        tracing::event!(
            name: "nrz.layout",
            target: "nrz::work",
            tracing::Level::TRACE,
            family = "matrix.lc-joint-finite-union",
            operation = "lower finite union",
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

    /// Charge the complete request and stage all numerical leaves before publication.
    fn build(
        original: &LcJointOriginal,
        union: LcJointFiniteUnion,
        pi: PiConstant<P>,
        literals: LiteralLimits,
        context: &ArithmeticContext,
        budget: &mut Budget,
        visited: &mut u64,
    ) -> Result<Self, LcProjectionError> {
        let before = budget.usage();
        budget.work(1, AT)?;
        union.check_owner(original, budget)?;
        if context.revision() != pi.arithmetic_revision() {
            return Err(LcProjectionError::Revision);
        }
        let count = union.expected().children.len();
        let count_u64 = u64::try_from(count).map_err(|_| LcProjectionError::Capacity)?;
        budget.work(count_u64, AT)?;
        let turns = u64::try_from(union.expected().selectors.len())
            .map_err(|_| LcProjectionError::Capacity)?;
        let limb = budget.limits().component_bits.div_ceil(8);
        // Eleven ray rationals and one per turn, each with two components.
        let per_leaf = (size_of::<LcNumericalFiniteUnionBranch<P>>() as u64)
            .saturating_add(turns.saturating_mul(size_of::<Rational>() as u64))
            .saturating_add(
                turns
                    .saturating_add(11)
                    .saturating_mul(2)
                    .saturating_mul(limb),
            );
        let bytes = count_u64
            .saturating_mul(per_leaf)
            .saturating_add(size_of::<Data<P>>() as u64)
            .saturating_add(1_024);
        let retained = bytes
            .saturating_add(union.retained_payload_bytes())
            .saturating_add(union.source_payload_bytes())
            .saturating_add(original.retained_payload_bytes())
            .saturating_add(
                u64::try_from(pi.owned_bytes()).map_err(|_| LcProjectionError::Capacity)?,
            );
        budget.check(BudgetKind::OutputBytes, bytes, AT)?;
        budget.check(BudgetKind::StagedPayloadBytes, retained, AT)?;
        let branches = budget.with_retained_payload(retained, AT, |budget| {
            let mut branches = Vec::with_capacity(count);
            for index in 0..count {
                let ray = union.branch_ray(original, index, budget)?;
                let rates = [
                    affine(&ray.lower[0], &pi, literals, context, budget)?,
                    affine(&ray.upper[0], &pi, literals, context, budget)?,
                ];
                let intercepts = [
                    affine(&ray.lower[1], &pi, literals, context, budget)?,
                    affine(&ray.upper[1], &pi, literals, context, budget)?,
                ];
                let reference_box = lower::decode(ray.reference, literals, context, budget)?;
                let safe_reference_box =
                    affine(ray.safe_reference, &pi, literals, context, budget)?;
                branches.push(LcNumericalFiniteUnionBranch {
                    turns: ray.turns.to_vec(),
                    form: ray.form,
                    reference: ray.reference.clone(),
                    safe_reference: ray.safe_reference.clone(),
                    lower: ray.lower.clone(),
                    upper: ray.upper.clone(),
                    rates,
                    intercepts,
                    reference_box,
                    safe_reference_box,
                    assurance: if ray.lifting {
                        LcFiniteUnionAssurance::Lifted
                    } else {
                        LcFiniteUnionAssurance::ForwardOnly
                    },
                });
                *visited = visited.saturating_add(1);
            }
            Ok::<_, LcProjectionError>(branches)
        })?;
        Ok(Self(Rc::new(Data {
            union,
            pi,
            branches,
            revision: context.revision(),
            usage: [before, budget.usage()],
            bytes,
        })))
    }

    /// The original qualified finite outer inventory.
    #[must_use]
    pub fn union(&self) -> &LcJointFiniteUnion {
        &self.0.union
    }
    /// Distinct original leaves, never a convex hull of disconnected images.
    #[must_use]
    pub fn branches(&self) -> &[LcNumericalFiniteUnionBranch<P>] {
        &self.0.branches
    }
    /// Shared numerical pi authority.
    #[must_use]
    pub fn pi(&self) -> &PiConstant<P> {
        &self.0.pi
    }
    /// Numerical arithmetic revision.
    #[must_use]
    pub fn arithmetic_revision(&self) -> u32 {
        self.0.revision
    }
    /// Caller-ledger snapshots for this construction.
    #[must_use]
    pub fn usage(&self) -> [BudgetUsage; 2] {
        self.0.usage
    }
    /// Newly owned numerical payload allowance.
    #[must_use]
    pub fn owned_bytes(&self) -> u64 {
        self.0.bytes
    }

    /// Evaluate one leaf at a proved in-domain exact future coordinate.
    /// # Errors
    /// Refuses a missing leaf, pre-reference coordinate, revision change or exhausted ledger.
    pub fn branch_at(
        &self,
        index: usize,
        r: &Rational,
        literals: LiteralLimits,
        context: &ArithmeticContext,
        budget: &mut Budget,
    ) -> Result<[Enclosure<P>; 2], LcProjectionError> {
        budget.work(1, AT)?;
        if context.revision() != self.0.revision {
            return Err(LcProjectionError::Revision);
        }
        let branch = self
            .0
            .branches
            .get(index)
            .ok_or(LcProjectionError::Domain)?;
        if r.compare(&branch.reference, budget)? == Ordering::Less {
            return Err(LcProjectionError::Domain);
        }
        let r = lower::decode(r, literals, context, budget)?;
        budget.work(4, AT)?;
        Ok([
            branch.intercepts[0].add(branch.rates[0].mul(r, context)?, context)?,
            branch.intercepts[1].add(branch.rates[1].mul(r, context)?, context)?,
        ])
    }
}

/// Lower one exact affine-pi endpoint with the shared numerical pi authority.
fn affine<P: Scalar + 'static>(
    value: &PiAffine,
    pi: &PiConstant<P>,
    literals: LiteralLimits,
    context: &ArithmeticContext,
    budget: &mut Budget,
) -> Result<Enclosure<P>, LcProjectionError> {
    let base = lower::decode(&value.base, literals, context, budget)?;
    let coefficient = lower::decode(&value.pi, literals, context, budget)?;
    budget.work(2, AT)?;
    Ok(base.add(coefficient.mul(pi.pi().enclosure(), context)?, context)?)
}

/// Convert the authenticated rational reference on the same ledger as publication.
/// # Errors
/// Refuses non-growing evidence or exhausted literal and arithmetic resources.
pub fn sufficient_start<P: nrz_scalar::Scalar>(
    evidence: &nrz_bindings::LcJointOwnedVerdict,
    literals: nrz_scalar::LiteralLimits,
    context: &nrz_scalar::ArithmeticContext,
    budget: &mut nrz_bindings::Budget,
) -> Result<nrz_scalar::Enclosure<P>, super::LcProjectionError> {
    if evidence.conclusion().route() != nrz_bindings::LcJointPortableRoute::GrowthRay {
        return Err(super::LcProjectionError::Domain);
    }
    super::lower::decode(evidence.reference(), literals, context, budget)
}
