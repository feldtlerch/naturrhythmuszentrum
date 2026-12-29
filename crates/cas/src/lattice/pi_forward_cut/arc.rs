// SPDX-License-Identifier: AGPL-3.0-only
//! Lazy materialization of one possible floor cell.

use super::{
    AT, ForwardCutDisposition, ForwardCutEnd, ForwardCutRelation, ForwardEndpointCut,
    PiForwardCutCover, ReciprocalRootEndpoint, rational_bytes,
};
use crate::lattice::{PiAffineEndpoint, PiIntervalArc};
use crate::limits::{Budget, BudgetKind};
use crate::{Fault, Rational};
use std::cmp::Ordering;

/// An exact lifted endpoint, an exact cell face, or a retained outer bound.
#[derive(Clone, Debug)]
pub enum ForwardArcEndpoint {
    /// Original reciprocal-root expression after subtracting two pi times the cycle.
    Lifted {
        /// Original exact expression.
        source: Box<ReciprocalRootEndpoint>,
        /// Coefficient of pi after cycle subtraction.
        pi_coefficient: Rational,
        /// Whether this endpoint belongs to the arc.
        included: bool,
    },
    /// A half-open cell face with its exact coefficient of pi.
    Face {
        /// Exact coefficient of pi.
        pi_coefficient: Rational,
        /// Whether this face belongs to the arc.
        included: bool,
    },
    /// Rational outer endpoint when the exact cut remains unresolved or excluded.
    Outer {
        /// Checked rational-plus-pi outer endpoint.
        endpoint: PiAffineEndpoint,
        /// Relation to the upper face for the lower endpoint, or the lower
        /// face for the upper endpoint; unresolved when no face is proved.
        cut: ForwardCutDisposition,
    },
}

/// One candidate arc. None means nonemptiness is not proved.
#[derive(Clone, Debug)]
pub struct PiForwardCutArc {
    /// Checked rational outer candidate arc.
    outer: PiIntervalArc,
    /// Exact or outer tagged representative endpoints.
    endpoints: [ForwardArcEndpoint; 2],
    /// Proven intersection status when available.
    nonempty: Option<bool>,
}

impl PiForwardCutArc {
    /// Original complete-range rational outer arc.
    #[must_use]
    pub const fn outer(&self) -> &PiIntervalArc {
        &self.outer
    }
    /// Tagged exact or outer representative endpoints.
    #[must_use]
    pub const fn endpoints(&self) -> &[ForwardArcEndpoint; 2] {
        &self.endpoints
    }
    /// Proved intersection, proved exclusion, or unresolved intersection.
    #[must_use]
    pub const fn nonempty(&self) -> Option<bool> {
        self.nonempty
    }
}

/// A constant-size frontier decides every face outside its unresolved gap.
fn lookup(
    cuts: &[ForwardEndpointCut],
    end: ForwardCutEnd,
    face: &Rational,
    budget: &mut Budget,
) -> Result<ForwardCutDisposition, Fault> {
    let offset = if end == ForwardCutEnd::Lower { 0 } else { 2 };
    let low = &cuts[offset];
    let high = &cuts[offset + 1];
    let first = face.compare(&low.face, budget)?;
    if first == Ordering::Equal {
        return Ok(low.disposition);
    }
    if first == Ordering::Less {
        return Ok(ForwardCutDisposition::Resolved(ForwardCutRelation::Above));
    }
    let last = face.compare(&high.face, budget)?;
    if last == Ordering::Equal {
        Ok(high.disposition)
    } else if last == Ordering::Greater {
        Ok(ForwardCutDisposition::Resolved(ForwardCutRelation::Below))
    } else {
        Ok(ForwardCutDisposition::Unresolved)
    }
}

/// Convert the checked disposition to a relation when it is resolved.
const fn relation(cut: ForwardCutDisposition) -> Option<ForwardCutRelation> {
    match cut {
        ForwardCutDisposition::Resolved(value) => Some(value),
        ForwardCutDisposition::Unresolved => None,
    }
}

/// Select the original expression or an exact cell face.
fn original_or_face(
    source: &ReciprocalRootEndpoint,
    index: &Rational,
    original: bool,
    upper: bool,
    budget: &mut Budget,
) -> Result<ForwardArcEndpoint, Fault> {
    if original {
        let factor = index.mul(&Rational::from_ratio(-2, 1, budget)?, budget)?;
        Ok(ForwardArcEndpoint::Lifted {
            source: Box::new(source.clone()),
            pi_coefficient: factor,
            included: true,
        })
    } else {
        Ok(ForwardArcEndpoint::Face {
            pi_coefficient: if upper {
                Rational::from_ratio(2, 1, budget)?
            } else {
                Rational::zero()
            },
            included: !upper,
        })
    }
}

/// Charge the delegated outer arc and all possible cloned endpoint limbs.
fn arc_bytes(cover: &PiForwardCutCover, index: &Rational, outer: &PiIntervalArc) -> u64 {
    let mut bytes = 768_u64.saturating_add(rational_bytes(index));
    for endpoint in [outer.endpoints().0, outer.endpoints().1] {
        let (rational, coefficient) = endpoint.coefficients();
        bytes = bytes
            .saturating_add(rational_bytes(rational))
            .saturating_add(rational_bytes(coefficient));
    }
    for endpoint in &cover.endpoints {
        let (alpha, time, product) = endpoint.parts();
        let values: [&Rational; 3] = (alpha, time, product).into();
        for value in values {
            bytes = bytes.saturating_add(rational_bytes(value));
        }
        if let Some(value) = endpoint.rational() {
            bytes = bytes.saturating_add(rational_bytes(value));
        }
        bytes = bytes
            .saturating_add(rational_bytes(index))
            .saturating_add(256);
    }
    bytes
}

/// A candidate is retained even when its exact intersection is unknown or excluded.
#[expect(
    clippy::too_many_lines,
    reason = "materialization selects both tagged endpoints from one cut state"
)]
pub(super) fn materialize(
    cover: &PiForwardCutCover,
    index: &Rational,
    budget: &mut Budget,
) -> Result<PiForwardCutArc, Fault> {
    budget.with_retained_payload(cover.bytes, AT, |budget| {
        budget.work(1, AT)?;
        let outer = cover.outer.arc(index.clone(), budget)?;
        let bytes = arc_bytes(cover, index, &outer);
        budget.check(BudgetKind::OutputBytes, bytes, AT)?;
        budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
        let next = index.add(&Rational::one(), budget)?;
        let rational = cover
            .endpoints
            .iter()
            .all(|endpoint| endpoint.rational().is_some());
        let (lower_start, lower_end, upper_start, upper_end) = if rational {
            (None, None, None, None)
        } else {
            (
                relation(lookup(&cover.cuts, ForwardCutEnd::Lower, index, budget)?),
                relation(lookup(&cover.cuts, ForwardCutEnd::Lower, &next, budget)?),
                relation(lookup(&cover.cuts, ForwardCutEnd::Upper, index, budget)?),
                relation(lookup(&cover.cuts, ForwardCutEnd::Upper, &next, budget)?),
            )
        };
        let nonempty = if rational {
            Some(true)
        } else if !cover.ordered {
            None
        } else {
            match (lower_end, upper_start) {
                (
                    Some(ForwardCutRelation::Below),
                    Some(ForwardCutRelation::Above | ForwardCutRelation::On),
                ) => Some(true),
                (Some(ForwardCutRelation::Above | ForwardCutRelation::On), _)
                | (_, Some(ForwardCutRelation::Below)) => Some(false),
                _ => None,
            }
        };
        let outer_endpoints = outer.endpoints();
        let endpoints = if rational {
            [
                original_or_face(
                    &cover.endpoints[0],
                    index,
                    index.compare(&cover.candidate_cycles[0], budget)? == Ordering::Equal,
                    false,
                    budget,
                )?,
                original_or_face(
                    &cover.endpoints[1],
                    index,
                    index.compare(&cover.candidate_cycles[1], budget)? == Ordering::Equal,
                    true,
                    budget,
                )?,
            ]
        } else if nonempty == Some(true) {
            [
                match lower_start {
                    Some(ForwardCutRelation::Above | ForwardCutRelation::On) => {
                        original_or_face(&cover.endpoints[0], index, true, false, budget)?
                    }
                    Some(ForwardCutRelation::Below) => {
                        original_or_face(&cover.endpoints[0], index, false, false, budget)?
                    }
                    None => ForwardArcEndpoint::Outer {
                        endpoint: outer_endpoints.0.clone(),
                        cut: ForwardCutDisposition::Unresolved,
                    },
                },
                match upper_end {
                    Some(ForwardCutRelation::Above | ForwardCutRelation::On) => {
                        original_or_face(&cover.endpoints[1], index, false, true, budget)?
                    }
                    Some(ForwardCutRelation::Below) => {
                        original_or_face(&cover.endpoints[1], index, true, true, budget)?
                    }
                    None => ForwardArcEndpoint::Outer {
                        endpoint: outer_endpoints.1.clone(),
                        cut: ForwardCutDisposition::Unresolved,
                    },
                },
            ]
        } else {
            [
                ForwardArcEndpoint::Outer {
                    endpoint: outer_endpoints.0.clone(),
                    cut: lower_end.map_or(
                        ForwardCutDisposition::Unresolved,
                        ForwardCutDisposition::Resolved,
                    ),
                },
                ForwardArcEndpoint::Outer {
                    endpoint: outer_endpoints.1.clone(),
                    cut: upper_start.map_or(
                        ForwardCutDisposition::Unresolved,
                        ForwardCutDisposition::Resolved,
                    ),
                },
            ]
        };
        Ok(PiForwardCutArc {
            outer,
            endpoints,
            nonempty,
        })
    })
}
