// SPDX-License-Identifier: AGPL-3.0-only
//! Borrowed phase expressions retain the candidate's exact cut evidence.

use nrz_cas::{
    Rational,
    lattice::{ForwardArcEndpoint, PiAffineEndpoint, PiForwardCutArc, PiIntervalArc},
};

/// A checked affine endpoint or a tagged cut in its original cell.
#[derive(Clone, Copy, Debug)]
pub enum LcPhaseEndpoint<'a> {
    /// Rational offset plus an exact multiple of pi.
    Affine(&'a PiAffineEndpoint),
    /// Original expression, cell face or explicitly conditional outer bound.
    Cut(&'a ForwardArcEndpoint),
}

impl<'a> LcPhaseEndpoint<'a> {
    /// Exact affine coefficients for a proved substitution. Outer bounds carry no such proof.
    /// A face has zero offset and exposes its coefficient through its tag.
    #[must_use]
    pub fn coefficients(self) -> Option<(&'a Rational, &'a Rational)> {
        match self {
            Self::Affine(endpoint) => Some(endpoint.coefficients()),
            Self::Cut(ForwardArcEndpoint::Lifted {
                source,
                pi_coefficient,
                ..
            }) => source.rational().map(|value| (value, pi_coefficient)),
            Self::Cut(ForwardArcEndpoint::Face { .. } | ForwardArcEndpoint::Outer { .. }) => None,
        }
    }
}

/// One checked candidate, including the complete outer arc and face obligations.
#[derive(Clone, Debug)]
pub struct LcForwardArc(ArcData);

/// The compact rational representation needs no duplicate endpoint expressions.
#[derive(Clone, Debug)]
#[expect(
    clippy::large_enum_variant,
    reason = "inline affine arcs preserve the original allocation and the root owner pays for its box"
)]
enum ArcData {
    /// Exact affine cell.
    Affine(PiIntervalArc),
    /// Candidate with checked intersection and face evidence.
    Cut(Box<PiForwardCutArc>),
}

impl LcForwardArc {
    /// Preserve the rational cell directly.
    pub(super) const fn affine(arc: PiIntervalArc) -> Self {
        Self(ArcData::Affine(arc))
    }

    /// Keep both outer and exact evidence.
    pub(super) fn cut(arc: PiForwardCutArc) -> Self {
        Self(ArcData::Cut(Box::new(arc)))
    }

    /// Checked rational outer cell, including the half-open upper face convention.
    #[must_use]
    pub fn outer(&self) -> &PiIntervalArc {
        match &self.0 {
            ArcData::Affine(arc) => arc,
            ArcData::Cut(arc) => arc.outer(),
        }
    }

    /// Original integer lift.
    #[must_use]
    pub fn index(&self) -> &Rational {
        self.outer().index()
    }

    /// A candidate can be proved present, proved absent or unresolved.
    #[must_use]
    pub fn nonempty(&self) -> Option<bool> {
        match &self.0 {
            ArcData::Affine(_) => Some(true),
            ArcData::Cut(arc) => arc.nonempty(),
        }
    }

    /// Upper inclusion in the represented arc. Outer inclusion applies only to the bound.
    #[must_use]
    pub fn upper_included(&self) -> bool {
        match self.endpoints().1 {
            LcPhaseEndpoint::Cut(
                ForwardArcEndpoint::Lifted { included, .. }
                | ForwardArcEndpoint::Face { included, .. },
            ) => *included,
            _ => self.outer().upper_included(),
        }
    }

    /// Original exact expressions and face tags, including any unresolved obligations.
    #[must_use]
    pub fn endpoints(&self) -> (LcPhaseEndpoint<'_>, LcPhaseEndpoint<'_>) {
        match &self.0 {
            ArcData::Affine(arc) => {
                let (low, high) = arc.endpoints();
                (LcPhaseEndpoint::Affine(low), LcPhaseEndpoint::Affine(high))
            }
            ArcData::Cut(arc) => {
                let [low, high] = arc.endpoints();
                (LcPhaseEndpoint::Cut(low), LcPhaseEndpoint::Cut(high))
            }
        }
    }
}
