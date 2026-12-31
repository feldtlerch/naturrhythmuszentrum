// SPDX-License-Identifier: AGPL-3.0-only
//! Exact finite circular faces and time strata over checked endpoint lines.

#![expect(
    clippy::redundant_pub_crate,
    reason = "the sibling ray tests use these face types"
)]

use super::AT;
use crate::budget::{Budget, BudgetKind};
use crate::enclosure::lc_affine_fibre::PiAffine;
use crate::pi_bounds::CheckedPiBounds;
use crate::{Fault, FaultKind, InvalidCode, Rational};
use std::cmp::Ordering;
use std::mem::size_of;

/// A checked clipped arc in one canonical chart `[0,tau)`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Arc {
    /// Index of the ordered left endpoint.
    pub(crate) start: usize,
    /// Index of the ordered right endpoint.
    pub(crate) end: usize,
    /// Whether the original image owns its left endpoint.
    pub(crate) owns_start: bool,
    /// Whether the original image owns its right endpoint.
    pub(crate) owns_end: bool,
}

/// One nonempty intersection with a checked half-open wrap band.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ClippedArc {
    /// Left endpoint after subtracting the band's integer turn.
    pub(crate) start: PiAffine,
    /// Right endpoint after subtracting the band's integer turn.
    pub(crate) end: PiAffine,
    /// Original and band intersection owns the left endpoint.
    pub(crate) owns_start: bool,
    /// Original and band intersection owns the right endpoint.
    pub(crate) owns_end: bool,
}

/// A checked interval endpoint varying affinely in the original time.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct EndpointLine {
    /// Exact value at original time zero.
    pub(crate) intercept: PiAffine,
    /// Rational time coefficient.
    pub(crate) slope: Rational,
}

/// One outer original image and its proposed exact wrap copy on a time piece.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ImageLine {
    /// Checked lower endpoint law.
    pub(crate) lower: EndpointLine,
    /// Checked upper endpoint law.
    pub(crate) upper: EndpointLine,
    /// Exact integer band index.
    pub(crate) k: Rational,
    /// Original lower endpoint ownership.
    pub(crate) owns_lower: bool,
    /// Original upper endpoint ownership.
    pub(crate) owns_upper: bool,
}

/// Boundary singletons and open time strata in alternating order.
#[derive(Clone, Debug)]
pub(crate) struct PieceFaces {
    /// `None` retains an unresolved stratum without claiming coverage.
    pub(crate) strata: Vec<Option<Faces>>,
    /// Checked gap faces at exact singleton cut times only.
    pub(crate) singleton_gaps: Vec<TimeGapWitness>,
    /// Parametric gap laws valid throughout their open original-time strata.
    pub(crate) open_gaps: Vec<OpenTimeGapWitness>,
}

/// A checked angular gap restricted to one exact original time.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct TimeGapWitness {
    /// Original cut time at which every child arc excludes this face.
    pub(crate) at: PiAffine,
    /// Exact singleton or segment witness in the canonical angular chart.
    pub(crate) gap: GapWitness,
}

/// A phase law excluded by every child over one open original-time stratum.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct OpenTimeGapWitness {
    /// Excluded first time bound.
    pub(crate) start: PiAffine,
    /// Excluded last time bound.
    pub(crate) end: PiAffine,
    /// Affine phase strictly between adjacent ordered image endpoints, or on
    /// one uncovered singleton endpoint, throughout the stratum.
    pub(crate) phase: EndpointLine,
    /// Face position at the exact sample, for receiving-store replay.
    pub(crate) sample_face: u32,
}

/// A producer's outward integer wrap range for one checked child image.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WrapRange {
    /// First included integer band.
    pub first: Rational,
    /// Last included integer band.
    pub last: Rational,
}

/// Exact requested time window and finite wrap proposal, without child claims.
#[derive(Clone, Copy)]
pub(super) struct PieceWindow<'a> {
    /// Proposed outward wrap ranges in authenticated child order.
    pub(super) wraps: &'a [WrapRange],
    /// First requested original time.
    pub(super) start: &'a PiAffine,
    /// Last requested original time.
    pub(super) end: &'a PiAffine,
    /// Proposed complete crossings and boundary singletons.
    pub(super) cuts: &'a [PiAffine],
    /// Request-owned finite wrap-copy ceiling.
    pub(super) max_copies: u32,
}

impl EndpointLine {
    /// Evaluate this exact affine endpoint at an exact original time.
    fn at(&self, time: &PiAffine, budget: &mut Budget) -> Result<PiAffine, Fault> {
        self.intercept.add(&time.mul(&self.slope, budget)?, budget)
    }
}

/// Assurance for one independently inspected angular face.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum FaceStatus {
    /// Every retained clipped arc excludes the face.
    Gap,
    /// At least one outer image covers the face, without a complete Lift.
    Outer,
}

/// Ordered point and open-segment faces; the duplicate `tau` point is omitted.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Faces {
    /// In order: point zero, following open segment, and so on.
    pub(crate) statuses: Vec<FaceStatus>,
    /// Exact witnesses for uncovered faces at this checked time. An open time
    /// stratum still needs its affine endpoint-order proof before reuse.
    pub(crate) gaps: Vec<GapWitness>,
}

/// A point excluded by every retained arc at one checked time.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct GapWitness {
    /// Position in the alternating singleton/open-segment face inventory.
    pub(crate) face: u32,
    /// Singleton endpoint or exact midpoint of an open angular segment.
    pub(crate) phase: PiAffine,
}

impl Faces {
    /// Whether every canonical angular face has an outer image.
    pub(crate) fn outer_full(&self) -> bool {
        self.statuses.iter().all(|face| *face != FaceStatus::Gap)
    }
}

/// Refusal for an unsupported or malformed finite-union claim.
pub(super) const fn invalid() -> Fault {
    Fault::invalid(InvalidCode::UnsupportedCertificate, AT)
}

/// Round one rational component to bytes for the symbolic copy price.
fn component_bytes(bits: u64) -> Result<u64, Fault> {
    bits.checked_add(7)
        .map(|rounded| rounded / 8)
        .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))
}

/// Count the two rational components without a minimum-one adjustment.
fn rational_copy_bytes(value: &Rational) -> Result<u64, Fault> {
    let (numerator, denominator) = value.component_bits();
    component_bytes(numerator)?
        .checked_add(component_bytes(denominator)?)
        .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))
}

/// Count successful direct face copies in one phase.
#[derive(Default)]
pub(super) struct FaceCopyCounts {
    /// Successfully copied endpoints.
    pub(super) endpoints: u64,
    /// Successfully copied coefficients.
    pub(super) coefficients: u64,
}

/// Report completed copies and refused prefixes at the phase boundary.
pub(super) fn emit_copy_observations<T>(
    operation: &'static str,
    copies: &FaceCopyCounts,
    result: &Result<T, Fault>,
    endpoints: bool,
    coefficients: bool,
) {
    for (enabled, action, count, unit) in [
        (endpoints, "endpoint-copy", copies.endpoints, "endpoints"),
        (
            coefficients,
            "coefficient-copy",
            copies.coefficients,
            "coefficients",
        ),
    ] {
        if enabled {
            tracing::event!(
                name: "nrz.layout",
                target: "nrz::work",
                tracing::Level::TRACE,
                family = "cas.future-union-faces",
                operation,
                tariff_revision = 1_u64,
                phase = "copy",
                action,
                count,
                unit,
                outcome = if result.is_ok() { "completed" } else { "refused" },
                complete = true,
                loss = false
            );
        }
    }
}

/// Copy a bounded exact endpoint after concrete storage admission.
pub(super) fn copy_endpoint(
    value: &PiAffine,
    budget: &mut Budget,
    copied: &mut u64,
) -> Result<PiAffine, Fault> {
    let mut bytes = size_of::<PiAffine>() as u64;
    for rational in [&value.base, &value.pi] {
        let (numerator, denominator) = rational.component_bits();
        bytes = bytes
            .checked_add(numerator.div_ceil(8))
            .and_then(|value| value.checked_add(denominator.div_ceil(8)))
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
    }
    budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
    let work = rational_copy_bytes(&value.base)?
        .checked_add(rational_copy_bytes(&value.pi)?)
        .and_then(|bytes| bytes.checked_add(4))
        .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?;
    budget.work(work, AT)?;
    let retained = value.clone();
    *copied += 1;
    Ok(retained)
}

/// Copy a bounded rational coefficient after concrete storage admission.
pub(super) fn copy_coefficient(
    value: &Rational,
    budget: &mut Budget,
    copied: &mut u64,
) -> Result<Rational, Fault> {
    let (numerator, denominator) = value.component_bits();
    let bytes = (size_of::<Rational>() as u64)
        .checked_add(numerator.div_ceil(8))
        .and_then(|value| value.checked_add(denominator.div_ceil(8)))
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
    budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
    let work = rational_copy_bytes(value)?
        .checked_add(3)
        .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?;
    budget.work(work, AT)?;
    let retained = value.clone();
    *copied += 1;
    Ok(retained)
}

/// Verify an outward finite set of exact wrap bands for one bounded image.
///
/// `lower` and `upper` are already checked extrema over the complete time
/// piece. Their source proof is a separate obligation of the enclosing union.
/// An original endpoint on the right seam needs the following band, because
/// every band excludes its own right endpoint.
///
/// # Errors
/// Refuses nonintegral indices, an omitted band or exhausted wrap capacity.
pub(crate) fn check_wrap_bounds(
    lower: &PiAffine,
    upper: &PiAffine,
    k_lo: &Rational,
    k_hi: &Rational,
    max_copies: u32,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<u32, Fault> {
    budget.work(5, AT)?;
    if !k_lo.is_integer() || !k_hi.is_integer() || max_copies == 0 {
        return Err(invalid());
    }
    if lower.compare(upper, pi, budget)? == Ordering::Greater {
        return Err(invalid());
    }
    let one = Rational::one();
    let count = k_hi.sub(k_lo, budget)?.add(&one, budget)?;
    if count.compare(&one, budget)? == Ordering::Less {
        return Err(invalid());
    }
    let allowance = Rational::from_ratio(i64::from(max_copies), 1, budget)?;
    if count.compare(&allowance, budget)? == Ordering::Greater {
        return Err(Fault::capacity(BudgetKind::StagedVertices, AT));
    }
    let count = count.integer_exponent(budget)?.ok_or_else(invalid)?;
    let count = u32::try_from(count).map_err(|_| invalid())?;
    let two = Rational::from_ratio(2, 1, budget)?;
    let low_band = PiAffine {
        base: Rational::zero(),
        pi: k_lo.mul(&two, budget)?,
    };
    let high_band = PiAffine {
        base: Rational::zero(),
        pi: k_hi.add(&one, budget)?.mul(&two, budget)?,
    };
    if low_band.compare(lower, pi, budget)? == Ordering::Greater
        || upper.compare(&high_band, pi, budget)? != Ordering::Less
    {
        return Err(invalid());
    }
    Ok(count)
}

/// Intersect one checked original interval with one half-open wrap band.
///
/// The enclosing proof must establish that the interval endpoints are the
/// exact image on the whole time stratum. `None` is a checked empty
/// intersection; it does not exclude other bands or original branches.
///
/// # Errors
/// Refuses nonintegral indices, inverted source bounds or unresolved order.
pub(crate) fn clip_band(
    lower: &PiAffine,
    upper: &PiAffine,
    owns_lower: bool,
    owns_upper: bool,
    k: &Rational,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<Option<ClippedArc>, Fault> {
    budget.work(8, AT)?;
    if !k.is_integer() || lower.compare(upper, pi, budget)? == Ordering::Greater {
        return Err(invalid());
    }
    let two = Rational::from_ratio(2, 1, budget)?;
    let band_low = PiAffine {
        base: Rational::zero(),
        pi: k.mul(&two, budget)?,
    };
    let band_high = PiAffine {
        base: Rational::zero(),
        pi: k.add(&Rational::one(), budget)?.mul(&two, budget)?,
    };
    let low_order = lower.compare(&band_low, pi, budget)?;
    let high_order = upper.compare(&band_high, pi, budget)?;
    if lower.compare(&band_high, pi, budget)? != Ordering::Less
        || upper.compare(&band_low, pi, budget)? == Ordering::Less
    {
        return Ok(None);
    }
    let (start, owns_start) = if low_order == Ordering::Less {
        (&band_low, true)
    } else {
        (lower, owns_lower)
    };
    let (end, owns_end) = if high_order == Ordering::Less {
        (upper, owns_upper)
    } else {
        (&band_high, false)
    };
    let order = start.compare(end, pi, budget)?;
    if order == Ordering::Greater || (order == Ordering::Equal && !(owns_start && owns_end)) {
        return Ok(None);
    }
    let start = start.sub(&band_low, budget)?;
    let end = end.sub(&band_low, budget)?;
    Ok(Some(ClippedArc {
        start,
        end,
        owns_start,
        owns_end,
    }))
}

/// Check that a proposed bounded time partition contains every line crossing.
///
/// Boundary singleton strata are the entries of `cuts`; open time strata lie
/// between adjacent entries. Coincident lines retain their tie throughout.
/// Extra cuts are permitted only within the pair-crossing envelope.
///
/// # Errors
/// Refuses unordered cuts, omitted crossings or exhausted finite resources.
pub(crate) fn check_time_cuts(
    lines: &[EndpointLine],
    cuts: &[PiAffine],
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<(), Fault> {
    budget.work(1, AT)?;
    let pairs = lines
        .len()
        .checked_mul(lines.len().saturating_sub(1))
        .map(|value| value / 2)
        .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?;
    let max_cuts = pairs
        .checked_add(2)
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedVertices, AT))?;
    budget.check(BudgetKind::StagedVertices, cuts.len() as u64, AT)?;
    if cuts.len() < 2 || cuts.len() > max_cuts {
        return Err(invalid());
    }
    let visits = pairs
        .checked_mul(
            cuts.len()
                .checked_mul(3)
                .and_then(|value| value.checked_add(4))
                .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?,
        )
        .and_then(|value| value.checked_add(cuts.len()))
        .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?;
    budget.work(visits as u64, AT)?;
    for pair in cuts.windows(2) {
        if pair[0].compare(&pair[1], pi, budget)? != Ordering::Less {
            return Err(invalid());
        }
    }
    for left_index in 0..lines.len() {
        for right in &lines[left_index + 1..] {
            let left = &lines[left_index];
            let slope = left.slope.sub(&right.slope, budget)?;
            if slope.is_zero() {
                continue;
            }
            let crossing = right
                .intercept
                .sub(&left.intercept, budget)?
                .div(&slope, budget)?;
            if cuts[0].compare(&crossing, pi, budget)? != Ordering::Less
                || crossing.compare(cuts.last().ok_or_else(invalid)?, pi, budget)? != Ordering::Less
            {
                continue;
            }
            if !cuts.contains(&crossing) {
                return Err(invalid());
            }
        }
    }
    for left_index in 0..lines.len() {
        for right in &lines[left_index + 1..] {
            let left = &lines[left_index];
            for cut in cuts {
                left.at(cut, budget)?
                    .compare(&right.at(cut, budget)?, pi, budget)?;
            }
            for pair in cuts.windows(2) {
                open_order(left, right, &pair[0], &pair[1], pi, budget)?;
            }
        }
    }
    Ok(())
}

/// Prove one fixed pair order over an entire open time stratum.
///
/// Zero at both limiting faces retains an equality; one zero and one strict
/// sign proves that same strict sign throughout the interior.
///
/// # Errors
/// Refuses inverted time, an unpartitioned crossing or undecided exact signs.
pub(crate) fn open_order(
    left: &EndpointLine,
    right: &EndpointLine,
    start: &PiAffine,
    end: &PiAffine,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<Ordering, Fault> {
    budget.work(4, AT)?;
    if start.compare(end, pi, budget)? != Ordering::Less {
        return Err(invalid());
    }
    let first = left
        .at(start, budget)?
        .compare(&right.at(start, budget)?, pi, budget)?;
    let last = left
        .at(end, budget)?
        .compare(&right.at(end, budget)?, pi, budget)?;
    match (first, last) {
        (Ordering::Equal, Ordering::Equal) => Ok(Ordering::Equal),
        (Ordering::Less | Ordering::Equal, Ordering::Less) | (Ordering::Less, Ordering::Equal) => {
            Ok(Ordering::Less)
        }
        (Ordering::Greater | Ordering::Equal, Ordering::Greater)
        | (Ordering::Greater, Ordering::Equal) => Ok(Ordering::Greater),
        _ => Err(invalid()),
    }
}

/// Replay every angular face at one checked time singleton.
///
/// The same operation may be used at an open stratum's exact midpoint only
/// after `check_time_cuts` covers all raw line crossings on that stratum.
///
/// # Errors
/// Refuses unresolved endpoint order, malformed clipped arcs or resources.
fn faces_at(
    images: &[ImageLine],
    time: &PiAffine,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<Faces, Fault> {
    let mut copies = FaceCopyCounts::default();
    let result = budget.with_work_phase("future union faces", "faces at", |budget| {
        faces_at_owned(images, time, pi, budget, &mut copies)
    });
    emit_copy_observations("faces at", &copies, &result, true, false);
    result
}

/// Execute the direct copies accounted by this phase owner.
fn faces_at_owned(
    images: &[ImageLine],
    time: &PiAffine,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
    copies: &mut FaceCopyCounts,
) -> Result<Faces, Fault> {
    budget.work(1, AT)?;
    let max_endpoints = images
        .len()
        .checked_mul(2)
        .and_then(|value| value.checked_add(2))
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedVertices, AT))?;
    budget.check(BudgetKind::StagedVertices, max_endpoints as u64, AT)?;
    budget.work(endpoint_work(max_endpoints, images.len())?, AT)?;
    let mut clipped = Vec::new();
    clipped
        .try_reserve_exact(images.len())
        .map_err(|_| Fault::allocation(AT))?;
    for image in images {
        let lower = image.lower.at(time, budget)?;
        let upper = image.upper.at(time, budget)?;
        if let Some(arc) = clip_band(
            &lower,
            &upper,
            image.owns_lower,
            image.owns_upper,
            &image.k,
            pi,
            budget,
        )? {
            clipped.push(arc);
        }
    }
    let mut endpoints = Vec::new();
    endpoints
        .try_reserve_exact(max_endpoints)
        .map_err(|_| Fault::allocation(AT))?;
    endpoints.push(PiAffine::rational(Rational::zero()));
    endpoints.push(PiAffine {
        base: Rational::zero(),
        pi: Rational::from_ratio(2, 1, budget)?,
    });
    for arc in &clipped {
        for endpoint in [&arc.start, &arc.end] {
            let mut slot = endpoints.len();
            for (index, current) in endpoints.iter().enumerate() {
                match endpoint.compare(current, pi, budget)? {
                    Ordering::Less => {
                        slot = index;
                        break;
                    }
                    Ordering::Equal => {
                        slot = endpoints.len();
                        break;
                    }
                    Ordering::Greater => {}
                }
            }
            if slot < endpoints.len() || !endpoints.contains(endpoint) {
                endpoints.insert(
                    slot,
                    copy_endpoint(endpoint, budget, &mut copies.endpoints)?,
                );
            }
        }
    }
    let mut arcs = Vec::new();
    arcs.try_reserve_exact(clipped.len())
        .map_err(|_| Fault::allocation(AT))?;
    for arc in clipped {
        let start = endpoints
            .iter()
            .position(|value| *value == arc.start)
            .ok_or_else(invalid)?;
        let end = endpoints
            .iter()
            .position(|value| *value == arc.end)
            .ok_or_else(invalid)?;
        arcs.push(Arc {
            start,
            end,
            owns_start: arc.owns_start,
            owns_end: arc.owns_end,
        });
    }
    check_faces(&endpoints, &arcs, pi, budget)
}

/// Copy every original and wrap-boundary line after a finite line preflight.
fn raw_lines(
    images: &[ImageLine],
    line_count: usize,
    budget: &mut Budget,
) -> Result<Vec<EndpointLine>, Fault> {
    let mut copies = FaceCopyCounts::default();
    let result = budget.with_work_phase("future union faces", "raw lines", |budget| {
        raw_lines_owned(images, line_count, budget, &mut copies)
    });
    emit_copy_observations("raw lines", &copies, &result, true, true);
    result
}

/// Execute the direct copies accounted by this phase owner.
fn raw_lines_owned(
    images: &[ImageLine],
    line_count: usize,
    budget: &mut Budget,
    copies: &mut FaceCopyCounts,
) -> Result<Vec<EndpointLine>, Fault> {
    let mut lines = Vec::new();
    lines
        .try_reserve_exact(line_count)
        .map_err(|_| Fault::allocation(AT))?;
    let two = Rational::from_ratio(2, 1, budget)?;
    lines.push(EndpointLine {
        intercept: PiAffine::rational(Rational::zero()),
        slope: Rational::zero(),
    });
    lines.push(EndpointLine {
        intercept: PiAffine {
            base: Rational::zero(),
            pi: copy_coefficient(&two, budget, &mut copies.coefficients)?,
        },
        slope: Rational::zero(),
    });
    for image in images {
        if !image.k.is_integer() {
            return Err(invalid());
        }
        for line in [&image.lower, &image.upper] {
            lines.push(EndpointLine {
                intercept: copy_endpoint(&line.intercept, budget, &mut copies.endpoints)?,
                slope: copy_coefficient(&line.slope, budget, &mut copies.coefficients)?,
            });
        }
        let next_turn = image.k.add(&Rational::one(), budget)?;
        let band_low = PiAffine {
            base: Rational::zero(),
            pi: image.k.mul(&two, budget)?,
        };
        for line in [&image.lower, &image.upper] {
            lines.push(EndpointLine {
                intercept: line.intercept.sub(&band_low, budget)?,
                slope: copy_coefficient(&line.slope, budget, &mut copies.coefficients)?,
            });
        }
        for turn in [&image.k, &next_turn] {
            lines.push(EndpointLine {
                intercept: PiAffine {
                    base: Rational::zero(),
                    pi: turn.mul(&two, budget)?,
                },
                slope: Rational::zero(),
            });
        }
    }
    Ok(lines)
}

/// Price every ordered endpoint pair before clipping can discard images.
fn endpoint_work(max_endpoints: usize, image_count: usize) -> Result<u64, Fault> {
    let endpoints = work_count(max_endpoints)?;
    let images = work_count(image_count)?;
    endpoints
        .checked_mul(endpoints)
        .and_then(|value| value.checked_add(images))
        .and_then(|value| value.checked_add(4))
        .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))
}

/// Convert a logical count after its storage checks have succeeded.
fn work_count(count: usize) -> Result<u64, Fault> {
    u64::try_from(count).map_err(|_| Fault::capacity(BudgetKind::Work, AT))
}

/// Prepay bounded time-piece visits, logical slots and gap searches.
fn piece_envelope(
    images: &[ImageLine],
    cuts: &[PiAffine],
    budget: &mut Budget,
) -> Result<(usize, usize, usize, usize), Fault> {
    let line_count = images
        .len()
        .checked_mul(6)
        .and_then(|value| value.checked_add(2))
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedVertices, AT))?;
    let stratum_count = cuts
        .len()
        .checked_mul(2)
        .and_then(|value| value.checked_sub(1))
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedVertices, AT))?;
    let max_faces = images
        .len()
        .checked_mul(4)
        .and_then(|value| value.checked_add(2))
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedVertices, AT))?;
    let total_faces = stratum_count
        .checked_mul(max_faces)
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedVertices, AT))?;
    let max_singleton_gaps = cuts
        .len()
        .checked_mul(max_faces)
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedVertices, AT))?;
    let max_open_gaps = cuts
        .len()
        .saturating_sub(1)
        .checked_mul(max_faces)
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedVertices, AT))?;
    budget.check(BudgetKind::StagedVertices, total_faces as u64, AT)?;
    let payload = total_faces
        .checked_mul(size_of::<FaceStatus>())
        .and_then(|value| {
            stratum_count
                .checked_mul(size_of::<Option<Faces>>())
                .and_then(|shell| value.checked_add(shell))
        })
        .and_then(|value| {
            max_singleton_gaps
                .checked_mul(size_of::<TimeGapWitness>())
                .and_then(|gaps| value.checked_add(gaps))
                .and_then(|value| {
                    max_open_gaps
                        .checked_mul(size_of::<OpenTimeGapWitness>())
                        .and_then(|gaps| value.checked_add(gaps))
                })
        })
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
    let endpoint_ceiling = (size_of::<PiAffine>() as u64)
        .checked_add(
            budget
                .limits()
                .component_bits
                .div_ceil(8)
                .checked_mul(4)
                .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?,
        )
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
    let exact_records = max_singleton_gaps
        .checked_mul(2)
        .and_then(|value| max_open_gaps.checked_mul(4)?.checked_add(value))
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
    let exact_ceiling = u64::try_from(exact_records)
        .ok()
        .and_then(|count| count.checked_mul(endpoint_ceiling))
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
    let staged_ceiling = (payload as u64)
        .checked_add(exact_ceiling)
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
    budget.check(BudgetKind::StagedPayloadBytes, staged_ceiling, AT)?;
    let slots = [
        total_faces,
        stratum_count,
        max_singleton_gaps,
        max_open_gaps,
    ]
    .into_iter()
    .try_fold(0_u64, |sum, count| {
        sum.checked_add(work_count(count)?)
            .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))
    })?;
    let gap_visits = max_open_gaps
        .checked_mul(line_count)
        .and_then(|value| value.checked_mul(2))
        .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?;
    let visits = work_count(gap_visits)?;
    budget.work(
        work_count(line_count)?
            .checked_add(slots)
            .and_then(|value| value.checked_add(visits))
            .and_then(|value| value.checked_add(6))
            .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?,
        AT,
    )?;
    Ok((line_count, stratum_count, max_singleton_gaps, max_open_gaps))
}

/// Derive an affine gap point from the full crossing-censused endpoint list.
/// Every active image endpoint is in that list. A fixed endpoint order makes
/// the chosen singleton or interior midpoint a gap over the entire stratum.
fn open_gap_line(
    lines: &[EndpointLine],
    gap: &GapWitness,
    sample: &PiAffine,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<EndpointLine, Fault> {
    let mut copies = FaceCopyCounts::default();
    let result = budget.with_work_phase("future union faces", "open gap line", |budget| {
        open_gap_line_owned(lines, gap, sample, pi, budget, &mut copies)
    });
    emit_copy_observations("open gap line", &copies, &result, true, true);
    result
}

/// Execute the direct copies accounted by this phase owner.
fn open_gap_line_owned(
    lines: &[EndpointLine],
    gap: &GapWitness,
    sample: &PiAffine,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
    copies: &mut FaceCopyCounts,
) -> Result<EndpointLine, Fault> {
    let mut lower: Option<(&EndpointLine, PiAffine)> = None;
    let mut upper: Option<(&EndpointLine, PiAffine)> = None;
    for line in lines {
        let value = line.at(sample, budget)?;
        match value.compare(&gap.phase, pi, budget)? {
            Ordering::Equal if gap.face % 2 == 0 => {
                return Ok(EndpointLine {
                    intercept: copy_endpoint(&line.intercept, budget, &mut copies.endpoints)?,
                    slope: copy_coefficient(&line.slope, budget, &mut copies.coefficients)?,
                });
            }
            Ordering::Less => {
                let replace = match &lower {
                    Some((_, prior)) => prior.compare(&value, pi, budget)? == Ordering::Less,
                    None => true,
                };
                if replace {
                    lower = Some((line, value));
                }
            }
            Ordering::Greater => {
                let replace = match &upper {
                    Some((_, prior)) => prior.compare(&value, pi, budget)? == Ordering::Greater,
                    None => true,
                };
                if replace {
                    upper = Some((line, value));
                }
            }
            Ordering::Equal => {}
        }
    }
    if gap.face % 2 == 0 {
        return Err(invalid());
    }
    let (low, _) = lower.ok_or_else(invalid)?;
    let (high, _) = upper.ok_or_else(invalid)?;
    let two = Rational::from_ratio(2, 1, budget)?;
    Ok(EndpointLine {
        intercept: copy_endpoint(
            &low.intercept
                .add(&high.intercept, budget)?
                .div(&two, budget)?,
            budget,
            &mut copies.endpoints,
        )?,
        slope: copy_coefficient(
            &low.slope.add(&high.slope, budget)?.div(&two, budget)?,
            budget,
            &mut copies.coefficients,
        )?,
    })
}

/// Replay a bounded piece at every boundary and open time stratum.
///
/// The caller binds `start` and `end` to its independently expected original
/// time question, authenticates each image and its Lift, and checks each
/// image's outward wrap range before proposing the cuts. A pending exact
/// comparison retains the affected strata as unresolved.
///
/// # Errors
/// Refuses omitted crossings, unsupported source order or finite capacity.
fn check_piece(
    images: &[ImageLine],
    start: &PiAffine,
    end: &PiAffine,
    cuts: &[PiAffine],
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<PieceFaces, Fault> {
    let mut copies = FaceCopyCounts::default();
    let result = budget.with_work_phase("future union faces", "check piece", |budget| {
        check_piece_owned(images, start, end, cuts, pi, budget, &mut copies)
    });
    emit_copy_observations("check piece", &copies, &result, true, false);
    result
}

/// Execute the direct copies accounted by this phase owner.
fn check_piece_owned(
    images: &[ImageLine],
    start: &PiAffine,
    end: &PiAffine,
    cuts: &[PiAffine],
    pi: &CheckedPiBounds,
    budget: &mut Budget,
    copies: &mut FaceCopyCounts,
) -> Result<PieceFaces, Fault> {
    budget.work(1, AT)?;
    if cuts.first() != Some(start) || cuts.last() != Some(end) {
        return Err(invalid());
    }
    let (line_count, stratum_count, max_singleton_gaps, max_open_gaps) =
        piece_envelope(images, cuts, budget)?;
    let lines = raw_lines(images, line_count, budget)?;
    let partition = check_time_cuts(&lines, cuts, pi, budget);
    let unresolved_partition = match partition {
        Ok(()) => false,
        Err(fault) if fault.kind == FaultKind::Invalid(InvalidCode::PendingPremise) => true,
        Err(fault) => return Err(fault),
    };
    let mut strata = Vec::new();
    strata
        .try_reserve_exact(stratum_count)
        .map_err(|_| Fault::allocation(AT))?;
    let mut singleton_gaps = Vec::new();
    singleton_gaps
        .try_reserve_exact(max_singleton_gaps)
        .map_err(|_| Fault::allocation(AT))?;
    let mut open_gaps = Vec::new();
    open_gaps
        .try_reserve_exact(max_open_gaps)
        .map_err(|_| Fault::allocation(AT))?;
    let mid_divisor = Rational::from_ratio(2, 1, budget)?;
    for (index, cut) in cuts.iter().enumerate() {
        let point = if unresolved_partition {
            None
        } else {
            match faces_at(images, cut, pi, budget) {
                Ok(faces) => Some(faces),
                Err(fault) if fault.kind == FaultKind::Invalid(InvalidCode::PendingPremise) => None,
                Err(fault) => return Err(fault),
            }
        };
        if let Some(faces) = &point {
            for gap in &faces.gaps {
                budget.work(1, AT)?;
                singleton_gaps.push(TimeGapWitness {
                    at: copy_endpoint(cut, budget, &mut copies.endpoints)?,
                    gap: GapWitness {
                        face: gap.face,
                        phase: copy_endpoint(&gap.phase, budget, &mut copies.endpoints)?,
                    },
                });
            }
        }
        strata.push(point);
        if let Some(next) = cuts.get(index + 1) {
            let open = if unresolved_partition {
                None
            } else {
                let midpoint = cut.add(next, budget)?.div(&mid_divisor, budget)?;
                match faces_at(images, &midpoint, pi, budget) {
                    Ok(faces) => {
                        let previous = open_gaps.len();
                        let mut pending = false;
                        for gap in &faces.gaps {
                            let phase = match open_gap_line(&lines, gap, &midpoint, pi, budget) {
                                Ok(phase) => phase,
                                Err(fault)
                                    if fault.kind
                                        == FaultKind::Invalid(InvalidCode::PendingPremise) =>
                                {
                                    pending = true;
                                    break;
                                }
                                Err(fault) => return Err(fault),
                            };
                            open_gaps.push(OpenTimeGapWitness {
                                start: copy_endpoint(cut, budget, &mut copies.endpoints)?,
                                end: copy_endpoint(next, budget, &mut copies.endpoints)?,
                                phase,
                                sample_face: gap.face,
                            });
                        }
                        if pending {
                            open_gaps.truncate(previous);
                            None
                        } else {
                            Some(faces)
                        }
                    }
                    Err(fault) if fault.kind == FaultKind::Invalid(InvalidCode::PendingPremise) => {
                        None
                    }
                    Err(fault) => return Err(fault),
                }
            };
            strata.push(open);
        }
    }
    Ok(PieceFaces {
        strata,
        singleton_gaps,
        open_gaps,
    })
}

/// Check wraps and angular faces over authenticated child lines, without
/// repeating child receipt replay.
pub(super) fn checked_lines_piece(
    lines: &[[EndpointLine; 2]],
    window: &PieceWindow<'_>,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<PieceFaces, Fault> {
    let mut copies = FaceCopyCounts::default();
    let result = budget.with_work_phase("future union faces", "checked lines piece", |budget| {
        checked_lines_piece_owned(lines, window, pi, budget, &mut copies)
    });
    emit_copy_observations("checked lines piece", &copies, &result, true, true);
    result
}

/// Execute the direct copies accounted by this phase owner.
fn checked_lines_piece_owned(
    lines: &[[EndpointLine; 2]],
    window: &PieceWindow<'_>,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
    copies: &mut FaceCopyCounts,
) -> Result<PieceFaces, Fault> {
    let PieceWindow {
        wraps,
        start,
        end,
        cuts,
        max_copies,
    } = *window;
    if wraps.len() != lines.len() || max_copies == 0 {
        return Err(invalid());
    }
    let mut counts = Vec::new();
    counts
        .try_reserve_exact(wraps.len())
        .map_err(|_| Fault::allocation(AT))?;
    budget.work(
        (wraps.len() as u64)
            .checked_mul(2)
            .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?,
        AT,
    )?;
    let mut total = 0_u32;
    for (pair, range) in lines.iter().zip(wraps.iter()) {
        let lower_start = pair[0].at(start, budget)?;
        let lower_end = pair[0].at(end, budget)?;
        let upper_start = pair[1].at(start, budget)?;
        let upper_end = pair[1].at(end, budget)?;
        let lower = if lower_start.compare(&lower_end, pi, budget)? == Ordering::Greater {
            &lower_end
        } else {
            &lower_start
        };
        let upper = if upper_start.compare(&upper_end, pi, budget)? == Ordering::Less {
            &upper_end
        } else {
            &upper_start
        };
        let remaining = max_copies.checked_sub(total).ok_or_else(invalid)?;
        let count = check_wrap_bounds(
            lower,
            upper,
            &range.first,
            &range.last,
            remaining,
            pi,
            budget,
        )?;
        total = total
            .checked_add(count)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedVertices, AT))?;
        counts.push(count);
    }
    budget.check(BudgetKind::StagedVertices, u64::from(total), AT)?;
    budget.work(
        u64::from(total)
            .checked_mul(2)
            .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?,
        AT,
    )?;
    let mut images = Vec::new();
    images
        .try_reserve_exact(usize::try_from(total).map_err(|_| invalid())?)
        .map_err(|_| Fault::allocation(AT))?;
    for ((pair, range), count) in lines.iter().zip(wraps.iter()).zip(counts) {
        let mut k = copy_coefficient(&range.first, budget, &mut copies.coefficients)?;
        for _ in 0..count {
            images.push(ImageLine {
                lower: EndpointLine {
                    intercept: copy_endpoint(&pair[0].intercept, budget, &mut copies.endpoints)?,
                    slope: copy_coefficient(&pair[0].slope, budget, &mut copies.coefficients)?,
                },
                upper: EndpointLine {
                    intercept: copy_endpoint(&pair[1].intercept, budget, &mut copies.endpoints)?,
                    slope: copy_coefficient(&pair[1].slope, budget, &mut copies.coefficients)?,
                },
                k: copy_coefficient(&k, budget, &mut copies.coefficients)?,
                owns_lower: true,
                owns_upper: true,
                // A child Lift reaches its own source. The original source map
                // has not yet been checked in this private ray-piece route.
            });
            k = k.add(&Rational::one(), budget)?;
        }
    }
    check_piece(&images, start, end, cuts, pi, budget)
}

/// Recheck every singleton and intervening open segment against every arc.
///
/// `endpoints` includes distinct zero and tau endpoints in checked order.
/// The tau endpoint is a band boundary, not a second chart singleton.
///
/// # Errors
/// Refuses malformed incidence, count overflow or exhausted caller resources.
fn check_faces(
    endpoints: &[PiAffine],
    arcs: &[Arc],
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<Faces, Fault> {
    budget.work(1, AT)?;
    let endpoint_count = endpoints.len();
    let segments = endpoint_count.checked_sub(1).ok_or_else(invalid)?;
    let count = segments
        .checked_mul(2)
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedVertices, AT))?;
    let visits = count
        .checked_mul(arcs.len())
        .and_then(|value| value.checked_add(count))
        .and_then(|value| value.checked_add(arcs.len()))
        .and_then(|value| value.checked_add(2))
        .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?;
    budget.check(BudgetKind::StagedVertices, count as u64, AT)?;
    budget.check(
        BudgetKind::StagedPayloadBytes,
        count.saturating_mul(size_of::<FaceStatus>()) as u64,
        AT,
    )?;
    budget.work(visits as u64, AT)?;
    if segments == 0 {
        return Err(invalid());
    }
    let zero = PiAffine::rational(Rational::zero());
    let tau = PiAffine {
        base: Rational::zero(),
        pi: Rational::from_ratio(2, 1, budget)?,
    };
    budget.work(endpoint_count as u64, AT)?;
    if endpoints.first() != Some(&zero) || endpoints.last() != Some(&tau) {
        return Err(invalid());
    }
    for pair in endpoints.windows(2) {
        if pair[0].compare(&pair[1], pi, budget)? != Ordering::Less {
            return Err(invalid());
        }
    }
    for arc in arcs {
        let valid_indices = arc.start < endpoint_count && arc.end < endpoint_count;
        let valid_singleton = arc.start != arc.end || (arc.owns_start && arc.owns_end);
        let owns_duplicate_seam = arc.end == segments && arc.owns_end;
        if !valid_indices || arc.start > arc.end || !valid_singleton || owns_duplicate_seam {
            return Err(invalid());
        }
    }
    let mut statuses = Vec::new();
    statuses
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    for index in 0..segments {
        let mut point = FaceStatus::Gap;
        let mut segment = FaceStatus::Gap;
        for arc in arcs {
            let owns_point = (arc.start < index && index < arc.end)
                || (arc.start == index && arc.owns_start)
                || (arc.end == index && arc.owns_end);
            let covers_segment = arc.start <= index && index < arc.end;
            if owns_point {
                point = FaceStatus::Outer;
            }
            if covers_segment {
                segment = FaceStatus::Outer;
            }
        }
        statuses.push(point);
        statuses.push(segment);
    }
    let gaps = gap_witnesses(endpoints, &statuses, budget)?;
    Ok(Faces { statuses, gaps })
}

/// Retain a singleton or exact interior point for every uncovered angular face.
fn gap_witnesses(
    endpoints: &[PiAffine],
    statuses: &[FaceStatus],
    budget: &mut Budget,
) -> Result<Vec<GapWitness>, Fault> {
    let mut copies = FaceCopyCounts::default();
    let result = budget.with_work_phase("future union faces", "gap witnesses", |budget| {
        gap_witnesses_owned(endpoints, statuses, budget, &mut copies)
    });
    emit_copy_observations("gap witnesses", &copies, &result, true, false);
    result
}

/// Execute the direct copies accounted by this phase owner.
fn gap_witnesses_owned(
    endpoints: &[PiAffine],
    statuses: &[FaceStatus],
    budget: &mut Budget,
    copies: &mut FaceCopyCounts,
) -> Result<Vec<GapWitness>, Fault> {
    budget.work(
        (statuses.len() as u64)
            .checked_mul(2)
            .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?,
        AT,
    )?;
    let gap_count = statuses
        .iter()
        .filter(|status| **status == FaceStatus::Gap)
        .count();
    budget.check(
        BudgetKind::StagedVertices,
        (statuses.len() as u64)
            .checked_add(gap_count as u64)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedVertices, AT))?,
        AT,
    )?;
    let mut gap_bytes = statuses
        .len()
        .checked_mul(size_of::<FaceStatus>())
        .and_then(|value| {
            gap_count
                .checked_mul(size_of::<GapWitness>())
                .and_then(|extra| value.checked_add(extra))
        })
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?
        as u64;
    budget.check(BudgetKind::StagedPayloadBytes, gap_bytes, AT)?;
    budget.work(
        (gap_count as u64)
            .checked_add(if gap_count == 0 { 0 } else { 2 })
            .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?,
        AT,
    )?;
    let mut gaps = Vec::new();
    gaps.try_reserve_exact(gap_count)
        .map_err(|_| Fault::allocation(AT))?;
    let two = Rational::from_ratio(2, 1, budget)?;
    for (face, status) in statuses.iter().enumerate() {
        if *status != FaceStatus::Gap {
            continue;
        }
        budget.work(2, AT)?;
        let endpoint = &endpoints[face / 2];
        let phase = if face % 2 == 0 {
            copy_endpoint(endpoint, budget, &mut copies.endpoints)?
        } else {
            endpoint
                .add(&endpoints[face / 2 + 1], budget)?
                .div(&two, budget)?
        };
        for component in [&phase.base, &phase.pi] {
            let (numerator, denominator) = component.component_bits();
            gap_bytes = gap_bytes
                .checked_add(numerator.div_ceil(8))
                .and_then(|value| value.checked_add(denominator.div_ceil(8)))
                .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
        }
        budget.check(BudgetKind::StagedPayloadBytes, gap_bytes, AT)?;
        gaps.push(GapWitness {
            face: u32::try_from(face).map_err(|_| invalid())?,
            phase,
        });
    }
    Ok(gaps)
}

#[cfg(test)]
mod tests {
    use super::{
        Arc, EndpointLine, FaceStatus, Faces, ImageLine, check_faces, check_piece, check_time_cuts,
        check_wrap_bounds, clip_band, faces_at, open_order,
    };
    use crate::Rational;
    use crate::budget::{Budget, Limits};
    use crate::enclosure::lc_affine_fibre::PiAffine;
    use crate::pi_bounds::{CheckedPiBounds, PiBoundCertificate};

    type TestResult = Result<(), Box<dyn std::error::Error>>;

    fn budget() -> Result<Budget, Box<dyn std::error::Error>> {
        Ok(Budget::new(Limits::blind_cubic())?)
    }

    fn pi(b: &mut Budget) -> Result<CheckedPiBounds, Box<dyn std::error::Error>> {
        Ok(PiBoundCertificate {
            version: 1,
            terms: [2, 1],
            sums: [
                Rational::from_ratio(74, 375, b)?,
                Rational::from_ratio(1, 239, b)?,
            ],
            lower: Rational::from_ratio(128, 41, b)?,
            upper: Rational::from_ratio(640, 203, b)?,
        }
        .check(b)?)
    }

    fn endpoints(
        count: usize,
        b: &mut Budget,
    ) -> Result<Vec<PiAffine>, Box<dyn std::error::Error>> {
        let mut points = Vec::new();
        points.push(PiAffine::rational(Rational::zero()));
        for value in 1..count - 1 {
            points.push(PiAffine::rational(Rational::from_ratio(
                i64::try_from(value)?,
                1,
                b,
            )?));
        }
        points.push(PiAffine {
            base: Rational::zero(),
            pi: Rational::from_ratio(2, 1, b)?,
        });
        Ok(points)
    }

    /// Replay prices count endpoint pairs and slots after storage admission.
    /// ´test:unit:lc-future-union-replay-admission´
    #[test]
    fn replay_admission() -> TestResult {
        use super::{AT, piece_envelope};
        use crate::FaultKind;
        use crate::budget::BudgetKind;
        use crate::testing::work_trace::{observed, without_observation};

        let point = PiAffine::rational(Rational::zero());
        let cuts = std::slice::from_ref(&point);
        let pi = pi(&mut budget()?)?;
        assert!(
            super::endpoint_work(usize::MAX, 1).is_err_and(|fault| matches!(
                fault.kind,
                FaultKind::Exhausted {
                    budget: BudgetKind::Work,
                    ..
                }
            ))
        );
        assert_eq!(super::endpoint_work(4, 1)?, 21);
        let prior = 17;
        let end = PiAffine::rational(Rational::one());
        let image = textbook_image(
            point.clone(),
            end.clone(),
            Rational::zero(),
            0,
            true,
            &mut budget()?,
        )?;
        let mut ledger = budget()?;
        ledger.work(prior, AT)?;
        piece_envelope(&[image], &[point.clone(), end], &mut ledger)?;
        // Eight lines, 39 slots, 96 open gap visits and six fixed units.
        assert_eq!(ledger.usage().work, prior + 149);

        // Two lines, two faces, one stratum, two singleton gaps and six fixed units.
        let piece = prior + 2 + 2 + 1 + 2 + 6;
        for (vertices, bytes, work, kind) in [
            (1, 1, prior, BudgetKind::StagedVertices),
            (2, 1, prior, BudgetKind::StagedPayloadBytes),
            (2, 4096, piece - 1, BudgetKind::Work),
        ] {
            let mut short = Budget::new(Limits {
                work,
                staged_vertices: vertices,
                staged_payload_bytes: bytes,
                ..Limits::blind_cubic()
            })?;
            short.work(prior, AT)?;
            assert!(
                piece_envelope(&[], cuts, &mut short).is_err_and(|fault| matches!(
                    fault.kind,
                    FaultKind::Exhausted { budget, .. } if budget == kind
                ))
            );
            assert_eq!(short.usage().work, prior);
        }
        let mut exact = Budget::new(Limits {
            work: piece,
            ..Limits::blind_cubic()
        })?;
        exact.work(prior, AT)?;
        assert!(piece_envelope(&[], &[], &mut exact).is_err());
        assert_eq!(piece_envelope(&[], cuts, &mut exact)?, (2, 1, 2, 0));
        assert_eq!(exact.usage().work, piece);

        let replay = |work| -> Result<_, crate::Fault> {
            let mut ledger = Budget::new(Limits {
                work,
                ..Limits::blind_cubic()
            })?;
            ledger.work(prior, AT)?;
            let result = faces_at(&[], &point, &pi, &mut ledger);
            Ok((result.map(|faces| faces.statuses), ledger.usage().work))
        };
        let (result, spent) = without_observation(|| replay(1_000_000))?;
        let statuses = result?;
        let (enabled, report) = observed(4096, || replay(spent));
        let (again, paid) = enabled?;
        assert_eq!(again?, statuses);
        assert_eq!(paid, spent);
        assert!(report.complete);
        assert!(!report.ledgers.is_empty());
        let (short, prefix) = replay(spent - 1)?;
        assert!(short.is_err_and(|fault| matches!(
            fault.kind,
            FaultKind::Exhausted {
                budget: BudgetKind::Work,
                ..
            }
        )));
        assert!(prefix >= prior + 1 + 4 + 4);
        let (short, prefix) = replay(prior + 8)?;
        assert!(short.is_err_and(|fault| matches!(
            fault.kind,
            FaultKind::Exhausted {
                budget: BudgetKind::Work,
                ..
            }
        )));
        assert_eq!(prefix, prior + 1);
        Ok(())
    }

    /// Exact face-copy tariffs preserve geometry and storage refusal order.
    /// ´test:unit:lc-future-union-face-copy-boundaries´
    #[test]
    fn face_copy_boundaries() -> TestResult {
        use super::{AT, copy_coefficient, copy_endpoint};
        use crate::FaultKind;
        use crate::budget::BudgetKind;
        use std::mem::size_of;

        let mut construction = budget()?;
        let zero = Rational::zero();
        let nonzero = Rational::from_ratio(3, 5, &mut construction)?;
        let point = PiAffine {
            base: zero.clone(),
            pi: nonzero.clone(),
        };
        let endpoint_price = 7;
        let coefficient_price = 5;
        for (price, copy) in [(endpoint_price, true), (coefficient_price, false)] {
            let mut exact = Budget::new(Limits {
                work: 7 + price,
                ..Limits::blind_cubic()
            })?;
            exact.work(7, AT)?;
            if copy {
                let retained = copy_endpoint(&point, &mut exact, &mut 0_u64)?;
                assert_eq!(retained.base, point.base);
                assert_eq!(retained.pi, point.pi);
            } else {
                assert_eq!(copy_coefficient(&nonzero, &mut exact, &mut 0_u64)?, nonzero);
            }
            assert_eq!(exact.usage().work, 7 + price);

            let mut short = Budget::new(Limits {
                work: 6 + price,
                ..Limits::blind_cubic()
            })?;
            short.work(7, AT)?;
            let refusal = if copy {
                copy_endpoint(&point, &mut short, &mut 0_u64).map(|_| ())
            } else {
                copy_coefficient(&nonzero, &mut short, &mut 0_u64).map(|_| ())
            };
            assert!(refusal.is_err_and(|fault| matches!(
                fault.kind,
                FaultKind::Exhausted {
                    budget: BudgetKind::Work,
                    ..
                }
            )));
            assert_eq!(short.usage().work, 7);
        }

        let mut endpoint_storage = Budget::new(Limits {
            staged_payload_bytes: size_of::<PiAffine>() as u64 - 1,
            ..Limits::blind_cubic()
        })?;
        assert!(
            copy_endpoint(&point, &mut endpoint_storage, &mut 0_u64).is_err_and(|fault| matches!(
                fault.kind,
                FaultKind::Exhausted {
                    budget: BudgetKind::StagedPayloadBytes,
                    ..
                }
            ))
        );
        assert_eq!(endpoint_storage.usage().work, 0);
        let mut coefficient_storage = Budget::new(Limits {
            staged_payload_bytes: size_of::<Rational>() as u64 - 1,
            ..Limits::blind_cubic()
        })?;
        assert!(copy_coefficient(&nonzero, &mut coefficient_storage, &mut 0_u64).is_err());
        assert_eq!(coefficient_storage.usage().work, 0);

        let zero_point = PiAffine::rational(zero.clone());
        let mut zero_endpoint = budget()?;
        let retained = copy_endpoint(&zero_point, &mut zero_endpoint, &mut 0_u64)?;
        assert_eq!(retained.base, zero);
        assert_eq!(retained.pi, zero);
        assert_eq!(zero_endpoint.usage().work, 6);
        let mut zero_coefficient = budget()?;
        assert_eq!(
            copy_coefficient(&zero, &mut zero_coefficient, &mut 0_u64)?,
            zero
        );
        assert_eq!(zero_coefficient.usage().work, 4);

        Ok(())
    }

    /// The copy events report completed records and refused prefixes.
    /// ´test:unit:lc-future-union-face-copy-layout-fields´
    #[expect(clippy::too_many_lines, reason = "checks the complete event contract")]
    #[test]
    fn face_copy_layout_fields() -> TestResult {
        use std::collections::BTreeMap;
        use std::sync::{Arc, Mutex};
        use tracing::field::{Field, Visit};
        use tracing::span::{Attributes, Id, Record};
        use tracing::subscriber::Interest;
        use tracing::{Event, Metadata, Subscriber};

        struct Fields(BTreeMap<String, String>);
        impl Visit for Fields {
            fn record_debug(&mut self, field: &Field, value: &dyn std::fmt::Debug) {
                self.0.insert(field.name().to_owned(), format!("{value:?}"));
            }
        }
        struct Recorder(Arc<Mutex<Vec<BTreeMap<String, String>>>>);
        impl Subscriber for Recorder {
            fn register_callsite(&self, metadata: &'static Metadata<'static>) -> Interest {
                if self.enabled(metadata) {
                    Interest::sometimes()
                } else {
                    Interest::never()
                }
            }
            fn enabled(&self, metadata: &Metadata<'_>) -> bool {
                metadata.target() == "nrz::work" && metadata.name() == "nrz.layout"
            }
            fn new_span(&self, _: &Attributes<'_>) -> Id {
                Id::from_u64(1)
            }
            fn record(&self, _: &Id, _: &Record<'_>) {}
            fn record_follows_from(&self, _: &Id, _: &Id) {}
            fn event(&self, event: &Event<'_>) {
                let mut fields = Fields(BTreeMap::new());
                event.record(&mut fields);
                self.0
                    .lock()
                    .unwrap_or_else(std::sync::PoisonError::into_inner)
                    .push(fields.0);
            }
            fn enter(&self, _: &Id) {}
            fn exit(&self, _: &Id) {}
        }

        let guard = crate::testing::work_trace::dispatcher_guard();
        let seen = Arc::new(Mutex::new(Vec::new()));
        tracing::subscriber::with_default(Recorder(Arc::clone(&seen)), || -> TestResult {
            tracing::callsite::rebuild_interest_cache();
            let point = PiAffine::rational(Rational::zero());
            for limit in [100, 6, 0] {
                let mut copies = super::FaceCopyCounts::default();
                let mut ledger = Budget::new(Limits {
                    work: limit,
                    ..Limits::blind_cubic()
                })?;
                let result =
                    ledger.with_work_phase("future union faces", "sample phase", |budget| {
                        for _ in 0..2 {
                            super::copy_endpoint(&point, budget, &mut copies.endpoints)?;
                            super::copy_coefficient(
                                &Rational::zero(),
                                budget,
                                &mut copies.coefficients,
                            )?;
                        }
                        Ok(())
                    });
                super::emit_copy_observations("sample phase", &copies, &result, true, true);
            }
            Ok(())
        })?;
        let events = seen
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        assert_eq!(events.len(), 6);
        for (fields, (action, unit, count, outcome)) in events.iter().zip([
            ("endpoint-copy", "endpoints", "2", "completed"),
            ("coefficient-copy", "coefficients", "2", "completed"),
            ("endpoint-copy", "endpoints", "1", "refused"),
            ("coefficient-copy", "coefficients", "0", "refused"),
            ("endpoint-copy", "endpoints", "0", "refused"),
            ("coefficient-copy", "coefficients", "0", "refused"),
        ]) {
            for (name, value) in [
                ("family", "cas.future-union-faces"),
                ("operation", "sample phase"),
                ("phase", "copy"),
                ("action", action),
                ("unit", unit),
                ("outcome", outcome),
            ] {
                assert!(
                    fields
                        .get(name)
                        .is_some_and(|actual| actual.contains(value))
                );
            }
            for (name, value) in [
                ("tariff_revision", "1"),
                ("count", count),
                ("complete", "true"),
                ("loss", "false"),
            ] {
                assert_eq!(fields.get(name).map(String::as_str), Some(value));
            }
        }
        drop(events);
        drop(guard);
        for limit in [0, 6, 100] {
            let run = || -> Result<(bool, u64), Box<dyn std::error::Error>> {
                let point = PiAffine::rational(Rational::zero());
                let mut ledger = Budget::new(Limits {
                    work: limit,
                    ..Limits::blind_cubic()
                })?;
                let mut copies = super::FaceCopyCounts::default();
                let result =
                    ledger.with_work_phase("future union faces", "sample phase", |budget| {
                        for _ in 0..2 {
                            super::copy_endpoint(&point, budget, &mut copies.endpoints)?;
                        }
                        Ok(())
                    });
                super::emit_copy_observations("sample phase", &copies, &result, true, false);
                Ok((result.is_ok(), ledger.usage().work))
            };
            let (enabled, report) = crate::testing::work_trace::observed(1024, run);
            assert_eq!(
                enabled?,
                crate::testing::work_trace::without_observation(run)?
            );
            assert!(report.complete);
        }
        Ok(())
    }

    /// ´test:unit:lc-future-union-independent-angular-faces´
    #[test]
    fn every_segment_and_singleton_is_independent() -> TestResult {
        let left = Arc {
            start: 0,
            end: 1,
            owns_start: true,
            owns_end: false,
        };
        let right = Arc {
            start: 1,
            end: 3,
            owns_start: false,
            owns_end: false,
        };
        let b = &mut budget()?;
        let pi = pi(b)?;
        let points = endpoints(4, b)?;
        let faces = check_faces(&points, &[left, right], &pi, b)?;
        assert_eq!(
            faces.statuses,
            [
                FaceStatus::Outer,
                FaceStatus::Outer,
                FaceStatus::Gap,
                FaceStatus::Outer,
                FaceStatus::Outer,
                FaceStatus::Outer,
            ]
        );
        assert!(!faces.outer_full());
        assert_eq!(faces.gaps.len(), 1);
        assert_eq!(faces.gaps[0].face, 2);
        assert_eq!(faces.gaps[0].phase, points[1]);
        let joined = check_faces(
            &points,
            &[
                left,
                Arc {
                    owns_start: true,
                    ..right
                },
            ],
            &pi,
            b,
        )?;
        assert!(joined.outer_full());
        assert_eq!(joined.statuses[2], FaceStatus::Outer);
        assert_eq!(joined.gaps.first(), None);
        Ok(())
    }

    /// ´test:unit:lc-future-union-gap-witnesses´
    #[test]
    fn uncovered_points_and_segments_retain_exact_witnesses() -> TestResult {
        let b = &mut budget()?;
        let pi = pi(b)?;
        let points = endpoints(3, b)?;
        let faces = check_faces(&points, &[], &pi, b)?;
        assert_eq!(faces.gaps.len(), faces.statuses.len());
        assert_eq!(faces.gaps[0].phase, points[0]);
        assert_eq!(
            faces.gaps[1].phase,
            PiAffine::rational(Rational::from_ratio(1, 2, b)?)
        );
        assert_eq!(faces.gaps[2].phase, points[1]);
        Ok(())
    }

    /// ´test:unit:lc-future-union-seam-ownership´
    #[test]
    fn chart_seam_is_one_owned_point() -> TestResult {
        let full = Arc {
            start: 0,
            end: 1,
            owns_start: true,
            owns_end: false,
        };
        let b = &mut budget()?;
        let pi = pi(b)?;
        let points = endpoints(2, b)?;
        let faces = check_faces(&points, &[full], &pi, b)?;
        assert!(faces.outer_full());
        let open = check_faces(
            &points,
            &[Arc {
                owns_start: false,
                ..full
            }],
            &pi,
            b,
        )?;
        assert_eq!(open.statuses[0], FaceStatus::Gap);
        assert!(!open.outer_full());
        let duplicate_tau = Arc {
            owns_end: true,
            ..full
        };
        assert!(check_faces(&points, &[duplicate_tau], &pi, b).is_err());
        Ok(())
    }

    /// ´test:unit:lc-future-union-ordered-chart-endpoints´
    #[test]
    fn endpoint_order_and_tau_are_checked() -> TestResult {
        let b = &mut budget()?;
        let pi = pi(b)?;
        let mut points = endpoints(4, b)?;
        let full = Arc {
            start: 0,
            end: 3,
            owns_start: true,
            owns_end: false,
        };
        assert!(check_faces(&points, &[full], &pi, b)?.outer_full());
        points.swap(1, 2);
        assert!(check_faces(&points, &[full], &pi, b).is_err());
        points.swap(1, 2);
        points.pop();
        assert!(check_faces(&points, &[full], &pi, b).is_err());
        Ok(())
    }

    /// ´test:unit:lc-future-union-exact-wrap-seam´
    #[test]
    fn exact_wrap_requires_owning_next_band() -> TestResult {
        let b = &mut budget()?;
        let pi = pi(b)?;
        let points = endpoints(2, b)?;
        let zero = Rational::zero();
        let one = Rational::one();
        assert_eq!(
            check_wrap_bounds(&points[0], &points[1], &zero, &one, 2, &pi, b)?,
            2
        );
        assert!(check_wrap_bounds(&points[0], &points[1], &zero, &zero, 2, &pi, b).is_err());
        assert!(check_wrap_bounds(&points[0], &points[1], &zero, &one, 1, &pi, b).is_err());
        assert!(check_wrap_bounds(&points[0], &points[1], &one, &one, 2, &pi, b).is_err());
        Ok(())
    }

    /// ´test:unit:lc-future-union-half-open-band-ownership´
    #[test]
    fn clip_preserves_original_and_band_endpoint_ownership() -> TestResult {
        let b = &mut budget()?;
        let pi = pi(b)?;
        let points = endpoints(2, b)?;
        let zero = Rational::zero();
        let one = Rational::one();
        let left = clip_band(&points[0], &points[1], true, true, &zero, &pi, b)?
            .ok_or("missing left-band image")?;
        assert!(left.owns_start);
        assert!(!left.owns_end);
        assert_eq!(left.start, points[0]);
        assert_eq!(left.end, points[1]);
        let seam = clip_band(&points[0], &points[1], true, true, &one, &pi, b)?
            .ok_or("missing owned seam")?;
        assert_eq!(seam.start, points[0]);
        assert_eq!(seam.end, points[0]);
        assert!(seam.owns_start && seam.owns_end);
        assert!(clip_band(&points[0], &points[1], true, false, &one, &pi, b)?.is_none());
        assert!(clip_band(&points[1], &points[1], true, true, &zero, &pi, b)?.is_none());
        Ok(())
    }

    /// ´test:unit:lc-future-union-all-time-crossings´
    #[test]
    fn time_partition_must_include_each_crossing_singleton() -> TestResult {
        let b = &mut budget()?;
        let pi = pi(b)?;
        let zero = PiAffine::rational(Rational::zero());
        let one = PiAffine::rational(Rational::one());
        let two = PiAffine::rational(Rational::from_ratio(2, 1, b)?);
        let lines = [
            EndpointLine {
                intercept: zero.clone(),
                slope: Rational::one(),
            },
            EndpointLine {
                intercept: one.clone(),
                slope: Rational::zero(),
            },
        ];
        assert!(check_time_cuts(&lines, &[zero.clone(), two.clone()], &pi, b).is_err());
        assert!(open_order(&lines[0], &lines[1], &zero, &two, &pi, b).is_err());
        check_time_cuts(&lines, &[zero.clone(), one.clone(), two.clone()], &pi, b)?;
        assert_eq!(
            open_order(&lines[0], &lines[1], &zero, &one, &pi, b)?,
            std::cmp::Ordering::Less
        );
        assert_eq!(
            open_order(&lines[0], &lines[1], &one, &two, &pi, b)?,
            std::cmp::Ordering::Greater
        );
        Ok(())
    }

    /// ´test:unit:lc-future-union-outer-time-face´
    #[test]
    fn time_face_keeps_outer_seam_and_segment() -> TestResult {
        let b = &mut budget()?;
        let pi = pi(b)?;
        let points = endpoints(2, b)?;
        let flat = Rational::zero();
        let images = [
            ImageLine {
                lower: EndpointLine {
                    intercept: points[0].clone(),
                    slope: flat.clone(),
                },
                upper: EndpointLine {
                    intercept: points[1].clone(),
                    slope: flat.clone(),
                },
                k: flat.clone(),
                owns_lower: false,
                owns_upper: false,
            },
            ImageLine {
                lower: EndpointLine {
                    intercept: points[1].clone(),
                    slope: flat.clone(),
                },
                upper: EndpointLine {
                    intercept: points[1].clone(),
                    slope: flat,
                },
                k: Rational::one(),
                owns_lower: true,
                owns_upper: true,
            },
        ];
        let faces = faces_at(&images, &points[0], &pi, b)?;
        assert_eq!(faces.statuses, [FaceStatus::Outer, FaceStatus::Outer]);
        assert!(faces.outer_full());
        Ok(())
    }

    /// ´test:unit:lc-future-union-all-time-strata´
    #[test]
    fn piece_replays_both_boundaries_and_open_time() -> TestResult {
        let b = &mut budget()?;
        let pi = pi(b)?;
        let angular = endpoints(2, b)?;
        let start = PiAffine::rational(Rational::zero());
        let end = PiAffine::rational(Rational::one());
        let image = ImageLine {
            lower: EndpointLine {
                intercept: angular[0].clone(),
                slope: Rational::zero(),
            },
            upper: EndpointLine {
                intercept: angular[1].clone(),
                slope: Rational::zero(),
            },
            k: Rational::zero(),
            owns_lower: true,
            owns_upper: false,
        };
        let cuts = [start.clone(), end.clone()];
        let piece = check_piece(std::slice::from_ref(&image), &start, &end, &cuts, &pi, b)?;
        assert_eq!(piece.strata.len(), 3);
        assert!(
            piece
                .strata
                .iter()
                .all(|face| face.as_ref().is_some_and(Faces::outer_full))
        );
        assert!(check_piece(std::slice::from_ref(&image), &end, &start, &cuts, &pi, b).is_err());
        let open = ImageLine {
            owns_lower: false,
            ..image
        };
        let piece = check_piece(&[open], &start, &end, &cuts, &pi, b)?;
        assert!(
            piece
                .strata
                .iter()
                .all(|face| face.as_ref().is_some_and(|faces| !faces.outer_full()))
        );
        assert_eq!(piece.singleton_gaps.len(), 2);
        assert_eq!(piece.singleton_gaps[0].at, start);
        assert_eq!(piece.singleton_gaps[1].at, end);
        assert_eq!(piece.singleton_gaps[0].gap.phase, angular[0]);
        assert_eq!(piece.singleton_gaps[1].gap.phase, angular[0]);
        let has_open_gap = !piece.open_gaps.is_empty();
        assert!(has_open_gap);
        assert_eq!(piece.open_gaps[0].start, start);
        assert_eq!(piece.open_gaps[0].end, end);
        let half = PiAffine::rational(Rational::from_ratio(1, 2, b)?);
        assert_eq!(piece.open_gaps[0].phase.at(&half, b)?, angular[0]);
        Ok(())
    }

    /// `test:unit:lc-future-union-two-images-jointly-fill-finite-chart`.
    #[test]
    fn two_images_jointly_fill_each_others_angular_gap() -> TestResult {
        let b = &mut budget()?;
        let pi = pi(b)?;
        let zero = PiAffine::rational(Rational::zero());
        let four = PiAffine::rational(Rational::from_ratio(4, 1, b)?);
        let tau = PiAffine {
            base: Rational::zero(),
            pi: Rational::from_ratio(2, 1, b)?,
        };
        let flat = Rational::zero();
        let line = |point: &PiAffine| EndpointLine {
            intercept: point.clone(),
            slope: flat.clone(),
        };
        let left = ImageLine {
            lower: line(&zero),
            upper: line(&four),
            k: flat.clone(),
            owns_lower: true,
            owns_upper: true,
        };
        let right = ImageLine {
            lower: line(&four),
            upper: line(&tau),
            k: flat,
            owns_lower: true,
            owns_upper: false,
        };
        let start = zero;
        let end = PiAffine::rational(Rational::one());
        let cuts = [start.clone(), end.clone()];
        for image in [&left, &right] {
            let piece = check_piece(std::slice::from_ref(image), &start, &end, &cuts, &pi, b)?;
            assert!(
                piece
                    .strata
                    .iter()
                    .any(|face| face.as_ref().is_some_and(|f| !f.outer_full()))
            );
        }
        let joined = check_piece(&[left, right], &start, &end, &cuts, &pi, b)?;
        assert!(
            joined
                .strata
                .iter()
                .all(|face| face.as_ref().is_some_and(Faces::outer_full))
        );
        assert_eq!(joined.singleton_gaps.len(), 0);
        assert_eq!(joined.open_gaps.len(), 0);
        Ok(())
    }

    /// ´test:unit:lc-future-union-wrapped-time-crossing´
    #[test]
    fn wrapped_images_require_their_canonical_crossing_cut() -> TestResult {
        let b = &mut budget()?;
        let pi = pi(b)?;
        let zero = PiAffine::rational(Rational::zero());
        let half = PiAffine::rational(Rational::from_ratio(1, 2, b)?);
        let one = PiAffine::rational(Rational::one());
        let two = Rational::from_ratio(2, 1, b)?;
        let plus_two = PiAffine {
            base: two,
            pi: Rational::from_ratio(2, 1, b)?,
        };
        let first = EndpointLine {
            intercept: one.clone(),
            slope: Rational::one(),
        };
        let second = EndpointLine {
            intercept: plus_two,
            slope: Rational::from_ratio(-1, 1, b)?,
        };
        let images = [
            ImageLine {
                lower: first.clone(),
                upper: first,
                k: Rational::zero(),
                owns_lower: true,
                owns_upper: true,
            },
            ImageLine {
                lower: second.clone(),
                upper: second,
                k: Rational::one(),
                owns_lower: true,
                owns_upper: true,
            },
        ];
        let complete = [zero.clone(), half, one.clone()];
        check_piece(&images, &zero, &one, &complete, &pi, b)?;
        assert!(matches!(
            check_piece(&images, &zero, &one, &[zero.clone(), one.clone()], &pi, b),
            Err(fault)
                if fault.kind
                    == crate::error::FaultKind::Invalid(
                        crate::error::InvalidCode::UnsupportedCertificate,
                    )
        ));
        Ok(())
    }

    fn textbook_pi(base: i64, pi: i64, b: &mut Budget) -> Result<PiAffine, crate::Fault> {
        Ok(PiAffine {
            base: Rational::from_ratio(base, 1, b)?,
            pi: Rational::from_ratio(pi, 1, b)?,
        })
    }

    fn textbook_image(
        lower: PiAffine,
        upper: PiAffine,
        slope: Rational,
        wrap: i64,
        owns_upper: bool,
        b: &mut Budget,
    ) -> Result<ImageLine, crate::Fault> {
        Ok(ImageLine {
            lower: EndpointLine {
                intercept: lower,
                slope: slope.clone(),
            },
            upper: EndpointLine {
                intercept: upper,
                slope,
            },
            k: Rational::from_ratio(wrap, 1, b)?,
            owns_lower: true,
            owns_upper,
        })
    }

    /// A closed static fundamental window is full and its phase laws transport exactly.
    /// ´test:unit:lc-future-union-textbook-full-period´
    #[test]
    fn textbook_full_period_geometry() -> TestResult {
        use super::super::relative::check_relative_period;
        let b = &mut budget()?;
        let authority = pi(b)?;
        let zero = textbook_pi(0, 0, b)?;
        let one = textbook_pi(1, 0, b)?;
        let half = textbook_pi(0, 1, b)?;
        let tau = textbook_pi(0, 2, b)?;
        let flat = Rational::zero();
        let images = [
            textbook_image(zero.clone(), half.clone(), flat.clone(), 0, true, b)?,
            textbook_image(half, tau, flat.clone(), 0, false, b)?,
        ];
        let lines = [
            [images[0].lower.clone(), images[0].upper.clone()],
            [images[1].lower.clone(), images[1].upper.clone()],
        ];
        assert_eq!(
            check_relative_period(
                &lines,
                &zero,
                &one,
                &zero,
                &[flat.clone(), flat],
                &authority,
                b
            )?,
            one
        );
        let piece = check_piece(
            &images,
            &zero,
            &one,
            &[zero.clone(), one.clone()],
            &authority,
            b,
        )?;
        assert!(
            piece
                .strata
                .iter()
                .all(|face| face.as_ref().is_some_and(Faces::outer_full))
        );
        for repetition in 0..=2 {
            let time = textbook_pi(repetition, 0, b)?;
            for image in &images {
                assert_eq!(image.lower.at(&time, b)?, image.lower.intercept);
                assert_eq!(image.upper.at(&time, b)?, image.upper.intercept);
            }
        }
        Ok(())
    }

    /// Distinct constant rates are full initially but retain a recurring outer gap.
    /// ´test:unit:lc-future-union-textbook-distinct-rate-gap´
    #[test]
    fn textbook_distinct_rate_recurring_gap() -> TestResult {
        use super::super::relative::check_relative_period;
        let b = &mut budget()?;
        let authority = pi(b)?;
        let zero = textbook_pi(0, 0, b)?;
        let half = PiAffine {
            base: Rational::zero(),
            pi: Rational::from_ratio(1, 2, b)?,
        };
        let pi_point = textbook_pi(0, 1, b)?;
        let tau = textbook_pi(0, 2, b)?;
        let one = Rational::one();
        let two = Rational::from_ratio(2, 1, b)?;
        let first = textbook_image(zero.clone(), pi_point.clone(), one.clone(), 0, true, b)?;
        let second = textbook_image(pi_point, tau.clone(), two, 0, false, b)?;
        let lines = [
            [first.lower.clone(), first.upper.clone()],
            [second.lower.clone(), second.upper.clone()],
        ];
        assert_eq!(
            check_relative_period(
                &lines,
                &zero,
                &tau,
                &PiAffine::rational(one),
                &[Rational::zero(), Rational::one()],
                &authority,
                b
            )?,
            tau
        );
        assert!(faces_at(&[first.clone(), second.clone()], &zero, &authority, b)?.outer_full());
        let mut shifted = second;
        shifted.k = Rational::one();
        let gap = faces_at(&[first.clone(), shifted.clone()], &half, &authority, b)?;
        assert!(!gap.outer_full());
        assert_ne!(gap.gaps.len(), 0);
        let later = PiAffine {
            base: Rational::zero(),
            pi: Rational::from_ratio(5, 2, b)?,
        };
        let mut later_first = first;
        later_first.k = Rational::one();
        shifted.k = Rational::from_ratio(3, 1, b)?;
        let repeated = faces_at(&[later_first, shifted], &later, &authority, b)?;
        assert_eq!(gap.gaps, repeated.gaps);
        Ok(())
    }

    /// Two moving images first touch to fill at pi; one image fills at two pi.
    /// ´test:unit:lc-future-union-textbook-pi-horizons´
    #[test]
    fn textbook_pi_and_two_pi_horizons() -> TestResult {
        let b = &mut budget()?;
        let authority = pi(b)?;
        let zero = textbook_pi(0, 0, b)?;
        let half = PiAffine {
            base: Rational::zero(),
            pi: Rational::from_ratio(1, 2, b)?,
        };
        let pi_point = textbook_pi(0, 1, b)?;
        let tau = textbook_pi(0, 2, b)?;
        let first = ImageLine {
            lower: EndpointLine {
                intercept: zero.clone(),
                slope: Rational::one(),
            },
            upper: EndpointLine {
                intercept: zero,
                slope: Rational::from_ratio(2, 1, b)?,
            },
            k: Rational::zero(),
            owns_lower: true,
            owns_upper: false,
        };
        let second = ImageLine {
            lower: EndpointLine {
                intercept: pi_point.clone(),
                slope: Rational::one(),
            },
            upper: EndpointLine {
                intercept: pi_point.clone(),
                slope: Rational::from_ratio(2, 1, b)?,
            },
            k: Rational::zero(),
            owns_lower: true,
            owns_upper: false,
        };
        let before = faces_at(&[first.clone(), second.clone()], &half, &authority, b)?;
        assert!(!before.outer_full());
        assert_ne!(before.gaps.len(), 0);
        let mut wrapped = second;
        wrapped.k = Rational::one();
        assert!(faces_at(&[first.clone(), wrapped], &pi_point, &authority, b)?.outer_full());
        let mut single = first;
        single.k = Rational::one();
        assert!(faces_at(&[single], &tau, &authority, b)?.outer_full());
        Ok(())
    }

    /// Two exact-rate points leave a gap despite a lifted hull wider than a turn.
    /// ´test:unit:lc-future-union-textbook-wide-hull-points´
    #[test]
    fn textbook_wide_hull_points_remain_gapped() -> TestResult {
        use super::super::relative::check_relative_period;
        let b = &mut budget()?;
        let authority = pi(b)?;
        let zero = textbook_pi(0, 0, b)?;
        let three_pi = textbook_pi(0, 3, b)?;
        let tau = textbook_pi(0, 2, b)?;
        let one = Rational::one();
        let first = textbook_image(zero.clone(), zero.clone(), one.clone(), 0, true, b)?;
        let second = textbook_image(three_pi.clone(), three_pi, one.clone(), 1, true, b)?;
        let lines = [
            [first.lower.clone(), first.upper.clone()],
            [second.lower.clone(), second.upper.clone()],
        ];
        check_relative_period(
            &lines,
            &zero,
            &tau,
            &PiAffine::rational(one),
            &[Rational::zero(), Rational::zero()],
            &authority,
            b,
        )?;
        let gap = faces_at(&[first.clone(), second.clone()], &zero, &authority, b)?;
        assert!(!gap.outer_full());
        assert_ne!(gap.gaps.len(), 0);
        let mut later_first = first;
        later_first.k = Rational::one();
        let mut later_second = second;
        later_second.k = Rational::from_ratio(2, 1, b)?;
        let repeated = faces_at(&[later_first, later_second], &tau, &authority, b)?;
        assert_eq!(gap.gaps, repeated.gaps);
        Ok(())
    }
}
