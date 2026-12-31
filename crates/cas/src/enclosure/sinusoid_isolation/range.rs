// SPDX-License-Identifier: AGPL-3.0-only
//! Independent outward replay of each ordered sum over a closed hull.
use super::{
    AT, Budget, Cas, Cell, Fault, FiniteSumRecipe, Handle, Interval, Operator, Rational, Reduction,
    ValueEvidence, invalid, size,
};
use crate::enclosure::{EnclosureGoal, EnclosureRequest};
use std::cmp::Ordering;

/// Common dyadic grid for outward arithmetic.
pub(super) const GRID: u32 = 48;

/// Exact integer interval.
fn scalar(n: i64, b: &mut Budget) -> Result<Interval, Fault> {
    Interval::singleton(&Rational::from_ratio(n, 1, b)?, b)
}

/// Reverse both signs and endpoints.
fn minus(x: &Interval, b: &mut Budget) -> Result<Interval, Fault> {
    Interval::new(x.upper().negated(b)?, x.lower().negated(b)?, b)
}

/// Reconstruct the signed finite polynomial and add a symmetric remainder.
fn polynomial(
    r: &Interval,
    odd: bool,
    degree: u32,
    tail: &Rational,
    b: &mut Budget,
) -> Result<Interval, Fault> {
    let square = r.mul(r, GRID, b)?;
    let mut term = if odd { r.copied(b)? } else { scalar(1, b)? };
    let mut sum = term.copied(b)?;
    for index in 1..=degree {
        b.work(1, AT)?;
        let n = 2 * i64::from(index) + i64::from(odd);
        let denominator = scalar(n, b)?.mul(&scalar(n - 1, b)?, GRID, b)?;
        let factor = square.mul(&denominator.reciprocal(GRID, b)?, GRID, b)?;
        term = minus(&term.mul(&factor, GRID, b)?, b)?;
        sum = sum.add(&term, GRID, b)?;
    }
    let error = Interval::new(tail.negated(b)?, tail.clone(), b)?;
    sum.add(&error, GRID, b)
}

/// Check the actual reduced argument, then transport cosine and sine together.
/// Before range evaluation, `checker::tails` has verified each distinct `SincosTaylorClaim` in the certificate.
fn circular(
    u: &Interval,
    pi: &Interval,
    recipe: &Reduction,
    b: &mut Budget,
) -> Result<(Interval, Interval), Fault> {
    let unit = Interval::new(Rational::one().negated(b)?, Rational::one(), b)?;
    let Reduction::Taylor(index, claim) = recipe else {
        return Ok((unit.copied(b)?, unit));
    };
    for value in [&claim.radius, &claim.sine_tail, &claim.cosine_tail] {
        value.check(b, AT)?;
    }
    let shift_index = Rational::from_ratio(*index, 1, b)?;
    let (_, residue) = crate::trig::reduction::quadrant(&shift_index, b)?;
    let shift = Interval::singleton(&Rational::from_ratio(*index, 2, b)?, b)?;
    let r = u.sub(&shift.mul(pi, GRID, b)?, GRID, b)?;
    if r.abs(GRID, b)?.upper().compare(&claim.radius, b)? == Ordering::Greater {
        return Err(invalid());
    }
    let cosine_bound =
        polynomial(&r, false, claim.degree, &claim.cosine_tail, b)?.intersection(&unit, b)?;
    let sine_bound =
        polynomial(&r, true, claim.degree, &claim.sine_tail, b)?.intersection(&unit, b)?;
    match residue {
        0 => Ok((cosine_bound, sine_bound)),
        1 => Ok((minus(&sine_bound, b)?, cosine_bound)),
        2 => Ok((minus(&cosine_bound, b)?, minus(&sine_bound, b)?)),
        3 => Ok((sine_bound, minus(&cosine_bound, b)?)),
        _ => Err(invalid()),
    }
}

/// Bind every scalar closure to the original cell, excluding time.
pub(super) fn value(
    cas: &mut Cas,
    context: &Handle,
    cell: &Cell,
    handle: &Handle,
    evidence: &ValueEvidence,
    b: &mut Budget,
) -> Result<Interval, Fault> {
    b.work(2, AT)?;
    let expression = cas.state.expression(cas.checked(handle, b)?, b)?;
    match evidence {
        ValueEvidence::Literal => {
            let Operator::Rational(r) = &expression.operator else {
                return Err(invalid());
            };
            Interval::singleton(r, b)
        }
        ValueEvidence::OriginalEnclosure(policy, proof) => {
            let count = size(cell.bounds.len(), AT)?;
            b.work(count.saturating_add(2), AT)?;
            let mut coordinates = Vec::new();
            coordinates
                .try_reserve_exact(cell.bounds.len())
                .map_err(|_| Fault::allocation(AT))?;
            coordinates.extend_from_slice(&cell.bounds);
            let request = EnclosureRequest {
                target: handle.clone(),
                context: context.clone(),
                coordinates,
                goal: EnclosureGoal::Width,
            };
            let report = cas.check_enclosure(&request, *policy, proof, b, &mut |_| false)?;
            report.checked.ok_or_else(invalid)?.interval().copied(b)
        }
    }
}

/// Verified constants for one original root.
pub(super) struct Scope<'a> {
    /// Checked common pi interval.
    pub(super) pi: &'a Interval,
    /// Original ordered coefficient enclosures.
    pub(super) values: &'a [Interval],
}

impl Scope<'_> {
    /// Evaluate only the derivative pass selected by the requested theorem position.
    pub(super) fn sign(
        &self,
        time: &Interval,
        order: u8,
        recipe: &FiniteSumRecipe,
        b: &mut Budget,
    ) -> Result<i8, Fault> {
        let [epoch, offset, level, modes @ ..] = self.values else {
            return Err(invalid());
        };
        let delta = time.sub(epoch, GRID, b)?;
        let mut sum = if order == 0 {
            offset.sub(level, GRID, b)?
        } else {
            scalar(0, b)?
        };
        let (chunks, extra) = modes.as_chunks::<3>();
        if chunks.len() != recipe.reductions.len() || !extra.is_empty() {
            return Err(invalid());
        }
        for (row, reduction) in chunks.iter().zip(&recipe.reductions) {
            b.work(4, AT)?;
            let [frequency, cosine, sine] = row;
            let (cosine_bound, sine_bound) =
                circular(&frequency.mul(&delta, GRID, b)?, self.pi, reduction, b)?;
            let mut x = cosine.copied(b)?;
            let mut y = sine.copied(b)?;
            for _ in 0..order {
                (x, y) = (
                    frequency.mul(&y, GRID, b)?,
                    minus(&frequency.mul(&x, GRID, b)?, b)?,
                );
            }
            sum = sum.add(&x.mul(&cosine_bound, GRID, b)?, GRID, b)?;
            sum = sum.add(&y.mul(&sine_bound, GRID, b)?, GRID, b)?;
        }
        if !recipe.claimed.contains(&sum, b)? {
            return Err(invalid());
        }
        Ok(
            if recipe.claimed.lower().compare(&Rational::zero(), b)? == Ordering::Greater {
                1
            } else if recipe.claimed.upper().is_negative() {
                -1
            } else {
                0
            },
        )
    }
}
