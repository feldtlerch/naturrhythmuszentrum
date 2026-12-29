// SPDX-License-Identifier: AGPL-3.0-only
//! Sparse exact comparisons of original endpoints with candidate pi faces.

use super::{
    AT, ForwardCutDisposition, ForwardCutEnd, ForwardCutRelation, ForwardEndpointCut,
    ReciprocalRootEndpoint, rational_bytes,
};
use crate::limits::{Budget, BudgetKind};
use crate::pi_bounds::CheckedPiBounds;
use crate::{Fault, FaultKind, Rational};
use std::cmp::Ordering;

/// Map exact ordering to its public cut relation.
const fn relation(order: Ordering) -> ForwardCutRelation {
    match order {
        Ordering::Less => ForwardCutRelation::Below,
        Ordering::Equal => ForwardCutRelation::On,
        Ordering::Greater => ForwardCutRelation::Above,
    }
}

/// Signed multiplication reverses the constant interval for negative faces.
fn face(
    index: &Rational,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<[Rational; 2], Fault> {
    let factor = index.mul(&Rational::from_ratio(2, 1, budget)?, budget)?;
    let lower = factor.mul(&pi.contract().lower, budget)?;
    let upper = factor.mul(&pi.contract().upper, budget)?;
    Ok(if factor.is_negative() {
        [upper, lower]
    } else {
        [lower, upper]
    })
}

/// Compare the supplied bracket before spending any proposal.
fn compare(
    endpoint: &ReciprocalRootEndpoint,
    root: &[Rational; 2],
    index: &Rational,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<ForwardCutDisposition, Fault> {
    if index.is_zero() {
        return Ok(ForwardCutDisposition::Resolved(relation(
            endpoint.zero_relation(budget)?,
        )));
    }
    let value = if let Some(q) = endpoint.rational() {
        [q.clone(), q.clone()]
    } else {
        endpoint.bounds(root, budget)?
    };
    let face = face(index, pi, budget)?;
    if value[1].compare(&face[0], budget)? == Ordering::Less {
        Ok(ForwardCutDisposition::Resolved(ForwardCutRelation::Below))
    } else if value[0].compare(&face[1], budget)? == Ordering::Greater {
        Ok(ForwardCutDisposition::Resolved(ForwardCutRelation::Above))
    } else {
        Ok(ForwardCutDisposition::Unresolved)
    }
}

/// A root proposal cannot resolve a value interval already inside the face interval.
fn face_contains(
    endpoint: &ReciprocalRootEndpoint,
    root: &[Rational; 2],
    index: &Rational,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<bool, Fault> {
    let value = endpoint.bounds(root, budget)?;
    let face = face(index, pi, budget)?;
    Ok(face[0].compare(&value[0], budget)? != Ordering::Greater
        && value[1].compare(&face[1], budget)? != Ordering::Greater)
}

/// Spend bounded root proposals while preserving Work and storage failures.
fn decide(
    endpoint: &ReciprocalRootEndpoint,
    root: &mut [Rational; 2],
    index: &Rational,
    pi: &CheckedPiBounds,
    attempts: &mut u32,
    max_proposals: u32,
    budget: &mut Budget,
) -> Result<ForwardCutDisposition, Fault> {
    budget.work(1, AT)?;
    let mut disposition = compare(endpoint, root, index, pi, budget)?;
    if endpoint.rational().is_some() || index.is_zero() {
        return Ok(disposition);
    }
    while disposition == ForwardCutDisposition::Unresolved
        && *attempts < max_proposals
        && !face_contains(endpoint, root, index, pi, budget)?
    {
        budget.work(1, AT)?;
        *attempts += 1;
        let attempt = (|| {
            let proposed = endpoint.parts().2.square_root_grid(*attempts, budget)?;
            let mut next = root.clone();
            if proposed.0.compare(&next[0], budget)? == Ordering::Greater {
                next[0] = proposed.0;
            }
            if proposed.1.compare(&next[1], budget)? == Ordering::Less {
                next[1] = proposed.1;
            }
            let relation = compare(endpoint, &next, index, pi, budget)?;
            Ok::<_, Fault>((next, relation))
        })();
        match attempt {
            Ok((next, relation)) => {
                *root = next;
                disposition = relation;
            }
            Err(fault) => {
                if matches!(
                    fault.kind,
                    FaultKind::Exhausted {
                        budget: BudgetKind::ComponentBits
                            | BudgetKind::IntermediateBits
                            | BudgetKind::IntegerExponent,
                        ..
                    }
                ) {
                    return Ok(ForwardCutDisposition::Unresolved);
                }
                return Err(fault);
            }
        }
    }
    Ok(disposition)
}

/// Integer midpoint strictly between distinct nonadjacent face indices.
fn midpoint(
    low: &Rational,
    high: &Rational,
    budget: &mut Budget,
) -> Result<Option<Rational>, Fault> {
    let gap = high.sub(low, budget)?;
    if gap.compare(&Rational::one(), budget)? != Ordering::Greater {
        return Ok(None);
    }
    let two = Rational::from_ratio(2, 1, budget)?;
    let mid = low.add(high, budget)?.div(&two, budget)?.floor(budget)?;
    Ok(Some(mid))
}

/// Record one of the at most four sparse frontier faces.
fn push(
    cuts: &mut Vec<ForwardEndpointCut>,
    allocated: &mut u64,
    cut: ForwardEndpointCut,
    budget: &Budget,
) -> Result<(), Fault> {
    let next = allocated
        .saturating_add(std::mem::size_of::<ForwardEndpointCut>() as u64)
        .saturating_add(rational_bytes(&cut.face));
    budget.check(BudgetKind::StagedPayloadBytes, next, AT)?;
    cuts.try_reserve(1).map_err(|_| Fault::allocation(AT))?;
    cuts.push(cut);
    *allocated = next;
    Ok(())
}

/// Result of sparse collection and retained root refinement.
type CollectedCuts = (Vec<ForwardEndpointCut>, [[Rational; 2]; 2], bool);

/// A constant-size frontier proves all faces outside its unresolved gap.
#[expect(
    clippy::too_many_lines,
    reason = "integer bisection and both endpoint frontiers share one bounded loop"
)]
pub(super) fn collect(
    endpoints: &[ReciprocalRootEndpoint; 2],
    brackets: &[[Rational; 2]; 2],
    cycles: &[Rational; 2],
    pi: &CheckedPiBounds,
    max_proposals: u32,
    budget: &mut Budget,
) -> Result<CollectedCuts, Fault> {
    if endpoints
        .iter()
        .all(|endpoint| endpoint.rational().is_some())
    {
        return Ok((Vec::new(), brackets.clone(), true));
    }
    let mut cuts = Vec::new();
    let mut allocated = 0_u64;
    let mut tightened = brackets.clone();
    let mut complete = true;
    for (position, end) in [ForwardCutEnd::Lower, ForwardCutEnd::Upper]
        .into_iter()
        .enumerate()
    {
        let endpoint = &endpoints[position];
        let root = &mut tightened[position];
        let mut low = cycles[0].clone();
        let mut high = cycles[1].add(&Rational::one(), budget)?;
        let mut attempts = 0_u32;
        let mut low_cut = decide(
            endpoint,
            root,
            &low,
            pi,
            &mut attempts,
            max_proposals,
            budget,
        )?;
        let mut high_cut = decide(
            endpoint,
            root,
            &high,
            pi,
            &mut attempts,
            max_proposals,
            budget,
        )?;
        let zero = Rational::zero();
        if low.compare(&zero, budget)? == Ordering::Less
            && high.compare(&zero, budget)? == Ordering::Greater
        {
            let at_zero = decide(
                endpoint,
                root,
                &zero,
                pi,
                &mut attempts,
                max_proposals,
                budget,
            )?;
            match at_zero {
                ForwardCutDisposition::Resolved(ForwardCutRelation::Below) => {
                    high = zero;
                    high_cut = at_zero;
                }
                ForwardCutDisposition::Resolved(
                    ForwardCutRelation::Above | ForwardCutRelation::On,
                ) => {
                    low = zero;
                    low_cut = at_zero;
                }
                ForwardCutDisposition::Unresolved => {}
            }
        }
        while let Some(mid) = midpoint(&low, &high, budget)? {
            let disposition = decide(
                endpoint,
                root,
                &mid,
                pi,
                &mut attempts,
                max_proposals,
                budget,
            )?;
            match disposition {
                ForwardCutDisposition::Resolved(
                    ForwardCutRelation::Above | ForwardCutRelation::On,
                ) => {
                    low = mid;
                    low_cut = disposition;
                }
                ForwardCutDisposition::Resolved(ForwardCutRelation::Below) => {
                    high = mid;
                    high_cut = disposition;
                }
                ForwardCutDisposition::Unresolved => {
                    let mut left = mid.clone();
                    while let Some(probe) = midpoint(&low, &left, budget)? {
                        match decide(
                            endpoint,
                            root,
                            &probe,
                            pi,
                            &mut attempts,
                            max_proposals,
                            budget,
                        )? {
                            found @ ForwardCutDisposition::Resolved(
                                ForwardCutRelation::Above | ForwardCutRelation::On,
                            ) => {
                                low = probe;
                                low_cut = found;
                            }
                            _ => left = probe,
                        }
                    }
                    let mut right = mid;
                    while let Some(probe) = midpoint(&right, &high, budget)? {
                        match decide(
                            endpoint,
                            root,
                            &probe,
                            pi,
                            &mut attempts,
                            max_proposals,
                            budget,
                        )? {
                            found @ ForwardCutDisposition::Resolved(ForwardCutRelation::Below) => {
                                high = probe;
                                high_cut = found;
                            }
                            _ => right = probe,
                        }
                    }
                    break;
                }
            }
        }
        complete &= midpoint(&low, &high, budget)?.is_none()
            && matches!(
                low_cut,
                ForwardCutDisposition::Resolved(ForwardCutRelation::Above | ForwardCutRelation::On)
            )
            && matches!(
                high_cut,
                ForwardCutDisposition::Resolved(ForwardCutRelation::Below)
            );
        for (face, disposition) in [(low, low_cut), (high, high_cut)] {
            push(
                &mut cuts,
                &mut allocated,
                ForwardEndpointCut {
                    end,
                    face,
                    disposition,
                },
                budget,
            )?;
        }
    }
    Ok((cuts, tightened, complete))
}
