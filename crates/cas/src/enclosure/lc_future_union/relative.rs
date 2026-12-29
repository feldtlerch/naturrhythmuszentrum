// SPDX-License-Identifier: AGPL-3.0-only
//! Exact relative-period premises for constant-width circular images.

use super::{AT, faces::EndpointLine, faces::invalid};
use crate::budget::Budget;
use crate::enclosure::lc_affine_fibre::PiAffine;
use crate::pi_bounds::CheckedPiBounds;
use crate::{Fault, Rational};
use std::cmp::Ordering;

/// Check a common relative period and return the closed fundamental end.
///
/// The caller separately authenticates these lines, their ownership, the
/// complete original inventory and every face of the fundamental window.
///
/// # Errors
/// Refuses a nonpositive period, nonconstant image, noninteger winding,
/// unsupported pi-squared term or failed exact relative-period identity.
pub(crate) fn check_relative_period(
    lines: &[[EndpointLine; 2]],
    start: &PiAffine,
    period: &PiAffine,
    drift: &PiAffine,
    windings: &[Rational],
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<PiAffine, Fault> {
    budget.work(1, AT)?;
    if lines.is_empty() || lines.len() != windings.len() {
        return Err(invalid());
    }
    if period.compare(&PiAffine::rational(Rational::zero()), pi, budget)? != Ordering::Greater {
        return Err(invalid());
    }
    let end = start.add(period, budget)?;
    budget.work(lines.len() as u64, AT)?;
    let two = Rational::from_ratio(2, 1, budget)?;
    for (pair, winding) in lines.iter().zip(windings) {
        if pair[0].slope != pair[1].slope
            || pair[0].intercept.compare(&pair[1].intercept, pi, budget)? == Ordering::Greater
            || !winding.is_integer()
        {
            return Err(invalid());
        }
        let difference = PiAffine::rational(pair[0].slope.clone()).sub(drift, budget)?;
        let constant = difference.base.mul(&period.base, budget)?;
        let quadratic = difference.pi.mul(&period.pi, budget)?;
        let cross = difference
            .base
            .mul(&period.pi, budget)?
            .add(&difference.pi.mul(&period.base, budget)?, budget)?;
        if !constant.is_zero() || !quadratic.is_zero() || cross != winding.mul(&two, budget)? {
            return Err(invalid());
        }
    }
    Ok(end)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::budget::Limits;
    use crate::pi_bounds::PiBoundCertificate;

    type TestResult = Result<(), Box<dyn std::error::Error>>;

    fn budget() -> Result<Budget, Fault> {
        Budget::new(Limits::blind_cubic())
    }

    fn exact_pi(coefficient: i64, budget: &mut Budget) -> Result<PiAffine, Fault> {
        Ok(PiAffine {
            base: Rational::zero(),
            pi: Rational::from_ratio(coefficient, 1, budget)?,
        })
    }

    /// The two distinct rates have a common exact two-pi relative period.
    /// ´test:unit:lc-future-union-exact-relative-period´
    #[test]
    fn exact_relative_period() -> TestResult {
        let mut budget = budget()?;
        let pi = PiBoundCertificate {
            version: 1,
            terms: [2, 1],
            sums: [
                Rational::from_ratio(74, 375, &mut budget)?,
                Rational::from_ratio(1, 239, &mut budget)?,
            ],
            lower: Rational::from_ratio(128, 41, &mut budget)?,
            upper: Rational::from_ratio(640, 203, &mut budget)?,
        }
        .check(&mut budget)?;
        let zero = PiAffine::rational(Rational::zero());
        let one_pi = exact_pi(1, &mut budget)?;
        let two_pi = exact_pi(2, &mut budget)?;
        let lines = [
            [
                EndpointLine {
                    intercept: zero.clone(),
                    slope: Rational::one(),
                },
                EndpointLine {
                    intercept: one_pi.clone(),
                    slope: Rational::one(),
                },
            ],
            [
                EndpointLine {
                    intercept: one_pi,
                    slope: Rational::from_ratio(2, 1, &mut budget)?,
                },
                EndpointLine {
                    intercept: two_pi.clone(),
                    slope: Rational::from_ratio(2, 1, &mut budget)?,
                },
            ],
        ];
        let drift = PiAffine::rational(Rational::one());
        assert_eq!(
            check_relative_period(
                &lines,
                &zero,
                &two_pi,
                &drift,
                &[Rational::zero(), Rational::one()],
                &pi,
                &mut budget,
            )?,
            two_pi
        );
        assert!(
            check_relative_period(
                &lines,
                &zero,
                &two_pi,
                &drift,
                &[Rational::zero(), Rational::zero()],
                &pi,
                &mut budget,
            )
            .is_err()
        );
        assert!(
            check_relative_period(
                &lines,
                &zero,
                &PiAffine::rational(Rational::zero()),
                &drift,
                &[Rational::zero(), Rational::one()],
                &pi,
                &mut budget,
            )
            .is_err()
        );
        Ok(())
    }
}
