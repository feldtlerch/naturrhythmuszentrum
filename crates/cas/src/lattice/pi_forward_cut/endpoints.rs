// SPDX-License-Identifier: AGPL-3.0-only
//! Checked exact reciprocal-root expressions and rational outer bounds.

use super::{AT, invalid};
use crate::limits::Budget;
use crate::{Fault, InvalidCode, Rational};
use std::cmp::Ordering;

/// An exact lifted phase alpha + time / sqrt(product), with positive product.
#[derive(Clone, Debug)]
pub struct ReciprocalRootEndpoint {
    /// Rational phase offset.
    alpha: Rational,
    /// Signed rational time coefficient.
    time: Rational,
    /// Positive exact element product.
    product: Rational,
    /// Proven rational simplification, when available.
    rational: Option<Rational>,
}

impl ReciprocalRootEndpoint {
    /// Check the product and retain a rational simplification when one exists.
    /// # Errors
    /// Refuses a nonpositive product or exhausted exact arithmetic resources.
    pub fn check(
        alpha: Rational,
        time: Rational,
        product: Rational,
        budget: &mut Budget,
    ) -> Result<Self, Fault> {
        budget.work(1, AT)?;
        for value in [&alpha, &time, &product] {
            value.check(budget, AT)?;
        }
        if product.is_negative() || product.is_zero() {
            return Err(invalid(InvalidCode::RefutedDomain));
        }
        let rational = if time.is_zero() {
            Some(alpha.clone())
        } else {
            product
                .square_root_exact(budget)?
                .map(|root| alpha.add(&time.div(&root, budget)?, budget))
                .transpose()?
        };
        Ok(Self {
            alpha,
            time,
            product,
            rational,
        })
    }

    /// The original rational coefficients and positive product.
    #[must_use]
    pub const fn parts(&self) -> (&Rational, &Rational, &Rational) {
        (&self.alpha, &self.time, &self.product)
    }

    /// Exact rational value, if simplification was proved.
    #[must_use]
    pub const fn rational(&self) -> Option<&Rational> {
        self.rational.as_ref()
    }

    /// Outward rational interval from a checked positive root bracket.
    pub(super) fn bounds(
        &self,
        root: &[Rational; 2],
        budget: &mut Budget,
    ) -> Result<[Rational; 2], Fault> {
        let first = self.alpha.add(&self.time.div(&root[0], budget)?, budget)?;
        let second = self.alpha.add(&self.time.div(&root[1], budget)?, budget)?;
        if first.compare(&second, budget)? == Ordering::Greater {
            Ok([second, first])
        } else {
            Ok([first, second])
        }
    }

    /// Decide a nonsquare endpoint's relation to zero using only exact rationals.
    pub(super) fn zero_relation(&self, budget: &mut Budget) -> Result<Ordering, Fault> {
        if let Some(value) = &self.rational {
            return value.compare(&Rational::zero(), budget);
        }
        let alpha = self.alpha.compare(&Rational::zero(), budget)?;
        let time = self.time.compare(&Rational::zero(), budget)?;
        if alpha == Ordering::Equal {
            return Ok(time);
        }
        if alpha == time {
            return Ok(alpha);
        }
        let left = self
            .alpha
            .mul(&self.alpha, budget)?
            .mul(&self.product, budget)?;
        let right = self.time.mul(&self.time, budget)?;
        let magnitude = left.compare(&right, budget)?;
        Ok(if alpha == Ordering::Less {
            magnitude.reverse()
        } else {
            magnitude
        })
    }
}
