// SPDX-License-Identifier: AGPL-3.0-only
//! Fixed kernel laws with exact dyadic endpoint certificates and explicit Work.
//!
//! Each record is a conditional mathematical enclosure over its complete operand
//! boxes. It proves no source, heap version, context, physical coverage or exact
//! target correspondence. The receiving owner must prove those premises separately.
//! The law fixes all rational endpoint relations; no supplied success flag is trusted.

mod budget;
mod dyadic;

use crate::{
    ArithmeticContext, ArithmeticFailure, Enclosure, Finite, LiteralLimits, NumericLiteral, Scalar,
};
pub use budget::{KernelBudget, KernelUsage};
pub use dyadic::{Dyadic, DyadicInterval};

/// A failed certificate attempt, with all earlier Work charges retained.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum KernelError {
    /// Explicit cumulative certificate Work is exhausted.
    #[error("kernel certificate work limit exceeded")]
    WorkLimit,
    /// A rational constant must have a positive denominator.
    #[error("kernel rational denominator is zero")]
    ZeroDenominator,
    /// This certificate family admits square root only on strictly positive boxes.
    #[error("kernel square root requires a positive lower endpoint")]
    PositiveRoot,
    /// The underlying outward arithmetic or bounded literal import refused.
    #[error("kernel certificate arithmetic: {0}")]
    Arithmetic(#[from] ArithmeticFailure),
}

/// Closed mathematical operations and their complete exact operand coverage.
///
/// For output `[l,u]`, rational import checks `l <= n/d <= u`; sum checks
/// `l <= a.lower+b.lower` and `a.upper+b.upper <= u`; product checks both
/// inequalities for every endpoint product. Reciprocal first excludes zero,
/// then checks `l <= 1/a.upper` and `1/a.lower <= u`. Positive square root
/// checks `0 < a.lower`, `0 <= l <= u`, `l*l <= a.lower` and `a.upper <= u*u`.
/// All inputs and the output must be ordered. These are exact rational relations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KernelLaw {
    /// Exact rational constant, independently checkable without its decoding procedure.
    Rational {
        /// Exact signed numerator.
        numerator: i64,
        /// Exact positive denominator.
        denominator: u64,
    },
    /// Exact real addition over the entire Cartesian product of the operand boxes.
    Sum {
        /// Complete covered left operand set.
        left: DyadicInterval,
        /// Complete covered right operand set.
        right: DyadicInterval,
    },
    /// Exact real multiplication over the entire Cartesian product of the operand boxes.
    Product {
        /// Complete covered left operand set.
        left: DyadicInterval,
        /// Complete covered right operand set.
        right: DyadicInterval,
    },
    /// Exact reciprocal on one connected interval excluding zero.
    Reciprocal {
        /// Complete covered operand set; both endpoints have the same strict sign.
        input: DyadicInterval,
    },
    /// Nonnegative square root on a strictly positive operand box.
    SquareRoot {
        /// Complete covered positive operand set.
        input: DyadicInterval,
    },
}

/// Pure mathematical candidate for independent exact replay; contains no floats.
///
/// Public fields deliberately confer no authority. A consumer reconstructs every
/// relation specified by `KernelLaw` and binds every input to its original scope.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KernelCertificate {
    /// Closed law and complete dyadic operand sets.
    pub law: KernelLaw,
    /// Claimed outward result; both endpoints require independent exact checking.
    pub output: DyadicInterval,
}

/// A numerical evaluation with a separately exportable mathematical certificate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KernelEvaluation<P: Scalar> {
    /// Finite numerical endpoints returned by the existing outward operations.
    enclosure: Enclosure<P>,
    /// Integer-only mathematical record, retained independently of numerical storage.
    certificate: KernelCertificate,
}

impl<P: Scalar> KernelEvaluation<P> {
    /// Charge the entry before computing the atomic balance. Join child phases by span.
    fn attempt<R>(
        budget: &mut KernelBudget,
        law: &'static str,
        export: bool,
        remainder: impl FnOnce() -> Option<u64>,
        run: impl FnOnce(&mut KernelBudget) -> Result<R, KernelError>,
    ) -> Result<R, KernelError> {
        let start = budget.usage().work;
        let phase = if export { "export" } else { "construct" };
        let _span = tracing::trace_span!(target: "nrz::work", "kernel", law, phase,
            precision = crate::precision_digits::<P>(), ledger = "caller kernel budget", attempt = "current span",
            start, tariff_revision = 1_u64, realization_revision = 1_u64).entered();
        let admitted = budget
            .charge(1)
            .and_then(|()| budget.charge(remainder().ok_or(KernelError::WorkLimit)?));
        crate::observe("kernel", "admission", "requests", 1, admitted.is_ok());
        let result = admitted.and_then(|()| run(budget));
        tracing::trace!(target: "nrz::work", operation = "kernel", law, phase,
            precision = crate::precision_digits::<P>(), start, end = budget.usage().work,
            outcome = ?result.as_ref().err(), "kernel receipt");
        crate::observe(
            "kernel",
            phase,
            "records",
            u64::from(result.is_ok()),
            result.is_ok(),
        );
        result
    }

    /// Import one bounded exact rational constant and retain its original definition.
    ///
    /// The local tariff covers bounded formatting. Import transfers actual literal Work once.
    /// # Errors
    /// Refuses a zero denominator, decoding limits, nonfinite enclosure or Work.
    pub fn rational(
        numerator: i64,
        denominator: u64,
        literals: LiteralLimits,
        context: &ArithmeticContext,
        budget: &mut KernelBudget,
    ) -> Result<Self, KernelError> {
        Self::attempt(
            budget,
            "rational",
            false,
            || crate::precision_digits::<P>().checked_add(2),
            |budget| {
                crate::observe("kernel", "denominator", "checks", 1, denominator != 0);
                if denominator == 0 {
                    return Err(KernelError::ZeroDenominator);
                }
                let spelling = format!("{numerator}/{denominator}");
                crate::observe("kernel", "format", "bytes", spelling.len() as u64, true);
                // Integer fraction: one slash, optional sign and no decimal scales.
                let digits = spelling.len() - 1 - usize::from(numerator < 0);
                let price =
                    2 + spelling.len() as u64 + crate::precision_digits::<P>() + digits as u64;
                let remaining = budget.limit() - budget.usage().work;
                let parent_short = digits <= literals.max_digits()
                    && price <= literals.max_work()
                    && price > remaining;
                let limits = LiteralLimits::new(
                    literals.max_digits(),
                    literals.max_exponent(),
                    literals.max_work().min(remaining),
                );
                let mut receipt = 0;
                let decoded = NumericLiteral::new_with_work(&spelling, limits, &mut receipt)
                    .and_then(|literal| literal.decode_with_work::<P>(context, &mut receipt));
                // Decode reports the cumulative attempt including intake, even on refusal.
                budget.charge(receipt)?;
                crate::observe("kernel", "literal boundary", "attempts", 1, decoded.is_ok());
                if parent_short {
                    return Err(KernelError::WorkLimit);
                }
                let enclosure = decoded?.enclosure();
                Ok(Self::finish(
                    enclosure,
                    KernelLaw::Rational {
                        numerator,
                        denominator,
                    },
                    budget,
                ))
            },
        )
    }

    /// Enclose exact addition over both complete input boxes and record their dyadics.
    /// # Errors
    /// Refuses the underlying addition or cumulative Work.
    pub fn sum(
        left: Enclosure<P>,
        right: Enclosure<P>,
        context: &ArithmeticContext,
        budget: &mut KernelBudget,
    ) -> Result<Self, KernelError> {
        Self::attempt(
            budget,
            "sum",
            false,
            || crate::precision_digits::<P>().checked_add(4),
            |budget| {
                let result = left.add(right, context);
                crate::observe("kernel", "enclosure", "evaluations", 1, result.is_ok());
                let enclosure = result?;
                let law = KernelLaw::Sum {
                    left: DyadicInterval::from_enclosure(left),
                    right: DyadicInterval::from_enclosure(right),
                };
                crate::observe("kernel", "input", "endpoint conversions", 4, true);
                Ok(Self::finish(enclosure, law, budget))
            },
        )
    }

    /// Enclose exact multiplication over both complete input boxes.
    /// # Errors
    /// Refuses the underlying endpoint products or cumulative Work.
    pub fn product(
        left: Enclosure<P>,
        right: Enclosure<P>,
        context: &ArithmeticContext,
        budget: &mut KernelBudget,
    ) -> Result<Self, KernelError> {
        Self::attempt(
            budget,
            "product",
            false,
            || crate::precision_digits::<P>().checked_add(4),
            |budget| {
                let result = left.mul(right, context);
                crate::observe("kernel", "enclosure", "evaluations", 1, result.is_ok());
                let enclosure = result?;
                let law = KernelLaw::Product {
                    left: DyadicInterval::from_enclosure(left),
                    right: DyadicInterval::from_enclosure(right),
                };
                crate::observe("kernel", "input", "endpoint conversions", 4, true);
                Ok(Self::finish(enclosure, law, budget))
            },
        )
    }

    /// Enclose the reciprocal of a box proved away from zero by its endpoints.
    /// # Errors
    /// Refuses a zero-containing divisor, unavailable finite bounds or Work.
    pub fn reciprocal(
        input: Enclosure<P>,
        context: &ArithmeticContext,
        budget: &mut KernelBudget,
    ) -> Result<Self, KernelError> {
        Self::attempt(
            budget,
            "reciprocal",
            false,
            || crate::precision_digits::<P>().checked_add(2),
            |budget| {
                let result = Enclosure::singleton(Finite::ONE).div(input, context);
                crate::observe("kernel", "enclosure", "evaluations", 1, result.is_ok());
                let enclosure = result?;
                let law = KernelLaw::Reciprocal {
                    input: DyadicInterval::from_enclosure(input),
                };
                crate::observe("kernel", "input", "endpoint conversions", 2, true);
                Ok(Self::finish(enclosure, law, budget))
            },
        )
    }

    /// Enclose a strictly positive square root with squared-endpoint proof obligations.
    /// # Errors
    /// Refuses a nonpositive lower endpoint, scalar arithmetic or cumulative Work.
    pub fn square_root(
        input: Enclosure<P>,
        context: &ArithmeticContext,
        budget: &mut KernelBudget,
    ) -> Result<Self, KernelError> {
        Self::attempt(
            budget,
            "square_root",
            false,
            || crate::precision_digits::<P>().checked_add(2),
            |budget| {
                crate::observe(
                    "kernel",
                    "positive root",
                    "checks",
                    1,
                    input.lower() > Finite::ZERO,
                );
                if input.lower() <= Finite::ZERO {
                    return Err(KernelError::PositiveRoot);
                }
                let result = input.sqrt(context);
                crate::observe("kernel", "enclosure", "evaluations", 1, result.is_ok());
                let enclosure = result?;
                let law = KernelLaw::SquareRoot {
                    input: DyadicInterval::from_enclosure(input),
                };
                crate::observe("kernel", "input", "endpoint conversions", 2, true);
                Ok(Self::finish(enclosure, law, budget))
            },
        )
    }

    /// Read the computed numerical interval; this getter performs no certificate export.
    #[must_use]
    pub const fn enclosure(self) -> Enclosure<P> {
        self.enclosure
    }

    /// Export one fixed-size pure record, priced by the supplied scalar fields.
    /// # Errors
    /// Refuses cumulative Work without returning a partial certificate.
    pub fn export(&self, budget: &mut KernelBudget) -> Result<KernelCertificate, KernelError> {
        let (law, fields) = match self.certificate.law {
            KernelLaw::Rational { .. } => ("rational", 4),
            KernelLaw::Sum { .. } => ("sum", 6),
            KernelLaw::Product { .. } => ("product", 6),
            KernelLaw::Reciprocal { .. } => ("reciprocal", 4),
            KernelLaw::SquareRoot { .. } => ("square_root", 4),
        };
        Self::attempt(
            budget,
            law,
            true,
            || Some(fields),
            |budget| {
                budget.exported();
                Ok(self.certificate)
            },
        )
    }

    /// Assemble the prepaid output dyadics before publishing success.
    fn finish(enclosure: Enclosure<P>, law: KernelLaw, budget: &mut KernelBudget) -> Self {
        let certificate = KernelCertificate {
            law,
            output: DyadicInterval::from_enclosure(enclosure),
        };
        crate::observe("kernel", "output", "endpoint conversions", 2, true);
        budget.constructed();
        Self {
            enclosure,
            certificate,
        }
    }
}
