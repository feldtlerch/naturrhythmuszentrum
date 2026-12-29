// SPDX-License-Identifier: AGPL-3.0-only
//! Inclusion-preserving digit and decimal-scale evaluation.

use super::syntax::Decimal;
use crate::{ArithmeticContext, ArithmeticFailure, Enclosure, Finite, Scalar};

/// Accumulate exact digits and then apply each bounded decimal-scale factor.
pub(crate) fn decimal<P: Scalar>(
    literal: &Decimal<'_>,
    context: &ArithmeticContext,
) -> Result<Enclosure<P>, ArithmeticFailure> {
    let ten = Enclosure::singleton(Finite::new(P::from_u8(10))?);
    let mut value = Enclosure::singleton(Finite::ZERO);
    for digit in literal.whole.bytes().chain(literal.fraction.bytes()) {
        let unit = Enclosure::singleton(Finite::new(P::from_u8(digit - b'0'))?);
        value = value.mul(ten, context)?.add(unit, context)?;
    }
    for _ in 0..literal.exponent.unsigned_abs() {
        value = if literal.exponent < 0 {
            nonnegative(value.div(ten, context)?)?
        } else {
            value.mul(ten, context)?
        };
    }
    crate::observe(
        "literal",
        "accumulate",
        "digits",
        u64::try_from(literal.digits()).map_err(|_| ArithmeticFailure::ResourceLimit)?,
        true,
    );
    crate::observe(
        "literal",
        "decimal scaling",
        "factors",
        literal.exponent.unsigned_abs(),
        true,
    );
    Ok(if literal.negative {
        value.negated()
    } else {
        value
    })
}

/// A decimal magnitude is mathematically nonnegative, including after underflow.
fn nonnegative<P: Scalar>(value: Enclosure<P>) -> Result<Enclosure<P>, ArithmeticFailure> {
    let lower = if value.lower() < Finite::ZERO {
        P::ZERO
    } else {
        value.lower().get()
    };
    Enclosure::new(lower, value.upper().get())
}
