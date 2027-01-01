// SPDX-License-Identifier: AGPL-3.0-only
//! Ordered Real elementary chain factors and their independently replayed laws.

#![expect(
    clippy::redundant_pub_crate,
    reason = "The scalar and scoped kernel owners share these private entry points"
)]

use crate::budget::Budget;
use crate::error::Fault;
use crate::graph::{Cas, Handle, LogicalId, State};
use crate::model::Operator;
use crate::producer::{integer, term};
use crate::rule::Primitive;
use crate::rule_check::{binary_in, literal_in, mismatch};

pub(crate) mod defined;

/// Select the only admissible totality key for this operator.
pub(crate) const fn law(operator: &Operator) -> Option<Primitive> {
    match operator {
        Operator::Exponential | Operator::Sigmoid | Operator::Tanh => Some(Primitive::ExpDefined),
        Operator::NaturalLog => Some(Primitive::LogDefined),
        _ => None,
    }
}

/// Inspect the exact original unary node using the common Real frame check.
pub(crate) fn operand(cas: &Cas, function: &Handle, budget: &mut Budget) -> Result<Handle, Fault> {
    let value = cas
        .state
        .expression(cas.checked(function, budget)?, budget)?;
    if law(&value.operator).is_some() {
        crate::trig::defined::real_operand(cas, function, budget)
    } else {
        crate::trig::defined::operand(cas, function, budget)
    }
}

/// Propose an unsimplified product retaining original node identities.
pub(crate) fn product(
    cas: &mut Cas,
    subject: LogicalId,
    argument: LogicalId,
    derivative: LogicalId,
    budget: &mut Budget,
) -> Result<LogicalId, Fault> {
    let factor = match cas.state.expression(subject, budget)?.operator {
        Operator::Exponential => subject,
        Operator::NaturalLog => {
            let one = integer(cas, subject, 1, budget)?;
            term(cas, subject, Operator::Div, &[one, argument], budget)?
        }
        Operator::Sigmoid => {
            let one = integer(cas, subject, 1, budget)?;
            let complement = term(cas, subject, Operator::Sub, &[one, subject], budget)?;
            term(cas, subject, Operator::Mul, &[subject, complement], budget)?
        }
        Operator::Tanh => {
            let one = integer(cas, subject, 1, budget)?;
            let square = term(cas, subject, Operator::Mul, &[subject, subject], budget)?;
            term(cas, subject, Operator::Sub, &[one, square], budget)?
        }
        _ => return Err(mismatch()),
    };
    term(cas, subject, Operator::Mul, &[factor, derivative], budget)
}

/// Match ordered edges directly without interning a replacement subject.
pub(crate) fn factor_matches(
    state: &State,
    rule: Primitive,
    subject: LogicalId,
    argument: LogicalId,
    factor: LogicalId,
    budget: &mut Budget,
) -> Result<bool, Fault> {
    match (rule, &state.expression(subject, budget)?.operator) {
        (Primitive::DifferentiateExp, Operator::Exponential) => Ok(factor == subject),
        (Primitive::DifferentiateLog, Operator::NaturalLog) => {
            let (one, denominator) = binary_in(state, factor, &Operator::Div, budget)?;
            Ok(denominator == argument && literal_in(state, one, 1, budget)?)
        }
        (Primitive::DifferentiateSigmoid, Operator::Sigmoid) => {
            let (first, rest) = binary_in(state, factor, &Operator::Mul, budget)?;
            let (one, second) = binary_in(state, rest, &Operator::Sub, budget)?;
            Ok(first == subject && second == subject && literal_in(state, one, 1, budget)?)
        }
        (Primitive::DifferentiateTanh, Operator::Tanh) => {
            let (one, square) = binary_in(state, factor, &Operator::Sub, budget)?;
            Ok(
                binary_in(state, square, &Operator::Mul, budget)? == (subject, subject)
                    && literal_in(state, one, 1, budget)?,
            )
        }
        _ => Err(mismatch()),
    }
}

#[cfg(test)]
mod tests {
    use super::{Operator, Primitive, factor_matches, integer};
    use crate::testing::common::{TestResult, default_budget};
    use crate::testing::half_pi::{prepared, term};

    /// Keep a nonzero derivative while changing the exact complement literal.
    /// ´test:unit:elementary-chain-factor´
    #[test]
    fn elementary_chain_factor() -> TestResult {
        let mut f = prepared("0", "0", true, false)?;
        let x = term(&mut f.cas, &f.header, Operator::Free("x".into()), &[])?;
        let subject = term(
            &mut f.cas,
            &f.header,
            Operator::Sigmoid,
            std::slice::from_ref(&x),
        )?;
        for constant in [1, 2] {
            let mut budget = default_budget()?;
            let numeral = integer(&mut f.cas, x.logical_id(), constant, &mut budget)?;
            let id = subject.logical_id();
            let rest = super::term(&mut f.cas, id, Operator::Sub, &[numeral, id], &mut budget)?;
            let factor = super::term(&mut f.cas, id, Operator::Mul, &[id, rest], &mut budget)?;
            assert_eq!(
                factor_matches(
                    &f.cas.state,
                    Primitive::DifferentiateSigmoid,
                    id,
                    x.logical_id(),
                    factor,
                    &mut budget
                )?,
                constant == 1
            );
        }
        Ok(())
    }
}
