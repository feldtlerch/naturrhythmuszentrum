// SPDX-License-Identifier: AGPL-3.0-only
//! Public elementary derivative controls.

use crate::testing::common::{TestResult, default_budget};
use crate::testing::requests::Fixture;
use nrz_cas::request::{Outcome, Task};
use nrz_cas::syntax::Operator;

/// ´test:integration:elementary-chain-formulas´
#[test]
fn elementary_chain_formulas() -> TestResult {
    for (operator, key) in [
        (Operator::Exponential, "diff.exp"),
        (Operator::Sigmoid, "diff.sigmoid"),
        (Operator::Tanh, "diff.tanh"),
        (Operator::NaturalLog, "diff.log"),
    ] {
        let mut origin = Fixture::new(&["x"])?;
        let x = origin.variable("x")?;
        let argument = if operator == Operator::NaturalLog {
            origin.number("2")?
        } else {
            x
        };
        let subject = origin.term(operator.clone(), std::slice::from_ref(&argument))?;
        let request = origin.request(
            Task::Differentiate {
                coordinate: "x".into(),
                order: 1,
                layer: nrz_cas::domain::Layer::Pointwise,
                domain: origin.domain.clone(),
            },
            std::slice::from_ref(&subject),
        )?;
        let Outcome::Proved { result, .. } = origin.cas.run(&request) else {
            return Err("elementary derivative unavailable".into());
        };
        let bytes = origin
            .cas
            .export_witness(&result.witness, &mut default_budget()?)?;
        assert!(bytes.windows(key.len()).any(|part| part == key.as_bytes()));
        let mut receiver = Fixture::new(&["x"])?;
        let one = receiver.number("1")?;
        let (operand, child) = if operator == Operator::NaturalLog {
            (receiver.number("2")?, receiver.number("0")?)
        } else {
            (receiver.variable("x")?, one.clone())
        };
        let function = receiver.term(operator.clone(), std::slice::from_ref(&operand))?;
        let factor = match operator {
            Operator::Exponential => function.clone(),
            Operator::NaturalLog => receiver.term(Operator::Div, &[one, operand])?,
            Operator::Sigmoid => {
                let difference = receiver.term(Operator::Sub, &[one, function.clone()])?;
                receiver.term(Operator::Mul, &[function.clone(), difference])?
            }
            Operator::Tanh => {
                let square = receiver.term(Operator::Mul, &[function.clone(), function.clone()])?;
                receiver.term(Operator::Sub, &[one, square])?
            }
            _ => return Err("elementary discriminator".into()),
        };
        let derivative = receiver.term(Operator::Mul, &[factor, child])?;
        let mut expected = nrz_cas::proof::Judgment {
            context: receiver.context.clone(),
            layer: nrz_cas::domain::Layer::Pointwise,
            space: None,
            statement: nrz_cas::proof::Statement::DerivativeOn {
                function,
                derivative,
                coordinate: "x".into(),
                domain: receiver.domain.clone(),
            },
            residuals: Vec::new(),
        };
        receiver
            .cas
            .replay(&bytes, &expected, &mut default_budget()?)
            .map_err(|fault| format!("{key} replay: {fault:?}"))?;
        let nrz_cas::proof::Statement::DerivativeOn { derivative, .. } = &mut expected.statement
        else {
            return Err("derivative".into());
        };
        *derivative = receiver.number("7")?;
        assert!(
            receiver
                .cas
                .replay(&bytes, &expected, &mut default_budget()?)
                .is_err()
        );
    }
    Ok(())
}
