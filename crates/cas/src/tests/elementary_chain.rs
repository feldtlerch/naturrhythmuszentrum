// SPDX-License-Identifier: AGPL-3.0-only
//! Reject changed ordered factors before derivative transport.

use crate::model::Operator;
use crate::testing::common::{TestResult, default_budget};
use crate::testing::half_pi::term;

/// ´test:crate:elementary-chain-identity´
#[test]
fn elementary_chain_identity() -> TestResult {
    for op in [
        Operator::Exponential,
        Operator::Sigmoid,
        Operator::Tanh,
        Operator::NaturalLog,
    ] {
        let (mut f, plan) = super::trig_chain::proposal(op.clone(), false)?;
        let logarithm = op == Operator::NaturalLog;
        let mut budget = default_budget()?;
        let frame = f.context.logical_id();
        let original = f.cas.transaction(&mut budget, |cas, ledger| {
            plan.verify_derivative(cas, frame, ledger)
        })?;
        check_version(&plan, &original.bytes)?;
        let mut drafts = plan.lower(&mut f.cas, &f.context, &mut default_budget()?)?;
        f.cas
            .check_proof(&f.context, &drafts, &mut default_budget()?)?;
        let mut wrong_frame = drafts.clone();
        let other = wrong_frame.first_mut().ok_or("domain")?;
        other.context = f.header.clone();
        assert!(
            f.cas
                .check_proof(&f.context, &wrong_frame, &mut default_budget()?)
                .is_err()
        );
        if logarithm {
            log_slots(&mut f, &drafts)?;
        }
        let root = drafts.last_mut().ok_or("chain")?;
        root.premises.remove(0);
        let before = f.cas.counts();
        assert!(
            f.cas
                .check_proof(&f.context, &drafts, &mut default_budget()?)
                .is_err()
        );
        assert_eq!(before, f.cas.counts());
        let mut changed = plan;
        let x = term(&mut f.cas, &f.header, Operator::Free("x".into()), &[])?;
        let chain = changed.steps.last_mut().ok_or("derivative")?;
        let child = term(
            &mut f.cas,
            &f.header,
            Operator::Rational(crate::Rational::one()),
            &[],
        )?;
        let wrong = if logarithm {
            let factor = term(
                &mut f.cas,
                &f.header,
                Operator::Div,
                &[child, chain.left.clone()],
            )?;
            let zero = term(
                &mut f.cas,
                &f.header,
                Operator::Rational(crate::Rational::zero()),
                &[],
            )?;
            term(&mut f.cas, &f.header, Operator::Mul, &[factor, zero])?
        } else {
            let subject = chain.left.clone();
            let factor = match op {
                Operator::Sigmoid => {
                    let sub = term(&mut f.cas, &f.header, Operator::Sub, &[child.clone(), x])?;
                    term(&mut f.cas, &f.header, Operator::Mul, &[subject, sub])?
                }
                Operator::Tanh => {
                    let square = term(&mut f.cas, &f.header, Operator::Mul, &[subject, x])?;
                    term(
                        &mut f.cas,
                        &f.header,
                        Operator::Sub,
                        &[child.clone(), square],
                    )?
                }
                _ => x,
            };
            term(&mut f.cas, &f.header, Operator::Mul, &[factor, child])?
        };
        chain.right = wrong;
        assert!(
            changed
                .verify_derivative(&mut f.cas, frame, &mut default_budget()?)
                .is_err()
        );
    }
    Ok(())
}

/// Change only the selected schema version in the original portable record.
fn check_version(plan: &crate::producer::Plan, bytes: &[u8]) -> TestResult {
    let mut fresh = crate::Cas::new(default_budget()?.limits().clone())?;
    let key = plan
        .steps
        .last()
        .ok_or("schema")?
        .primitive
        .specification()
        .key;
    let mut changed_version = bytes.to_vec();
    let offset = changed_version
        .windows(key.len())
        .position(|window| window == key.as_bytes())
        .ok_or("wire key")?;
    *changed_version
        .get_mut(offset + key.len())
        .ok_or("version")? = 255;
    let refused = fresh
        .inspect(&changed_version, &mut default_budget()?)
        .err()
        .ok_or("future version accepted")?;
    assert_eq!(
        refused.kind,
        crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedVersion)
    );
    fresh.inspect(bytes, &mut default_budget()?)?;
    Ok(())
}

/// ´test:crate:elementary-chain-admission´
#[test]
fn elementary_chain_admission() -> TestResult {
    use crate::budget::{Budget, BudgetKind};

    for (op, [check, reuse, bytes, full]) in [
        (Operator::Exponential, [5, 5, 1057, 79675]),
        (Operator::NaturalLog, [7, 7, 1289, 86826]),
        (Operator::Sigmoid, [2, 2, 764, 40264]),
        (Operator::Tanh, [2, 2, 761, 40261]),
    ] {
        let nested = matches!(op, Operator::Exponential | Operator::NaturalLog);
        let (mut f, plan) = super::trig_chain::proposal(op.clone(), nested)?;

        let mut ceiling = default_budget()?.limits().clone();
        ceiling.work = full;
        let mut complete = Budget::new(ceiling.clone())?;
        plan.verify_derivative(&mut f.cas, f.context.logical_id(), &mut complete)?;
        assert_eq!(complete.usage().work, full);
        ceiling.work -= 1;
        let (mut rejected, short) = super::trig_chain::proposal(op.clone(), nested)?;
        let frame = rejected.context.logical_id();
        let before = rejected.cas.counts();
        let mut limited = Budget::new(ceiling)?;
        let fault = rejected
            .cas
            .transaction(&mut limited, |cas, b| {
                short.verify_derivative(cas, frame, b)
            })
            .err()
            .ok_or("short complete operation")?;
        assert!(matches!(fault.kind, crate::FaultKind::Exhausted { .. }));
        assert_eq!(before, rejected.cas.counts());
        for (warm, exact) in [(false, check), (true, reuse)] {
            for amount in [exact - 1, exact] {
                let (mut other, cold) = super::trig_chain::proposal(op.clone(), nested)?;
                let input = cold.lower(&mut other.cas, &other.context, &mut default_budget()?)?;
                if warm {
                    other
                        .cas
                        .check_proof(&other.context, &input, &mut default_budget()?)?;
                }
                let mut limits = default_budget()?.limits().clone();
                limits.work = amount + 17;
                let mut budget = Budget::new(limits)?;
                budget.work(17, crate::Location::new("earlier work"))?;
                let before = other.cas.counts();
                let result = other.cas.check_proof(&other.context, &input, &mut budget);
                if amount == exact {
                    assert_eq!(result?.exported_byte_len(), usize::try_from(bytes)?);
                    assert_eq!(budget.usage().work, exact + 17);
                } else {
                    let fault = result.err().ok_or("short admission")?;
                    assert!(matches!(
                        fault.kind,
                        crate::FaultKind::Exhausted {
                            budget: BudgetKind::Work,
                            ..
                        }
                    ));
                    assert_eq!(before, other.cas.counts());
                }
            }
        }
        let drafts = plan.lower(&mut f.cas, &f.context, &mut default_budget()?)?;
        check_guards(&mut f, &drafts)?;
    }

    Ok(())
}

fn check_guards(
    f: &mut crate::testing::half_pi::Fixture,
    drafts: &[crate::proof_model::ApplicationDraft],
) -> TestResult {
    use crate::rule::Primitive;

    for draft in drafts {
        if matches!(draft.rule, Primitive::ExpDefined | Primitive::LogDefined) {
            let mut prefix = Vec::new();
            for index in &draft.premises {
                prefix.push(
                    drafts
                        .get(usize::try_from(*index)?)
                        .ok_or("guard source")?
                        .clone(),
                );
            }
            let mut law = draft.clone();
            law.premises = (0..u32::try_from(prefix.len())?).collect();
            prefix.push(law);
            f.cas
                .check_proof(&f.context, &prefix, &mut default_budget()?)?;
            if draft.rule == Primitive::LogDefined {
                let mut missing = prefix.clone();
                missing.remove(1);
                let unsigned = missing.last_mut().ok_or("guard")?;
                unsigned.premises.pop();
                unsigned.rule = Primitive::ExpDefined;
                let fault = f
                    .cas
                    .check_proof(&f.context, &missing, &mut default_budget()?)
                    .err()
                    .ok_or("logarithm accepted as total")?;
                assert_eq!(
                    fault.kind,
                    crate::FaultKind::Invalid(crate::InvalidCode::Rule)
                );
                missing.last_mut().ok_or("guard")?.rule = Primitive::LogDefined;
                assert!(
                    f.cas
                        .check_proof(&f.context, &missing, &mut default_budget()?)
                        .is_err()
                );
                let mut wrong = prefix.clone();
                wrong.swap(0, 1);
                assert!(
                    f.cas
                        .check_proof(&f.context, &wrong, &mut default_budget()?)
                        .is_err()
                );
            }
            let mut domain = prefix.clone();
            let crate::proof_model::Statement::PredicateFact { region, .. } =
                &mut domain.last_mut().ok_or("guard")?.conclusion
            else {
                return Err("totality".into());
            };
            *region = f.header.clone();
            assert!(
                f.cas
                    .check_proof(&f.context, &domain, &mut default_budget()?)
                    .is_err()
            );
            let mut changed = prefix;
            changed.last_mut().ok_or("guard law")?.rule = Primitive::TrigDefined;
            assert!(
                f.cas
                    .check_proof(&f.context, &changed, &mut default_budget()?)
                    .is_err()
            );
        }
    }
    Ok(())
}

/// Keep every reference live, including an independently checkable opposite sign.
fn sign_controls(
    f: &mut crate::testing::half_pi::Fixture,
    drafts: &[crate::proof_model::ApplicationDraft],
) -> TestResult {
    use crate::proof_model::Statement;

    let mut budget = default_budget()?;
    for literal in ["-2", "3"] {
        let value = crate::Rational::parse(literal, &mut budget)?;
        let negative = term(&mut f.cas, &f.header, Operator::Rational(value), &[])?;
        let sign = crate::strict_sign::proposal(&f.cas, &f.context, &negative, &mut budget)?;
        f.cas
            .check_proof(&f.context, std::slice::from_ref(&sign), &mut budget)?;
        let mut forged = drafts.to_vec();
        let projection = forged.len().checked_sub(2).ok_or("sign source")?;
        *forged.get_mut(projection).ok_or("sign")? = sign;
        let blocker = f
            .cas
            .check_proof(&f.context, &forged, &mut budget)
            .err()
            .ok_or("forged strict sign")?;
        assert_eq!(
            blocker.kind,
            crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedFragment)
        );
    }
    let mut shifted = drafts.to_vec();
    let head = shifted.last_mut().ok_or("log derivative")?;
    let Statement::DerivativeOn { coordinate, .. } = &mut head.conclusion else {
        return Err("log conclusion".into());
    };
    *coordinate = "y".into();
    assert!(
        f.cas
            .check_proof(&f.context, &shifted, &mut budget)
            .is_err()
    );
    Ok(())
}

fn log_slots(
    f: &mut crate::testing::half_pi::Fixture,
    drafts: &[crate::proof_model::ApplicationDraft],
) -> TestResult {
    let mut omitted = drafts.to_vec();
    omitted.last_mut().ok_or("logarithm")?.premises.pop();
    omitted.remove(drafts.len().checked_sub(2).ok_or("sign")?);
    assert!(
        f.cas
            .check_proof(&f.context, &omitted, &mut default_budget()?)
            .is_err()
    );
    sign_controls(f, drafts)?;
    let mut unsigned = drafts.to_vec();
    let log = unsigned.last_mut().ok_or("logarithm")?;
    let first = *log.premises.first().ok_or("domain")?;
    *log.premises.last_mut().ok_or("sign")? = first;
    let missing = unsigned.len().checked_sub(2).ok_or("provider")?;
    unsigned.remove(missing);
    // The unsigned child still feeds the guard and derivative roles.
    let step = unsigned.last().ok_or("unsigned logarithm")?;
    assert_eq!(step.premises.len(), 4);
    assert!(step.premises.iter().all(|index| *index == first));
    assert!(
        f.cas
            .check_proof(&f.context, &unsigned, &mut default_budget()?)
            .is_err()
    );
    Ok(())
}
