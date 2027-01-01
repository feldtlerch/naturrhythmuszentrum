// SPDX-License-Identifier: AGPL-3.0-only
//! Public elementary derivative controls.

use crate::testing::common::{TestResult, default_budget};
use crate::testing::requests::Fixture;
use nrz_cas::request::{Outcome, Task};
use nrz_cas::syntax::Operator;

/// ´test:integration:elementary-chain-nested´
#[test]
fn elementary_chain_nested() -> TestResult {
    for inner in [Operator::Exponential, Operator::NaturalLog] {
        let mut f = Fixture::new(&["x"])?;
        let argument = if inner == Operator::NaturalLog {
            f.number("2")?
        } else {
            f.variable("x")?
        };
        let u = f.term(inner.clone(), &[argument])?;
        let subject = f.term(Operator::Exponential, &[u])?;
        let request = f.request(
            Task::Differentiate {
                coordinate: "x".into(),
                order: 1,
                layer: nrz_cas::domain::Layer::Pointwise,
                domain: f.domain.clone(),
            },
            std::slice::from_ref(&subject),
        )?;
        for _ in 0..2 {
            let Outcome::Proved { result, .. } = f.cas.run(&request) else {
                return Err("missing nested proof".into());
            };
            let key = if inner == Operator::NaturalLog {
                "log.defined"
            } else {
                "exp.defined"
            };
            let bytes = f
                .cas
                .export_witness(&result.witness, &mut default_budget()?)?;
            assert!(bytes.windows(key.len()).any(|part| part == key.as_bytes()));
            let mut receiver = Fixture::new(&["x"])?;
            receiver.cas.inspect(&bytes, &mut default_budget()?)?;
        }
    }
    Ok(())
}

/// ´test:integration:elementary-chain-unsigned´
#[test]
fn elementary_chain_unsigned() -> TestResult {
    let mut f = Fixture::new(&["x"])?;
    let x = f.variable("x")?;
    let exp = f.term(Operator::Exponential, std::slice::from_ref(&x))?;
    let one = f.number("1")?;
    let sum = f.term(Operator::Add, &[one, exp.clone()])?;
    for argument in [x, exp, sum] {
        let subject = f.term(Operator::NaturalLog, &[argument])?;
        let request = f.request(
            Task::Differentiate {
                coordinate: "x".into(),
                order: 1,
                layer: nrz_cas::domain::Layer::Pointwise,
                domain: f.domain.clone(),
            },
            std::slice::from_ref(&subject),
        )?;
        assert!(matches!(f.cas.run(&request), Outcome::Unresolved { .. }));
    }
    Ok(())
}

/// ´test:integration:elementary-chain-work´
#[test]
fn elementary_chain_work() -> TestResult {
    use nrz_cas::FaultKind;
    use nrz_cas::limits::BudgetKind;

    // Generation ceiling, spent generation, independent checker, portable bytes,
    // and a fixed FNV-1a checksum over every byte of the canonical record.
    for (op, [generation, spent, checking, bytes, golden]) in [
        (
            Operator::Exponential,
            [30_064, 32_371, 75_104, 1029, 17_286_766_220_832_886_923],
        ),
        (
            Operator::NaturalLog,
            [29_244, 31_783, 82_255, 1261, 14_453_428_289_571_065_088],
        ),
        (
            Operator::Sigmoid,
            [23_203, 25_139, 33_852, 658, 5_670_383_300_190_914_953],
        ),
        (
            Operator::Tanh,
            [23_341, 25_274, 33_849, 655, 4_985_795_497_640_070_696],
        ),
    ] {
        for (generation_limit, replay_limit) in [
            (generation - 1, checking),
            (generation, checking - 1),
            (generation, checking),
        ] {
            let mut f = Fixture::new(&["x"])?;
            let (function, _) = work_graph(&mut f, op.clone())?;
            let mut request = f.request(
                Task::Differentiate {
                    coordinate: "x".into(),
                    order: 1,
                    layer: nrz_cas::domain::Layer::Pointwise,
                    domain: f.domain.clone(),
                },
                &[function],
            )?;
            request.limits.work = Some(generation_limit);
            request.limits.replay_work = Some(replay_limit);
            let before = f.cas.canonical_snapshot(&mut default_budget()?)?;
            let outcome = f.cas.run(&request);
            if generation_limit < generation || replay_limit < checking {
                let Outcome::Exhausted { fault, .. } = outcome else {
                    return Err(format!(
                        "short {op:?} {generation_limit} {replay_limit} {outcome:?}"
                    )
                    .into());
                };
                assert!(matches!(
                    fault.kind,
                    FaultKind::Exhausted {
                        budget: BudgetKind::Work | BudgetKind::ReplayWork,
                        ..
                    }
                ));
                assert_eq!(f.cas.canonical_snapshot(&mut default_budget()?)?, before);
                continue;
            }
            let Outcome::Proved { result, usage, .. } = outcome else {
                return Err(format!("exact {op:?}").into());
            };
            assert!(usage.work <= generation && generation <= spent);
            let mut independent = Fixture::new(&["x"])?;
            let (original, _) = work_graph(&mut independent, op.clone())?;
            let mut task = request.task.clone();
            let Task::Differentiate { domain, .. } = &mut task else {
                return Err("wrong operation".into());
            };
            *domain = independent.domain.clone();
            let plain = independent.request(task, &[original])?;
            let Outcome::Proved { usage: cold, .. } = independent.cas.run(&plain) else {
                return Err("unlimited control".into());
            };
            assert_eq!(cold.work, spent);
            assert_eq!(result.replay_usage.work, checking);
            let raw = f
                .cas
                .export_witness(&result.witness, &mut default_budget()?)?;
            assert_eq!(
                raw.iter()
                    .fold(0xcbf2_9ce4_8422_2325_u64, |h, b| (h ^ u64::from(*b))
                        .wrapping_mul(0x0100_0000_01b3)),
                golden
            );
            transport(&f, &result.witness, &op, bytes)?;
        }
    }
    Ok(())
}

fn transport(
    f: &Fixture,
    proof: &nrz_cas::proof::VerifiedWitness,
    op: &Operator,
    bytes: u64,
) -> TestResult {
    use crate::testing::trig_limits::limits;
    use nrz_cas::limits::{Budget, BudgetKind};
    use nrz_cas::{FaultKind, Location};

    const PRIOR: u64 = 37;
    for allowance in [bytes, bytes - 1] {
        let ledger = || -> TestResult<Budget> {
            let mut budget = Budget::new(limits(BudgetKind::Work, PRIOR + allowance)?)?;
            budget.work(PRIOR, Location::new("earlier work"))?;
            Ok(budget)
        };
        let mut export = ledger()?;
        let sent = f.cas.export_witness(proof, &mut export);
        if allowance < bytes {
            let fault = sent.err().ok_or("short export accepted")?;
            assert!(matches!(
                fault.kind,
                FaultKind::Exhausted {
                    budget: BudgetKind::Work,
                    ..
                }
            ));
        } else {
            assert_eq!(sent?.len(), usize::try_from(bytes)?);
            assert_eq!(export.usage().work, bytes + PRIOR);
        }
        let record = f.cas.export_witness(proof, &mut default_budget()?)?;
        for warm in [false, true] {
            let mut receiver = Fixture::new(&["x"])?;
            let expected = work_graph(&mut receiver, op.clone())?.1;
            if warm {
                receiver
                    .cas
                    .replay(&record, &expected, &mut default_budget()?)?;
            }
            let before = receiver.cas.canonical_snapshot(&mut default_budget()?)?;
            let mut budget = ledger()?;
            let attempt = receiver.cas.replay(&record, &expected, &mut budget);
            if allowance == bytes {
                assert!(attempt?.is_unconditional());
                assert_eq!(budget.usage().work, bytes + PRIOR);
            } else {
                let fault = attempt.err().ok_or("short replay accepted")?;
                assert!(matches!(
                    fault.kind,
                    FaultKind::Exhausted {
                        budget: BudgetKind::Work,
                        ..
                    }
                ));
                assert_eq!(
                    receiver.cas.canonical_snapshot(&mut default_budget()?)?,
                    before
                );
            }
        }
    }
    Ok(())
}

fn work_graph(
    f: &mut Fixture,
    op: Operator,
) -> TestResult<(nrz_cas::Handle, nrz_cas::proof::Judgment)> {
    use nrz_cas::proof::{Judgment, Statement};
    let one = f.number("1")?;
    let x = f.variable("x")?;
    let (argument, child) = match op {
        Operator::NaturalLog => {
            let two = f.number("2")?;
            let inner = f.term(Operator::NaturalLog, std::slice::from_ref(&two))?;
            let reciprocal = f.term(Operator::Div, &[one.clone(), two])?;
            let zero = f.number("0")?;
            (inner, f.term(Operator::Mul, &[reciprocal, zero])?)
        }
        Operator::Exponential => {
            let inner = f.term(Operator::Exponential, &[x])?;
            let raw = f.term(Operator::Mul, &[inner.clone(), one.clone()])?;
            (inner, raw)
        }
        _ => (x, one.clone()),
    };
    let outer = if op == Operator::NaturalLog {
        Operator::Exponential
    } else {
        op
    };
    let function = f.term(outer.clone(), &[argument])?;
    let factor = match outer {
        Operator::Sigmoid => {
            let complement = f.term(Operator::Sub, &[one, function.clone()])?;
            f.term(Operator::Mul, &[function.clone(), complement])?
        }
        Operator::Tanh => {
            let square = f.term(Operator::Mul, &[function.clone(), function.clone()])?;
            f.term(Operator::Sub, &[one, square])?
        }
        _ => function.clone(),
    };
    let derivative = f.term(Operator::Mul, &[factor, child])?;
    Ok((
        function.clone(),
        Judgment {
            context: f.context.clone(),
            layer: nrz_cas::domain::Layer::Pointwise,
            space: None,
            statement: Statement::DerivativeOn {
                function,
                derivative,
                coordinate: "x".into(),
                domain: f.domain.clone(),
            },
            residuals: Vec::new(),
        },
    ))
}

/// Derivatives remain on the exact guarded coordinate region.
/// ´test:integration:elementary-chain-positive´
#[test]
fn elementary_chain_positive() -> TestResult {
    use crate::testing::common::real;
    use crate::testing::readings::Fixture as Declared;
    use crate::testing::strict_sign::guarded;

    for sign in [1, 2, -1] {
        let mut declared = Declared::new(&[("x", real())])?;
        let x = declared.symbol("x")?;
        guarded(&mut declared, &x, sign)?;
        let domain = declared
            .cas
            .admissible_region(&declared.context, &mut default_budget()?)?;
        let mut f = Fixture {
            cas: declared.cas,
            context: declared.context,
            domain,
        };
        let log = f.term(Operator::NaturalLog, &[x])?;
        let subject = f.term(Operator::Exponential, &[log])?;
        let request = f.request(
            Task::Differentiate {
                coordinate: "x".into(),
                order: 1,
                layer: nrz_cas::domain::Layer::Pointwise,
                domain: f.domain.clone(),
            },
            std::slice::from_ref(&subject),
        )?;
        let answer = f.cas.run(&request);
        if sign == 1 {
            let Outcome::Proved { result, .. } = answer else {
                return Err("guarded logarithm".into());
            };
            assert!(result.witness.is_unconditional());
            let bytes = f
                .cas
                .export_witness(&result.witness, &mut default_budget()?)?;
            let mut receiver = Fixture::new(&["x"])?;
            receiver.cas.inspect(&bytes, &mut default_budget()?)?;
        } else {
            assert!(matches!(
                answer,
                Outcome::Unresolved { .. } | Outcome::Refused { .. }
            ));
        }
    }
    Ok(())
}

/// Hold the frequency and positive divisor fixed on the original region.
/// ´test:integration:elementary-chain-coordinate´
#[test]
fn elementary_chain_coordinate() -> TestResult {
    let (mut f, subject, _) = coordinate_graph()?;
    let request = f.request(
        Task::Differentiate {
            coordinate: "x".into(),
            order: 1,
            layer: nrz_cas::domain::Layer::Pointwise,
            domain: f.domain.clone(),
        },
        std::slice::from_ref(&subject),
    )?;
    let answer = f.cas.run(&request);
    let Outcome::Conditional { result, .. } = answer else {
        return Err("missing exponential product".into());
    };
    assert_eq!(result.witness.judgment().residuals.len(), 1);
    assert_eq!(result.witness.hypotheses(), []);
    let bytes = f
        .cas
        .export_witness(&result.witness, &mut default_budget()?)?;
    let (mut fresh, _, mut target) = coordinate_graph()?;
    let header = fresh
        .cas
        .context_header(&fresh.context, &mut default_budget()?)?;
    let denominator = fresh.variable("d")?;
    let predicate = crate::testing::builders::admit(
        &mut fresh.cas,
        nrz_cas::syntax::Draft::Condition {
            header: nrz_cas::Reference::Existing(header),
            scope: Vec::new(),
            kind: nrz_cas::syntax::PredicateKind::NonZero,
            arguments: vec![nrz_cas::Reference::Existing(denominator)],
        },
        &mut default_budget()?,
    )?;
    target.residuals.push(nrz_cas::proof::GuardedObligation {
        home: fresh.context.clone(),
        scope: Vec::new(),
        layer: target.layer,
        space: None,
        region: fresh.domain.clone(),
        predicate,
    });
    let mut unqualified = target.clone();
    unqualified.residuals.clear();
    assert!(
        fresh
            .cas
            .replay(&bytes, &unqualified, &mut default_budget()?)
            .is_err()
    );
    let received = fresh.cas.replay(&bytes, &target, &mut default_budget()?)?;
    assert_eq!(received.judgment(), &target);
    assert_eq!(received.hypotheses(), []);
    Ok(())
}

fn coordinate_graph() -> TestResult<(Fixture, nrz_cas::Handle, nrz_cas::proof::Judgment)> {
    use crate::testing::common::real;
    use crate::testing::readings::Fixture as Declared;
    use crate::testing::strict_sign::guarded;

    let mut declared = Declared::new(&[("x", real()), ("omega", real()), ("d", real())])?;
    let x = declared.symbol("x")?;
    let omega = declared.symbol("omega")?;
    let d = declared.symbol("d")?;
    guarded(&mut declared, &d, 1)?;
    let domain = declared
        .cas
        .admissible_region(&declared.context, &mut default_budget()?)?;
    let mut f = Fixture {
        cas: declared.cas,
        context: declared.context,
        domain,
    };
    let rate = f.term(Operator::Div, &[omega, d])?;
    let phase = f.term(Operator::Mul, &[rate.clone(), x])?;
    let subject = f.term(Operator::Exponential, &[phase])?;
    let expected = f.term(Operator::Mul, &[subject.clone(), rate])?;
    let claim = nrz_cas::proof::Judgment {
        context: f.context.clone(),
        layer: nrz_cas::domain::Layer::Pointwise,
        space: None,
        statement: nrz_cas::proof::Statement::DerivativeOn {
            function: subject.clone(),
            derivative: expected,
            coordinate: "x".into(),
            domain: f.domain.clone(),
        },
        residuals: Vec::new(),
    };
    Ok((f, subject, claim))
}

/// One shared reciprocal leaves its original divisor visible in all rows.
/// ´test:integration:elementary-chain-jacobian´
#[test]
fn elementary_chain_jacobian() -> TestResult {
    let mut f = Fixture::new(&["x"])?;
    let x = f.variable("x")?;
    let one = f.number("1")?;
    let argument = f.term(Operator::Div, &[one, x.clone()])?;
    let mut rows = Vec::new();
    for operator in [Operator::Exponential, Operator::Sigmoid, Operator::Tanh] {
        rows.push(f.term(operator, std::slice::from_ref(&argument))?);
    }
    let request = f.request(Task::Jacobian(vec!["x".into()]), &rows)?;
    let Outcome::Conditional { result, .. } = f.cas.run(&request) else {
        return Err("reciprocal domain lost".into());
    };
    let guards = &result.witness.judgment().residuals;
    assert_ne!(guards.as_slice(), []);
    for guard in guards {
        let arguments = f
            .cas
            .predicate_arguments(&guard.predicate, &mut default_budget()?)?;
        assert_eq!(arguments, std::slice::from_ref(&x));
    }
    let bytes = f
        .cas
        .export_witness(&result.witness, &mut default_budget()?)?;
    let mut receiver = Fixture::new(&["x"])?;
    receiver.cas.inspect(&bytes, &mut default_budget()?)?;
    Ok(())
}

fn positive_log(
    square: bool,
    local: bool,
) -> TestResult<(Fixture, nrz_cas::Handle, nrz_cas::proof::Judgment)> {
    use crate::testing::builders::admit;
    use crate::testing::common::real;
    use crate::testing::readings::Fixture as Declared;
    use crate::testing::strict_sign::guarded;
    use nrz_cas::Reference;
    use nrz_cas::domain::{AssumptionDraft, ContextDraft, Layer};
    use nrz_cas::proof::{Judgment, Statement};
    use nrz_cas::syntax::{Draft, PredicateKind};

    let mut declared = Declared::new(&[("x", real()), ("y", real())])?;
    if !local {
        let subject = declared.symbol("x")?;
        guarded(&mut declared, &subject, 1)?;
    }
    let domain = declared
        .cas
        .admissible_region(&declared.context, &mut default_budget()?)?;
    let mut f = Fixture {
        cas: declared.cas,
        context: declared.context,
        domain,
    };
    let x = f.variable("x")?;
    if local {
        let header = f.cas.context_header(&f.context, &mut default_budget()?)?;
        let predicate = admit(
            &mut f.cas,
            Draft::Condition {
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                kind: PredicateKind::Positive,
                arguments: vec![Reference::Existing(x.clone())],
            },
            &mut default_budget()?,
        )?;
        f.context = admit(
            &mut f.cas,
            Draft::Context(ContextDraft::Root {
                header: Reference::Existing(header),
                admissible: Reference::Existing(f.domain.clone()),
                assumptions: vec![AssumptionDraft {
                    key: "positive".into(),
                    condition: Reference::Existing(predicate),
                }],
            }),
            &mut default_budget()?,
        )?;
        f.context = admit(
            &mut f.cas,
            Draft::Context(ContextDraft::Local {
                parent: Reference::Existing(f.context),
                region: Reference::Existing(f.domain.clone()),
                hypotheses: Vec::new(),
            }),
            &mut default_budget()?,
        )?;
        f.domain = f
            .cas
            .admissible_region(&f.context, &mut default_budget()?)?;
    }
    let two = f.number("2")?;
    let (u, v) = if local {
        (x, f.number("1")?)
    } else if square {
        (
            f.term(Operator::Mul, &[x.clone(), x.clone()])?,
            f.term(Operator::Mul, &[two, x])?,
        )
    } else {
        (f.term(Operator::Mul, &[two.clone(), x])?, two)
    };
    let subject = f.term(Operator::NaturalLog, std::slice::from_ref(&u))?;
    let one = f.number("1")?;
    let reciprocal = f.term(Operator::Div, &[one, u])?;
    let derivative = f.term(Operator::Mul, &[reciprocal, v])?;
    let expected = Judgment {
        context: f.context.clone(),
        layer: Layer::Pointwise,
        space: None,
        statement: Statement::DerivativeOn {
            function: subject.clone(),
            derivative,
            coordinate: "x".into(),
            domain: f.domain.clone(),
        },
        residuals: Vec::new(),
    };
    Ok((f, subject, expected))
}

/// ´test:integration:elementary-chain-composite´
#[test]
fn elementary_chain_composite() -> TestResult {
    for (square, local) in [(false, false), (true, false), (false, true)] {
        let (mut f, subject, _) = positive_log(square, local)?;
        let request = f.request(
            Task::Differentiate {
                coordinate: "x".into(),
                order: 1,
                layer: nrz_cas::domain::Layer::Pointwise,
                domain: f.domain.clone(),
            },
            std::slice::from_ref(&subject),
        )?;
        let answer = f.cas.run(&request);
        let Outcome::Proved { result, .. } = answer else {
            return Err(format!("positive product {square} {local}: {answer:?}").into());
        };
        assert_eq!(
            result.witness.judgment().residuals,
            [] as [nrz_cas::proof::GuardedObligation; 0]
        );
        assert_eq!(result.witness.hypotheses().len(), usize::from(local));
        let raw = f
            .cas
            .export_witness(&result.witness, &mut default_budget()?)?;
        let (mut receiver, _, mut expected) = positive_log(square, local)?;
        let replayed = receiver
            .cas
            .replay(&raw, &expected, &mut default_budget()?)?;
        assert_eq!(
            replayed.judgment().residuals,
            [] as [nrz_cas::proof::GuardedObligation; 0]
        );
        assert_eq!(replayed.hypotheses().len(), usize::from(local));
        if let nrz_cas::proof::Statement::DerivativeOn { coordinate, .. } = &mut expected.statement
        {
            *coordinate = "y".into();
        }
        assert!(
            receiver
                .cas
                .replay(&raw, &expected, &mut default_budget()?)
                .is_err()
        );
    }
    Ok(())
}

/// ´test:integration:elementary-chain-constants´
#[test]
fn elementary_chain_constants() -> TestResult {
    for denominator in ["3", "0"] {
        let mut f = Fixture::new(&["x"])?;
        let x = f.variable("x")?;
        let two = f.number("2")?;
        let d = f.number(denominator)?;
        let ratio = f.term(Operator::Div, &[two, d])?;
        let phase = f.term(Operator::Mul, &[ratio, x])?;
        let subject = f.term(Operator::Exponential, &[phase])?;
        let request = f.request(
            Task::Differentiate {
                coordinate: "x".into(),
                order: 1,
                layer: nrz_cas::domain::Layer::Pointwise,
                domain: f.domain.clone(),
            },
            std::slice::from_ref(&subject),
        )?;

        let outcome = f.cas.run(&request);
        if denominator == "0" {
            assert!(matches!(outcome, Outcome::Refused { .. }), "{outcome:?}");
        } else {
            let Outcome::Proved { result, .. } = outcome else {
                return Err("constant ratio".into());
            };
            let rate = f.number("2/3")?;
            let product = f.term(Operator::Mul, &[subject, rate])?;
            let nrz_cas::proof::Statement::DerivativeOn { derivative, .. } =
                &result.witness.judgment().statement
            else {
                return Err("product".into());
            };
            assert_eq!(derivative, &product);
            assert_eq!(result.witness.hypotheses(), []);
            assert!(result.witness.is_unconditional());
        }
    }
    Ok(())
}

/// ´test:integration:elementary-chain-log-zero´
#[test]
fn elementary_chain_log_zero() -> TestResult {
    let mut f = Fixture::new(&["x"])?;
    let zero = f.number("0")?;
    let subject = f.term(Operator::NaturalLog, &[zero])?;
    let request = f.request(
        Task::Differentiate {
            coordinate: "x".into(),
            order: 1,
            layer: nrz_cas::domain::Layer::Pointwise,
            domain: f.domain.clone(),
        },
        std::slice::from_ref(&subject),
    )?;

    let Outcome::Refused { fault, .. } = f.cas.run(&request) else {
        return Err("zero accepted".into());
    };
    assert_eq!(
        fault.kind,
        nrz_cas::FaultKind::Invalid(nrz_cas::InvalidCode::RefutedDomain)
    );
    Ok(())
}
