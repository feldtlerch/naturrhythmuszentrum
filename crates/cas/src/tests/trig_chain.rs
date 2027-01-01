// SPDX-License-Identifier: AGPL-3.0-only
//! Replay the raw ordered chain products, including shared regularity sources.

use crate::calculus::Deriver;
use crate::model::Operator;
use crate::producer::Plan;
use crate::rule::Primitive;
use crate::scalar_model::Relation;
use crate::testing::common::{TestResult, default_budget};
use crate::testing::half_pi::{Fixture, prepared, term};
use crate::{FaultKind, InvalidCode};

fn two_coordinates(f: &mut Fixture) -> TestResult {
    use crate::test_api::Reference;
    use crate::test_api::domain::{
        AmbientDomain, ContextDraft, HeaderDraft, RegionDraft, RegionExpr,
    };
    use crate::test_api::syntax::{Declaration, Draft, Environment};
    let declarations = ["x", "y"]
        .into_iter()
        .map(|key| Declaration {
            key: key.into(),
            display_name: key.into(),
            sort: crate::testing::common::real(),
        })
        .collect();
    let mut objects = f.cas.admit(
        &[
            Draft::Header(HeaderDraft::Core(Environment {
                declarations,
                ..Environment::default()
            })),
            Draft::Region(RegionDraft {
                header: Reference::Local(0),
                scope: Vec::new(),
                ambient: AmbientDomain::Real("x".into()),
                expression: RegionExpr::Ambient,
            }),
            Draft::Context(ContextDraft::Root {
                header: Reference::Local(0),
                admissible: Reference::Local(1),
                assumptions: Vec::new(),
            }),
        ],
        &mut default_budget()?,
    )?;
    f.context = objects.pop().ok_or("context")?;
    f.domain = objects.pop().ok_or("domain")?;
    f.header = objects.pop().ok_or("header")?;
    Ok(())
}

pub(super) fn proposal(operator: Operator, nested: bool) -> TestResult<(Fixture, Plan)> {
    let mut f = prepared("0", "0", true, false)?;
    if nested {
        two_coordinates(&mut f)?;
    }
    let x = term(&mut f.cas, &f.header, Operator::Free("x".into()), &[])?;
    let u = if nested && operator == Operator::Exponential {
        term(&mut f.cas, &f.header, Operator::Exponential, &[x])?
    } else if operator == Operator::NaturalLog {
        let two = crate::Rational::parse("2", &mut default_budget()?)?;
        term(&mut f.cas, &f.header, Operator::Rational(two), &[])?
    } else if nested {
        term(&mut f.cas, &f.header, Operator::Sine, &[x])?
    } else {
        x
    };
    let root = if nested && operator == Operator::NaturalLog {
        let log = term(&mut f.cas, &f.header, Operator::NaturalLog, &[u])?;
        term(&mut f.cas, &f.header, Operator::Exponential, &[log])?
    } else if operator == Operator::Add {
        let mut node = |op, operands: &[crate::Handle]| term(&mut f.cas, &f.header, op, operands);
        let mut constant = |n: &str| {
            node(
                Operator::Rational(crate::Rational::parse(n, &mut default_budget()?)?),
                &[],
            )
        };
        let offset = constant("3")?;
        let frequency = constant("2")?;
        let baseline = constant("7")?;
        let cosine = constant("5")?;
        let sine = constant("-4")?;
        let delta = node(Operator::Sub, &[u, offset])?;
        let phase = node(Operator::Mul, &[frequency, delta])?;
        let cos = node(Operator::Cosine, std::slice::from_ref(&phase))?;
        let sin = node(Operator::Sine, &[phase])?;
        let first = node(Operator::Mul, &[cosine, cos])?;
        let second = node(Operator::Mul, &[sine, sin])?;
        let sum = node(Operator::Add, &[baseline, first])?;
        node(Operator::Add, &[sum, second])?
    } else {
        term(&mut f.cas, &f.header, operator, &[u])?
    };
    let mut producer = Deriver::default();
    let (_, index) = producer.derive(
        &mut f.cas,
        f.context.logical_id(),
        root.logical_id(),
        "x",
        &mut default_budget()?,
    )?;
    Ok((f, producer.plan.selected(index, &mut default_budget()?)?))
}

fn expected_replay(op: &Operator, nested: bool, bytes: &[u8]) -> TestResult {
    use crate::domain_model::Layer;
    use crate::proof_model::{Judgment, Statement};
    let mut f = prepared("0", "0", true, true)?;
    if nested {
        two_coordinates(&mut f)?;
    }
    let x = term(&mut f.cas, &f.header, Operator::Free("x".into()), &[])?;
    let mut node = |op, operands: &[crate::Handle]| term(&mut f.cas, &f.header, op, operands);
    let one = node(Operator::Rational(crate::Rational::one()), &[])?;
    let sine = node(Operator::Sine, std::slice::from_ref(&x))?;
    let cos = node(Operator::Cosine, &[x])?;
    let inner = node(Operator::Mul, &[cos.clone(), one.clone()])?;
    let (function, derivative) = if nested {
        let outer = node(Operator::Sine, std::slice::from_ref(&sine))?;
        let factor = node(Operator::Cosine, &[sine])?;
        (outer, node(Operator::Mul, &[factor, inner])?)
    } else if *op == Operator::Cosine {
        let negative = node(Operator::Neg, &[sine])?;
        (cos, node(Operator::Mul, &[negative, one])?)
    } else {
        (sine, inner)
    };
    let mut expected = Judgment {
        context: f.context,
        layer: Layer::Pointwise,
        space: None,
        statement: Statement::DerivativeOn {
            function,
            derivative,
            coordinate: "x".into(),
            domain: f.domain,
        },
        residuals: Vec::new(),
    };
    let proof = f.cas.replay(bytes, &expected, &mut default_budget()?)?;
    assert!(proof.is_unconditional());
    let Statement::DerivativeOn { derivative, .. } = &mut expected.statement else {
        return Err("missing conclusion".into());
    };
    *derivative = f.header;
    let fault = f
        .cas
        .replay(bytes, &expected, &mut default_budget()?)
        .err()
        .ok_or("bad endpoint")?;
    assert_eq!(fault.kind, FaultKind::Invalid(InvalidCode::Reference));
    Ok(())
}

/// ´test:crate:trig-chain-replay´
#[test]
fn trig_chain_replay() -> TestResult {
    for (op, nested) in [
        (Operator::Sine, false),
        (Operator::Cosine, false),
        (Operator::Sine, true),
        (Operator::Add, false),
    ] {
        let (mut f, plan) = proposal(op.clone(), nested)?;
        let witness =
            plan.verify_derivative(&mut f.cas, f.context.logical_id(), &mut default_budget()?)?;
        assert!(witness.is_unconditional());
        if op != Operator::Add {
            expected_replay(&op, nested, &witness.bytes)?;
        }
        let mut changed = witness.bytes;
        let key = if nested || op != Operator::Cosine {
            b"diff.sin"
        } else {
            b"diff.cos"
        };
        let position = changed
            .windows(key.len())
            .position(|slice| slice == key)
            .ok_or("missing chain schema")?;
        let version = changed
            .get_mut(position + key.len())
            .ok_or("schema version")?;
        *version = 255;
        let mut fresh = crate::Cas::new(default_budget()?.limits().clone())?;
        let fault = fresh
            .inspect(&changed, &mut default_budget()?)
            .err()
            .ok_or("schema accepted")?;
        assert_eq!(
            fault.kind,
            FaultKind::Invalid(InvalidCode::UnsupportedVersion)
        );
    }
    Ok(())
}

/// ´test:crate:trig-chain-refusals´
#[test]
fn trig_chain_refusals() -> TestResult {
    let (mut f, original) = proposal(Operator::Sine, true)?;
    for change in 0..4 {
        let mut plan = original.clone();
        let outer = plan.steps.last_mut().ok_or("outer derivative")?;
        match change {
            0 => {
                outer.premises.remove(1);
            }
            1 => outer.premises[1] = 0,
            2 => {
                outer.relation = Relation::Derivative {
                    variable: "y".into(),
                }
            }
            _ => outer.relation = Relation::EqualOnDomain,
        }
        let fault = plan
            .verify_derivative(&mut f.cas, f.context.logical_id(), &mut default_budget()?)
            .err()
            .ok_or("bad chain")?;
        let code = if matches!(change, 1 | 2) {
            InvalidCode::UnsupportedFragment
        } else {
            InvalidCode::Rule
        };
        assert_eq!(fault.kind, FaultKind::Invalid(code), "change {change}");
    }
    let (mut f, mut plan) = proposal(Operator::Cosine, false)?;
    let x = term(&mut f.cas, &f.header, Operator::Free("x".into()), &[])?;
    let sine = term(&mut f.cas, &f.header, Operator::Sine, &[x])?;
    let child = plan.steps.first().ok_or("child")?.right.clone();
    let product = term(&mut f.cas, &f.header, Operator::Mul, &[sine, child])?;
    let last = plan.steps.last_mut().ok_or("cosine derivative")?;
    assert_eq!(last.primitive, Primitive::DifferentiateCos);
    last.right = product;
    let fault = plan
        .verify_derivative(&mut f.cas, f.context.logical_id(), &mut default_budget()?)
        .err()
        .ok_or("bad chain")?;
    assert_eq!(fault.kind, FaultKind::Invalid(InvalidCode::Rule));
    Ok(())
}

/// ´test:crate:trig-chain-projections´
#[test]
fn trig_chain_projections() -> TestResult {
    use crate::proof_model::{SemanticPremise, Statement};
    use crate::scalar_model::ScalarPremise;
    use crate::solving::RealSignConclusion;

    let (mut f, plan) = proposal(Operator::Sine, false)?;
    let source = plan.steps.first().ok_or("coordinate proof")?;
    let child = plan.selected(0, &mut default_budget()?)?;
    let witness = child.check(&mut f.cas, f.context.logical_id(), &mut default_budget()?)?;
    let previous =
        crate::proof_view::application(&f.cas, witness.proof.logical_id(), &mut default_budget()?)?;
    let predicate = positive_predicate(&mut f, &source.left)?;
    let project = |version,
                   application: &crate::proof_model::CheckedApplication,
                   context,
                   role|
     -> TestResult<bool> {
        let checked = crate::proof_view::semantic_premise(
            &f.cas,
            version,
            application,
            context,
            &source.left,
            role,
            &mut default_budget()?,
        );
        match checked {
            Ok(_) => Ok(true),
            Err(fault) => {
                assert_eq!(
                    fault.kind,
                    FaultKind::Invalid(InvalidCode::UnsupportedFragment)
                );
                Ok(false)
            }
        }
    };
    let slot = SemanticPremise::Scalar(ScalarPremise::Differentiable, "x");
    assert!(project(1, &previous, &f.context, slot)?);
    assert!(!project(2, &previous, &f.context, slot)?);
    assert!(!project(1, &previous, &f.header, slot)?);
    let other = SemanticPremise::Scalar(ScalarPremise::Derivative, "y");
    assert!(!project(1, &previous, &f.context, other)?);
    let mut altered = previous.clone();
    let Statement::DerivativeOn { domain, .. } = &mut altered.judgment.statement else {
        return Err("missing derivative".into());
    };
    *domain = f.header.clone();
    assert!(!project(1, &altered, &f.context, slot)?);
    let mut bare = previous.clone();
    bare.judgment.statement = f.steps.first().ok_or("guard")?.conclusion.clone();
    assert!(!project(1, &bare, &f.context, slot)?);
    use crate::solving::{SolveStatement, StatementRealSign};
    let positive = RealSignConclusion::Positive;
    let negative = RealSignConclusion::Negative;
    for (polarity, opposite) in [(positive, negative), (negative, positive)] {
        let role = SemanticPremise::StrictSign(polarity);
        for conclusion in [
            polarity,
            opposite,
            RealSignConclusion::NonNegative,
            RealSignConclusion::NonZero,
        ] {
            let mut fact = previous.clone();
            fact.judgment.statement =
                Statement::Solve(Box::new(SolveStatement::RealSign(StatementRealSign {
                    subject: source.left.clone(),
                    region: f.domain.clone(),
                    conclusion,
                })));
            assert_eq!(project(1, &fact, &f.context, role)?, conclusion == polarity);
            let Statement::Solve(statement) = &mut fact.judgment.statement else {
                return Err("missing sign".into());
            };
            let SolveStatement::RealSign(value) = statement.as_mut() else {
                return Err("missing field".into());
            };
            value.subject = source.right.clone();
            assert!(!project(1, &fact, &f.context, role)?);
        }
    }
    let strict = SemanticPremise::StrictSign(RealSignConclusion::Positive);
    assert!(!project(1, &bare, &f.context, strict)?);
    assert!(!project(1, &previous, &f.context, strict)?);
    let mut positive = previous;
    positive.judgment.statement = Statement::PredicateFact {
        region: f.domain.clone(),
        predicate,
    };
    assert!(project(1, &positive, &f.context, strict)?);
    assert!(!project(1, &positive, &f.context, slot)?);
    Ok(())
}

fn positive_predicate(f: &mut Fixture, subject: &crate::Handle) -> TestResult<crate::Handle> {
    use crate::test_api::Reference;
    use crate::test_api::syntax::{Draft, PredicateKind};
    let predicate = f
        .cas
        .admit(
            &[Draft::Condition {
                header: Reference::Existing(f.header.clone()),
                scope: Vec::new(),
                kind: PredicateKind::Positive,
                arguments: vec![Reference::Existing(subject.clone())],
            }],
            &mut default_budget()?,
        )?
        .pop()
        .ok_or("positive predicate")?;
    Ok(predicate)
}
