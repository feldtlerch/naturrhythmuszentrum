// SPDX-License-Identifier: AGPL-3.0-only
//! Original syntax and explicitly assumed claims survive fresh portable replay.

use crate::testing::common::{TestResult, default_budget};
use crate::testing::trig::{Fixture, operators};
use crate::testing::trig_replay::{prepared, witness};
use nrz_cas::domain::ContextDraft;
use nrz_cas::proof::{Judgment, Primitive};
use nrz_cas::source::WalkEvent;
use nrz_cas::syntax::{Draft, Operator, Substitution};
use nrz_cas::{Cas, FaultKind, InvalidCode, Reference};

/// Round trips retain checked projections and explicit hypotheses without proving a new law.
/// ´test:integration:trig-fresh-replay´
#[test]
fn trig_fresh_replay() -> TestResult {
    for (operator, _) in operators() {
        let (origin, proof) = witness(operator.clone())?;
        let bytes = origin.export_witness(&proof, &mut default_budget()?)?;
        assert_eq!(bytes.get(..8), Some(b"NRZCAS05".as_slice()));
        let (mut destination, expected) = prepared(operator, true)?;
        let replayed = destination.replay(&bytes, &expected, &mut default_budget()?)?;
        assert_eq!(replayed.judgment(), &expected);
        assert_eq!(replayed.hypotheses().len(), 1);
        assert_eq!(
            destination.export_witness(&replayed, &mut default_budget()?)?,
            bytes
        );
    }
    Ok(())
}

/// Shared unary syntax keeps every original use, including an unreduced zero divisor.
/// ´test:integration:trig-original-occurrences´
#[test]
fn trig_original_occurrences() -> TestResult {
    let mut f = Fixture::new()?;
    for (operator, name) in operators() {
        let zero = f.term(Operator::Rational(nrz_cas::Rational::zero()), &[])?;
        let quotient = f.term(Operator::Div, &[f.x.clone(), zero.clone()])?;
        let node = f.term(operator.clone(), &[quotient])?;
        hidden_zero(&mut f, &node, &zero)?;
        let sum = f.term(Operator::Add, &[node.clone(), node.clone()])?;
        let source = f
            .cas
            .admit(
                &[Draft::Source {
                    key: name.into(),
                    text: "original".into(),
                }],
                &mut default_budget()?,
            )?
            .pop()
            .ok_or("source")?;
        let root = f
            .cas
            .materialize_original(&sum, &source, &mut default_budget()?)?;
        let before = f.cas.walk_original(&root, &mut default_budget()?)?;
        let visits: Vec<_> = before
            .events
            .iter()
            .filter_map(|event| match event {
                WalkEvent::Visit(visit) if visit.expression == node => Some(visit),
                _ => None,
            })
            .collect();
        assert_eq!(visits.len(), 2);
        assert_ne!(visits[0].occurrence, visits[1].occurrence);
        let y = f.term(Operator::Free("y".into()), &[])?;
        let output = f.cas.substitute(
            &sum,
            &[
                Substitution {
                    key: "x".into(),
                    replacement: y.clone(),
                },
                Substitution {
                    key: "y".into(),
                    replacement: f.x.clone(),
                },
            ],
            &mut default_budget()?,
        )?;
        let nodes = f.cas.operands(&output, &mut default_budget()?)?;
        assert_eq!(nodes.len(), 2);
        assert_eq!(nodes[0], nodes[1]);
        assert_eq!(
            f.cas
                .expression(&nodes[0], &mut crate::testing::budgets::graph_budget()?)?
                .0,
            &operator
        );
        let quotient = f
            .cas
            .operands(&nodes[0], &mut default_budget()?)?
            .pop()
            .ok_or("quotient")?;
        assert_eq!(
            f.cas.operands(&quotient, &mut default_budget()?)?.first(),
            Some(&y)
        );
        assert_eq!(
            format!("{:?}", before.events),
            format!(
                "{:?}",
                f.cas.walk_original(&root, &mut default_budget()?)?.events
            )
        );
    }
    Ok(())
}

/// Mutations of complete accepted witnesses fail before any imported prefix is published.
/// ´test:integration:trig-replay-mutations´
#[test]
fn trig_replay_mutations() -> TestResult {
    let (origin, proof) = witness(Operator::Sine)?;
    let bytes = origin.export_witness(&proof, &mut default_budget()?)?;
    let records = crate::testing::answer::records(&bytes)?;
    // Empty scope, absent space, present ambient and scalar sort put the operator at byte 22.
    let expressions: Vec<_> = records
        .iter()
        .enumerate()
        .filter(|(_, (tag, _))| *tag == 3)
        .collect();
    let (_, (_, sine)) = expressions
        .iter()
        .find(|(_, (_, range))| bytes.get(range.start + 22) == Some(&58))
        .ok_or("sine record")?;
    let (complex, (_, source)) = expressions
        .iter()
        .find(|(_, (_, range))| bytes.get(range.start + 22) == Some(&1))
        .ok_or("Complex source")?;
    assert_eq!(
        bytes.get(source.start + 19..source.start + 22),
        Some([0, 1, 2].as_slice())
    );
    assert_eq!(
        bytes.get(sine.start + 23..sine.start + 28),
        Some([0, 1, 0, 0, 0].as_slice())
    );
    let mut unknown = bytes.clone();
    *unknown.get_mut(sine.start + 22).ok_or("operator")? = 63;
    let mut changed = bytes.clone();
    changed
        .get_mut(sine.start + 28..sine.start + 32)
        .ok_or("operand")?
        .copy_from_slice(&u32::try_from(*complex)?.to_le_bytes());
    let (cosine_store, cosine) = witness(Operator::Cosine)?;
    let cosine = cosine_store.export_witness(&cosine, &mut default_budget()?)?;
    // The changed known constructor remains valid for its own independent expectation.
    let (mut control, expected) = prepared(Operator::Cosine, true)?;
    control.replay(&cosine, &expected, &mut default_budget()?)?;
    for reordered in [false, true] {
        let (mut destination, expected) = prepared(Operator::Sine, reordered)?;
        refused(&mut destination, &expected, &unknown, InvalidCode::Encoding)?;
        refused(
            &mut destination,
            &expected,
            &cosine,
            InvalidCode::EndpointMismatch,
        )?;
        refused(&mut destination, &expected, &changed, InvalidCode::Sort)?;
        destination.replay(&bytes, &expected, &mut default_budget()?)?;
    }
    Ok(())
}

fn refused(cas: &mut Cas, expected: &Judgment, bytes: &[u8], code: InvalidCode) -> TestResult {
    let before = cas.canonical_snapshot(&mut default_budget()?)?;
    let fault = cas
        .replay(bytes, expected, &mut default_budget()?)
        .err()
        .ok_or("accepted changed witness")?;
    assert_eq!(fault.kind, FaultKind::Invalid(code));
    assert_eq!(cas.canonical_snapshot(&mut default_budget()?)?, before);
    Ok(())
}

fn hidden_zero(f: &mut Fixture, node: &nrz_cas::Handle, zero: &nrz_cas::Handle) -> TestResult {
    let product = f.term(Operator::Mul, &[zero.clone(), node.clone()])?;
    let domain = crate::testing::trig_replay::region(f)?;
    let context = f
        .cas
        .admit(
            &[Draft::Context(ContextDraft::Root {
                header: Reference::Existing(f.header.clone()),
                admissible: Reference::Existing(domain.clone()),
                assumptions: Vec::new(),
            })],
            &mut default_budget()?,
        )?
        .pop()
        .ok_or("context")?;
    let step =
        crate::testing::witness::equality(&context, &domain, Primitive::MulZero, &product, zero);
    let before = f.cas.canonical_snapshot(&mut default_budget()?)?;
    let fault = f
        .cas
        .check_proof(&context, &[step], &mut default_budget()?)
        .err()
        .ok_or("erased original divisor")?;
    assert_eq!(fault.kind, FaultKind::Invalid(InvalidCode::RefutedDomain));
    assert_eq!(f.cas.canonical_snapshot(&mut default_budget()?)?, before);
    Ok(())
}

// The expected endpoints are built in a separate graph without importing a proof.
fn chain_claim(
    f: &mut crate::testing::requests::Fixture,
    cosine: bool,
    nested: bool,
) -> TestResult<Judgment> {
    use nrz_cas::proof::Statement;

    let x = f.variable("x")?;
    let one = f.number("1")?;
    let sine = f.term(Operator::Sine, std::slice::from_ref(&x))?;
    let cos = f.term(Operator::Cosine, &[x])?;
    let inner = f.term(Operator::Mul, &[cos.clone(), one.clone()])?;
    let (function, derivative) = if nested {
        let function = f.term(Operator::Sine, std::slice::from_ref(&sine))?;
        let outer = f.term(Operator::Cosine, &[sine])?;
        (function, f.term(Operator::Mul, &[outer, inner])?)
    } else if cosine {
        let neg = f.term(Operator::Neg, &[sine])?;
        (cos, f.term(Operator::Mul, &[neg, one])?)
    } else {
        (sine, inner)
    };
    Ok(Judgment {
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
    })
}

fn opaque_domain(f: &mut crate::testing::requests::Fixture) -> TestResult {
    use nrz_cas::domain::{AmbientDomain, RegionDraft, RegionExpr};

    let header = f.cas.context_header(&f.context, &mut default_budget()?)?;
    f.domain = f
        .cas
        .admit(
            &[Draft::Region(RegionDraft {
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Opaque("x".into()),
                expression: RegionExpr::Ambient,
            })],
            &mut default_budget()?,
        )?
        .pop()
        .ok_or("opaque domain")?;
    f.context = f
        .cas
        .admit(
            &[Draft::Context(ContextDraft::Root {
                header: Reference::Existing(header),
                admissible: Reference::Existing(f.domain.clone()),
                assumptions: Vec::new(),
            })],
            &mut default_budget()?,
        )?
        .pop()
        .ok_or("opaque context")?;
    Ok(())
}

fn chain_request(
    f: &mut crate::testing::requests::Fixture,
    root: &nrz_cas::Handle,
) -> TestResult<nrz_cas::request::Request> {
    f.request(
        nrz_cas::request::Task::Differentiate {
            coordinate: "x".into(),
            order: 1,
            layer: nrz_cas::domain::Layer::Pointwise,
            domain: f.domain.clone(),
        },
        std::slice::from_ref(root),
    )
}

/// ´test:integration:trig-chain-expected´
#[test]
fn trig_chain_expected() -> TestResult {
    use nrz_cas::proof::Statement;
    use nrz_cas::request::Outcome;

    for (cosine, nested, opaque) in [
        (false, false, false),
        (true, false, false),
        (false, true, false),
        (false, true, true),
    ] {
        let mut f = crate::testing::requests::Fixture::new(&["x", "y"])?;
        if opaque {
            opaque_domain(&mut f)?;
        }
        let Statement::DerivativeOn { function, .. } =
            chain_claim(&mut f, cosine, nested)?.statement
        else {
            return Err("missing function".into());
        };
        let request = chain_request(&mut f, &function)?;
        let Outcome::Proved { result, .. } = f.cas.run(&request) else {
            return Err("missing derivative".into());
        };
        let bytes = f
            .cas
            .export_witness(&result.witness, &mut default_budget()?)?;
        let mut receiver = crate::testing::requests::Fixture::new(&["x", "y"])?;
        if opaque {
            opaque_domain(&mut receiver)?;
        }
        let mut claim = chain_claim(&mut receiver, cosine, nested)?;
        let proof = receiver
            .cas
            .replay(&bytes, &claim, &mut default_budget()?)?;
        assert!(proof.is_unconditional());
        let Statement::DerivativeOn { coordinate, .. } = &mut claim.statement else {
            return Err("missing coordinate".into());
        };
        *coordinate = "y".into();
        refused(
            &mut receiver.cas,
            &claim,
            &bytes,
            InvalidCode::EndpointMismatch,
        )?;
    }
    let (f, result) = reciprocal_chain()?;
    let bytes = f.cas.export_witness(&result, &mut default_budget()?)?;
    let (mut receiver, expected) = reciprocal_chain()?;
    let replayed = receiver
        .cas
        .replay(&bytes, expected.judgment(), &mut default_budget()?)?;
    assert_eq!(replayed.judgment(), expected.judgment());
    nested_callers()?;
    Ok(())
}

/// Whole-input checks precede scalar differentiation in these callers.
fn nested_callers() -> TestResult {
    use nrz_cas::jacobians::SourceCoordinates;
    use nrz_cas::request::{Outcome, Task};

    let mut f = crate::testing::requests::Fixture::new(&["x"])?;
    let x = f.variable("x")?;
    let inner = f.term(Operator::Sine, &[x])?;
    let function = f.term(Operator::Sine, &[inner])?;
    let coordinates = SourceCoordinates {
        sources: vec!["x".into()],
        fixed: Vec::new(),
    };
    let key =
        f.cas
            .source_jacobian_key(&f.context, &function, &coordinates, &mut default_budget()?)?;
    let refusal = f
        .cas
        .source_jacobian(&key, &mut default_budget()?)
        .err()
        .ok_or("missing original domain guard")?;
    assert_eq!(
        refusal.kind,
        FaultKind::Invalid(InvalidCode::JacobianDomain)
    );
    let request = f.request(
        Task::Differentiate {
            coordinate: "x".into(),
            order: 2,
            layer: nrz_cas::domain::Layer::Pointwise,
            domain: f.domain.clone(),
        },
        &[function],
    )?;
    let outcome = f.cas.run(&request);
    let Outcome::Invalid { fault, .. } = outcome else {
        return Err("unvalidated boundary derivative".into());
    };
    assert_eq!(fault.kind, FaultKind::Invalid(InvalidCode::Rule));
    Ok(())
}

fn reciprocal_chain() -> TestResult<(
    crate::testing::requests::Fixture,
    nrz_cas::proof::VerifiedWitness,
)> {
    use nrz_cas::request::Outcome;
    use nrz_cas::syntax::PredicateKind;

    let mut f = crate::testing::requests::Fixture::new(&["x", "y"])?;
    let x = f.variable("x")?;
    let one = f.number("1")?;
    let quotient = f.term(Operator::Div, &[one, x.clone()])?;
    let function = f.term(Operator::Sine, &[quotient])?;
    let request = chain_request(&mut f, &function)?;
    let Outcome::Conditional { result, .. } = f.cas.run(&request) else {
        return Err("lost original denominator".into());
    };
    assert_eq!(result.witness.judgment().residuals.len(), 1);
    let header = f.cas.context_header(&f.context, &mut default_budget()?)?;
    let predicate = f
        .cas
        .admit(
            &[Draft::Condition {
                header: Reference::Existing(header),
                scope: Vec::new(),
                kind: PredicateKind::NonZero,
                arguments: vec![Reference::Existing(x)],
            }],
            &mut default_budget()?,
        )?
        .pop()
        .ok_or("denominator guard")?;
    assert_eq!(result.witness.judgment().residuals[0].predicate, predicate);
    Ok((f, result.witness))
}

/// ´test:integration:trig-chain-bounds´
#[test]
fn trig_chain_bounds() -> TestResult {
    use crate::testing::requests::Fixture as Chain;
    use nrz_cas::Location;
    use nrz_cas::proof::Statement;
    use nrz_cas::request::Outcome;

    use crate::testing::trig_limits::limits;
    use nrz_cas::limits::{Budget, BudgetKind};

    // One shared child proof, one native guard and two ordered products.
    const GENERATION: u64 = 30_924;
    const PORTABLE: u64 = 1_129;
    const PRIOR: u64 = 37;
    const CALL: u64 = PRIOR + PORTABLE;
    for amount in [GENERATION - 1, GENERATION] {
        let mut origin = Chain::new(&["x", "y"])?;
        let Statement::DerivativeOn { function, .. } =
            chain_claim(&mut origin, false, true)?.statement
        else {
            return Err("inner guard".into());
        };
        let mut request = chain_request(&mut origin, &function)?;
        request.limits.work = Some(amount);
        let before = origin.cas.canonical_snapshot(&mut default_budget()?)?;
        let outcome = origin.cas.run(&request);
        if amount < GENERATION {
            let Outcome::Exhausted { fault, .. } = outcome else {
                return Err("generation prefix".into());
            };
            assert!(matches!(
                fault.kind,
                FaultKind::Exhausted {
                    budget: BudgetKind::Work,
                    ..
                }
            ));
            assert_eq!(
                origin.cas.canonical_snapshot(&mut default_budget()?)?,
                before
            );
            continue;
        }
        let Outcome::Proved { result, .. } = outcome else {
            return Err("generation limit".into());
        };
        for (kind, exact) in [
            (BudgetKind::Work, CALL),
            (BudgetKind::WitnessBytes, PORTABLE),
            (BudgetKind::OutputBytes, PORTABLE),
        ] {
            for limit in [exact - 1, exact] {
                let mut export = Budget::new(limits(kind, limit)?)?;
                export.work(PRIOR, Location::new("existing caller work"))?;
                let snapshot = origin.cas.canonical_snapshot(&mut default_budget()?)?;
                let attempt = origin.cas.export_witness(&result.witness, &mut export);
                assert_eq!(
                    origin.cas.canonical_snapshot(&mut default_budget()?)?,
                    snapshot
                );
                if limit < exact {
                    let fault = attempt.err().ok_or("short export")?;
                    assert!(
                        matches!(fault.kind, FaultKind::Exhausted { budget, .. } if budget == kind)
                    );
                    continue;
                }
                let bytes = attempt?;
                assert_eq!(u64::try_from(bytes.len())?, PORTABLE);
                if kind != BudgetKind::OutputBytes {
                    replay_limit(&bytes, kind, exact)?;
                }
            }
        }
    }
    Ok(())
}

fn replay_limit(bytes: &[u8], kind: nrz_cas::limits::BudgetKind, exact: u64) -> TestResult {
    use crate::testing::trig_limits::limits;
    use nrz_cas::Location;
    use nrz_cas::limits::Budget;

    for limit in [exact - 1, exact] {
        let mut f = crate::testing::requests::Fixture::new(&["x", "y"])?;
        let expected = chain_claim(&mut f, false, true)?;
        let before = f.cas.canonical_snapshot(&mut default_budget()?)?;
        let mut budget = Budget::new(limits(kind, limit)?)?;
        budget.work(37, Location::new("existing caller work"))?;
        let result = f.cas.replay(bytes, &expected, &mut budget);
        if limit == exact {
            assert!(result?.is_unconditional());
        } else {
            let fault = result.err().ok_or("short replay")?;
            assert!(matches!(fault.kind, FaultKind::Exhausted { budget, .. } if budget == kind));
            assert_eq!(f.cas.canonical_snapshot(&mut default_budget()?)?, before);
        }
    }
    Ok(())
}

fn chain_drafts(
    f: &mut crate::testing::requests::Fixture,
) -> TestResult<Vec<nrz_cas::proof::ApplicationDraft>> {
    use nrz_cas::proof::{ApplicationDraft, Certificate, Statement};

    let x = f.variable("x")?;
    let one = f.number("1")?;
    let expected = chain_claim(f, false, true)?;
    let sine = f.term(Operator::Sine, std::slice::from_ref(&x))?;
    let cos = f.term(Operator::Cosine, std::slice::from_ref(&x))?;
    let product = f.term(Operator::Mul, &[cos, one.clone()])?;
    let derivative = |subject, value, key: &str| Statement::DerivativeOn {
        function: subject,
        derivative: value,
        coordinate: key.into(),
        domain: f.domain.clone(),
    };
    let make = |rule, conclusion, premises| ApplicationDraft {
        rule,
        context: f.context.clone(),
        conclusion,
        premises,
        substitutions: Vec::new(),
        certificate: Certificate::None,
    };
    let leaf = make(
        Primitive::DifferentiateVariable,
        derivative(x.clone(), one, "x"),
        Vec::new(),
    );
    let inner = make(
        Primitive::DifferentiateSin,
        derivative(sine, product, "x"),
        vec![0, 0, 0],
    );
    let outer = make(
        Primitive::DifferentiateSin,
        expected.statement,
        vec![1, 1, 1],
    );
    Ok(vec![leaf, inner, outer])
}

/// ´test:integration:trig-chain-ordered-references´
#[test]
fn trig_chain_ordered_references() -> TestResult {
    use nrz_cas::proof::Statement;
    let mut f = crate::testing::requests::Fixture::new(&["x", "y"])?;
    let steps = chain_drafts(&mut f)?;
    let witness = f
        .cas
        .check_proof(&f.context, &steps, &mut default_budget()?)?;
    assert!(witness.is_unconditional());
    let bytes = f.cas.export_witness(&witness, &mut default_budget()?)?;
    let mut receiver = crate::testing::requests::Fixture::new(&["x", "y"])?;
    let claim = chain_claim(&mut receiver, false, true)?;
    receiver
        .cas
        .replay(&bytes, &claim, &mut default_budget()?)?;
    for change in 0..4 {
        let mut candidate = steps.clone();
        let outer = candidate.last_mut().ok_or("outer")?;
        match change {
            0 => {
                outer.premises.remove(1);
            }
            1 => outer.premises[1] = 0,
            2 => outer.premises[2] = 0,
            _ => {
                let Statement::DerivativeOn { coordinate, .. } = &mut outer.conclusion else {
                    return Err("missing coordinate".into());
                };
                *coordinate = "y".into();
            }
        }
        let before = f.cas.canonical_snapshot(&mut default_budget()?)?;
        let fault = f
            .cas
            .check_proof(&f.context, &candidate, &mut default_budget()?)
            .err()
            .ok_or("forged premise")?;
        let code = InvalidCode::Rule;
        assert_eq!(fault.kind, FaultKind::Invalid(code), "change {change}");
        assert_eq!(before, f.cas.canonical_snapshot(&mut default_budget()?)?);
    }
    Ok(())
}

/// ´test:integration:trig-chain-check-limits´
#[test]
fn trig_chain_check_limits() -> TestResult {
    use crate::testing::trig_limits::limits;
    use nrz_cas::Location;
    use nrz_cas::limits::{Budget, BudgetKind};

    for (kind, exact) in [(BudgetKind::Work, 40_u64), (BudgetKind::WitnessBytes, 822)] {
        for amount in [exact, exact.saturating_sub(1)] {
            let mut f = crate::testing::requests::Fixture::new(&["x", "y"])?;
            let drafts = chain_drafts(&mut f)?;
            let snapshot = f.cas.canonical_snapshot(&mut default_budget()?)?;
            let mut budget = Budget::new(limits(kind, amount)?)?;
            budget.work(37, Location::new("earlier work"))?;
            let checked = f.cas.check_proof(&f.context, &drafts, &mut budget);
            if amount == exact {
                let proof = checked?;
                assert_eq!((budget.usage().work, proof.exported_byte_len()), (40, 822));
            } else {
                let fault = checked.err().ok_or("short proof accepted")?;
                assert!(
                    matches!(fault.kind, FaultKind::Exhausted { budget, .. } if budget == kind)
                );
                assert_eq!(snapshot, f.cas.canonical_snapshot(&mut default_budget()?)?);
            }
        }
    }
    Ok(())
}

// Preserve independent native syntax in the regularity and original-domain slots.
fn guarded_drafts(f: &mut crate::testing::half_pi::Fixture) -> TestResult {
    use crate::testing::half_pi::term;
    use nrz_cas::proof::{ApplicationDraft, Certificate, Statement};

    let mut node = |op, operands: &[nrz_cas::Handle]| term(&mut f.cas, &f.header, op, operands);
    let x = node(Operator::Free("x".into()), &[])?;
    let one = node(Operator::Rational(nrz_cas::Rational::one()), &[])?;
    let sx = node(Operator::Sine, std::slice::from_ref(&x))?;
    let cx = node(Operator::Cosine, std::slice::from_ref(&x))?;
    let ds = node(Operator::Mul, &[cx, one.clone()])?;
    let nested = node(Operator::Sine, std::slice::from_ref(&sx))?;
    let factor = node(Operator::Cosine, std::slice::from_ref(&sx))?;
    let output = node(Operator::Mul, &[factor, ds.clone()])?;
    let count = u32::try_from(f.steps.len())?;
    let (inner_guard, outer_guard) = (0, 1);
    for (rule, function, derivative, premises) in [
        (Primitive::DifferentiateVariable, x, one, Vec::new()),
        (
            Primitive::DifferentiateSin,
            sx,
            ds,
            vec![inner_guard, count, count],
        ),
        (
            Primitive::DifferentiateSin,
            nested,
            output,
            vec![outer_guard, count + 1, count + 1],
        ),
    ] {
        f.steps.push(ApplicationDraft {
            rule,
            context: f.context.clone(),
            conclusion: Statement::DerivativeOn {
                function,
                derivative,
                coordinate: "x".into(),
                domain: f.domain.clone(),
            },
            premises,
            substitutions: Vec::new(),
            certificate: Certificate::None,
        });
    }
    f.expected.layer = nrz_cas::domain::Layer::Pointwise;
    f.expected.statement = f
        .steps
        .last()
        .ok_or("outer application")?
        .conclusion
        .clone();
    Ok(())
}

/// ´test:integration:trig-chain-native-guard´
#[test]
fn trig_chain_native_guard() -> TestResult {
    for residual in [false, true] {
        let prepare = |reverse| native_fixture(reverse, residual);
        let mut f = prepare(false)?;
        let checked = f
            .cas
            .check_proof(&f.context, &f.steps, &mut default_budget()?)
            .map_err(|fault| format!("residual {residual} check {fault:?}"))?;
        let portable = f.cas.export_witness(&checked, &mut default_budget()?)?;
        let mut receiver = prepare(true)?;
        if residual {
            let target = receiver.cas.check_proof(
                &receiver.context,
                &receiver.steps,
                &mut default_budget()?,
            )?;
            receiver.expected.residuals = target.judgment().residuals.clone();
        }
        let proof = receiver
            .cas
            .replay(&portable, &receiver.expected, &mut default_budget()?)
            .map_err(|fault| format!("residual {residual} replay {fault:?}"))?;
        assert_eq!(proof.judgment(), &receiver.expected);
        assert_eq!(proof.hypotheses().len(), 1);
        assert_eq!(proof.judgment().residuals.len(), usize::from(residual));
    }
    Ok(())
}

fn native_fixture(reverse: bool, residual: bool) -> TestResult<crate::testing::half_pi::Fixture> {
    use crate::testing::half_pi::{prepared, term};
    use crate::testing::trig_defined::expected_predicate;
    use nrz_cas::domain::AssumptionDraft;
    use nrz_cas::proof::{ApplicationDraft, Certificate, Statement};

    let mut f = prepared("0", "0", true, reverse)?;
    let x = term(&mut f.cas, &f.header, Operator::Free("x".into()), &[])?;
    let guard = expected_predicate(&mut f, &x)?;
    let sine = term(&mut f.cas, &f.header, Operator::Sine, &[x])?;
    let predicate = expected_predicate(&mut f, &sine)?;
    f.context = f
        .cas
        .admit(
            &[Draft::Context(ContextDraft::Root {
                header: Reference::Existing(f.header.clone()),
                admissible: Reference::Existing(f.domain.clone()),
                assumptions: vec![AssumptionDraft {
                    key: "subject-defined".into(),
                    condition: Reference::Existing(guard.clone()),
                }],
            })],
            &mut default_budget()?,
        )?
        .pop()
        .ok_or("hypothesis frame")?;
    f.expected.context = f.context.clone();
    let original = ApplicationDraft {
        rule: Primitive::ContextHypothesis,
        context: f.context.clone(),
        conclusion: Statement::PredicateFact {
            region: f.domain.clone(),
            predicate: guard,
        },
        certificate: Certificate::Hypothesis(nrz_cas::domain::HypothesisRef {
            context: f.context.clone(),
            slot: 0,
        }),
        premises: Vec::new(),
        substitutions: Vec::new(),
    };
    f.steps = vec![
        original,
        ApplicationDraft {
            rule: Primitive::TrigDefined,
            context: f.context.clone(),
            conclusion: Statement::PredicateFact {
                region: f.domain.clone(),
                predicate,
            },
            certificate: Certificate::None,
            premises: vec![0],
            substitutions: Vec::new(),
        },
    ];
    guarded_drafts(&mut f)?;
    if residual {
        conditional_subject(&mut f)?;
    }
    Ok(f)
}

fn conditional_subject(f: &mut crate::testing::half_pi::Fixture) -> TestResult {
    use crate::testing::half_pi::term;
    use nrz_cas::proof::{ApplicationDraft, Certificate, Statement};

    let mut node = |op, operands: &[nrz_cas::Handle]| term(&mut f.cas, &f.header, op, operands);
    let x = node(Operator::Free("x".into()), &[])?;
    let Statement::DerivativeOn {
        function,
        derivative,
        ..
    } = f.expected.statement.clone()
    else {
        return Err("inner judgment".into());
    };
    let one = node(Operator::Rational(nrz_cas::Rational::one()), &[])?;
    let left = node(Operator::Mul, &[derivative, x.clone()])?;
    let right = node(Operator::Mul, &[function.clone(), one])?;
    let numerator = node(Operator::Sub, &[left, right])?;
    let square = node(Operator::IntegerPower(2), std::slice::from_ref(&x))?;
    let quotient = node(Operator::Div, &[function, x])?;
    let velocity = node(Operator::Div, &[numerator, square])?;
    let root = node(Operator::Sine, std::slice::from_ref(&quotient))?;
    let factor = node(Operator::Cosine, std::slice::from_ref(&quotient))?;
    let value = node(Operator::Mul, &[factor, velocity.clone()])?;
    let parent = u32::try_from(f.steps.len())?;
    for (rule, function, derivative, premises) in [
        (
            Primitive::DifferentiateQuotient,
            quotient,
            velocity,
            vec![parent - 1, parent - 3],
        ),
        (Primitive::DifferentiateSin, root, value, vec![parent; 3]),
    ] {
        f.steps.push(ApplicationDraft {
            rule,
            context: f.context.clone(),
            conclusion: Statement::DerivativeOn {
                function,
                derivative,
                coordinate: "x".into(),
                domain: f.domain.clone(),
            },
            premises,
            substitutions: Vec::new(),
            certificate: Certificate::None,
        });
    }
    f.expected.statement = f.steps.last().ok_or("final step")?.conclusion.clone();
    Ok(())
}

/// ´test:integration:trig-chain-exact-base´
#[test]
fn trig_chain_exact_base() -> TestResult {
    let mut f = crate::testing::half_pi::prepared("0", "0", true, false)?;
    f.steps = vec![coordinate_domain(&mut f)?];
    guarded_drafts(&mut f)?;
    f.steps.truncate(3);
    let inner = f.steps.last_mut().ok_or("sine")?;
    inner.premises = vec![0, 1, 1];
    let theorem = f
        .cas
        .check_proof(&f.context, &f.steps, &mut default_budget()?)?;
    assert!(theorem.is_unconditional());
    Ok(())
}

fn coordinate_domain(
    f: &mut crate::testing::half_pi::Fixture,
) -> TestResult<nrz_cas::proof::ApplicationDraft> {
    use crate::testing::half_pi::term;
    use nrz_cas::domain::{AmbientDomain, RegionDraft, RegionExpr};
    use nrz_cas::proof::{
        ApplicationDraft, CaseCertificate, Certificate, RegionCertificate, Statement,
    };

    let x = term(&mut f.cas, &f.header, Operator::Free("x".into()), &[])?;
    let mut meet = |members| -> TestResult<_> {
        f.cas
            .admit(
                &[Draft::Region(RegionDraft {
                    header: Reference::Existing(f.header.clone()),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Real("x".into()),
                    expression: RegionExpr::Meet(members),
                })],
                &mut default_budget()?,
            )?
            .pop()
            .ok_or_else(|| "intersection".into())
    };
    let domain = Reference::Existing(f.domain.clone());
    let base = meet(vec![domain.clone()])?;
    let actual = meet(vec![domain, Reference::Existing(base)])?;
    let partition = RegionCertificate {
        cuts: Vec::new(),
        membership: vec![vec![true], vec![true]],
    };
    Ok(ApplicationDraft {
        rule: Primitive::CaseDomain,
        context: f.context.clone(),
        conclusion: Statement::DefinedDomain {
            function: x,
            domain: f.domain.clone(),
        },
        premises: Vec::new(),
        substitutions: Vec::new(),
        certificate: Certificate::Cases(Box::new(CaseCertificate {
            regions: vec![f.domain.clone(), actual.clone(), actual, f.domain.clone()],
            cells: vec![partition.clone(), partition],
            ..CaseCertificate::default()
        })),
    })
}

/// ´test:integration:trig-chain-equality-guard´
#[test]
fn trig_chain_equality_guard() -> TestResult {
    use nrz_cas::proof::{ApplicationDraft, Certificate, DomainContract, Statement};

    let mut f = crate::testing::requests::Fixture::new(&["x", "y"])?;
    let mut applications = chain_drafts(&mut f)?;
    let x = f.variable("x")?;
    let sine = f.term(Operator::Sine, &[x])?;
    let equality = ApplicationDraft {
        rule: Primitive::Reflexivity,
        context: f.context.clone(),
        conclusion: Statement::Equality {
            left: sine.clone(),
            right: sine,
            domain: f.domain.clone(),
            domain_contract: DomainContract::DefinedAndEqual,
        },
        premises: Vec::new(),
        substitutions: Vec::new(),
        certificate: Certificate::None,
    };
    let proof = f.cas.check_proof(
        &f.context,
        std::slice::from_ref(&equality),
        &mut default_budget()?,
    )?;
    assert_eq!(proof.judgment().residuals.len(), 1);
    closed_equality_guard()?;
    applications.insert(2, equality);
    applications.last_mut().ok_or("outer")?.premises = vec![2, 1, 1];
    let fault = f
        .cas
        .check_proof(&f.context, &applications, &mut default_budget()?)
        .err()
        .ok_or("equality used as totality")?;
    assert_eq!(fault.kind, FaultKind::Invalid(InvalidCode::Rule));
    Ok(())
}

/// A local discharge establishes equality on the narrowed domain only.
fn closed_equality_guard() -> TestResult {
    use crate::testing::trig_defined::{expected_predicate, fixture};
    use nrz_cas::proof::{
        ApplicationDraft, Certificate, ConstructorLaw, DomainContract, Statement,
    };

    let (mut f, sine) = fixture(Operator::Sine, false, false)?;
    let base = coordinate_domain(&mut f)?;
    let defined = expected_predicate(&mut f, &sine)?;
    let (frame, empty, region) = equality_frames(&mut f, &defined)?;
    let equality = |domain| Statement::Equality {
        left: sine.clone(),
        right: sine.clone(),
        domain,
        domain_contract: DomainContract::DefinedAndEqual,
    };
    let fact = Statement::PredicateFact {
        predicate: defined.clone(),
        region: region.clone(),
    };
    let parent = &f.context;
    let mut steps = Vec::new();
    let mut push = |context: &nrz_cas::Handle, rule, conclusion, premises, certificate| {
        steps.push(ApplicationDraft {
            rule,
            context: context.clone(),
            conclusion,
            premises,
            substitutions: Vec::new(),
            certificate,
        });
    };
    push(
        &frame,
        Primitive::Reflexivity,
        equality(region.clone()),
        vec![],
        Certificate::None,
    );
    push(
        parent,
        Primitive::RegionConstruct,
        Statement::Constructor {
            region: region.clone(),
            law: ConstructorLaw::Membership,
        },
        vec![],
        Certificate::None,
    );
    push(
        parent,
        Primitive::RegionConstruct,
        Statement::Subset {
            subset: region.clone(),
            superset: f.domain.clone(),
        },
        vec![],
        Certificate::None,
    );
    push(parent, base.rule, base.conclusion, vec![], base.certificate);
    push(
        parent,
        Primitive::TrigDefined,
        Statement::PredicateFact {
            region: f.domain.clone(),
            predicate: defined.clone(),
        },
        vec![3],
        Certificate::None,
    );
    push(
        &empty,
        Primitive::ContextWeaken,
        fact.clone(),
        vec![4, 2],
        Certificate::None,
    );
    push(
        parent,
        Primitive::ContextClose,
        fact,
        vec![5, 1],
        Certificate::Close { frame: empty },
    );
    push(
        parent,
        Primitive::ContextClose,
        equality(region.clone()),
        vec![0, 1, 6],
        Certificate::Close { frame },
    );
    finish_symmetry(
        &mut steps,
        parent,
        &f.domain,
        region,
        equality(f.domain.clone()),
    );
    let proof = f.cas.check_proof(parent, &steps, &mut default_budget()?)?;
    assert_eq!(proof.judgment().residuals.len(), 1);
    assert_eq!(proof.judgment().residuals[0].predicate, defined);
    Ok(())
}

fn equality_frames(
    f: &mut crate::testing::half_pi::Fixture,
    defined: &nrz_cas::Handle,
) -> TestResult<(nrz_cas::Handle, nrz_cas::Handle, nrz_cas::Handle)> {
    use nrz_cas::domain::AssumptionDraft;

    let mut local = |hypotheses| -> TestResult<_> {
        f.cas
            .admit(
                &[Draft::Context(ContextDraft::Local {
                    parent: Reference::Existing(f.context.clone()),
                    region: Reference::Existing(f.domain.clone()),
                    hypotheses,
                })],
                &mut default_budget()?,
            )?
            .pop()
            .ok_or_else(|| "local frame".into())
    };
    let frame = local(vec![AssumptionDraft {
        key: "sine-domain".into(),
        condition: Reference::Existing(defined.clone()),
    }])?;
    let empty = local(Vec::new())?;
    let region = f.cas.admissible_region(&frame, &mut default_budget()?)?;
    Ok((frame, empty, region))
}

fn finish_symmetry(
    steps: &mut Vec<nrz_cas::proof::ApplicationDraft>,
    parent: &nrz_cas::Handle,
    domain: &nrz_cas::Handle,
    region: nrz_cas::Handle,
    equality: nrz_cas::proof::Statement,
) {
    use nrz_cas::proof::{ApplicationDraft, Certificate, Statement};

    let mut push = |context: &nrz_cas::Handle, rule, conclusion, premises, certificate| {
        steps.push(ApplicationDraft {
            rule,
            context: context.clone(),
            conclusion,
            premises,
            substitutions: Vec::new(),
            certificate,
        });
    };
    let evidence = nrz_cas::proof::RegionCertificate {
        cuts: Vec::new(),
        membership: vec![vec![true], vec![true]],
    };
    push(
        parent,
        Primitive::RegionDecide,
        Statement::Subset {
            subset: domain.clone(),
            superset: region,
        },
        vec![],
        Certificate::Region(evidence),
    );
    push(
        parent,
        Primitive::ContextWeaken,
        equality.clone(),
        vec![7, 8],
        Certificate::None,
    );
    push(
        parent,
        Primitive::Symmetry,
        equality,
        vec![9],
        Certificate::None,
    );
}
