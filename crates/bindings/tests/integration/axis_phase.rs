// SPDX-License-Identifier: AGPL-3.0-only
//! Original LC sign questions retain exact phase branches, proof assumptions and explicit absence.

#[path = "axis_phase/costs.rs"]
mod costs;
#[path = "../../src/testing/axis_phase.rs"]
mod fixture;
use fixture::{TestResult, enclosure, fixture, ledger};
use nrz_bindings::{
    AxisPhaseOutcome, DecisionError, Kind, Role,
    readings::algebra::proof::{HypothesisKind, Statement},
};

/// Independent original LC references select exact axes or undefined phase, never a default zero.
/// ´test:integration:bindings-lc-axis-phase-outcomes´
#[test]
fn bindings_lc_axis_phase_outcomes() -> TestResult {
    for (frequency, lower, upper, expected) in [
        (1000, "-301/4", "-299/4", AxisPhaseOutcome::Negative),
        (2000, "0", "0", AxisPhaseOutcome::Undefined),
        (4000, "299/4", "301/4", AxisPhaseOutcome::Positive),
        (2000, "-1/4", "1/4", AxisPhaseOutcome::Undecided),
        (1000, "-100", "1", AxisPhaseOutcome::Undecided),
        (4000, "-1", "100", AxisPhaseOutcome::Undecided),
    ] {
        let source = fixture(frequency)?;
        let result = source
            .case
            .attempts(1)
            .attempt(&enclosure(&source, lower, upper)?, &mut ledger()?)?;
        assert_eq!(result.outcome(), expected);
        assert_eq!(result.case().angle().kind(), &Kind::Angle);
        assert_eq!(result.case().angle().role(), Role::Difference);
        if matches!(
            expected,
            AxisPhaseOutcome::Negative | AxisPhaseOutcome::Positive
        ) {
            assert_eq!(
                result.phase(),
                Some(&source.case.phases()[usize::from(expected == AxisPhaseOutcome::Positive)])
            );
            exact_phase(&source, &result, expected == AxisPhaseOutcome::Positive)?;
            let reciprocal = result.reciprocal().ok_or("original reciprocal discharge")?;
            assert!(reciprocal.is_discharged());
            assert!(!reciprocal.is_unconditional());
            assert_eq!(reciprocal.hypotheses().len(), 2);
            let Statement::Equality { left, right, .. } = &reciprocal.judgment().statement else {
                return Err("reciprocal equality".into());
            };
            assert_eq!(left, source.case.reciprocal());
            assert_eq!(right, source.case.reciprocal());
            let cas = source.graph.lock().map_err(|_| "graph poisoned")?;
            let citations = cas.proof_citations(reciprocal.proof(), &mut ledger()?)?;
            drop(cas);
            let discharge = citations.last().ok_or("discharge")?;
            let original = citations
                .iter()
                .find(|citation| citation.proof == discharge.premises[0].proof)
                .ok_or("original")?;
            assert_eq!(original.residuals, [HypothesisKind::NonZero]);
            assert_eq!(discharge.residuals, [] as [HypothesisKind; 0]);
        } else {
            assert!(result.phase().is_none());
            assert!(result.reciprocal().is_none());
        }
        assert_eq!(
            result.membership().is_some(),
            expected != AxisPhaseOutcome::Undecided
        );
    }
    Ok(())
}

/// Refinements share their finite allowance, original target and consumed Work.
/// ´test:integration:bindings-lc-axis-phase-attempt-limits´
#[test]
fn bindings_lc_axis_phase_attempt_limits() -> TestResult {
    let source = fixture(1000)?;
    for maximum in [1, 2] {
        let mut attempts = source.case.attempts(maximum);
        let mut budget = ledger()?;
        let first = attempts.attempt(&enclosure(&source, "-100", "1")?, &mut budget)?;
        assert_eq!(first.outcome(), AxisPhaseOutcome::Undecided);
        let consumed = budget.usage().work;
        let second = attempts.attempt(&enclosure(&source, "-301/4", "-299/4")?, &mut budget);
        assert_eq!(second.is_ok(), maximum == 2);
        if maximum == 1 {
            assert!(matches!(second, Err(DecisionError::Attempts)));
        }
        assert!(budget.usage().work > consumed);
        assert_eq!(attempts.used(), maximum);
    }
    Ok(())
}

/// Invalid origins and changed targets consume attempts without providing any selected evidence.
/// ´test:integration:bindings-lc-axis-phase-original-refusals´
#[test]
fn bindings_lc_axis_phase_original_refusals() -> TestResult {
    let source = fixture(1000)?;
    let other = fixture(4000)?;
    let mut attempts = source.case.attempts(2);
    let mut changed = enclosure(&source, "-301/4", "-299/4")?;
    changed.target = other.case.specification().target.clone();
    assert!(attempts.attempt(&changed, &mut ledger()?).is_err());
    let mut false_origin = enclosure(&source, "-301/4", "-299/4")?;
    false_origin.origin = nrz_bindings::readings::algebra::decision::EnclosureOrigin::Unverified;
    assert!(attempts.attempt(&false_origin, &mut ledger()?).is_err());
    assert_eq!(attempts.used(), 2);
    assert!(matches!(
        attempts.attempt(&enclosure(&source, "-301/4", "-299/4")?, &mut ledger()?),
        Err(DecisionError::Attempts)
    ));
    Ok(())
}

/// A poisoned declaration graph refuses before any local Work is spent.
/// ´test:integration:bindings-axis-declaration-poison-precedes-work´
#[test]
fn declaration_poison_precedes_work() -> TestResult {
    let source = fixture(1000)?;
    let graph = std::sync::Arc::clone(&source.graph);
    let poisoned = std::sync::Arc::clone(&graph);
    assert!(
        std::thread::spawn(move || {
            if let Ok(_guard) = poisoned.lock() {
                panic!("poison declaration graph");
            }
        })
        .join()
        .is_err()
    );
    let mut budget = ledger()?;
    let result = nrz_bindings::AxisPhaseCase::declare(
        graph,
        source.case.source().clone(),
        source.case.specification().clone(),
        &mut budget,
    );
    assert!(matches!(result, Err(DecisionError::GraphPoisoned)));
    assert_eq!(budget.usage().work, 0);
    Ok(())
}

/// Authentication and attempts retain their Work after unrelated graph growth.
/// ´test:integration:bindings-axis-authentication-work-boundary´
#[test]
fn authentication_work_boundary() -> TestResult {
    use nrz_bindings::readings::algebra::{
        FaultKind, Location,
        domain::HeaderDraft,
        limits::BudgetKind,
        syntax::{AtomicSort, Declaration as Symbol, Draft, Environment, Field, Sort},
    };
    use nrz_bindings::{Budget, Limits};
    for grow in [false, true] {
        let source = fixture(2000)?;
        if grow {
            let mut cas = source.graph.lock().map_err(|_| "graph poisoned")?;
            cas.admit(
                &[Draft::Header(HeaderDraft::Core(Environment {
                    declarations: vec![Symbol {
                        key: "unrelated-axis-control".into(),
                        display_name: "unrelated axis control".into(),
                        sort: Sort::Value(AtomicSort::Scalar(Field::Real)),
                    }],
                    ..Environment::default()
                }))],
                &mut ledger()?,
            )?;
        }
        let mut attempts = source.case.attempts(1);
        let mut attempt = ledger()?;
        attempts.attempt(&enclosure(&source, "-1/4", "1/4")?, &mut attempt)?;
        assert_eq!(attempt.usage().work, 50_488);
        for short in [0, 1] {
            let mut budget = Budget::new(Limits {
                work: 20 - short,
                ..Limits::default()
            })?;
            budget.work(17, Location::new("axis authentication prior caller"))?;
            let result = source.case.authenticate(source.case.symbols(), &mut budget);
            assert_eq!(result.is_ok(), short == 0);
            if short == 0 {
                assert_eq!(budget.usage().work, 20);
            } else {
                assert_eq!(budget.usage().work, 17);
                assert!(matches!(
                    result,
                    Err(DecisionError::Algebra(fault))
                        if matches!(fault.kind, FaultKind::Exhausted {
                            budget: BudgetKind::Work,
                            ..
                        })
                ));
            }
        }
    }
    Ok(())
}

/// Entry refusal preserves caller spend and the attempt counter.
/// ´test:integration:bindings-axis-entry-refusal-prefixes´
#[test]
fn axis_entry_refusal_prefixes() -> TestResult {
    use nrz_bindings::{Budget, Limits};
    let source = fixture(1000)?;
    for (limit, expected_used) in [(0, 0), (1, 1)] {
        let mut budget = Budget::new(Limits {
            work: limit,
            ..Limits::default()
        })?;
        let mut attempts = source.case.attempts(1);
        assert!(
            attempts
                .attempt(&enclosure(&source, "-301/4", "-299/4")?, &mut budget)
                .is_err()
        );
        assert_eq!(budget.usage().work, limit);
        assert_eq!(attempts.used(), expected_used);
    }
    for limit in [6, 7] {
        let mut budget = Budget::new(Limits {
            work: limit,
            ..Limits::default()
        })?;
        assert!(
            nrz_bindings::AxisPhaseCase::declare(
                std::sync::Arc::clone(&source.graph),
                source.case.source().clone(),
                source.case.specification().clone(),
                &mut budget,
            )
            .is_err()
        );
        assert_eq!(budget.usage().work, if limit == 6 { 0 } else { 7 });
    }
    Ok(())
}

/// Independent constant construction checks the exact selected expression, not only its handle.
fn exact_phase(
    source: &fixture::Fixture,
    result: &nrz_bindings::AxisPhaseAttempt,
    positive: bool,
) -> TestResult {
    use nrz_bindings::readings::algebra::{ExactConstant, Rational, syntax::Constant};
    let mut budget = ledger()?;
    let graph = source.graph.lock().map_err(|_| "graph poisoned")?;
    let actual =
        ExactConstant::from_expression(&graph, result.phase().ok_or("exact phase")?, &mut budget)?;
    drop(graph);
    let pi = ExactConstant::named(Constant::Pi, &mut budget)?;
    let two = Rational::from_ratio(2, 1, &mut budget)?;
    let expected = pi.div(&ExactConstant::from(two), &mut budget)?;
    let expected = if positive {
        expected
    } else {
        expected.negated(&mut budget)?
    };
    assert_eq!(actual, expected);
    Ok(())
}
