// SPDX-License-Identifier: AGPL-3.0-only
//! Prepared attempts retain complete question identity without granting selected authority.

use super::{decision_fixture::ledger, lattice_selection::prepared};
use crate::testing::declarations::TestResult;
use nrz_bindings::{DecisionError, LatticeDecisionCase, LatticeMetric};
use nrz_cas::lattice::LatticeConvention;

/// Matching evidence admits while foreign mathematical owners and changed conventions refuse.
/// ´test:integration:bindings-lattice-attempt-identity´
/// ´claim:bindings:lattice-attempt-identity´
#[test]
fn bindings_lattice_attempt_identity() -> TestResult {
    let mut source = prepared(2, LatticeConvention::Floor)?;
    let attempt = source.fixture.frame.cas.prepare_lattice_selection(
        &source.cover,
        &source.expected,
        &source.enclosure,
        &mut ledger()?,
    )?;
    source.case.validate_attempt(&attempt, &mut ledger()?)?;
    let foreign = prepared(2, LatticeConvention::Floor)?;
    let Err(fault) = foreign.case.validate_attempt(&attempt, &mut ledger()?) else {
        panic!("foreign mathematical handles must refuse at question matching");
    };
    assert!(matches!(fault, DecisionError::Case));
    let mut changed = source.case.specification().clone();
    changed.convention = LatticeConvention::Nearest;
    changed.metric = Some(LatticeMetric::EuclideanNormalized);
    let changed = LatticeDecisionCase::declare(&source.fixture.frame.cas, changed, &mut ledger()?)?;
    let Err(fault) = changed.validate_attempt(&attempt, &mut ledger()?) else {
        panic!("another convention must refuse at question matching");
    };
    assert!(matches!(fault, DecisionError::Case));
    Ok(())
}

/// An equal-valued target with different original syntax cannot inherit the prepared target identity.
/// ´test:integration:bindings-lattice-attempt-target-identity´
/// ´claim:bindings:lattice-attempt-target-identity´
#[test]
fn bindings_lattice_attempt_target_identity() -> TestResult {
    use super::lattice_fixture::{column_or_matrix, number, term};
    use crate::testing::readings::real;
    use nrz_cas::syntax::Operator;
    let mut source = prepared(2, LatticeConvention::Floor)?;
    let attempt = source.fixture.frame.cas.prepare_lattice_selection(
        &source.cover,
        &source.expected,
        &source.enclosure,
        &mut ledger()?,
    )?;
    let entries = source
        .fixture
        .frame
        .cas
        .operands(&source.fixture.target, &mut ledger()?)?;
    let zero = number(&mut source.fixture.frame, "0")?;
    let mut values = Vec::new();
    for entry in entries {
        values.push(term(
            &mut source.fixture.frame,
            Operator::Add,
            real(),
            &[entry, zero.clone()],
        )?);
    }
    let mut changed = source.case.specification().clone();
    changed.target = column_or_matrix(&mut source.fixture.frame, 2, 1, &values)?;
    assert_ne!(changed.target, source.fixture.target);
    let changed = LatticeDecisionCase::declare(&source.fixture.frame.cas, changed, &mut ledger()?)?;
    let Err(fault) = changed.validate_attempt(&attempt, &mut ledger()?) else {
        panic!("equal-valued original target substitution must refuse at question matching");
    };
    assert!(matches!(fault, DecisionError::Case));
    Ok(())
}

/// Attempt matching prepays its compared questions and preserves prior spend on refusal.
/// ´test:integration:bindings-lattice-attempt-work´
#[test]
fn bindings_lattice_attempt_work() -> TestResult {
    use nrz_bindings::{Budget, Limits};
    use nrz_cas::{FaultKind, Location, limits::BudgetKind};
    let mut source = prepared(2, LatticeConvention::Floor)?;
    let attempt = source.fixture.frame.cas.prepare_lattice_selection(
        &source.cover,
        &source.expected,
        &source.enclosure,
        &mut ledger()?,
    )?;
    let run = |limit: u64| -> TestResult<(bool, u64)> {
        let mut budget = Budget::new(Limits {
            work: limit,
            ..Limits::default()
        })?;
        budget.work(17, Location::new("prior lattice attempt"))?;
        let result = source.case.validate_attempt(&attempt, &mut budget);
        if result.is_err() {
            assert!(matches!(
                result.as_ref(),
                Err(DecisionError::Algebra(fault)) if matches!(
                    &fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, .. }
                )
            ));
        }
        Ok((result.is_ok(), budget.usage().work))
    };
    assert_eq!(run(17)?, (false, 17));
    assert_eq!(run(18)?, (false, 18));
    assert_eq!(run(65)?, (false, 18));
    assert_eq!(run(66)?, (true, 66));
    Ok(())
}

/// Observation preserves successful and refused lattice attempt receipts.
/// ´test:integration:bindings-lattice-attempt-observation´
#[test]
fn bindings_lattice_attempt_observation() -> TestResult {
    use nrz_bindings::{Budget, Limits};
    use nrz_cas::Location;
    use std::sync::{
        Arc,
        atomic::{AtomicUsize, Ordering},
    };
    struct Enabled(Arc<AtomicUsize>);
    impl tracing::Subscriber for Enabled {
        fn enabled(&self, _: &tracing::Metadata<'_>) -> bool {
            true
        }
        fn new_span(&self, _: &tracing::span::Attributes<'_>) -> tracing::span::Id {
            tracing::span::Id::from_u64(1)
        }
        fn record(&self, _: &tracing::span::Id, _: &tracing::span::Record<'_>) {}
        fn record_follows_from(&self, _: &tracing::span::Id, _: &tracing::span::Id) {}
        fn event(&self, event: &tracing::Event<'_>) {
            if event.metadata().name() == "nrz.layout" {
                self.0.fetch_add(1, Ordering::Relaxed);
            }
        }
        fn enter(&self, _: &tracing::span::Id) {}
        fn exit(&self, _: &tracing::span::Id) {}
    }
    let mut source = prepared(2, LatticeConvention::Floor)?;
    let attempt = source.fixture.frame.cas.prepare_lattice_selection(
        &source.cover,
        &source.expected,
        &source.enclosure,
        &mut ledger()?,
    )?;
    let run = || -> TestResult<[(bool, u64); 2]> {
        let mut receipts = Vec::new();
        for work in [66, 65] {
            let mut budget = Budget::new(Limits {
                work,
                ..Limits::default()
            })?;
            budget.work(17, Location::new("prior observed lattice attempt"))?;
            let result = source.case.validate_attempt(&attempt, &mut budget);
            receipts.push((result.is_ok(), budget.usage().work));
        }
        Ok(receipts.try_into().map_err(|_| "attempt receipt shape")?)
    };
    let events = Arc::new(AtomicUsize::new(0));
    let enabled = tracing::subscriber::with_default(Enabled(Arc::clone(&events)), || {
        tracing::callsite::rebuild_interest_cache();
        run()
    })?;
    assert!(events.load(Ordering::Relaxed) > 0);
    let disabled =
        tracing::subscriber::with_default(tracing::subscriber::NoSubscriber::new(), run)?;
    assert_eq!(enabled, disabled);
    assert_eq!(enabled, [(true, 66), (false, 18)]);
    Ok(())
}
