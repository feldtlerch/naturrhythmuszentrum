// SPDX-License-Identifier: AGPL-3.0-only
//! Physical-family admission preserves the complete original declaration and immutable attachment.

use super::{TestResult, family_fixture, ledger, physical, source};
use nrz_bindings::readings::algebra::Location;
use nrz_bindings::{DecisionError, DecisionExpression, IntegerDecisionCase};

/// Missing or renamed physical inputs cannot acquire an association from a valid CAS box.
/// ´test:integration:kernel-physical-family-inventory-refuses´
/// ´claim:matrix:kernel-physical-family-inventory-refuses´
#[test]
fn kernel_physical_family_inventory_refuses() -> TestResult {
    for renamed in [false, true] {
        let (source, family) = family_fixture()?;
        let owner = physical()?;
        let before = source.frame.cas.counts();
        let physical_before = owner.cas()?.counts();
        let inputs = if renamed {
            vec![("period".into(), family)]
        } else {
            Vec::new()
        };
        let mut budget = ledger()?;
        budget.work(17, Location::new("prior physical inventory"))?;
        let Err(fault) = DecisionExpression::family(
            &source.frame.cas,
            owner.clone(),
            "quotient",
            &source.context,
            inputs,
            &mut budget,
        ) else {
            panic!("incomplete original physical inventory must refuse");
        };
        assert!(matches!(fault, DecisionError::Source));
        assert_eq!(source.frame.cas.counts(), before);
        assert_eq!(owner.cas()?.counts(), physical_before);
        assert!(budget.usage().work >= 17);
    }
    Ok(())
}

/// Equal family boxes and source values do not authenticate an independently declared attachment.
/// ´test:integration:kernel-physical-family-attachment-refuses´
/// ´claim:matrix:kernel-physical-family-attachment-refuses´
#[test]
fn kernel_physical_family_attachment_refuses() -> TestResult {
    let (association, source) = source(&mut ledger()?)?;
    let original = association.case();
    let other = IntegerDecisionCase::declare_family(
        &source.frame.cas,
        original.source().clone(),
        original.specification().clone(),
        &mut ledger()?,
    )?;
    let before = source.frame.cas.counts();
    let mut budget = ledger()?;
    budget.work(17, Location::new("prior physical attachment"))?;
    let Err(fault) = other.validate_attachment(&original.attachment(), &mut budget) else {
        panic!("another family declaration must refuse the original attachment");
    };
    assert!(matches!(fault, DecisionError::Attachment));
    assert_eq!(source.frame.cas.counts(), before);
    assert!(budget.usage().work >= 17);
    Ok(())
}

/// A different original operand cannot inherit the same physical source-box declaration.
/// ´test:integration:kernel-physical-family-target-refuses´
/// ´claim:matrix:kernel-physical-family-target-refuses´
#[test]
fn kernel_physical_family_target_refuses() -> TestResult {
    let (association, source) = source(&mut ledger()?)?;
    let original = association.case();
    let mut specification = original.specification().clone();
    specification.target = original.source().input_families()[0].1.source.clone();
    let before = source.frame.cas.counts();
    let mut budget = ledger()?;
    budget.work(17, Location::new("prior physical target"))?;
    let Err(fault) = IntegerDecisionCase::declare_family(
        &source.frame.cas,
        original.source().clone(),
        specification,
        &mut budget,
    ) else {
        panic!("a different original quotient must refuse");
    };
    assert!(matches!(fault, DecisionError::Target));
    assert_eq!(source.frame.cas.counts(), before);
    assert!(budget.usage().work >= 17);
    Ok(())
}

/// Family admission checks the outer vertex ceiling after entry and before its remainder.
/// ´test:integration:kernel-physical-family-ceiling-precedence´
#[test]
fn kernel_physical_family_ceiling_precedence() -> TestResult {
    use nrz_bindings::readings::algebra::{FaultKind, limits::BudgetKind};
    use nrz_bindings::{Budget, Limits};
    let (source, family) = family_fixture()?;
    let owner = physical()?;
    for (work, vertices, kind, spent) in [
        (17, 0, BudgetKind::Work, 17),
        (18, 0, BudgetKind::Vertices, 18),
        (18, Limits::default().vertices, BudgetKind::Work, 18),
    ] {
        let mut budget = Budget::new(Limits {
            work,
            vertices,
            ..Limits::default()
        })?;
        budget.work(17, Location::new("prior family ceiling"))?;
        let result = DecisionExpression::family(
            &source.frame.cas,
            owner.clone(),
            "quotient",
            &source.context,
            vec![("duration".into(), family.clone())],
            &mut budget,
        );
        assert!(matches!(
            result,
            Err(DecisionError::Algebra(fault)) if matches!(
                fault.kind, FaultKind::Exhausted { budget, .. } if budget == kind
            )
        ));
        assert_eq!(budget.usage().work, spent);
    }
    Ok(())
}

/// Family admission mirrors actual inspection without changing success or refusal receipts.
/// ´test:integration:kernel-physical-family-observation-equivalence´
#[test]
fn kernel_physical_family_observation_equivalence() -> TestResult {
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
    let run = |grow: bool| -> TestResult<[(bool, u64); 3]> {
        let (mut source, family) = family_fixture()?;
        if grow {
            use nrz_bindings::readings::algebra::domain::HeaderDraft;
            use nrz_bindings::readings::algebra::syntax::{
                AtomicSort, Declaration, Draft, Environment, Field, Sort,
            };
            source.frame.cas.admit(
                &[Draft::Header(HeaderDraft::Core(Environment {
                    declarations: vec![Declaration {
                        key: "unrelated-family-control".into(),
                        display_name: "unrelated family control".into(),
                        sort: Sort::Value(AtomicSort::Scalar(Field::Real)),
                    }],
                    ..Environment::default()
                }))],
                &mut ledger()?,
            )?;
        }
        let owner = physical()?;
        let attempt = |work, vertices| -> TestResult<(bool, u64)> {
            let mut budget = nrz_bindings::Budget::new(nrz_bindings::Limits {
                work,
                vertices,
                ..nrz_bindings::Limits::default()
            })?;
            budget.work(17, Location::new("prior observed family"))?;
            let result = DecisionExpression::family(
                &source.frame.cas,
                owner.clone(),
                "quotient",
                &source.context,
                vec![("duration".into(), family.clone())],
                &mut budget,
            );
            Ok((result.is_ok(), budget.usage().work))
        };
        Ok([
            attempt(
                nrz_bindings::Limits::default().work,
                nrz_bindings::Limits::default().vertices,
            )?,
            attempt(18, nrz_bindings::Limits::default().vertices)?,
            attempt(18, 0)?,
        ])
    };
    let events = Arc::new(AtomicUsize::new(0));
    let enabled = tracing::subscriber::with_default(Enabled(Arc::clone(&events)), || {
        tracing::callsite::rebuild_interest_cache();
        run(false)
    })?;
    assert!(events.load(Ordering::Relaxed) > 0);
    let grown = tracing::subscriber::with_default(Enabled(Arc::clone(&events)), || run(true))?;
    let disabled =
        tracing::subscriber::with_default(tracing::subscriber::NoSubscriber::new(), || run(false))?;
    assert_eq!(enabled, disabled);
    assert_eq!(enabled, grown);
    assert!(enabled[0].0);
    assert_eq!(enabled[1], (false, 18));
    assert_eq!(enabled[2], (false, 18));
    Ok(())
}
