// SPDX-License-Identifier: AGPL-3.0-only
//! Closed trigonometric selection requires the checked physical operand and explicit identity.

use std::rc::Rc;

use crate::testing::declarations::{TestResult, input};
use nrz_bindings::{
    CheckedDeclarations, CheckedExpression, CheckedTrigLowering, Context, Descriptor,
    ExponentPolicy, Failure, FunctionSignature, Kind, Measure, Registry, Role, TrigApplication,
    TrigBuiltin, TrigLoweringError,
};
use nrz_cas::limits::{Budget, BudgetKind, Limits};
use nrz_cas::syntax::{
    AtomicSort, Declaration as Mathematical, Environment, Field, Operator, Sort,
};
use nrz_cas::{Fault, FaultKind};

fn budget() -> TestResult<Budget> {
    Ok(Budget::new(Limits::default())?)
}

fn angle() -> TestResult<Descriptor> {
    Ok(Descriptor::new(
        Kind::Angle,
        Measure::coherent(),
        Role::Difference,
    )?)
}

fn fixture() -> TestResult<(
    Rc<CheckedDeclarations>,
    Rc<CheckedExpression>,
    Rc<CheckedExpression>,
)> {
    let mut context = Context::with_real_symbols(
        Registry::new(ExponentPolicy::Rational),
        Limits::default(),
        &["angle", "ratio"],
    )?;
    input(&mut context, "angle", &angle()?)?;
    input(&mut context, "ratio", &Descriptor::ratio())?;
    let angle = Rc::new(context.check(&context.parse("trig:angle", "angle")?)?);
    let ratio = Rc::new(context.check(&context.parse("trig:ratio", "ratio")?)?);
    Ok((Rc::new(context.freeze()?), angle, ratio))
}

/// Each built-in selects its own CAS operator and fixed physical result kind.
/// ´test:integration:trig-lowering-closed-selector-kinds´
#[test]
fn trig_lowering_closed_selector_kinds() -> TestResult {
    let (owner, angle_operand, ratio) = fixture()?;
    for (builtin, source, expected, descriptor) in [
        (
            TrigBuiltin::Sine,
            &angle_operand,
            Operator::Sine,
            Descriptor::ratio(),
        ),
        (
            TrigBuiltin::Cosine,
            &angle_operand,
            Operator::Cosine,
            Descriptor::ratio(),
        ),
        (
            TrigBuiltin::Arctangent,
            &ratio,
            Operator::Arctangent,
            angle()?,
        ),
    ] {
        let lowered = CheckedTrigLowering::new(
            &owner,
            TrigApplication::builtin(builtin, source),
            &mut budget()?,
        )?;
        assert_eq!(lowered.builtin(), builtin);
        assert_eq!(lowered.result_descriptor(), &descriptor);
        assert_eq!(lowered.original().root, source.original().root);
        assert_eq!(
            owner.cas()?.expression(lowered.node(), &mut budget()?)?.0,
            &expected
        );
        lowered.check_expected(&owner, builtin, source, &descriptor, &mut budget()?)?;
    }
    Ok(())
}

/// Unrelated checked graph growth leaves the lowering price unchanged.
/// ´test:integration:trig-lowering-unrelated-graph-growth´
#[test]
fn trig_lowering_unrelated_graph_growth() -> TestResult {
    let measure = |grow| -> Result<u64, Box<dyn std::error::Error>> {
        let mut context = Context::with_real_symbols(
            Registry::new(ExponentPolicy::Rational),
            Limits::default(),
            &["angle", "ratio", "unused"],
        )?;
        input(&mut context, "angle", &angle()?)?;
        input(&mut context, "ratio", &Descriptor::ratio())?;
        if grow {
            input(&mut context, "unused", &Descriptor::ratio())?;
            context.check(&context.parse("trig:unused", "unused")?)?;
        }
        let operand = Rc::new(context.check(&context.parse("trig:angle", "angle")?)?);
        let owner = Rc::new(context.freeze()?);
        let mut ledger = budget()?;
        CheckedTrigLowering::new(
            &owner,
            TrigApplication::builtin(TrigBuiltin::Sine, &operand),
            &mut ledger,
        )?;
        Ok(ledger.usage().work)
    };
    assert_eq!(measure(false)?, measure(true)?);
    Ok(())
}

/// Observation keeps admitted and refused Work unchanged.
/// ´test:integration:trig-lowering-observation-equivalence´
#[test]
fn trig_lowering_observation_equivalence() -> TestResult {
    use std::sync::Arc;
    use std::sync::atomic::{AtomicUsize, Ordering};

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
    let run = || -> Result<[u64; 2], Box<dyn std::error::Error>> {
        let (owner, angle, _) = fixture()?;
        let mut accepted = budget()?;
        let lowered = CheckedTrigLowering::new(
            &owner,
            TrigApplication::builtin(TrigBuiltin::Sine, &angle),
            &mut accepted,
        )?;
        let mut refused = Budget::new(Limits {
            work: 1,
            ..Limits::default()
        })?;
        assert!(
            lowered
                .check_expected(
                    &owner,
                    TrigBuiltin::Sine,
                    &angle,
                    &Descriptor::ratio(),
                    &mut refused,
                )
                .is_err()
        );
        Ok([accepted.usage().work, refused.usage().work])
    };
    let events = Arc::new(AtomicUsize::new(0));
    let observed = tracing::subscriber::with_default(Enabled(Arc::clone(&events)), || {
        tracing::callsite::rebuild_interest_cache();
        run()
    })?;
    let silent = tracing::subscriber::with_default(tracing::subscriber::NoSubscriber::new(), run)?;
    assert_eq!(observed, silent);
    assert!(events.load(Ordering::Relaxed) > 0);
    Ok(())
}

/// Constructor and comparison keep exact caller Work across a prior spend.
/// ´test:integration:trig-lowering-request-work-boundaries´
#[test]
fn trig_lowering_request_work_boundaries() -> TestResult {
    let (owner, angle, _) = fixture()?;
    let construct = |budget: &mut Budget| {
        CheckedTrigLowering::new(
            &owner,
            TrigApplication::builtin(TrigBuiltin::Sine, &angle),
            budget,
        )
    };
    let mut measured = budget()?;
    let lowered = construct(&mut measured)?;
    let exact = measured.usage().work;
    for short in [0, 1] {
        let mut bounded = Budget::new(Limits {
            work: 17 + exact - short,
            ..Limits::default()
        })?;
        bounded.work(17, nrz_cas::Location::new("trig prior spend"))?;
        let (fresh_owner, fresh_angle, _) = fixture()?;
        let result = CheckedTrigLowering::new(
            &fresh_owner,
            TrigApplication::builtin(TrigBuiltin::Sine, &fresh_angle),
            &mut bounded,
        );
        assert_eq!(result.is_ok(), short == 0);
        if short == 0 {
            assert_eq!(bounded.usage().work, 17 + exact);
        }
    }
    for (limit, spent) in [(0, 0), (1, 1), (59, 1), (60, 60)] {
        let mut bounded = Budget::new(Limits {
            work: limit,
            ..Limits::default()
        })?;
        let (fresh_owner, fresh_angle, _) = fixture()?;
        assert!(
            CheckedTrigLowering::new(
                &fresh_owner,
                TrigApplication::builtin(TrigBuiltin::Sine, &fresh_angle),
                &mut bounded,
            )
            .is_err()
        );
        assert_eq!(bounded.usage().work, spent);
    }
    for (work, kind) in [(1, BudgetKind::Work), (u64::MAX, BudgetKind::OutputBytes)] {
        let (fresh_owner, fresh_angle, _) = fixture()?;
        let mut bounded = Budget::new(Limits {
            work,
            output_bytes: 0,
            ..Limits::default()
        })?;
        let result = CheckedTrigLowering::new(
            &fresh_owner,
            TrigApplication::builtin(TrigBuiltin::Sine, &fresh_angle),
            &mut bounded,
        );
        assert!(matches!(
            result,
            Err(TrigLoweringError::Algebra(Fault {
                kind: FaultKind::Exhausted { budget, .. },
                ..
            })) if budget == kind
        ));
    }
    let compare = |budget: &mut Budget| {
        lowered.check_expected(
            &owner,
            TrigBuiltin::Sine,
            &angle,
            &Descriptor::ratio(),
            budget,
        )
    };
    let mut measured = budget()?;
    compare(&mut measured)?;
    let exact = measured.usage().work;
    for short in [0, 1] {
        let mut bounded = Budget::new(Limits {
            work: exact - short,
            ..Limits::default()
        })?;
        assert_eq!(compare(&mut bounded).is_ok(), short == 0);
        if short == 0 {
            assert_eq!(bounded.usage().work, exact);
        }
    }
    Ok(())
}

/// Same-sort angle and ratio substitutions refuse without changing either accepted twin.
/// ´test:integration:trig-lowering-kind-refusals´
#[test]
fn trig_lowering_kind_refusals() -> TestResult {
    let (owner, angle, ratio) = fixture()?;
    for (builtin, wrong) in [
        (TrigBuiltin::Sine, &ratio),
        (TrigBuiltin::Cosine, &ratio),
        (TrigBuiltin::Arctangent, &angle),
    ] {
        assert!(matches!(
            CheckedTrigLowering::new(
                &owner,
                TrigApplication::builtin(builtin, wrong),
                &mut budget()?
            ),
            Err(TrigLoweringError::KindMismatch)
        ));
    }
    CheckedTrigLowering::new(
        &owner,
        TrigApplication::builtin(TrigBuiltin::Sine, &angle),
        &mut budget()?,
    )?;
    CheckedTrigLowering::new(
        &owner,
        TrigApplication::builtin(TrigBuiltin::Arctangent, &ratio),
        &mut budget()?,
    )?;
    Ok(())
}

/// A different original cannot reuse the seal; entry Work remains spent on refusal.
/// ´test:integration:trig-lowering-original-and-work-refusals´
#[test]
fn trig_lowering_original_and_work_refusals() -> TestResult {
    let (owner, angle, ratio) = fixture()?;
    let lowered = CheckedTrigLowering::new(
        &owner,
        TrigApplication::builtin(TrigBuiltin::Cosine, &angle),
        &mut budget()?,
    )?;
    assert!(matches!(
        lowered.check_expected(
            &owner,
            TrigBuiltin::Cosine,
            &ratio,
            &Descriptor::ratio(),
            &mut budget()?
        ),
        Err(TrigLoweringError::SourceMismatch)
    ));
    // Reauthentication retains no output, so its Work tariff applies without a storage check.
    let mut no_output = Budget::new(Limits {
        output_bytes: 0,
        ..Limits::default()
    })?;
    lowered.check_expected(
        &owner,
        TrigBuiltin::Cosine,
        &angle,
        &Descriptor::ratio(),
        &mut no_output,
    )?;
    assert!(no_output.usage().work > 0);
    let (foreign, _, _) = fixture()?;
    assert!(matches!(
        lowered.check_expected(
            &foreign,
            TrigBuiltin::Cosine,
            &angle,
            &Descriptor::ratio(),
            &mut budget()?
        ),
        Err(TrigLoweringError::Snapshot(_))
    ));
    let mut one_work = Budget::new(Limits {
        work: 1,
        ..Limits::default()
    })?;
    assert!(matches!(
        CheckedTrigLowering::new(
            &owner,
            TrigApplication::builtin(TrigBuiltin::Sine, &angle),
            &mut one_work
        ),
        Err(TrigLoweringError::Algebra(Fault {
            kind: FaultKind::Exhausted {
                budget: BudgetKind::Work,
                ..
            },
            ..
        }))
    ));
    assert_eq!(one_work.usage().work, 1);
    Ok(())
}

/// Equal syntax and coordinates from two original occurrences cannot exchange seals.
/// ´test:integration:trig-lowering-distinct-original-occurrences´
#[test]
fn trig_lowering_distinct_original_occurrences() -> TestResult {
    let mut context = Context::with_real_symbols(
        Registry::new(ExponentPolicy::Rational),
        Limits::default(),
        &["angle"],
    )?;
    input(&mut context, "angle", &angle()?)?;
    let first = Rc::new(context.check(&context.parse("trig:first", "angle")?)?);
    let second = context.check(&context.parse("trig:second", "angle")?)?;
    assert_eq!(first.original().syntax, second.original().syntax);
    assert_ne!(first.original().root, second.original().root);
    let owner = Rc::new(context.freeze()?);
    let lowered = CheckedTrigLowering::new(
        &owner,
        TrigApplication::builtin(TrigBuiltin::Sine, &first),
        &mut budget()?,
    )?;
    assert!(matches!(
        lowered.check_expected(
            &owner,
            TrigBuiltin::Sine,
            &second,
            &Descriptor::ratio(),
            &mut budget()?
        ),
        Err(TrigLoweringError::SourceMismatch)
    ));
    Ok(())
}

/// Textual `sin(angle)` resolves to the same-spelling CAS Call, which stays opaque;
/// the reserved name remains unavailable for a user declaration.
/// ´test:integration:trig-lowering-opaque-call-refusals´
#[test]
fn trig_lowering_opaque_call_refusals() -> TestResult {
    let environment = Environment {
        declarations: vec![
            Mathematical {
                key: "angle".into(),
                display_name: "angle".into(),
                sort: Sort::Value(AtomicSort::Scalar(Field::Real)),
            },
            Mathematical {
                key: "project".into(),
                display_name: "project".into(),
                sort: Sort::Function {
                    inputs: vec![AtomicSort::Scalar(Field::Real)],
                    output: AtomicSort::Scalar(Field::Real),
                },
            },
        ],
        ..Environment::default()
    };
    let mut context = Context::new(
        Registry::new(ExponentPolicy::Rational),
        Limits::default(),
        environment,
    )?;
    input(&mut context, "angle", &angle()?)?;
    let signature = FunctionSignature {
        parameters: vec![angle()?],
        result: Descriptor::ratio(),
    };
    assert_eq!(
        context
            .declare_function("sin".into(), signature.clone())
            .err()
            .ok_or("reserved name admitted")?
            .failure,
        Failure::Duplicate("sin".into())
    );
    context.declare_function("project".into(), signature)?;
    let same_spelling = context.check(&context.parse("trig:sin", "sin(angle)")?)?;
    let other_name = context.check(&context.parse("trig:project", "project(angle)")?)?;
    let non_call = context.check(&context.parse("trig:angle", "angle")?)?;
    let owner = context.freeze()?;
    for (checked, name) in [(&same_spelling, "sin"), (&other_name, "project")] {
        assert_eq!(
            owner
                .cas()?
                .expression(&checked.original().syntax, &mut budget()?)?
                .0,
            &Operator::Call(name.into())
        );
        assert!(matches!(
            CheckedTrigLowering::from_opaque_call(&owner, checked, &mut budget()?),
            Err(TrigLoweringError::UntrustedCall { original })
                if original == checked.original().root
        ));
        for (limit, spent) in [(0, 0), (1, 1), (3, 1), (4, 4)] {
            let mut bounded = Budget::new(Limits {
                work: limit,
                ..Limits::default()
            })?;
            let result = CheckedTrigLowering::from_opaque_call(&owner, checked, &mut bounded);
            assert_eq!(bounded.usage().work, spent);
            assert_eq!(
                matches!(result, Err(TrigLoweringError::UntrustedCall { .. })),
                limit == 4
            );
        }
    }
    assert!(matches!(
        CheckedTrigLowering::from_opaque_call(&owner, &non_call, &mut budget()?),
        Err(TrigLoweringError::UnsupportedOperandShape)
    ));
    let mut bounded = Budget::new(Limits {
        work: 4,
        ..Limits::default()
    })?;
    assert!(CheckedTrigLowering::from_opaque_call(&owner, &non_call, &mut bounded).is_err());
    assert_eq!(bounded.usage().work, 4);
    Ok(())
}
