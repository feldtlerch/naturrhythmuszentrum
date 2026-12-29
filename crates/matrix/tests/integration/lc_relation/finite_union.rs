// SPDX-License-Identifier: AGPL-3.0-only
//! Checked finite original leaves retain separate numerical future images.

use super::support::{TestResult, input, number, pi_certificate};
use crate::kernel_oracle::Rational as Oracle;
use nrz_bindings::readings::algebra::{
    FaultKind, Location, Rational, enclosure::lc_affine_fibre::PiAffine, limits::BudgetKind,
};
use nrz_bindings::{
    Budget, LcJointBridgeDirection, LcJointFiniteUnion, LcJointFiniteUnionBranch,
    LcJointFiniteUnionRequest, LcJointOriginal, LcJointOriginalRequest, LcJointOriginalSource,
    LcJointUnionBranchRequest, LcQuantity as Q, LcRelation, LcSampleTimes, Limits,
};
use nrz_matrix::{LcFiniteUnionAssurance, LcJointFiniteUnionProjection, LcProjectionError};
use nrz_scalar::{ArithmeticContext, LiteralLimits, Scalar};

const DOMAINS: [[i64; 2]; 2] = [[0, 0], [0, 1]];
const TURNS: [[i64; 2]; 2] = [[0, 0], [0, 1]];
const SELECTED: [i64; 2] = [0, 0];
const VERSIONS: [u64; 6] = [1, 2, 3, 4, 5, 6];

fn ledger() -> TestResult<Budget> {
    Ok(Budget::new(Limits {
        work: 100_000_000,
        ..Limits::blind_cubic()
    })?)
}

fn source() -> TestResult<LcSampleTimes> {
    let first_observation = 0;
    let second_observation = 1;
    let rows = vec![
        input(Q::Rate, ["1", "1"])?,
        input(Q::InitialPhase, ["0", "6"])?,
        input(Q::Time(first_observation), ["1", "1"])?,
        input(Q::Time(second_observation), ["1", "1"])?,
        input(Q::Phase(first_observation), ["1", "7"])?,
        input(Q::Phase(second_observation), ["-2", "2"])?,
    ];
    let relation = LcRelation::new("union epoch".into(), 2, rows, &mut ledger()?)?;
    Ok(LcSampleTimes::new(
        relation,
        vec![Rational::one(), Rational::one()],
        &mut ledger()?,
    )?)
}

fn request(source: &LcSampleTimes) -> TestResult<LcJointOriginalRequest<'_>> {
    Ok(LcJointOriginalRequest {
        source: LcJointOriginalSource::Plain(source),
        turns: &SELECTED,
        turn_domains: &DOMAINS,
        source_versions: &VERSIONS,
        pi: pi_certificate()?,
        reference: number("2")?,
        complete: true,
        deterministic: true,
    })
}

fn fixture(lifted: bool) -> TestResult<(LcJointOriginal, LcJointFiniteUnion)> {
    let source = source()?;
    let mut original = LcJointOriginal::new(request(&source)?, &mut ledger()?)?;
    let mut prepared = Vec::new();
    let mut forward = Vec::new();
    let mut lifting = Vec::new();
    for turns in &TURNS {
        let current = request(&source)?;
        let selection = LcJointUnionBranchRequest {
            original: &current,
            selected_turns: turns,
            direction: LcJointBridgeDirection::Forward,
        };
        let item = original.prepare_union_branch_bridge(&selection, &mut ledger()?)?;
        let proof = original.prove_union_branch_bridge(&item, &selection, &mut ledger()?)?;
        if lifted {
            let reverse = LcJointUnionBranchRequest {
                original: &current,
                selected_turns: turns,
                direction: LcJointBridgeDirection::Lifting,
            };
            let reverse_item = original.prepare_union_branch_bridge(&reverse, &mut ledger()?)?;
            lifting.push(Some(original.prove_union_branch_bridge(
                &reverse_item,
                &reverse,
                &mut ledger()?,
            )?));
        } else {
            lifting.push(None);
        }
        prepared.push(item);
        forward.push(proof);
    }
    let entries: Vec<_> = TURNS
        .iter()
        .zip(&prepared)
        .zip(&forward)
        .zip(&lifting)
        .map(
            |(((turns, prepared), forward), lifting)| LcJointFiniteUnionBranch {
                turns,
                prepared,
                forward,
                lifting: lifting.as_ref(),
            },
        )
        .collect();
    let current = request(&source)?;
    assert!(
        original
            .construct_finite_union(
                &LcJointFiniteUnionRequest {
                    original: &current,
                    branches: &entries[..1],
                },
                &mut ledger()?,
            )
            .is_err()
    );
    let mut changed_root = request(&source)?;
    changed_root.reference = number("3")?;
    assert!(
        original
            .construct_finite_union(
                &LcJointFiniteUnionRequest {
                    original: &changed_root,
                    branches: &entries,
                },
                &mut ledger()?,
            )
            .is_err()
    );
    let union = original.construct_finite_union(
        &LcJointFiniteUnionRequest {
            original: &current,
            branches: &entries,
        },
        &mut ledger()?,
    )?;
    Ok((original, union))
}

fn pi<P: Scalar + 'static>(context: &ArithmeticContext) -> TestResult<nrz_matrix::PiConstant<P>> {
    super::super::pi_conversion::pi::<P>(context, &mut ledger()?)
}

fn oracle(value: &PiAffine, pi: Oracle) -> TestResult<Oracle> {
    let (a, b) = value
        .base
        .small_ratio(&mut ledger()?)?
        .ok_or("small base")?;
    let (c, d) = value
        .pi
        .small_ratio(&mut ledger()?)?
        .ok_or("small coefficient")?;
    Oracle::new(i128::from(a), i128::from(b))?
        .add(Oracle::new(i128::from(c), i128::from(d))?.multiply(pi)?)
}

fn check_format<P: Scalar + 'static>() -> TestResult {
    let (original, union) = fixture(false)?;
    let context = ArithmeticContext::new()?;
    let projection = LcJointFiniteUnionProjection::new(
        &original,
        union,
        pi::<P>(&context)?,
        LiteralLimits::default(),
        &context,
        &mut ledger()?,
    )?;
    assert_eq!(projection.branches().len(), 2);
    assert!(matches!(
        projection.branch_at(
            2,
            &number("2")?,
            LiteralLimits::default(),
            &context,
            &mut ledger()?
        ),
        Err(LcProjectionError::Domain)
    ));
    assert!(
        projection
            .branches()
            .iter()
            .all(|branch| branch.assurance() == LcFiniteUnionAssurance::ForwardOnly)
    );
    let pi_bounds = super::super::pi_conversion::oracle::factor(1, 1, false, 52)?;
    for (index, branch) in projection.branches().iter().enumerate() {
        let [lower, upper] = projection.branch_at(
            index,
            &number("2")?,
            LiteralLimits::default(),
            &context,
            &mut ledger()?,
        )?;
        let (low_line, high_line) = branch.lines();
        for pi_bound in pi_bounds {
            let r = Oracle::new(2, 1)?;
            let exact_low = oracle(&low_line[1], pi_bound)?
                .add(oracle(&low_line[0], pi_bound)?.multiply(r)?)?;
            let exact_high = oracle(&high_line[1], pi_bound)?
                .add(oracle(&high_line[0], pi_bound)?.multiply(r)?)?;
            super::support::contains(lower, exact_low)?;
            super::support::contains(upper, exact_high)?;
        }
    }
    assert!(matches!(
        projection.branch_at(
            0,
            &number("1")?,
            LiteralLimits::default(),
            &context,
            &mut ledger()?
        ),
        Err(LcProjectionError::Domain)
    ));
    Ok(())
}

/// Both native formats enclose independently evaluated exact rays without joining leaves.
/// ´test:integration:lc-joint-finite-union-native-rays´
#[test]
fn lc_joint_finite_union_native_rays() -> TestResult {
    check_format::<f32>()?;
    check_format::<f64>()
}

/// Retained reverse bridges change leaf assurance but never declare circular Full.
/// ´test:integration:lc-joint-finite-union-native-lifting´
#[test]
fn lc_joint_finite_union_native_lifting() -> TestResult {
    for format in [false, true] {
        let (original, union) = fixture(true)?;
        let context = ArithmeticContext::new()?;
        if format {
            let projection = LcJointFiniteUnionProjection::new(
                &original,
                union,
                pi::<f64>(&context)?,
                LiteralLimits::default(),
                &context,
                &mut ledger()?,
            )?;
            assert!(
                projection
                    .branches()
                    .iter()
                    .all(|b| b.assurance() == LcFiniteUnionAssurance::Lifted)
            );
        } else {
            let projection = LcJointFiniteUnionProjection::new(
                &original,
                union,
                pi::<f32>(&context)?,
                LiteralLimits::default(),
                &context,
                &mut ledger()?,
            )?;
            assert!(
                projection
                    .branches()
                    .iter()
                    .all(|b| b.assurance() == LcFiniteUnionAssurance::Lifted)
            );
        }
    }
    Ok(())
}

fn check_exact_work(context: &ArithmeticContext, total: u64) -> TestResult {
    let (original, union) = fixture(false)?;
    let mut budget = Budget::new(Limits {
        work: total,
        ..Limits::blind_cubic()
    })?;
    budget.work(17, Location::new("prior work"))?;
    assert!(
        LcJointFiniteUnionProjection::new(
            &original,
            union,
            pi::<f64>(context)?,
            LiteralLimits::default(),
            context,
            &mut budget,
        )
        .is_ok()
    );
    assert_eq!(budget.usage().work, total);
    Ok(())
}

/// Foreign physical owners and one-below caller Work refuse without changing the exact claim.
/// ´test:integration:lc-joint-finite-union-native-refusals´
#[test]
fn lc_joint_finite_union_native_refusals() -> TestResult {
    let (original, union) = fixture(false)?;
    let foreign = LcJointOriginal::new(request(&source()?)?, &mut ledger()?)?;
    let context = ArithmeticContext::new()?;
    let result = LcJointFiniteUnionProjection::new(
        &foreign,
        union,
        pi::<f64>(&context)?,
        LiteralLimits::default(),
        &context,
        &mut ledger()?,
    );
    assert!(matches!(result, Err(LcProjectionError::Joint(_))));
    drop(original);
    let (original, union) = fixture(false)?;
    let mut budget = ledger()?;
    budget.work(17, Location::new("prior work"))?;
    let projection = LcJointFiniteUnionProjection::new(
        &original,
        union,
        pi::<f64>(&context)?,
        LiteralLimits::default(),
        &context,
        &mut budget,
    )?;
    let total = budget.usage().work;
    let direct = projection.owned_bytes();
    let staged = direct
        + projection.union().retained_payload_bytes()
        + projection.union().source_payload_bytes()
        + original.retained_payload_bytes()
        + u64::try_from(projection.pi().owned_bytes())?;
    assert_eq!((total, direct, staged), (2_947, 5_080, 536_421));
    check_exact_work(&context, total)?;
    for kind in [BudgetKind::OutputBytes, BudgetKind::StagedPayloadBytes] {
        let exact = if kind == BudgetKind::OutputBytes {
            direct
        } else {
            staged
        };
        for below in [false, true] {
            let (original, union) = fixture(false)?;
            let limits = Limits {
                output_bytes: if kind == BudgetKind::OutputBytes {
                    exact - u64::from(below)
                } else {
                    Limits::blind_cubic().output_bytes
                },
                staged_payload_bytes: if kind == BudgetKind::StagedPayloadBytes {
                    exact - u64::from(below)
                } else {
                    Limits::blind_cubic().staged_payload_bytes
                },
                ..Limits::blind_cubic()
            };
            let mut constrained = Budget::new(limits)?;
            constrained.work(17, Location::new("prior work"))?;
            let result = LcJointFiniteUnionProjection::new(
                &original,
                union,
                pi::<f64>(&context)?,
                LiteralLimits::default(),
                &context,
                &mut constrained,
            );
            assert!(if below {
                matches!(result, Err(LcProjectionError::Resources(ref fault))
                    if matches!(fault.kind, FaultKind::Exhausted { budget, limit, needed, .. }
                        if budget == kind && limit == exact - 1 && needed == exact))
            } else {
                result.is_ok()
            });
            assert_eq!(constrained.usage().work, if below { 100 } else { total });
        }
    }
    assert!(total > 17);
    assert_eq!(projection.usage()[0].work, 17);
    let (original, union) = fixture(false)?;
    let mut below = Budget::new(Limits {
        work: total - 1,
        ..Limits::blind_cubic()
    })?;
    below.work(17, Location::new("prior work"))?;
    let failed = LcJointFiniteUnionProjection::new(
        &original,
        union,
        pi::<f64>(&context)?,
        LiteralLimits::default(),
        &context,
        &mut below,
    );
    assert!(
        matches!(failed, Err(LcProjectionError::Resources(ref fault))
        if matches!(fault.kind, FaultKind::Exhausted {
            budget: BudgetKind::Work, limit: 2_946, needed: 2_947, ..
        }))
    );
    assert_eq!(below.usage().work, 2_945);
    Ok(())
}

/// Observing a completed lowering preserves its owner, numbers and admission ledger.
/// ´test:integration:lc-joint-finite-union-native-observation´
#[test]
fn lc_joint_finite_union_native_observation() -> TestResult {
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
            if event.metadata().name() == "nrz.layout"
                && event.metadata().target() == "nrz::work"
                && event.metadata().module_path() == Some("nrz_matrix::lc_relation::finite_union")
                && event.metadata().fields().len() == 10
            {
                self.0.fetch_add(1, Ordering::Relaxed);
            }
        }
        fn enter(&self, _: &tracing::span::Id) {}
        fn exit(&self, _: &tracing::span::Id) {}
    }
    let run = || -> TestResult<(u64, u64, usize, [f64; 2])> {
        let (original, union) = fixture(false)?;
        let context = ArithmeticContext::new()?;
        let mut budget = ledger()?;
        let projection = LcJointFiniteUnionProjection::new(
            &original,
            union,
            pi::<f64>(&context)?,
            LiteralLimits::default(),
            &context,
            &mut budget,
        )?;
        let phase = projection.branch_at(
            0,
            &number("2")?,
            LiteralLimits::default(),
            &context,
            &mut budget,
        )?;
        Ok((
            budget.usage().work,
            projection.owned_bytes(),
            projection.branches().len(),
            [phase[0].lower().get(), phase[1].upper().get()],
        ))
    };
    let events = Arc::new(AtomicUsize::new(0));
    let observed = crate::observer_dispatch::with_observer(Enabled(Arc::clone(&events)), || {
        tracing::callsite::rebuild_interest_cache();
        run()
    })?;
    assert!(events.load(Ordering::Relaxed) > 0);
    let unobserved =
        crate::observer_dispatch::with_observer(tracing::subscriber::NoSubscriber::new(), run)?;
    assert_eq!(observed, unobserved);
    Ok(())
}
