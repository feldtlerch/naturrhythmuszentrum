// SPDX-License-Identifier: AGPL-3.0-only
//! The structural route leaves the existing Product partition boundary intact.

use crate::testing::common::{TestResult, default_budget};
use crate::testing::series_residual::{Fixture, Term};
use crate::{FaultKind, InvalidCode};

#[test]
fn defined_total_does_not_partition_product() -> TestResult {
    let mut f = Fixture::totality(false)?;
    let (function, _) = f.term(&Term::X, 5)?;
    for produced in [false, true] {
        if produced {
            let witness = f
                .cas
                .defined_total(&function, &f.context, &mut default_budget()?)?;
            assert!(witness.is_unconditional());
        }
        assert_eq!(
            crate::region::partition_at(
                &f.cas.state,
                &[f.region.logical_id()],
                None,
                &mut default_budget()?
            )
            .err()
            .ok_or("Product partition accepted")?
            .kind,
            FaultKind::Invalid(InvalidCode::UnsupportedFragment)
        );
    }
    Ok(())
}

/// Sealing alone pays for all ten descriptors and the complete byte stream on this ledger.
#[test]
fn defined_total_sealing_boundaries() -> TestResult {
    use crate::Location;
    use crate::limits::{BudgetKind, Limits};
    use crate::testing::defined_total_minimal as inventory;
    let work = inventory::seal_work() + 37;
    let staged = 16 * inventory::PAYLOADS.iter().sum::<u64>()
        + 256 * inventory::REFERENCES.iter().sum::<u64>()
        + 19;
    for (kind, needed) in [
        (BudgetKind::Work, work),
        (BudgetKind::StagedPayloadBytes, staged),
    ] {
        for accepted in [true, false] {
            let (mut f, function) = inventory::fixture(false)?;
            let witness = f
                .cas
                .defined_total(&function, &f.context, &mut default_budget()?)?;
            let before = f.cas.canonical_snapshot(&mut default_budget()?)?;
            let counts = f.cas.counts();
            let amount = needed - u64::from(!accepted);
            let mut limits = Limits::default();
            match kind {
                BudgetKind::Work => limits.work = amount,
                BudgetKind::StagedPayloadBytes => limits.staged_payload_bytes = amount,
                _ => unreachable!("fixture kinds"),
            }
            let mut budget = crate::budget::Budget::new(limits.clone())?;
            budget.work(37, Location::new("prior sealing Work"))?;
            let result = budget.with_retained_payload(
                19,
                Location::new("prior sealing payload"),
                |budget| f.cas.seal_scoped(witness.proof(), budget),
            );
            assert_eq!(result.is_ok(), accepted, "{kind:?} at {amount}");
            if let Err(fault) = result {
                assert!(
                    matches!(fault.kind, FaultKind::Exhausted { budget, .. } if budget == kind)
                );
                if kind == BudgetKind::Work {
                    assert_eq!(budget.usage().work, work - 4);
                }
            } else {
                assert_eq!(budget.usage().work, work);
            }
            assert_eq!(budget.limits(), &limits);
            assert_eq!(f.cas.counts(), counts);
            assert_eq!(f.cas.canonical_snapshot(&mut default_budget()?)?, before);
        }
    }
    Ok(())
}

/// Isolate the native checker so sealing cannot hide ownership of the traversal stack.
#[test]
fn defined_total_walk_stack_boundary() -> TestResult {
    use crate::limits::{BudgetKind, Limits};
    use crate::syntax::{Branch, Operator};
    use crate::{Exhaustion, Location};
    let mut f = crate::testing::defined_total::Fixture::new(Branch::StrictReal, false, 0, false)?;
    let x = f.term(Operator::Free("x".into()), &[])?;
    let negated = f.term(Operator::Neg, &[x])?;
    let function = f.term(Operator::Neg, &[negated])?;
    let draft = f.draft(&function)?;
    let before = f.cas.canonical_snapshot(&mut default_budget()?)?;
    let counts = f.cas.counts();
    // Three active syntax levels retain an identity and a next-child index each.
    // The largest metadata is x: operator (1+4+1), Real sort (3), empty scope (4),
    // absent binder (1). Neg metadata is only nine bytes. Prior ownership adds 19.
    let slot = std::mem::size_of::<(crate::LogicalId, usize)>() as u64;
    let metadata = (1 + 4 + 1) + 3 + 4 + 1;
    let staged = 19 + 3 * slot + metadata;
    for accepted in [true, false] {
        let limits = Limits {
            staged_payload_bytes: staged - u64::from(!accepted),
            ..Limits::default()
        };
        let mut budget = crate::budget::Budget::new(limits.clone())?;
        budget.work(37, Location::new("prior walk Work"))?;
        let result =
            budget.with_retained_payload(19, Location::new("prior walk payload"), |budget| {
                crate::defined_total::check(
                    &f.cas,
                    &draft,
                    &[],
                    budget,
                    crate::defined_total::Owner::Independent,
                )
            });
        assert_eq!(result.is_ok(), accepted);
        assert_eq!(budget.limits(), &limits);
        if let Err(fault) = result {
            assert_eq!(
                fault.kind,
                FaultKind::Exhausted {
                    reason: Exhaustion::Limit,
                    budget: BudgetKind::StagedPayloadBytes,
                    limit: metadata - 1,
                    needed: metadata,
                }
            );
            // The independent four-unit tariff, frame and two visit metadata children,
            // then thirteen successful encoded bytes precede refusal.
            let prefix = 4 + 2 * 9 + 2 * (2 * 9) + metadata - 1;
            assert_eq!(budget.usage().work, 37 + prefix);
            assert_eq!(budget.usage().condition_steps, 3);
        }
        assert_eq!(f.cas.counts(), counts);
        assert_eq!(f.cas.canonical_snapshot(&mut default_budget()?)?, before);
    }
    Ok(())
}

/// Independent and producer entries refuse without partially paying their atomic remainders.
/// ´test:unit:defined-total-local-tariff-prefixes´
#[test]
fn defined_total_local_tariff_prefixes() -> TestResult {
    use crate::Location;
    use crate::budget::Budget;
    use crate::limits::{BudgetKind, Limits};
    use crate::testing::defined_total_minimal as inventory;
    let (mut f, function) = inventory::fixture(false)?;
    let draft = f.draft(&function)?;
    for (limit, expected) in [(17, 17), (18, 18)] {
        let mut budget = Budget::new(Limits {
            work: limit,
            ..Limits::default()
        })?;
        budget.work(17, Location::new("prior totality Work"))?;
        let result = crate::defined_total::check(
            &f.cas,
            &draft,
            &[],
            &mut budget,
            crate::defined_total::Owner::Independent,
        );
        assert!(matches!(
            result,
            Err(fault) if matches!(
                fault.kind,
                FaultKind::Exhausted {
                    budget: BudgetKind::Work,
                    ..
                }
            )
        ));
        assert_eq!(budget.usage().work, expected);
    }
    let mut malformed = draft.clone();
    malformed.premises.push(0);
    let mut budget = Budget::new(Limits {
        work: 18,
        ..Limits::default()
    })?;
    budget.work(17, Location::new("prior totality Work"))?;
    assert!(matches!(
        crate::defined_total::check(
            &f.cas,
            &malformed,
            &[],
            &mut budget,
            crate::defined_total::Owner::Independent,
        ),
        Err(fault) if fault.kind == FaultKind::Invalid(InvalidCode::Rule)
    ));
    assert_eq!(budget.usage().work, 18);
    let run_checker = |owner: crate::defined_total::Owner, limit| -> TestResult<(bool, u64)> {
        let mut budget = Budget::new(Limits {
            work: limit,
            ..Limits::default()
        })?;
        budget.work(17, Location::new("prior totality Work"))?;
        let accepted = crate::defined_total::check(&f.cas, &draft, &[], &mut budget, owner).is_ok();
        Ok((accepted, budget.usage().work))
    };
    let (_, independent) = run_checker(crate::defined_total::Owner::Independent, u64::MAX)?;
    let (_, lent) = run_checker(crate::defined_total::Owner::Lent, u64::MAX)?;
    assert_eq!(independent - lent, 4);
    assert_eq!(
        run_checker(crate::defined_total::Owner::Independent, independent)?,
        (true, independent)
    );
    assert_eq!(independent, 17 + 4 + inventory::FRAME + inventory::VISIT);
    // The last debit compares the literal's twenty encoded metadata bytes.
    assert_eq!(
        run_checker(crate::defined_total::Owner::Independent, independent - 1)?,
        (false, independent - 20)
    );
    for (limit, expected) in [(17, 17), (274, 274)] {
        let mut budget = Budget::new(Limits {
            work: limit,
            ..Limits::default()
        })?;
        budget.work(17, Location::new("prior totality Work"))?;
        let result = f.cas.defined_total(&function, &f.context, &mut budget);
        assert!(matches!(
            result,
            Err(fault) if matches!(
                fault.kind,
                FaultKind::Exhausted {
                    budget: BudgetKind::Work,
                    ..
                }
            )
        ));
        assert_eq!(budget.usage().work, expected);
    }
    Ok(())
}

/// Observation preserves receipts, ceilings and rollback on acceptance and each refusal.
/// ´test:unit:defined-total-observation-equivalence´
#[test]
fn defined_total_observation_equivalence() -> TestResult {
    use crate::budget::Budget;
    use crate::limits::{BudgetKind, Limits};
    use crate::testing::defined_total_minimal as inventory;
    use crate::testing::work_trace::{observed, without_observation};
    let run = |limits: &Limits| -> TestResult<(Result<bool, FaultKind>, u64, u64)> {
        let (mut f, function) = inventory::fixture(false)?;
        let before = f.cas.canonical_snapshot(&mut default_budget()?)?;
        let counts = f.cas.counts();
        let mut budget = Budget::new(limits.clone())?;
        let result = f
            .cas
            .defined_total(&function, &f.context, &mut budget)
            .map(|witness| witness.is_unconditional())
            .map_err(|fault| fault.kind);
        if result.is_err() {
            assert_eq!(f.cas.counts(), counts);
            assert_eq!(f.cas.canonical_snapshot(&mut default_budget()?)?, before);
        }
        Ok((result, budget.usage().work, budget.usage().condition_steps))
    };
    let (_, exact, _) = run(&Limits::default())?;
    for (limits, refused) in [
        (Limits::default(), None),
        (
            Limits {
                work: exact - 1,
                ..Limits::default()
            },
            Some(BudgetKind::Work),
        ),
        (
            Limits {
                condition_steps: 1,
                ..Limits::default()
            },
            Some(BudgetKind::ConditionSteps),
        ),
        (
            Limits {
                depth: 0,
                ..Limits::default()
            },
            Some(BudgetKind::Depth),
        ),
        (
            Limits {
                staged_payload_bytes: inventory::PENDING - 1,
                ..Limits::default()
            },
            Some(BudgetKind::StagedPayloadBytes),
        ),
    ] {
        let (enabled, report) = observed(4096, || run(&limits));
        let disabled = without_observation(|| run(&limits));
        let enabled = enabled?;
        assert_eq!(enabled, disabled?);
        match refused {
            None => assert_eq!(enabled.0, Ok(true)),
            Some(kind) => assert!(matches!(
                enabled.0,
                Err(FaultKind::Exhausted { budget, .. }) if budget == kind
            )),
        }
        assert!(report.complete && !report.ledgers.is_empty());
    }
    Ok(())
}
