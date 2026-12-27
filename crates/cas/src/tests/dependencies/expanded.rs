// SPDX-License-Identifier: AGPL-3.0-only
//! Complete block reconstruction retains every repeated coordinate and original definition.

use crate::domain::{AmbientDomain, ContextDraft, HeaderDraft, RegionDraft, RegionExpr};
use crate::graph::{Cas, Draft, ExpressionDraft, Handle, Reference};
use crate::limits::Limits;
use crate::proof::{DomainContract, Judgment, Statement};
use crate::readings::{AffineMap, SelectionSpec};
use crate::syntax::{AtomicSort, Declaration, Environment, Extent, Field, Operator, Sort};
use crate::testing::common::{TestResult, default_budget as ledger, real};

fn matrix(rows: u32, columns: u32) -> Sort {
    Sort::Value(AtomicSort::Matrix {
        field: Field::Real,
        rows: Extent::Literal(rows),
        columns: Extent::Literal(columns),
    })
}

fn declarations() -> Vec<(&'static str, Sort)> {
    let mut result = vec![
        ("z", matrix(2, 1)),
        ("block", matrix(2, 2)),
        ("c", Sort::Value(AtomicSort::Scalar(Field::Complex))),
        ("left", real()),
        ("right", real()),
    ];
    result.extend(
        [
            "p_left", "r_left", "e_left", "q_left", "p_right", "r_right", "e_right", "q_right",
        ]
        .map(|key| (key, matrix(1, 1))),
    );
    result
}

fn setup() -> TestResult<(Cas, Vec<Handle>)> {
    let mut cas = Cas::new(Limits::default())?;
    let declarations = declarations();
    let environment = Environment {
        declarations: declarations
            .iter()
            .map(|(key, sort)| Declaration {
                key: (*key).into(),
                display_name: "same display".into(),
                sort: sort.clone(),
            })
            .collect(),
        ..Environment::default()
    };
    let mut drafts = vec![
        Draft::Header(HeaderDraft::Core(environment)),
        Draft::Region(RegionDraft {
            header: Reference::Local(0),
            scope: Vec::new(),
            ambient: AmbientDomain::Assignments,
            expression: RegionExpr::Ambient,
        }),
        Draft::Context(ContextDraft::Root {
            header: Reference::Local(0),
            admissible: Reference::Local(1),
            assumptions: Vec::new(),
        }),
    ];
    drafts.extend(declarations.into_iter().map(|(key, sort)| {
        Draft::Expression(ExpressionDraft {
            header: Reference::Local(0),
            operator: Operator::Free(key.into()),
            sort,
            scope: Vec::new(),
            operands: Vec::new(),
            space: None,
            binding: None,
        })
    }));
    let handles = cas.admit(&drafts, &mut ledger()?)?;
    Ok((cas, handles))
}

fn map(inputs: u32, outputs: u32, values: &[i64]) -> TestResult<AffineMap> {
    let coefficients = values
        .iter()
        .map(|value| crate::Rational::from_ratio(*value, 1, &mut ledger()?))
        .collect::<Result<Vec<_>, crate::Fault>>()?;
    Ok(AffineMap::new(
        inputs,
        outputs,
        coefficients,
        vec![crate::Rational::zero(); usize::try_from(outputs)?],
        &mut ledger()?,
    )?)
}

fn fixture() -> TestResult<(Cas, Judgment)> {
    let mut budget = crate::testing::common::default_budget()?;
    let (mut cas, handles) = setup()?;
    let context = handles.get(2).ok_or("context")?.clone();
    let source = handles.get(3).ok_or("source")?;
    let symbol = handles.get(4).ok_or("block")?;
    let expansion = map(2, 4, &[1, 0, 0, 1, 0, -1, 1, 0])?;
    let block = cas.define_reading(symbol, source, &expansion, &mut ledger()?)?;
    let left = cas.select_entries(
        &block,
        &SelectionSpec::Block {
            row: 0,
            column: 0,
            rows: 2,
            columns: 2,
        },
        &mut ledger()?,
    )?;
    let value = cas.define_reading(
        handles.get(5).ok_or("complex")?,
        &left,
        &map(4, 2, &[1, 0, 0, 0, 0, 1, 0, 0])?,
        &mut ledger()?,
    )?;
    let right = cas.define_reading(symbol, &value, &expansion, &mut ledger()?)?;
    let domain = cas.admissible_region(&context, &mut budget)?;
    Ok((
        cas,
        Judgment {
            context,
            layer: crate::domain::Layer::Pointwise,
            space: None,
            residuals: Vec::new(),
            statement: Statement::Equality {
                left,
                right,
                domain,
                domain_contract: DomainContract::DefinedAndEqual,
            },
        },
    ))
}

/// Record separate exact proof, fresh replay and authenticated inventory costs.
/// ´test:crate:expanded-representation-costs´
#[test]
fn expanded_representation_costs() -> TestResult {
    let (mut cas, claim) = fixture()?;
    let Statement::Equality { left, right, .. } = &claim.statement else {
        return Err("representation equality".into());
    };
    let mut kernel = ledger()?;
    assert!(crate::readings::check::equal(
        &cas.state,
        left.logical_id(),
        right.logical_id(),
        &mut kernel,
    )?);
    let mut checking = ledger()?;
    let witness = cas.prove_reading_equality(&claim.context, left, right, &mut checking)?;
    let mut inventory = ledger()?;
    let contents = cas.witness_dependencies(&witness, &mut inventory)?;
    let bytes = cas.export_witness(&witness, &mut ledger()?)?;
    let (mut receiver, expected) = fixture()?;
    let mut replay = ledger()?;
    let (imported, obligations) = crate::testing::replay_answer::measured(|| {
        Ok(receiver.replay(&bytes, &expected, &mut replay)?)
    })?;
    let rules: Vec<_> = obligations
        .iter()
        .map(|row| {
            (
                row.rule.specification().key,
                row.after.work - row.before.work,
            )
        })
        .collect();
    assert_eq!(
        receiver
            .witness_dependencies(&imported, &mut ledger()?)?
            .contents(),
        contents.contents()
    );
    assert_eq!(
        (
            kernel.usage().work,
            checking.usage().work,
            replay.usage().work,
            inventory.usage().work,
            bytes.len(),
            rules
        ),
        (
            121_700,
            292,
            1_732,
            483_205,
            1_732,
            vec![("poly.jets-equal", 0)]
        )
    );
    Ok(())
}

fn limited(kind: crate::limits::BudgetKind, limit: u64) -> TestResult<crate::limits::Budget> {
    let mut limits = Limits::default();
    match kind {
        crate::limits::BudgetKind::Work => limits.work = limit,
        crate::limits::BudgetKind::StagedPayloadBytes => limits.staged_payload_bytes = limit,
        crate::limits::BudgetKind::OutputBytes => limits.output_bytes = limit,
        _ => return Err("expanded inventory boundary".into()),
    }
    Ok(crate::limits::Budget::new(limits)?)
}

/// Complete expanded inventories retain exact cumulative Work and simultaneous payload boundaries.
/// ´test:crate:expanded-representation-inventory-boundaries´
#[test]
fn expanded_representation_inventory_boundaries() -> TestResult {
    use crate::limits::BudgetKind;
    let (mut cas, claim) = fixture()?;
    let Statement::Equality { left, right, .. } = &claim.statement else {
        return Err("representation equality".into());
    };
    let witness = cas.prove_reading_equality(&claim.context, left, right, &mut ledger()?)?;
    let before = cas.counts();
    let mut measured = ledger()?;
    let expected = cas.witness_dependencies(&witness, &mut measured)?;
    for (kind, needed) in [
        (BudgetKind::Work, 483_205),
        (BudgetKind::StagedPayloadBytes, 61_028),
        (BudgetKind::OutputBytes, 23_380),
    ] {
        let actual = cas.witness_dependencies(&witness, &mut limited(kind, needed)?)?;
        assert_eq!(actual.contents(), expected.contents());
        let error = cas
            .witness_dependencies(&witness, &mut limited(kind, needed - 1)?)
            .err()
            .ok_or("short inventory budget accepted")?;
        assert!(matches!(error.kind, crate::FaultKind::Exhausted { budget, .. } if budget == kind));
        assert_eq!(cas.counts(), before);
    }
    let mut cumulative = limited(BudgetKind::Work, measured.usage().work)?;
    cumulative.work(1, crate::Location::new("prior inventory work"))?;
    assert!(cas.witness_dependencies(&witness, &mut cumulative).is_err());
    Ok(())
}

/// Each proof and reading inventory root pays entry and remainder before its children.
/// ´test:crate:proof-inventory-root-prefixes´
#[test]
fn proof_inventory_root_prefixes() -> TestResult {
    use crate::limits::{Budget, BudgetKind};
    use crate::{Fault, FaultKind};
    const PRIOR: u64 = 17;
    let (mut cas, claim) = fixture()?;
    let Statement::Equality { left, right, .. } = &claim.statement else {
        return Err("representation equality".into());
    };
    let witness = cas.prove_reading_equality(&claim.context, left, right, &mut ledger()?)?;
    let citations = cas.proof_citations(witness.proof(), &mut ledger()?)?;
    let citation = citations.first().ok_or("proof citation")?;
    for mode in 0..5 {
        let run = |limit: u64| -> TestResult<(Result<(), FaultKind>, u64)> {
            let mut budget = Budget::new(Limits {
                work: limit,
                ..Limits::default()
            })?;
            budget.work(PRIOR, crate::Location::new("inventory prior spend"))?;
            let result: Result<(), Fault> = match mode {
                0 => cas
                    .proof_citations(witness.proof(), &mut budget)
                    .map(|_| ()),
                1 => cas.reading_dependencies(left, &mut budget).map(|_| ()),
                2 => cas.witness_dependencies(&witness, &mut budget).map(|_| ()),
                3 => citation.constant_schema(&cas, &mut budget).map(|_| ()),
                _ => citation.auxiliary_schema(&cas, &mut budget).map(|_| ()),
            };
            Ok((result.map_err(|fault| fault.kind), budget.usage().work))
        };
        for (limit, spent) in [(PRIOR, PRIOR), (PRIOR + 1, PRIOR + 1)] {
            let (result, usage) = run(limit)?;
            assert!(matches!(
                result,
                Err(FaultKind::Exhausted {
                    budget: BudgetKind::Work,
                    ..
                })
            ));
            assert_eq!(usage, spent);
        }
        let (result, exact) = run(Limits::default().work)?;
        assert_eq!(result, Ok(()));
        match mode {
            1 => assert!(exact > PRIOR + 2),
            2 => assert_eq!(exact, PRIOR + 483_205),
            _ => assert_eq!(exact, PRIOR + 2),
        }
        assert_eq!(run(exact)?, (Ok(()), exact));
        let (refused, spent) = run(exact - 1)?;
        assert!(matches!(
            refused,
            Err(FaultKind::Exhausted {
                budget: BudgetKind::Work,
                ..
            })
        ));
        assert!(spent > PRIOR && spent < exact);
    }
    Ok(())
}

/// Check owned and foreign inventory receipts at each bound.
fn check_inventory_observation_receipts(receipts: &[(Result<(), crate::FaultKind>, u64)]) {
    use crate::FaultKind;
    use crate::limits::BudgetKind;
    for (index, (result, work)) in receipts.iter().enumerate() {
        if index % 3 == 1 {
            assert!(matches!(
                result,
                Err(FaultKind::Exhausted {
                    budget: BudgetKind::Work,
                    ..
                })
            ));
            assert_eq!(*work, 1);
        } else if index >= 15 && index % 3 == 0 {
            assert!(result.is_err());
            assert_eq!(*work, 2);
        } else if index < 15 && index % 3 == 0 {
            assert!(result.is_ok());
        } else if index < 9 {
            assert!(matches!(
                result,
                Err(FaultKind::Exhausted {
                    budget: BudgetKind::StagedPayloadBytes,
                    ..
                })
            ));
        }
    }
}

/// Observation records inventory events without changing successful or refused Work.
/// ´test:crate:proof-inventory-observation-equivalence´
#[test]
fn proof_inventory_observation_equivalence() -> TestResult {
    use crate::limits::Budget;
    use crate::{Fault, FaultKind};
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
    let (mut cas, claim) = fixture()?;
    let Statement::Equality { left, right, .. } = &claim.statement else {
        return Err("representation equality".into());
    };
    let witness = cas.prove_reading_equality(&claim.context, left, right, &mut ledger()?)?;
    let (foreign, _) = fixture()?;
    let citation = cas
        .proof_citations(witness.proof(), &mut ledger()?)?
        .into_iter()
        .next()
        .ok_or("proof citation")?;
    let run = || -> TestResult<Vec<(Result<(), FaultKind>, u64)>> {
        let mut receipts = Vec::new();
        for owner in [&cas, &foreign] {
            for mode in 0..5 {
                for limits in [
                    Limits::default(),
                    Limits {
                        work: 1,
                        ..Limits::default()
                    },
                    Limits {
                        staged_payload_bytes: 1,
                        ..Limits::default()
                    },
                ] {
                    let mut budget = Budget::new(limits)?;
                    let result: Result<(), Fault> = match mode {
                        0 => owner
                            .proof_citations(witness.proof(), &mut budget)
                            .map(|_| ()),
                        1 => owner.reading_dependencies(left, &mut budget).map(|_| ()),
                        2 => owner
                            .witness_dependencies(&witness, &mut budget)
                            .map(|_| ()),
                        3 => citation.constant_schema(owner, &mut budget).map(|_| ()),
                        _ => citation.auxiliary_schema(owner, &mut budget).map(|_| ()),
                    };
                    receipts.push((result.map_err(|fault| fault.kind), budget.usage().work));
                }
            }
        }
        check_inventory_observation_receipts(&receipts);
        Ok(receipts)
    };
    let _guard = crate::testing::work_trace::dispatcher_guard();
    let events = Arc::new(AtomicUsize::new(0));
    let enabled = tracing::subscriber::with_default(Enabled(Arc::clone(&events)), || {
        tracing::callsite::rebuild_interest_cache();
        run()
    })?;
    assert!(events.load(Ordering::Relaxed) > 0);
    let disabled =
        tracing::subscriber::with_default(tracing::subscriber::NoSubscriber::new(), run)?;
    assert_eq!(enabled, disabled);
    Ok(())
}
