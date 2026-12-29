// SPDX-License-Identifier: AGPL-3.0-only
//! Every budgeted physical adapter shares cumulative Work and explicit payload ceilings.

use crate::testing::readings::{TestResult, ledger, map, state_case};
use nrz_bindings::readings::{
    CoordinateFamily, EntryMeaning, PhysicalReading, ReadingAxis, ReadingDefinition,
    ReadingRelation, ReadingShape,
};
use nrz_bindings::{Budget, Limits};
use nrz_cas::readings::{AffineMap, EntryIndex, SelectionSpec};

/// Independent operation whose setup uses unchanged production limits.
#[derive(Clone, Copy, Debug)]
enum Operation {
    /// Exact per-entry reference and origin checks.
    Meaning,
    /// Complete original coordinate family admission.
    Family,
    /// Complete affine expansion and physical checks.
    Expansion,
    /// Defined physical reading and selected source.
    Reading,
    /// Exact ordered component projection.
    Projection,
    /// Whole-family physical equality proof.
    Proof,
    /// Complete portable proof export.
    Export,
    /// Independently reconstructed expected-judgment replay.
    Replay,
    /// Ordered index and partition admission.
    Axis,
    /// Complete matrix block coverage.
    Shape,
}

/// Operations covered by both resource-boundary tests.
const OPERATIONS: [Operation; 10] = [
    Operation::Meaning,
    Operation::Family,
    Operation::Expansion,
    Operation::Reading,
    Operation::Projection,
    Operation::Proof,
    Operation::Export,
    Operation::Replay,
    Operation::Axis,
    Operation::Shape,
];

/// Spend only the tested operation's work on the constrained cumulative ledger.
fn attempt(operation: Operation, limits: Limits, precharge: u64) -> TestResult<u64> {
    let mut case = state_case(0)?;
    let mut budget = Budget::new(limits)?;
    budget.work(
        precharge,
        nrz_cas::Location::new("physical reading boundary precharge"),
    )?;
    match operation {
        Operation::Meaning => {
            let entry = &case.component.entries()[0];
            EntryMeaning::new(
                entry.descriptor().clone(),
                entry.reference().clone(),
                None,
                &mut budget,
            )?;
        }
        Operation::Family => {
            CoordinateFamily::new(
                &case.fixture.cas,
                &case.fixture.context,
                case.whole.family().root(),
                case.whole.family().entries().to_vec(),
                &mut budget,
            )?;
        }
        Operation::Expansion => {
            let symbol = case.fixture.symbol("x")?;
            case.whole.family().expand(
                &mut case.fixture.cas,
                &symbol,
                &AffineMap::identity(2, &mut ledger()?)?,
                case.whole.entries().to_vec(),
                &mut budget,
            )?;
        }
        Operation::Reading => {
            let definition = ReadingDefinition {
                symbol: case.fixture.symbol("i")?,
                selection: SelectionSpec::Entry(EntryIndex { row: 1, column: 0 }),
                map: map(1, 1, &[2], &[0])?,
                entries: vec![case.whole.entries()[1].clone()],
            };
            PhysicalReading::define(
                &mut case.fixture.cas,
                case.whole.family(),
                definition,
                &mut budget,
            )?;
        }
        Operation::Projection => {
            case.whole
                .project(&mut case.fixture.cas, &[1], &mut budget)?;
        }
        Operation::Proof | Operation::Export | Operation::Replay => {
            relation_attempt(operation, &mut case, &mut budget)?;
        }
        Operation::Axis | Operation::Shape => {
            shape_attempt(operation, &case, &mut budget)?;
        }
    }
    Ok(budget.usage().work)
}

/// Separate setup evidence from the measured proof, export or fresh replay.
fn relation_attempt(
    operation: Operation,
    case: &mut crate::testing::readings::Case,
    budget: &mut Budget,
) -> TestResult {
    let left = case
        .component
        .project(&mut case.fixture.cas, &[0], &mut ledger()?)?;
    let right = case
        .whole
        .project(&mut case.fixture.cas, &[0], &mut ledger()?)?;
    if matches!(operation, Operation::Proof) {
        ReadingRelation::prove(&mut case.fixture.cas, left, right, budget)?;
        return Ok(());
    }
    let relation = ReadingRelation::prove(&mut case.fixture.cas, left, right, &mut ledger()?)?;
    if matches!(operation, Operation::Export) {
        relation.export(&case.fixture.cas, budget)?;
    } else {
        let bytes = relation.export(&case.fixture.cas, &mut ledger()?)?;
        let mut receiver = state_case(0)?;
        let left = receiver
            .component
            .project(&mut receiver.fixture.cas, &[0], &mut ledger()?)?;
        let right = receiver
            .whole
            .project(&mut receiver.fixture.cas, &[0], &mut ledger()?)?;
        ReadingRelation::replay(&mut receiver.fixture.cas, left, right, &bytes, budget)?;
    }
    Ok(())
}

/// Axis and block construction keep their own complete finite metadata checks.
fn shape_attempt(
    operation: Operation,
    case: &crate::testing::readings::Case,
    budget: &mut Budget,
) -> TestResult {
    let rows = case.fixture.symbol("rows")?;
    if matches!(operation, Operation::Axis) {
        ReadingAxis::new(
            &case.fixture.cas,
            &case.fixture.context,
            &rows,
            vec![0, 1],
            vec![1, 2],
            budget,
        )?;
    } else {
        let axes = [
            ReadingAxis::new(
                &case.fixture.cas,
                &case.fixture.context,
                &rows,
                vec![0, 1],
                vec![1, 2],
                &mut ledger()?,
            )?,
            ReadingAxis::new(
                &case.fixture.cas,
                &case.fixture.context,
                &case.fixture.symbol("columns")?,
                vec![0],
                vec![1],
                &mut ledger()?,
            )?,
        ];
        ReadingShape::new(
            &case.whole,
            axes,
            &[SelectionSpec::Block {
                row: 0,
                column: 0,
                rows: 2,
                columns: 1,
            }],
            budget,
        )?;
    }
    Ok(())
}

/// Exact N succeeds and N minus one refuses, including previously spent caller work.
/// ´test:integration:physical-reading-work-boundaries´
#[test]
fn physical_reading_work_boundaries() -> TestResult {
    for operation in OPERATIONS {
        let needed = attempt(operation, Limits::default(), 0)?;
        assert!(needed > 0);
        for (limit, succeeds) in [(needed, true), (needed - 1, false)] {
            assert_eq!(
                attempt(
                    operation,
                    Limits {
                        work: limit,
                        ..Limits::default()
                    },
                    0
                )
                .is_ok(),
                succeeds
            );
        }
        assert!(
            attempt(
                operation,
                Limits {
                    work: needed,
                    ..Limits::default()
                },
                1
            )
            .is_err()
        );
    }
    Ok(())
}

/// The minimum admitted staged payload succeeds exactly and refuses one byte below it.
/// ´test:integration:physical-reading-payload-boundaries´
#[test]
fn physical_reading_payload_boundaries() -> TestResult {
    for operation in OPERATIONS {
        if matches!(operation, Operation::Export) {
            continue;
        }
        attempt(operation, Limits::default(), 0)?;
        assert!(
            attempt(
                operation,
                Limits {
                    staged_payload_bytes: 0,
                    ..Limits::default()
                },
                0
            )
            .is_err(),
            "{operation:?}"
        );
        let mut lower = 0;
        let mut upper = Limits::default().staged_payload_bytes;
        while lower + 1 < upper {
            let middle = lower + (upper - lower) / 2;
            let limits = Limits {
                staged_payload_bytes: middle,
                ..Limits::default()
            };
            if attempt(operation, limits, 0).is_ok() {
                upper = middle;
            } else {
                lower = middle;
            }
        }
        assert!(
            attempt(
                operation,
                Limits {
                    staged_payload_bytes: upper,
                    ..Limits::default()
                },
                0
            )
            .is_ok()
        );
        assert!(
            attempt(
                operation,
                Limits {
                    staged_payload_bytes: upper - 1,
                    ..Limits::default()
                },
                0
            )
            .is_err()
        );
    }
    Ok(())
}

/// Export copies the already sealed proof bytes and is bounded by their actual wire length.
/// ´test:integration:physical-reading-export-witness-boundaries´
#[test]
fn physical_reading_export_witness_boundaries() -> TestResult {
    let mut case = state_case(0)?;
    let left = case
        .component
        .project(&mut case.fixture.cas, &[0], &mut ledger()?)?;
    let right = case
        .whole
        .project(&mut case.fixture.cas, &[0], &mut ledger()?)?;
    let relation = ReadingRelation::prove(&mut case.fixture.cas, left, right, &mut ledger()?)?;
    let needed = u64::try_from(relation.export(&case.fixture.cas, &mut ledger()?)?.len())?;
    for kind in [
        nrz_cas::limits::BudgetKind::Work,
        nrz_cas::limits::BudgetKind::StagedPayloadBytes,
        nrz_cas::limits::BudgetKind::WitnessBytes,
    ] {
        for (limit, succeeds) in [(needed, true), (needed - 1, false)] {
            let mut limits = Limits::default();
            match kind {
                nrz_cas::limits::BudgetKind::Work => limits.work = limit,
                nrz_cas::limits::BudgetKind::StagedPayloadBytes => {
                    limits.staged_payload_bytes = limit;
                }
                _ => limits.witness_bytes = limit,
            }
            let mut budget = Budget::new(limits)?;
            assert_eq!(
                relation.export(&case.fixture.cas, &mut budget).is_ok(),
                succeeds
            );
            assert_eq!(budget.usage().work, if succeeds { needed } else { 0 });
        }
    }
    assert_eq!(needed, 1_144);
    Ok(())
}

/// Entry Work precedes empty projection preparation and malformed coordinate or axis validation.
/// ´test:integration:physical-reading-atomic-entry-precedence´
#[test]
fn physical_reading_atomic_entry_precedence() -> TestResult {
    let mut case = state_case(0)?;
    let mut empty = Budget::new(Limits {
        work: 1,
        ..Limits::default()
    })?;
    drop(case.whole.project(&mut case.fixture.cas, &[], &mut empty));
    assert_eq!(empty.usage().work, 1);

    for selected in [false, true] {
        let mut low = Budget::new(Limits {
            work: 2,
            ..Limits::default()
        })?;
        let result = if selected {
            case.whole
                .project_selected(&mut case.fixture.cas, &[0, 0], &mut low)
        } else {
            case.whole.project(&mut case.fixture.cas, &[0, 0], &mut low)
        };
        assert!(result.is_err());
        assert_eq!(low.usage().work, 0);
    }

    let rows = case.fixture.symbol("rows")?;
    let mut low = Budget::new(Limits {
        work: 4,
        ..Limits::default()
    })?;
    assert!(
        ReadingAxis::new(
            &case.fixture.cas,
            &case.fixture.context,
            &rows,
            vec![0, 0],
            vec![1, 2],
            &mut low,
        )
        .is_err()
    );
    assert_eq!(low.usage().work, 0);
    Ok(())
}

/// Core reading entries keep prior Work, then their full price when a child refuses.
/// ´test:integration:physical-reading-entry-prefixes´
#[test]
fn physical_reading_entry_prefixes() -> TestResult {
    let mut case = state_case(0)?;
    let rows = case.fixture.symbol("rows")?;
    for (route, tariff) in [(0, 3), (1, 3), (2, 5)] {
        for (limit, spent) in [(16 + tariff, 17), (17 + tariff, 17 + tariff)] {
            let mut budget = Budget::new(Limits {
                work: limit,
                ..Limits::default()
            })?;
            budget.work(17, nrz_cas::Location::new("prior reading entry"))?;
            let refused = match route {
                0 => case
                    .whole
                    .project(&mut case.fixture.cas, &[0, 1], &mut budget)
                    .is_err(),
                1 => case
                    .whole
                    .project_selected(&mut case.fixture.cas, &[0, 1], &mut budget)
                    .is_err(),
                _ => ReadingAxis::new(
                    &case.fixture.cas,
                    &case.fixture.context,
                    &rows,
                    vec![0, 1],
                    vec![1, 2],
                    &mut budget,
                )
                .is_err(),
            };
            assert!(refused);
            assert_eq!(budget.usage().work, spent);
        }
    }
    Ok(())
}

/// Collect the three core entry receipts with the same reading inputs.
fn core_entry_receipts(extra: bool) -> TestResult<[(bool, u64); 6]> {
    use crate::testing::readings::state_case_with_growth;
    let mut receipts = [(false, 0); 6];
    for route in 0..3 {
        for limited in [false, true] {
            let mut case = state_case_with_growth(0, extra)?;
            let mut limits = Limits::default();
            if limited {
                limits.work = if route == 2 { 4 } else { 2 };
            }
            let mut budget = Budget::new(limits)?;
            let accepted = match route {
                0 => case
                    .whole
                    .project(&mut case.fixture.cas, &[0, 1], &mut budget)
                    .is_ok(),
                1 => case
                    .whole
                    .project_selected(&mut case.fixture.cas, &[0, 1], &mut budget)
                    .is_ok(),
                _ => ReadingAxis::new(
                    &case.fixture.cas,
                    &case.fixture.context,
                    &case.fixture.symbol("rows")?,
                    vec![0, 1],
                    vec![1, 2],
                    &mut budget,
                )
                .is_ok(),
            };
            receipts[route * 2 + usize::from(limited)] = (accepted, budget.usage().work);
        }
    }
    Ok(receipts)
}

/// Core entry receipts survive unrelated declarations and trace observation.
/// ´test:integration:physical-reading-entry-observation´
#[test]
fn physical_reading_entry_observation() -> TestResult {
    use std::{
        collections::BTreeMap,
        sync::{Arc, Mutex},
    };
    #[derive(Default)]
    struct Fields(BTreeMap<String, String>);
    impl tracing::field::Visit for Fields {
        fn record_debug(&mut self, field: &tracing::field::Field, value: &dyn std::fmt::Debug) {
            self.0.insert(field.name().into(), format!("{value:?}"));
        }
    }
    struct Enabled(Arc<Mutex<Vec<Fields>>>);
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
                let mut fields = Fields::default();
                event.record(&mut fields);
                if fields.0.get("family").map(String::as_str) == Some("\"bindings.readings.core\"")
                    && let Ok(mut events) = self.0.lock()
                {
                    events.push(fields);
                }
            }
        }
        fn enter(&self, _: &tracing::span::Id) {}
        fn exit(&self, _: &tracing::span::Id) {}
    }
    let events = Arc::new(Mutex::new(Vec::new()));
    let traced = tracing::subscriber::with_default(Enabled(Arc::clone(&events)), || {
        tracing::callsite::rebuild_interest_cache();
        Ok::<_, Box<dyn std::error::Error>>([
            core_entry_receipts(false)?,
            core_entry_receipts(true)?,
        ])
    })?;
    let silent =
        tracing::subscriber::with_default(tracing::subscriber::NoSubscriber::new(), || {
            Ok::<_, Box<dyn std::error::Error>>([
                core_entry_receipts(false)?,
                core_entry_receipts(true)?,
            ])
        })?;
    assert_eq!(traced, silent);
    assert_eq!(traced[0], traced[1]);
    for route in 0..3 {
        assert!(traced[0][route * 2].0);
        assert_eq!(traced[0][route * 2 + 1], (false, 0));
    }
    let events = {
        let mut guard = events.lock().map_err(|_| "poisoned reading event sink")?;
        std::mem::take(&mut *guard)
    };
    let names = [
        "family",
        "operation",
        "tariff_revision",
        "phase",
        "action",
        "count",
        "unit",
        "outcome",
        "complete",
        "loss",
    ];
    for (operation, unit) in [
        ("reading projection", "comparisons"),
        ("selected projection", "comparisons"),
        ("reading axis", "records"),
    ] {
        for outcome in ["completed", "refused"] {
            assert!(events.iter().any(|fields| {
                let keys: Vec<_> = fields.0.keys().map(String::as_str).collect();
                let mut expected = names.to_vec();
                expected.sort_unstable();
                keys == expected
                    && fields.0.get("operation").map(String::as_str)
                        == Some(format!("{operation:?}").as_str())
                    && fields.0.get("outcome").map(String::as_str)
                        == Some(format!("{outcome:?}").as_str())
                    && fields.0.get("tariff_revision").map(String::as_str) == Some("1")
                    && fields.0.get("phase").map(String::as_str) == Some("\"validation\"")
                    && fields.0.get("action").map(String::as_str) == Some("\"record-visit\"")
                    && fields.0.get("complete").map(String::as_str) == Some("true")
                    && fields.0.get("loss").map(String::as_str) == Some("false")
                    && fields.0.get("unit").map(String::as_str)
                        == Some(format!("{unit:?}").as_str())
                    && fields.0.contains_key("count")
            }));
        }
    }
    Ok(())
}
