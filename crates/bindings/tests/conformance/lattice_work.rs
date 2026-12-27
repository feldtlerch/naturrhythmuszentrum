// SPDX-License-Identifier: AGPL-3.0-only
//! Measured optional owners keep exact Work boundaries and publish no partial questions.

use super::{
    decision_fixture::ledger,
    lattice_fixture::lattice,
    lattice_physical::{source, specification},
};
use crate::testing::declarations::TestResult;
use nrz_bindings::{
    AdmissionError, Budget, DecisionError, DecisionOperand, LatticeDecisionCase, Limits,
};
use nrz_cas::{Fault, FaultKind, Location, limits::BudgetKind};

/// Independent physical declaration and input-association costs for one fixture.
struct Costs {
    /// Phase, two-angle or grid fixture selector.
    kind: u8,
    /// Complete physical question checking, excluding already prepared prerequisites.
    question: u64,
    /// Original input union and designated symbol construction.
    association: u64,
    /// Complete question and ordered companion authentication.
    authentication: u64,
    /// Newly owned question metadata and unique prepared exact judgments.
    question_bytes: u64,
    /// New association metadata and symbol graphs.
    input_bytes: u64,
    /// Distinct original physical constants.
    inputs: usize,
}

/// Literal measurements from the deliberately failing constructor probe, with unchanged defaults.
const COSTS: [Costs; 3] = [
    Costs {
        kind: 0,
        question: 61_705,
        association: 26_221,
        authentication: 11,
        question_bytes: 7_025,
        input_bytes: 13_426,
        inputs: 3,
    },
    Costs {
        kind: 1,
        question: 46_838,
        association: 43_720,
        authentication: 17,
        question_bytes: 5_711,
        input_bytes: 22_293,
        inputs: 5,
    },
    Costs {
        kind: 2,
        question: 32_654,
        association: 43_720,
        authentication: 17,
        question_bytes: 3_297,
        input_bytes: 22_293,
        inputs: 5,
    },
];

/// Original physical questions and their associations retain exact figures and add zero CAS records.
/// ´claim:bindings:lattice-question-costs´ Frozen input environments retain association Work of 26,221 or 43,720, with unchanged retained bytes.
/// ´test:integration:bindings-lattice-question-costs´
#[test]
fn bindings_lattice_question_costs() -> TestResult {
    for cost in COSTS {
        let mut fixture = lattice(cost.kind)?;
        let owner = source(cost.kind, "1", "original physical source")?;
        let spec = specification(&mut fixture, cost.kind, &owner)?;
        let before = fixture.frame.cas.counts();
        let mut budget = ledger()?;
        let case = LatticeDecisionCase::declare(&fixture.frame.cas, spec, &mut budget)?;
        assert_eq!(budget.usage().work, cost.question);
        assert_eq!(case.retained_payload_bytes(), cost.question_bytes);
        let inputs = case.associate_inputs(&mut budget)?;
        assert_eq!(budget.usage().work, cost.question + cost.association);
        assert_eq!(inputs.retained_payload_bytes(), cost.input_bytes);
        assert_eq!(inputs.operands().len(), cost.inputs);
        let symbols = inputs
            .operands()
            .iter()
            .map(DecisionOperand::symbols)
            .collect::<Vec<_>>();
        inputs.authenticate(&case, &symbols, &mut budget)?;
        assert_eq!(
            budget.usage().work,
            cost.question + cost.association + cost.authentication
        );
        assert_eq!(fixture.frame.cas.counts(), before);
    }
    Ok(())
}

/// Each question and association owner has one literal N/N−1 pair including prior caller spending.
/// ´claim:bindings:lattice-question-work´ Literal question and association boundaries retain prior spending and preserve the source graph on one-below refusal.
/// ´test:integration:bindings-lattice-question-work´
#[test]
fn bindings_lattice_question_work() -> TestResult {
    for cost in COSTS {
        let mut fixture = lattice(cost.kind)?;
        let owner = source(cost.kind, "1", "original physical source")?;
        let spec = specification(&mut fixture, cost.kind, &owner)?;
        let before = fixture.frame.cas.counts();
        for (work, accepted) in [(cost.question + 17, true), (cost.question + 16, false)] {
            let mut budget = prior(work)?;
            let result =
                LatticeDecisionCase::declare(&fixture.frame.cas, spec.clone(), &mut budget);
            if accepted {
                assert_eq!(result?.retained_payload_bytes(), cost.question_bytes);
                assert_eq!(budget.usage().work, work);
            } else {
                let Err(fault) = result else {
                    panic!("short physical question accepted");
                };
                work_error(&fault, false)?;
            }
            assert!(budget.usage().work >= 17);
            assert_eq!(fixture.frame.cas.counts(), before);
        }
        let case = LatticeDecisionCase::declare(&fixture.frame.cas, spec, &mut ledger()?)?;
        for (work, accepted) in [
            (cost.association + 17, true),
            (cost.association + 16, false),
        ] {
            let mut budget = prior(work)?;
            let result = case.associate_inputs(&mut budget);
            if accepted {
                assert_eq!(result?.operands().len(), cost.inputs);
                assert_eq!(budget.usage().work, work);
            } else {
                let Err(fault) = result else {
                    panic!("short input association accepted");
                };
                work_error(&fault, true)?;
            }
            assert!(budget.usage().work >= 17);
            assert_eq!(fixture.frame.cas.counts(), before);
        }
        authenticate(&case, &cost)?;
    }
    Ok(())
}

/// The independent authentication owner borrows all symbols and returns no partial validation.
fn authenticate(case: &LatticeDecisionCase, cost: &Costs) -> TestResult {
    let inputs = case.associate_inputs(&mut ledger()?)?;
    let symbols = inputs
        .operands()
        .iter()
        .map(DecisionOperand::symbols)
        .collect::<Vec<_>>();
    for (work, accepted) in [
        (cost.authentication + 17, true),
        (cost.authentication + 16, false),
    ] {
        let mut budget = prior(work)?;
        let result = inputs.authenticate(case, &symbols, &mut budget);
        if accepted {
            result?;
            assert_eq!(budget.usage().work, work);
        } else {
            work_error(&result.err().ok_or("short authentication accepted")?, false)?;
        }
        assert!(budget.usage().work >= 17);
    }
    Ok(())
}

/// One caller ledger accumulates question, association and authentication without private resets.
/// ´claim:bindings:lattice-question-cumulative-work´ One caller ledger accumulates the measured question, association and authentication costs without refunding refusal Work.
/// ´test:integration:bindings-lattice-question-cumulative-work´
#[test]
fn bindings_lattice_question_cumulative_work() -> TestResult {
    for cost in COSTS {
        let mut fixture = lattice(cost.kind)?;
        let owner = source(cost.kind, "1", "original physical source")?;
        let spec = specification(&mut fixture, cost.kind, &owner)?;
        let before = fixture.frame.cas.counts();
        let required = cost.question + cost.association + cost.authentication;
        for (work, accepted) in [(required + 17, true), (required + 16, false)] {
            let mut budget = prior(work)?;
            let case = LatticeDecisionCase::declare(&fixture.frame.cas, spec.clone(), &mut budget)?;
            let inputs = case.associate_inputs(&mut budget)?;
            let symbols = inputs
                .operands()
                .iter()
                .map(DecisionOperand::symbols)
                .collect::<Vec<_>>();
            let result = inputs.authenticate(&case, &symbols, &mut budget);
            if accepted {
                result?;
                assert_eq!(budget.usage().work, work);
            } else {
                let Err(fault) = result else {
                    panic!("short complete question accepted");
                };
                work_error(&fault, false)?;
            }
            assert_eq!(case.question(), fixture.index.question());
            assert_eq!(fixture.frame.cas.counts(), before);
            assert!(budget.usage().work >= 17);
        }
    }
    Ok(())
}

/// Exhausted returned or temporary storage refuses the entire question before publication.
/// ´claim:bindings:lattice-question-storage´
/// ´test:integration:bindings-lattice-question-storage´
#[test]
fn bindings_lattice_question_storage() -> TestResult {
    let mut fixture = lattice(2)?;
    let owner = source(2, "1", "original physical source")?;
    let spec = specification(&mut fixture, 2, &owner)?;
    let before = fixture.frame.cas.counts();
    for expected in [BudgetKind::OutputBytes, BudgetKind::StagedPayloadBytes] {
        let mut limits = Limits::default();
        if expected == BudgetKind::OutputBytes {
            limits.output_bytes = 1;
        } else {
            limits.staged_payload_bytes = 1;
        }
        let mut budget = Budget::new(limits)?;
        budget.work(17, Location::new("prior question storage"))?;
        let error = LatticeDecisionCase::declare(&fixture.frame.cas, spec.clone(), &mut budget)
            .err()
            .ok_or("short storage accepted")?;
        let DecisionError::Algebra(fault) = error else {
            return Err("wrong storage refusal".into());
        };
        assert!(matches!(fault.kind, FaultKind::Exhausted { budget, .. } if budget == expected));
        assert!(budget.usage().work >= 17);
        assert_eq!(fixture.frame.cas.counts(), before);
    }
    Ok(())
}

/// All measured boundaries include existing monotone caller Work.
fn prior(work: u64) -> TestResult<Budget> {
    let mut budget = Budget::new(Limits {
        work,
        ..Limits::default()
    })?;
    budget.work(17, Location::new("prior physical lattice work"))?;
    Ok(budget)
}

/// A symbol constructor and the physical wrapper retain their distinct error owners.
fn work_error(error: &DecisionError, symbols: bool) -> TestResult {
    let ((true, DecisionError::Symbols(AdmissionError::Algebra(fault)))
    | (false, DecisionError::Algebra(fault))) = (symbols, error)
    else {
        return Err("wrong Work refusal owner".into());
    };
    assert_work(fault);
    Ok(())
}

/// Verify the actual resource checker instead of accepting an arbitrary construction error.
fn assert_work(fault: &Fault) {
    assert!(matches!(
        fault.kind,
        FaultKind::Exhausted {
            budget: BudgetKind::Work,
            ..
        }
    ));
}

/// Equal lattice requests retain their local receipts after unrelated graph admission.
/// ´test:integration:bindings-lattice-unrelated-growth´
#[test]
fn bindings_lattice_unrelated_growth() -> TestResult {
    use nrz_cas::{
        domain::HeaderDraft,
        syntax::{AtomicSort, Declaration, Draft, Environment, Field, Sort},
    };
    let run = |grow: bool| -> TestResult<[u64; 3]> {
        let mut fixture = lattice(2)?;
        let owner = source(2, "1", "original physical source")?;
        let spec = specification(&mut fixture, 2, &owner)?;
        if grow {
            fixture.frame.cas.admit(
                &[Draft::Header(HeaderDraft::Core(Environment {
                    declarations: vec![Declaration {
                        key: "unrelated-lattice-control".into(),
                        display_name: "unrelated lattice control".into(),
                        sort: Sort::Value(AtomicSort::Scalar(Field::Real)),
                    }],
                    ..Environment::default()
                }))],
                &mut ledger()?,
            )?;
        }
        let mut question = ledger()?;
        let case = LatticeDecisionCase::declare(&fixture.frame.cas, spec, &mut question)?;
        let mut association = ledger()?;
        let inputs = case.associate_inputs(&mut association)?;
        let symbols = inputs
            .operands()
            .iter()
            .map(DecisionOperand::symbols)
            .collect::<Vec<_>>();
        let mut authentication = ledger()?;
        inputs.authenticate(&case, &symbols, &mut authentication)?;
        Ok([question, association, authentication].map(|budget| budget.usage().work))
    };
    assert_eq!(run(false)?, run(true)?);
    Ok(())
}

/// A separate admitted declaration changes the ambient store without changing a question.
fn add_unrelated(cas: &mut nrz_cas::Cas) -> TestResult {
    use nrz_cas::{
        domain::HeaderDraft,
        syntax::{AtomicSort, Declaration, Draft, Environment, Field, Sort},
    };
    cas.admit(
        &[Draft::Header(HeaderDraft::Core(Environment {
            declarations: vec![Declaration {
                key: "unrelated-owner-prefix".into(),
                display_name: "unrelated owner prefix".into(),
                sort: Sort::Value(AtomicSort::Scalar(Field::Real)),
            }],
            ..Environment::default()
        }))],
        &mut ledger()?,
    )?;
    Ok(())
}

/// Give each independent owner a fresh ledger, optionally exhausted by prior spending.
fn owner_meter(mode: u8, index: usize) -> TestResult<Budget> {
    match mode {
        0 => ledger(),
        1 => prior(17),
        2 => prior([18, 18, 18, 18, 19, 23, 18][index]),
        _ => Err("unknown owner limit mode".into()),
    }
}

/// Collect all seven owner receipts from the same semantic fixture.
fn owner_receipts(grow: bool, mode: u8) -> TestResult<[u64; 7]> {
    use super::lattice_physical::source_with_extra;
    use super::lattice_selection::{prepared, select};
    use nrz_bindings::DecisionCoordinate;
    use nrz_cas::lattice::LatticeConvention;
    use std::{
        rc::Rc,
        sync::{Arc, Mutex},
    };
    let owner = source_with_extra(2, "1", "original owner prefix", grow)?;
    let mut declared = owner_meter(mode, 0)?;
    let result = DecisionCoordinate::declared(Rc::clone(&owner), "axis_a", &mut declared);
    assert_eq!(result.is_err(), mode != 0);
    let mut batch = owner_meter(mode, 1)?;
    let requests = [(Rc::clone(&owner), "axis_a"), (owner, "axis_a")];
    let result = DecisionCoordinate::declared_many(&requests, &mut batch);
    assert_eq!(result.is_err(), mode != 0);

    let mut fixture = lattice(2)?;
    let physical = source_with_extra(2, "1", "original physical source", grow)?;
    let spec = specification(&mut fixture, 2, &physical)?;
    if grow {
        add_unrelated(&mut fixture.frame.cas)?;
    }
    let mut declaration = owner_meter(mode, 2)?;
    let result = LatticeDecisionCase::declare(&fixture.frame.cas, spec.clone(), &mut declaration);
    assert_eq!(result.is_err(), mode != 0);
    let case = LatticeDecisionCase::declare(&fixture.frame.cas, spec, &mut ledger()?)?;
    let mut association = owner_meter(mode, 3)?;
    let result = case.associate_inputs(&mut association);
    assert_eq!(result.is_err(), mode != 0);
    let inputs = case.associate_inputs(&mut ledger()?)?;
    let symbols = inputs
        .operands()
        .iter()
        .map(DecisionOperand::symbols)
        .collect::<Vec<_>>();
    let mut authentication = owner_meter(mode, 4)?;
    let result = inputs.authenticate(&case, &symbols, &mut authentication);
    assert_eq!(result.is_err(), mode != 0);

    let mut selection = prepared(2, LatticeConvention::Floor)?;
    if grow {
        add_unrelated(&mut selection.fixture.frame.cas)?;
    }
    let witness = select(&mut selection)?;
    let outputs = selection
        .fixture
        .frame
        .cas
        .lattice_selection_outputs(&witness, &mut ledger()?)?;
    let graph = Arc::new(Mutex::new(selection.fixture.frame.cas));
    let mut admission = owner_meter(mode, 5)?;
    let result = selection.case.admit(
        Arc::clone(&graph),
        &outputs,
        selection.case.attachment(),
        &mut admission,
    );
    assert_eq!(result.is_err(), mode != 0);
    let selected =
        selection
            .case
            .admit(graph, &outputs, selection.case.attachment(), &mut ledger()?)?;
    let mut site = owner_meter(mode, 6)?;
    let result = selected.site(&mut site);
    assert_eq!(result.is_err(), mode != 0);
    Ok([
        declared,
        batch,
        declaration,
        association,
        authentication,
        admission,
        site,
    ]
    .map(|budget| budget.usage().work))
}

/// Each owner preserves the exact entry refusal after seventeen prior Work.
/// ´test:integration:bindings-lattice-owner-prefixes´
#[test]
fn bindings_lattice_owner_prefixes() -> TestResult {
    assert_eq!(owner_receipts(false, 1)?, [17; 7]);
    assert_eq!(owner_receipts(false, 2)?, [18, 18, 18, 18, 19, 23, 18]);
    let accepted = owner_receipts(false, 0)?;
    assert_eq!(accepted[0], 6_771);
    assert_eq!(accepted[1], 6_778);
    assert_eq!(accepted[2], 32_654);
    assert_eq!(accepted[3], 43_720);
    assert_eq!(accepted[4], 17);
    assert_eq!(accepted[5], 2_232);
    assert_eq!(accepted[6], 4);
    Ok(())
}

/// Unrelated graph growth and trace observation preserve accepted and refused receipts.
/// ´test:integration:bindings-lattice-all-owners-observation´
#[test]
fn bindings_lattice_all_owners_observation() -> TestResult {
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
    let events = Arc::new(AtomicUsize::new(0));
    let enabled = tracing::subscriber::with_default(Enabled(Arc::clone(&events)), || {
        tracing::callsite::rebuild_interest_cache();
        Ok::<_, Box<dyn std::error::Error>>([owner_receipts(true, 0)?, owner_receipts(true, 2)?])
    })?;
    assert!(events.load(Ordering::Relaxed) > 0);
    let disabled =
        tracing::subscriber::with_default(tracing::subscriber::NoSubscriber::new(), || {
            Ok::<_, Box<dyn std::error::Error>>([
                owner_receipts(false, 0)?,
                owner_receipts(false, 2)?,
            ])
        })?;
    assert_eq!(enabled, disabled);
    Ok(())
}

/// Outer batch and matrix ceilings refuse after only reached owner and child debits.
/// ´test:integration:bindings-lattice-ceiling-order´
#[test]
fn bindings_lattice_ceiling_order() -> TestResult {
    use super::lattice_selection::{prepared, select};
    use nrz_bindings::DecisionCoordinate;
    use nrz_cas::lattice::LatticeConvention;
    use std::{
        rc::Rc,
        sync::{Arc, Mutex},
    };
    let owner = source(2, "1", "original ceiling source")?;
    let mut batch = Budget::new(Limits {
        vertices: 1,
        ..Limits::default()
    })?;
    batch.work(17, Location::new("prior batch ceiling"))?;
    let requests = [(Rc::clone(&owner), "axis_a"), (owner, "axis_a")];
    assert!(matches!(
        DecisionCoordinate::declared_many(&requests, &mut batch),
        Err(DecisionError::Algebra(Fault {
            kind: FaultKind::Exhausted {
                budget: BudgetKind::Vertices,
                ..
            },
            ..
        }))
    ));
    assert_eq!(batch.usage().work, 18);

    let mut fixture = lattice(2)?;
    let owner = source(2, "1", "original matrix source")?;
    let spec = specification(&mut fixture, 2, &owner)?;
    let case = LatticeDecisionCase::declare(&fixture.frame.cas, spec, &mut ledger()?)?;
    let mut association = Budget::new(Limits {
        matrix_entries: 3,
        ..Limits::default()
    })?;
    association.work(17, Location::new("prior matrix association"))?;
    assert!(matches!(
        case.associate_inputs(&mut association),
        Err(DecisionError::Algebra(Fault {
            kind: FaultKind::Exhausted {
                budget: BudgetKind::MatrixEntries,
                ..
            },
            ..
        }))
    ));
    assert_eq!(association.usage().work, 18);

    let mut selection = prepared(2, LatticeConvention::Floor)?;
    let witness = select(&mut selection)?;
    let outputs = selection
        .fixture
        .frame
        .cas
        .lattice_selection_outputs(&witness, &mut ledger()?)?;
    let graph = Arc::new(Mutex::new(selection.fixture.frame.cas));
    let mut admission = Budget::new(Limits {
        matrix_entries: 3,
        ..Limits::default()
    })?;
    admission.work(17, Location::new("prior matrix admission"))?;
    assert!(matches!(
        selection
            .case
            .admit(graph, &outputs, selection.case.attachment(), &mut admission),
        Err(DecisionError::Algebra(Fault {
            kind: FaultKind::Exhausted {
                budget: BudgetKind::MatrixEntries,
                ..
            },
            ..
        }))
    ));
    assert_eq!(admission.usage().work, 23);
    Ok(())
}
