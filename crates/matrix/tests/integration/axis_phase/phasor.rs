// SPDX-License-Identifier: AGPL-3.0-only
//! Original LC impedance blocks feed the predeclared consumers without a surrogate scalar import.

use super::{TestResult, contains, enclosure, fixture, ledger, scalar};
use nrz_bindings::readings::algebra::{FaultKind, limits::BudgetKind};
use nrz_bindings::{AxisPhaseImpedance, AxisPhaseOutcome, Budget};
use nrz_matrix::{
    AxisPhasePlan, Binding, DecisionSnapshotError, ExecutionLimits, Extent, Heap, HeapLimits,
    LiveDecisionError, PhasorError, PreparedAxisPhase, PublishedAxisPhase,
};
use nrz_scalar::{ArithmeticContext, LiteralLimits, Scalar};

/// Actual fixed physical equation and source, beside the independent original sign declaration.
pub(super) struct BlockCase<P: Scalar> {
    /// Original target and correspondence hypothesis declared before numerical use.
    pub(super) source: super::fixture::Fixture,
    /// Existing original whole block, selected copies and all source companions.
    pub(super) physical: crate::phasor_solve_testing::Case<P>,
    /// Predeclared exact connection to that original equation's fixed impedance.
    declaration: AxisPhaseImpedance,
    /// Complete original copy inventory prepared before any consumer attempt.
    operand: nrz_matrix::PhasorOperand<P>,
    /// One shared certified pi region for both branches.
    pub(super) plan: AxisPhasePlan<P>,
    /// Original arithmetic proof revision.
    pub(super) context: ArithmeticContext,
}

impl<P: Scalar + 'static> BlockCase<P> {
    /// The fixed physical map and original sign expression are declared independently.
    pub(super) fn new(
        frequency: i64,
        reactance: i64,
        radius: &str,
        rounded: bool,
    ) -> TestResult<Self> {
        let source = fixture(frequency)?;
        let physical = crate::phasor_solve_testing::fixed_case(
            reactance,
            scalar(radius)?,
            rounded,
            &mut crate::phasor_solve_testing::resources::fresh_budget()?,
        )?;
        let declaration = AxisPhaseImpedance::new(
            source.case.clone(),
            physical.definition.clone(),
            &mut ledger()?,
        )?;
        let context = ArithmeticContext::new()?;
        let pi = super::super::pi_conversion::pi::<P>(&context, &mut ledger()?)?;
        let plan = AxisPhasePlan::new(
            source.case.clone(),
            &pi,
            LiteralLimits::new(32, 32, 1024),
            &context,
            &mut ledger()?,
        )?;
        let operand = physical.operands(&mut ledger()?)?[0].clone();
        Ok(Self {
            source,
            physical,
            declaration,
            operand,
            plan,
            context,
        })
    }
    /// Every copied center and radius is captured only after its complete exact association matches.
    pub(super) fn prepare(
        &self,
        lower: &str,
        upper: &str,
        budget: &mut Budget,
    ) -> TestResult<PreparedAxisPhase<P>> {
        let frozen = self.physical.heap.freeze_phasor_axis_phase_input(
            &self.declaration,
            &self.operand,
            budget,
        )?;
        Ok(self
            .physical
            .heap
            .prepare_axis_phase(
                frozen,
                &mut self.source.case.attempts(1),
                &enclosure(&self.source, lower, upper)?,
                &self.plan,
                &self.context,
                budget,
            )
            .map_err(|cause| format!("original block preparation [{lower},{upper}]: {cause:?}"))?)
    }
    /// Publication adds only one dependent external authority to the existing original source.
    pub(super) fn publish(
        &self,
        lower: &str,
        upper: &str,
        budget: &mut Budget,
    ) -> TestResult<PublishedAxisPhase<P>> {
        Ok(self
            .physical
            .heap
            .publish_axis_phase(self.prepare(lower, upper, budget)?, budget)?)
    }
}

/// Phasor capture prepays the same selected copies across unrelated retained provenance.
/// ´test:integration:lc-axis-phase-phasor-provenance-locality´
#[test]
fn lc_axis_phase_phasor_provenance_locality() -> TestResult {
    inventory::<f32>()?;
    inventory::<f64>()?;
    let mut baseline = None;
    let mut usages = Vec::new();
    for unrelated in [0, 8] {
        let mut case = BlockCase::<f64>::new(1000, -75, "0.25", true)?;
        for _ in 0..unrelated {
            let source = case.physical.heap.import_represented(
                Extent::new(1, 1)?,
                &nrz_bindings::Descriptor::ratio(),
                &[2.0_f64],
            )?;
            let bound = Binding::new(
                crate::binding_testing::operation(1, 1)?,
                vec![source.value()],
                ExecutionLimits::default(),
            )
            .validate(&mut case.physical.heap)?;
            let candidate = bound.evaluate(bound.normalized_inputs()?)?;
            bound.publish(candidate)?;
        }
        usages.push(case.physical.heap.provenance_usage());
        let mut budget = ledger()?;
        case.physical.heap.freeze_phasor_axis_phase_input(
            &case.declaration,
            &case.operand,
            &mut budget,
        )?;
        let exact = budget.usage().work;
        if let Some(expected) = baseline {
            assert_eq!(exact, expected);
        } else {
            baseline = Some(exact);
        }
        for (limit, accepted) in [(exact, true), (exact - 1, false)] {
            let mut budget = Budget::new(nrz_bindings::Limits {
                work: limit,
                ..nrz_bindings::Limits::default()
            })?;
            let result = case.physical.heap.freeze_phasor_axis_phase_input(
                &case.declaration,
                &case.operand,
                &mut budget,
            );
            assert_eq!(result.is_ok(), accepted);
            if accepted {
                assert_eq!(budget.usage().work, exact);
            } else {
                assert!(matches!(
                    result,
                    Err(DecisionSnapshotError::Phasor(phasor_error))
                        if matches!(&*phasor_error, PhasorError::Exact(fault)
                            if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, .. }))
                ));
            }
        }
    }
    assert_eq!(usages[1].work() - usages[0].work(), 8 * 3);
    assert_eq!(usages[1].records() - usages[0].records(), 8 * 2);
    assert_eq!(baseline, Some(474));
    Ok(())
}

/// One source, eight cells, two blocks and eight projections, two radii per cell,
/// two discrepancies and six identity lengths per block or scalar projection.
fn inventory<P: Scalar + 'static>() -> TestResult {
    use nrz_bindings::{Limits, readings::algebra::Location};
    let case = BlockCase::<P>::new(1000, -75, "0.25", true)?;
    let heap = &case.physical.heap;
    let freeze = |budget: &mut Budget| {
        heap.freeze_phasor_axis_phase_input(&case.declaration, &case.operand, budget)
    };
    let frozen = freeze(&mut ledger()?)?;
    let seen = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
    let mut observed = ledger()?;
    crate::observer_dispatch::with_observer(
        InventoryObserver(std::sync::Arc::clone(&seen)),
        || {
            tracing::callsite::rebuild_interest_cache();
            heap.check_axis_phase_input(&frozen, &mut observed)
        },
    )?;
    assert!(seen.load(std::sync::atomic::Ordering::Relaxed));
    let bytes = frozen.retained_payload_bytes();
    for (stage, output) in [(bytes - 1, bytes), (bytes, bytes - 1)] {
        let mut budget = Budget::new(Limits {
            work: 1,
            staged_payload_bytes: stage,
            output_bytes: output,
            ..Limits::default()
        })?;
        let Err(DecisionSnapshotError::Resources(fault)) = freeze(&mut budget) else {
            return Err("expected snapshot byte refusal".into());
        };
        let expected = if stage < bytes {
            BudgetKind::StagedPayloadBytes
        } else {
            BudgetKind::OutputBytes
        };
        assert!(matches!(fault.kind, FaultKind::Exhausted { budget, .. } if budget == expected));
        assert_eq!(budget.usage().work, 1);
    }
    let block = 4 + 4 + 1 + 4 + 4 + 4;
    let projection = 1 + 4 + 1 + 1 + 1 + 1;
    let identity = 2 * block + (8 + 16) * projection;
    let remainder = 1 + (8 + 10) + (16 + 16) + 16 + 2 * (1 + 2 + 2) + identity;
    assert_eq!(observed.usage().work, remainder + 1);
    let mut child = ledger()?;
    case.declaration
        .authenticate(case.operand.whole().adapter().representation(), &mut child)?;
    let prefix = 1 + child.usage().work;
    for (limit, spent) in [
        (0, 0),
        (1, 1),
        (prefix + remainder - 1, prefix),
        (prefix + remainder, prefix + remainder),
    ] {
        let mut budget = Budget::new(Limits {
            work: limit,
            ..Limits::default()
        })?;
        assert!(freeze(&mut budget).is_err());
        assert_eq!(budget.usage().work, spent);
    }
    for available in [0, 1, remainder, remainder + 1] {
        let mut budget = Budget::new(Limits {
            work: 17 + available,
            ..Limits::default()
        })?;
        budget.work(17, Location::new("earlier axis work"))?;
        let result = heap.check_axis_phase_input(&frozen, &mut budget);
        assert_eq!(result.is_ok(), available > remainder);
        let spent = if result.is_ok() {
            available
        } else {
            available.min(1)
        };
        assert_eq!(budget.usage().work, 17 + spent);
    }
    Ok(())
}

/// Both stored reactance copies keep their actual rounding errors in both scalar formats.
/// ´test:integration:lc-axis-phase-original-block-twins´
#[test]
fn lc_axis_phase_original_block_twins() -> TestResult {
    twins::<f32>()?;
    twins::<f64>()
}

/// Separate rounded signed copies cannot be replaced by one preferred center.
fn twins<P: Scalar + 'static>() -> TestResult {
    for (frequency, reactance, lower, upper, expected) in [
        (1000, -75, "-76", "-74", AxisPhaseOutcome::Negative),
        (4000, 75, "74", "76", AxisPhaseOutcome::Positive),
    ] {
        for rounded in [false, true] {
            let case = BlockCase::<P>::new(frequency, reactance, "0.25", rounded)?;
            let usage = case.physical.heap.provenance_usage();
            let published = case.publish(lower, upper, &mut ledger()?)?;
            assert_eq!(case.physical.heap.provenance_usage(), usage);
            assert_eq!(
                published
                    .current(&case.physical.heap, &case.context, &mut ledger()?)?
                    .outcome(),
                expected
            );
            assert!(published.inputs().phasor().is_some());
            assert_eq!(published.inputs().operands().len(), 0);
            let phase = published.phase(&case.physical.heap, &case.context, &mut ledger()?)?;
            let positive = if expected == AxisPhaseOutcome::Negative {
                phase.negated()
            } else {
                phase
            };
            contains(
                positive,
                super::super::pi_conversion::oracle::factor(1, 2, false, 56)?,
            )?;
            assert!(
                published
                    .current(&case.physical.heap, &case.context, &mut ledger()?)?
                    .reciprocal()
                    .ok_or("original nonzero")?
                    .is_discharged()
            );
            assert!(
                published
                    .reciprocal(&case.physical.heap, &case.context, &mut ledger()?)
                    .is_ok()
            );
        }
    }
    Ok(())
}

/// Zero and unresolved full boxes leave original impedance readable and current guards unchanged.
/// ´test:integration:lc-axis-phase-original-block-undefined-undecided´
#[test]
fn lc_axis_phase_original_block_undefined_undecided() -> TestResult {
    unresolved::<f32>()?;
    unresolved::<f64>()
}

/// The exact equation's fixed nonzero fact cannot authorize a zero-containing numerical divisor.
fn unresolved<P: Scalar + 'static>() -> TestResult {
    for (frequency, reactance, radius, lower, upper, expected) in [
        (2000, 0, "0", "0", "0", AxisPhaseOutcome::Undefined),
        (2000, 0, "0.25", "-1/4", "1/4", AxisPhaseOutcome::Undecided),
        (1000, -75, "76", "-152", "2", AxisPhaseOutcome::Undecided),
        (4000, 75, "76", "-2", "152", AxisPhaseOutcome::Undecided),
    ] {
        let mut case = BlockCase::<P>::new(frequency, reactance, radius, false)?;
        let original = case
            .physical
            .heap
            .reading_entries(&case.physical.bindings[0])?;
        let published = case.publish(lower, upper, &mut ledger()?)?;
        assert_eq!(
            published
                .current(&case.physical.heap, &case.context, &mut ledger()?)?
                .outcome(),
            expected
        );
        assert!(
            published
                .phase(&case.physical.heap, &case.context, &mut ledger()?)
                .is_err()
        );
        assert!(
            published
                .reciprocal(&case.physical.heap, &case.context, &mut ledger()?)
                .is_err()
        );
        let solve = case
            .physical
            .publication(&mut crate::phasor_solve_testing::resources::fresh_budget()?)?;
        let result = case.physical.heap.publish_phasor_solve(
            &solve,
            &case.context,
            &mut crate::phasor_solve_testing::resources::fresh_budget()?,
        );
        if expected == AxisPhaseOutcome::Undefined {
            assert!(matches!(result, Err(PhasorError::ZeroImpedance)));
        } else if reactance == 0 {
            assert!(matches!(result, Err(PhasorError::ReactanceNotSeparated)));
        } else {
            assert!(result.is_err());
        }
        assert_eq!(
            case.physical
                .heap
                .reading_entries(&case.physical.bindings[0])?,
            original
        );
        assert!(
            published
                .current(&case.physical.heap, &case.context, &mut ledger()?)
                .is_ok()
        );
    }
    Ok(())
}

/// Actual source and either radius-only mutation retire both continuations together.
/// ´test:integration:lc-axis-phase-original-block-retirement´
#[test]
fn lc_axis_phase_original_block_retirement() -> TestResult {
    retirement::<f32>()?;
    retirement::<f64>()
}

/// Equal center bytes are insufficient, and transient foreign-heap probes preserve current authority.
fn retirement<P: Scalar + 'static>() -> TestResult {
    for channel in [None, Some(0), Some(1)] {
        let mut case = BlockCase::<P>::new(1000, -75, "0.25", channel.is_some())?;
        let published = case.publish("-76", "-74", &mut ledger()?)?;
        let foreign = Heap::new(HeapLimits::default())?;
        assert!(
            published
                .phase(&foreign, &case.context, &mut ledger()?)
                .is_err()
        );
        assert!(
            published
                .phase(&case.physical.heap, &case.context, &mut ledger()?)
                .is_ok()
        );
        let binding = &case.physical.bindings[if channel.is_some() { 3 } else { 0 }];
        if let Some(channel) = channel {
            let parameters = binding
                .companions()
                .iter()
                .enumerate()
                .filter(|(_, companion)| {
                    companion
                        .targets()
                        .iter()
                        .any(|target| target.reading() == binding.reading())
                })
                .map(|(index, _)| index)
                .collect::<Vec<_>>();
            assert_eq!(parameters.len(), 2);
            let original = case
                .physical
                .heap
                .reading_companion_entries(binding, parameters[channel])?;
            case.physical.heap.replace_reading_companion_entries(
                binding,
                parameters[channel],
                &original,
                &mut ledger()?,
            )?;
        } else {
            let original = case.physical.heap.reading_entries(binding)?;
            case.physical
                .heap
                .replace_reading_entries(binding, &original, &mut ledger()?)?;
        }
        assert!(
            published
                .phase(&case.physical.heap, &case.context, &mut ledger()?)
                .is_err()
        );
        assert!(matches!(
            published.reciprocal(&case.physical.heap, &case.context, &mut ledger()?),
            Err(LiveDecisionError::Retired)
        ));
    }
    Ok(())
}

/// Original varying equations, substituted targets and voltage blocks cannot supply impedance authority.
/// ´test:integration:lc-axis-phase-original-block-refusals´
#[test]
fn lc_axis_phase_original_block_refusals() -> TestResult {
    let case = BlockCase::<f64>::new(1000, -75, "0.25", false)?;
    let other = fixture(4000)?;
    assert!(
        AxisPhaseImpedance::new(other.case, case.physical.definition.clone(), &mut ledger()?)
            .is_err()
    );
    let varying = crate::phasor_solve_testing::case(
        -75.0_f64,
        0.25,
        false,
        &mut crate::phasor_solve_testing::resources::fresh_budget()?,
    )?;
    assert!(
        AxisPhaseImpedance::new(case.source.case.clone(), varying.definition, &mut ledger()?)
            .is_err()
    );
    let operands = case.physical.operands(&mut ledger()?)?;
    assert!(
        case.physical
            .heap
            .freeze_phasor_axis_phase_input(&case.declaration, &operands[1], &mut ledger()?)
            .is_err()
    );
    let broad = BlockCase::<f64>::new(1000, -75, "76", false)?;
    let original = broad
        .source
        .case
        .attempts(1)
        .attempt(&enclosure(&broad.source, "-76", "-74")?, &mut ledger()?)?;
    assert!(
        original
            .reciprocal()
            .ok_or("original nonzero discharge")?
            .is_discharged()
    );
    assert!(broad.publish("-76", "-74", &mut ledger()?).is_err());
    Ok(())
}

/// Undefined phase and refused current leave an already published independent spectrum available.
/// ´test:integration:lc-axis-phase-preserves-independent-spectrum´
#[test]
fn lc_axis_phase_preserves_independent_spectrum() -> TestResult {
    independent::<f32>()?;
    independent::<f64>()
}

/// The autonomous root is evaluated once; the phase consumer retains only the driven impedance.
fn independent<P: Scalar + 'static>() -> TestResult {
    let mut case = BlockCase::<P>::new(2000, 0, "0", false)?;
    let spectral = crate::spectral_testing::Fixture::with_outputs(["5", "1/10", "1/2000"])?;
    let sources = spectral.import_into(
        &mut case.physical.heap,
        [
            [scalar("0.25")?, scalar("0.015625")?, P::ZERO],
            [scalar("0.0625")?, scalar("0.00390625")?, P::ZERO],
        ],
        &mut ledger()?,
    )?;
    let plan = spectral.plan(sources, &mut ledger()?)?;
    let publication = spectral.publication(plan, &mut ledger()?)?;
    let spectrum =
        case.physical
            .heap
            .publish_lc_spectrum(&publication, &case.context, &mut ledger()?)?;
    let before = spectrum.reading(0, &case.physical.heap, &case.context, &mut ledger()?)?[1];
    let phase = case.publish("0", "0", &mut ledger()?)?;
    assert!(matches!(
        phase.phase(&case.physical.heap, &case.context, &mut ledger()?),
        Err(LiveDecisionError::UndefinedPhase)
    ));
    let after = spectrum.reading(0, &case.physical.heap, &case.context, &mut ledger()?)?[1];
    assert_eq!(before.center, after.center);
    assert_eq!(before.total, after.total);
    assert_eq!(before.error, after.error);
    assert!(
        case.physical
            .heap
            .reading_entries(&case.physical.bindings[0])
            .is_ok()
    );
    Ok(())
}

/// Inspect the selected group traversal without recording its multiplicity.
struct InventoryObserver(std::sync::Arc<std::sync::atomic::AtomicBool>);

impl tracing::Subscriber for InventoryObserver {
    fn enabled(&self, _: &tracing::Metadata<'_>) -> bool {
        true
    }
    fn new_span(&self, _: &tracing::span::Attributes<'_>) -> tracing::span::Id {
        tracing::span::Id::from_u64(1)
    }
    fn record(&self, _: &tracing::span::Id, _: &tracing::span::Record<'_>) {}
    fn record_follows_from(&self, _: &tracing::span::Id, _: &tracing::span::Id) {}
    fn enter(&self, _: &tracing::span::Id) {}
    fn exit(&self, _: &tracing::span::Id) {}
    fn event(&self, event: &tracing::Event<'_>) {
        if event.metadata().name() == "nrz.layout" {
            let mut fields = InventoryFields::default();
            event.record(&mut fields);
            if fields.operation {
                assert!(fields.family && fields.groups);
                assert_eq!(fields.complete, Some(true));
                assert_eq!(fields.loss, Some(false));
                self.0.store(true, std::sync::atomic::Ordering::Relaxed);
            }
        }
    }
}

/// Check the identity, unit and integrity of the observed visit.
#[derive(Default)]
struct InventoryFields {
    family: bool,
    operation: bool,
    groups: bool,
    complete: Option<bool>,
    loss: Option<bool>,
}

impl tracing::field::Visit for InventoryFields {
    fn record_str(&mut self, field: &tracing::field::Field, value: &str) {
        match field.name() {
            "family" => self.family = value == "matrix.axis_phase",
            "operation" => self.operation = value == "phasor inventory",
            "unit" => self.groups = value == "groups",
            _ => {}
        }
    }
    fn record_bool(&mut self, field: &tracing::field::Field, value: bool) {
        match field.name() {
            "complete" => self.complete = Some(value),
            "loss" => self.loss = Some(value),
            _ => {}
        }
    }
    fn record_debug(&mut self, _: &tracing::field::Field, _: &dyn std::fmt::Debug) {}
}
