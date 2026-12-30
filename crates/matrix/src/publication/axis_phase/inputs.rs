// SPDX-License-Identifier: AGPL-3.0-only
//! Native scalar and original phasor inputs retain their complete source and companion closure.

use super::AT;
use crate::publication::decision_inputs;
use crate::{
    Coverage, DecisionInputSnapshot, DecisionSnapshotError, Heap, HeapError, PhasorOperand,
    ValueBinding,
};
use nrz_bindings::{
    AxisPhaseCase, AxisPhaseImpedance, Budget, DecisionError, readings::algebra::limits::BudgetKind,
};
use nrz_scalar::Scalar;

/// Complete original block and exact association, with every separately rounded copy.
#[derive(Debug)]
struct PhasorInput<P: Scalar> {
    /// Sealed original physical/CAS association, prepared before any numerical read.
    declaration: AxisPhaseImpedance,
    /// Whole-family and every original selected copy retain the existing live group.
    operand: PhasorOperand<P>,
    /// Per-copy center, total and numerical radius in logical-column order.
    coordinates: [[P; 3]; 4],
    /// Captured complete deterministic coverage.
    coverage: Coverage,
}

/// One immutable original association and its complete numerical dependency closure.
#[derive(Debug)]
pub struct FrozenAxisPhaseInput<P: Scalar> {
    /// Allocating heap authority, separate from portable mathematical proof.
    scope: u64,
    /// Original physical source, sign case and both continuations.
    case: AxisPhaseCase,
    /// Native scalar inventory, empty for an original phasor source.
    operands: Vec<DecisionInputSnapshot<P>>,
    /// Original complete phasor, absent for native scalar input.
    phasor: Option<Box<PhasorInput<P>>>,
    /// Fixed owned snapshot allowance.
    bytes: u64,
}

impl<P: Scalar> FrozenAxisPhaseInput<P> {
    /// Original question and complete designated symbol bundle.
    #[must_use]
    pub const fn case(&self) -> &AxisPhaseCase {
        &self.case
    }
    /// Historical native scalar inventory; empty when the input is a complete phasor block.
    #[must_use]
    pub fn operands(&self) -> &[DecisionInputSnapshot<P>] {
        &self.operands
    }
    /// Historical complete original phasor inventory, when this source uses the block route.
    #[must_use]
    pub fn phasor(&self) -> Option<&PhasorOperand<P>> {
        self.phasor.as_ref().map(|source| &source.operand)
    }
    /// Original predeclared physical association for the complete impedance block.
    #[must_use]
    pub fn impedance(&self) -> Option<&AxisPhaseImpedance> {
        self.phasor.as_ref().map(|source| &source.declaration)
    }
    /// Fixed owned snapshot allowance, excluding original declaration owners.
    #[must_use]
    pub const fn retained_payload_bytes(&self) -> u64 {
        self.bytes
    }
    /// Every actual stored copy remains separate until the numerical containment check.
    pub(super) fn coordinates(&self) -> ([[P; 3]; 4], Coverage) {
        self.phasor.as_ref().map_or_else(
            || {
                let source = &self.operands[0];
                let [center, total, error] = source.coordinates();
                (
                    [
                        [P::ZERO; 3],
                        [center, total, error],
                        [-center, total, error],
                        [P::ZERO; 3],
                    ],
                    source.input().coverage,
                )
            },
            |source| (source.coordinates, source.coverage),
        )
    }
}

impl Heap {
    /// Freeze the predeclared normalized-reactance input and both companions under one borrow.
    /// # Errors
    /// Refuses foreign symbols, selections without native scalar coverage, stale inputs,
    /// missing radius channels and cumulative resources without reserving any output.
    pub fn freeze_axis_phase_input<P: Scalar + 'static>(
        &self,
        case: &AxisPhaseCase,
        input: &ValueBinding<P>,
        budget: &mut Budget,
    ) -> Result<FrozenAxisPhaseInput<P>, DecisionSnapshotError> {
        let bytes = decision_inputs::snapshot_bytes::<P, FrozenAxisPhaseInput<P>>(1)?;
        let operands = decision_inputs::capture(
            self,
            std::slice::from_ref(input),
            bytes,
            budget,
            |symbols, budget| {
                let [symbols] = symbols else {
                    return Err(DecisionError::Association);
                };
                case.authenticate(symbols, budget)
            },
        )?;
        if operands.len() != 1 {
            return Err(HeapError::Capacity.into());
        }
        Ok(FrozenAxisPhaseInput {
            scope: self.scope,
            case: case.clone(),
            operands,
            phasor: None,
            bytes,
        })
    }
    /// Capture the actual original impedance block and every copy's separate radius versions.
    /// # Errors
    /// Refuses substituted families, stale sources, incomplete companions or caller limits.
    pub fn freeze_phasor_axis_phase_input<P: Scalar + 'static>(
        &self,
        declaration: &AxisPhaseImpedance,
        operand: &PhasorOperand<P>,
        budget: &mut Budget,
    ) -> Result<FrozenAxisPhaseInput<P>, DecisionSnapshotError> {
        budget.work(1, AT)?;
        let bytes =
            u64::try_from(size_of::<FrozenAxisPhaseInput<P>>() + size_of::<PhasorInput<P>>())
                .map_err(|_| HeapError::Capacity)?;
        budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
        budget.check(BudgetKind::OutputBytes, bytes, AT)?;
        declaration
            .authenticate(operand.whole().adapter().representation(), budget)
            .map_err(|cause| DecisionSnapshotError::Association(Box::new(cause)))?;
        charge_phasor_scan(self.limits.group_extent, operand, budget)?;
        let (coordinates, coverage) = operand
            .axis_coordinates(self, budget)
            .map_err(|cause| DecisionSnapshotError::Phasor(Box::new(cause)))?;
        Ok(FrozenAxisPhaseInput {
            scope: self.scope,
            case: declaration.case().clone(),
            operands: Vec::new(),
            phasor: Some(Box::new(PhasorInput {
                declaration: declaration.clone(),
                operand: operand.clone(),
                coordinates,
                coverage,
            })),
            bytes,
        })
    }
    /// Validate the complete original lease, including source-only and radius-only changes.
    /// # Errors
    /// Refuses foreign heaps, stale source/companion versions and exhausted resources.
    pub fn check_axis_phase_input<P: Scalar + 'static>(
        &self,
        frozen: &FrozenAxisPhaseInput<P>,
        budget: &mut Budget,
    ) -> Result<(), DecisionSnapshotError> {
        decision_inputs::check(self, frozen.scope, &frozen.operands, budget)?;
        if let Some(source) = &frozen.phasor {
            charge_phasor_scan(self.limits.group_extent, &source.operand, budget)?;
            for copy in std::iter::once(source.operand.whole()).chain(source.operand.copies()) {
                self.validate_reading(copy)
                    .map_err(|cause| DecisionSnapshotError::Phasor(Box::new(cause.into())))?;
            }
        }
        Ok(())
    }
}

/// Admit the selected closure once per capture or independent validation.
fn charge_phasor_scan<P: Scalar>(
    limit: u64,
    operand: &PhasorOperand<P>,
    budget: &mut Budget,
) -> Result<(), DecisionSnapshotError> {
    let group = &operand.whole().group;
    if group.complete_extent > limit {
        return Err(HeapError::Capacity.into());
    }
    let mut work = 0_u64;
    for group in std::iter::once(group).chain(group.antecedents.iter().map(|source| &source.group))
    {
        group_scan(group, &mut work)?;
    }
    let before = budget.usage().work;
    let paid = budget.with_work_phase("matrix.axis_phase", "phasor inventory", |ledger| {
        ledger.work(work, AT)
    });
    tracing::event!(name: "nrz.layout", target: "nrz::work", tracing::Level::TRACE,
        family = "matrix.axis_phase", operation = "phasor inventory",
        tariff_revision = 1_u64, phase = "measure", action = "group-header",
        count = group.antecedents.len() + 1, unit = "groups",
        interval_start = before, interval_end = budget.usage().work,
        outcome = if paid.is_ok() { "accepted" } else { "refused" },
        complete = true, loss = false);
    paid?;
    Ok(())
}

/// Add logical slots without exposing a partial debit on overflow.
fn add(work: &mut u64, slots: usize) -> Result<(), HeapError> {
    *work = work.checked_add(count(slots)?).ok_or(HeapError::Capacity)?;
    Ok(())
}

/// Count each group occurrence, including repeated sources. Admission bounds comparison effort.
fn group_scan(group: &crate::binding::live::Group, work: &mut u64) -> Result<(), HeapError> {
    add(work, 1)?;
    add(work, group.coverage.entries().len())?;
    add(work, group.coverage.readings().len())?;
    add(work, group.companions.len())?;
    add(work, group.native.len())?;
    add(work, group.copies.len())?;
    for adapter in group.coverage.readings() {
        reading_cost(adapter.reading(), work)?;
    }
    for companion in &group.companions {
        add(work, companion.entries().len())?;
        add(work, companion.targets().len())?;
        for target in companion.targets() {
            reading_cost(target.reading(), work)?;
        }
    }
    for copy in &group.copies {
        add(work, copy.entries().len())?;
        add(work, copy.parameters().len())?;
    }
    Ok(())
}

/// Count logical reading identity slots without traversing numerical values.
fn reading_cost(
    reading: &nrz_bindings::readings::PhysicalReading,
    work: &mut u64,
) -> Result<(), HeapError> {
    for slots in [
        reading.entries().len(),
        reading.family().entries().len(),
        reading.family().original_entries().len(),
        reading.selection().indices().len(),
        reading.map().coefficients().len(),
        reading.map().offsets().len(),
    ] {
        add(work, slots)?;
    }
    Ok(())
}

/// Native counts never truncate into a smaller declared allowance.
fn count(value: usize) -> Result<u64, HeapError> {
    u64::try_from(value).map_err(|_| HeapError::Capacity)
}

/// A count beyond the ledger range refuses before any prefix can be charged.
/// ´test:unit:axis-phase-inventory-overflow´
#[cfg(test)]
#[test]
fn axis_phase_inventory_overflow() {
    let mut total = u64::MAX - 1;
    assert!(matches!(add(&mut total, 2), Err(HeapError::Capacity)));
    assert_eq!(total, u64::MAX - 1);
}
