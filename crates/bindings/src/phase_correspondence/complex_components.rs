// SPDX-License-Identifier: AGPL-3.0-only
//! Checked numerical sources for the exact Real and Imag projections of a phase target.

use std::{mem::size_of, rc::Rc};

use crate::{
    BindingSymbols, PhaseCorrespondenceError,
    readings::{PhysicalReading, ProjectionSpace, ReadingError, ReadingRelation},
};
use nrz_cas::{
    Location, PhaseSource,
    limits::{Budget, BudgetKind},
};

use super::CheckedPhasePreparationAuthority;

/// Resource location for the two ordered component correspondence slots.
const AT: Location = Location::new("bindings complex phase components");

/// One proposed numerical reading for an original Complex component.
#[derive(Clone, Copy, Debug)]
pub struct ComplexPhaseComponent<'a> {
    /// Checked value and error declaration for this numerical reading.
    pub symbols: &'a BindingSymbols,
    /// Entry selected from that reading.
    pub entry: u32,
    /// Exact equality from the original component to that entry.
    pub relation: &'a ReadingRelation,
}

/// Sealed ordered numerical readings of an original Complex phase target.
#[derive(Clone, Debug)]
pub struct CheckedComplexPhaseComponents {
    /// The original target reading, retained by identity.
    reading: Rc<PhysicalReading>,
    /// Original Real and Imag component numerical declarations.
    components: [BindingSymbols; 2],
    /// Selected entry in each numerical declaration.
    selections: [usize; 2],
    /// Retained exact relations and their portable evidence.
    relations: [ReadingRelation; 2],
    /// Concrete direct footprint, including exported proof bytes.
    bytes: u64,
}

impl CheckedComplexPhaseComponents {
    /// Check both original projections against ordered numerical reading entries.
    ///
    /// Wrapper Work is one entry plus two visits per supplied component. All
    /// reading and CAS child charges remain cumulative on the same ledger.
    ///
    /// # Errors
    /// Refuses a foreign store, replaced reading, swapped component, changed
    /// projection, open equality, missing error symbol or exhausted resources.
    pub fn new(
        authority: &Rc<CheckedPhasePreparationAuthority>,
        reading: &Rc<PhysicalReading>,
        components: [ComplexPhaseComponent<'_>; 2],
        budget: &mut Budget,
    ) -> Result<Self, PhaseCorrespondenceError> {
        let mut inspected = 0_u64;
        let admitted = budget
            .work(5, AT)
            .map_err(PhaseCorrespondenceError::from)
            .and_then(|()| Self::check(authority, reading, components, budget, &mut inspected));
        tracing::event!(
            name: "nrz.layout",
            target: "nrz::work",
            tracing::Level::TRACE,
            family = "bindings.phase",
            operation = "complex phase components",
            tariff_revision = 1_u64,
            phase = "admission",
            action = "metadata-visit",
            count = inspected,
            unit = "records",
            outcome = if admitted.is_ok() { "completed" } else { "refused" },
            complete = true,
            loss = false
        );
        admitted
    }

    /// Validate the two ordered components and retain their portable proofs.
    fn check(
        authority: &Rc<CheckedPhasePreparationAuthority>,
        reading: &Rc<PhysicalReading>,
        components: [ComplexPhaseComponent<'_>; 2],
        budget: &mut Budget,
        inspected: &mut u64,
    ) -> Result<Self, PhaseCorrespondenceError> {
        let cas = authority
            .complex_store()
            .ok_or(PhaseCorrespondenceError::Source)?;
        authority.check_expected_complex_reading(reading, budget)?;
        let super::PhaseCorrespondenceInner::ComplexReading {
            reading: original, ..
        } = &authority.input().meaning().correspondence().0
        else {
            return Err(PhaseCorrespondenceError::Source);
        };
        if !Rc::ptr_eq(original, reading) {
            return Err(PhaseCorrespondenceError::Source);
        }
        let PhaseSource::ComplexTarget { a, b, .. } = authority
            .input()
            .meaning()
            .correspondence()
            .source()
            .source()
        else {
            return Err(PhaseCorrespondenceError::Source);
        };
        let expected = [a, b];
        let mut selections = [0_usize; 2];
        let mut exports = 0_u64;
        for (index, component) in components.iter().enumerate() {
            *inspected += 1;
            let symbols = component.symbols;
            let value = symbols.value();
            let comp_reading = value.reading().ok_or(PhaseCorrespondenceError::Source)?;
            let entry =
                usize::try_from(component.entry).map_err(|_| PhaseCorrespondenceError::Source)?;
            let shape = value.shape();
            let in_bounds = entry < comp_reading.entries().len()
                && entry
                    < usize::try_from(shape[0]).map_err(|_| PhaseCorrespondenceError::Source)?;
            if !value.reading_store_is(cas) || symbols.error().is_none() || !in_bounds {
                return Err(PhaseCorrespondenceError::Source);
            }
            *inspected += 1;
            let left = component.relation.left();
            let right = component.relation.right();
            let left_matches = left.space() == ProjectionSpace::Value
                && left.reading() == reading.as_ref()
                && left.coordinates()
                    == [u32::try_from(index).map_err(|_| PhaseCorrespondenceError::Source)?]
                && left.node() == expected[index];
            let right_matches = right.space() == ProjectionSpace::Value
                && right.reading() == comp_reading
                && right.coordinates() == [component.entry];
            if !left_matches || !right_matches {
                return Err(PhaseCorrespondenceError::Reading(ReadingError::Relation));
            }
            let witness = component.relation.witness();
            let claim = component.relation.expected_judgment(cas, budget)?;
            if !witness.is_discharged()
                || !witness.is_unconditional()
                || witness.judgment() != &claim
            {
                return Err(PhaseCorrespondenceError::Reading(ReadingError::Relation));
            }
            let bytes = cas.export_witness(witness, budget)?.len();
            exports = exports
                .checked_add(u64::try_from(bytes).map_err(|_| PhaseCorrespondenceError::Source)?)
                .ok_or(PhaseCorrespondenceError::Source)?;
            selections[index] = entry;
        }
        let bytes = u64::try_from(size_of::<Self>())
            .map_err(|_| PhaseCorrespondenceError::Source)?
            .checked_add(exports)
            .ok_or(PhaseCorrespondenceError::Source)?;
        budget.check(BudgetKind::OutputBytes, bytes, AT)?;
        Ok(Self {
            reading: Rc::clone(reading),
            components: components.map(|component| component.symbols.clone()),
            selections,
            relations: components.map(|component| component.relation.clone()),
            bytes,
        })
    }

    /// Original target identity.
    #[must_use]
    pub const fn reading(&self) -> &Rc<PhysicalReading> {
        &self.reading
    }

    /// Checked numerical declaration for Real or Imag, in that order.
    #[must_use]
    pub fn symbols(&self, index: usize) -> Option<&BindingSymbols> {
        self.components.get(index)
    }

    /// Ordered numerical entry for Real or Imag.
    #[must_use]
    pub fn selection(&self, index: usize) -> Option<usize> {
        self.selections.get(index).copied()
    }

    /// Concrete direct bytes including retained relation proofs.
    #[must_use]
    pub const fn direct_bytes(&self) -> u64 {
        self.bytes
    }

    /// Recheck the retained source and exact original reading before use.
    ///
    /// # Errors
    /// Refuses a different authority or original reading.
    pub fn check_expected(
        &self,
        authority: &CheckedPhasePreparationAuthority,
        reading: &Rc<PhysicalReading>,
        budget: &mut Budget,
    ) -> Result<(), PhaseCorrespondenceError> {
        budget.work(1, AT)?;
        if !Rc::ptr_eq(&self.reading, reading) {
            return Err(PhaseCorrespondenceError::Source);
        }
        authority.check_expected_complex_reading(reading, budget)?;
        let super::PhaseCorrespondenceInner::ComplexReading {
            reading: original, ..
        } = &authority.input().meaning().correspondence().0
        else {
            return Err(PhaseCorrespondenceError::Source);
        };
        if !Rc::ptr_eq(original, reading) {
            return Err(PhaseCorrespondenceError::Source);
        }
        let cas = authority
            .complex_store()
            .ok_or(PhaseCorrespondenceError::Source)?;
        for relation in &self.relations {
            drop(cas.export_witness(relation.witness(), budget)?);
        }
        Ok(())
    }
}
