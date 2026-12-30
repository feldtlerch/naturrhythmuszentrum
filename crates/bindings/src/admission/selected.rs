// SPDX-License-Identifier: AGPL-3.0-only
//! Exact selected readings retain their declared measure for numerical input construction.

use super::{AdmissionError, BindingSymbols, HomogeneousRecipe, QuantitySymbol, SymbolKind, graph};
use crate::readings::{CoordinateFamily, PhysicalReading};
use nrz_cas::{
    Cas, Location, Rational,
    limits::{Budget, BudgetKind},
    syntax::{AtomicSort, Extent, Field, Sort},
};
use std::rc::Rc;

/// Report only comparisons actually reached by one selected-reading admission owner.
struct Observation {
    /// Boundary whose comparisons this event reports.
    operation: &'static str,
    /// Comparisons reached before this exit.
    comparisons: u64,
    /// Whether the owner returned a checked value.
    accepted: bool,
}

impl Observation {
    /// Begin an exit observation before the entry debit.
    const fn new(operation: &'static str) -> Self {
        Self {
            operation,
            comparisons: 0,
            accepted: false,
        }
    }

    /// Record one reached comparison.
    const fn compared(&mut self) {
        self.comparisons = self.comparisons.saturating_add(1);
    }
}

impl Drop for Observation {
    fn drop(&mut self) {
        tracing::event!(name: "nrz.layout", target: "nrz::work", tracing::Level::TRACE,
            family = "bindings.admission", operation = self.operation, tariff_revision = 1_u64,
            phase = "validation", action = "identity-comparison", count = self.comparisons,
            unit = "comparisons", outcome = if self.accepted { "completed" } else { "refused" },
            complete = true, loss = false);
    }
}

impl BindingSymbols {
    /// Retain one identity scalar difference reading in its declared input measure.
    ///
    /// This selected source does not acquire a homogeneous recipe. Its physical
    /// conversion is checked separately by the numerical input map.
    /// # Errors
    /// Refuses a non-Real, point, mixed or nonidentity reading and exhausted Work.
    pub fn from_numerical_point_reading(
        graph: Rc<Cas>,
        reading: &PhysicalReading,
        budget: &mut Budget,
    ) -> Result<Self, AdmissionError> {
        let mut observation = Observation::new("numerical selected reading");
        let at = Location::new("numerical selected reading");
        budget.work(1, at)?;
        let _syntax = graph.describe_syntax(reading.node(), budget)?;
        let remainder = selected_remainder(reading, budget, at)?;
        budget.work(remainder, at)?;
        let [entry] = reading.entries() else {
            return Err(AdmissionError::UnsupportedRecipe);
        };
        if !reading.numerical_input_point() {
            return Err(AdmissionError::UnsupportedRecipe);
        }
        identity(reading, &mut observation)?;
        let symbol = QuantitySymbol(Rc::new(graph::SymbolData {
            graph: graph::Authority::Reading(graph),
            node: reading.node().clone(),
            sort: reading.sort().clone(),
            shape: [1, 1],
            quantity: entry.descriptor().clone(),
            kind: SymbolKind::Value,
            companions: [false, false],
            relation: Some(reading.node().clone()),
            target: Some(reading.family().root().clone()),
            named_point: None,
            lineage: None,
            reading: Some(reading.clone()),
        }));
        let result = Self::check(symbol, None, None);
        observation.accepted = result.is_ok();
        result
    }

    /// Select an exact general reading for the closed homogeneous numerical recipe.
    ///
    /// The original definition and its graph are retained; no fresh unrelated symbol
    /// or numerical import can replace the selected reading. Nonidentity maps require
    /// coordinate lowering before this recipe can consume their stored coordinates.
    /// # Errors
    /// Refuses mixed/point/noncoherent meanings, nonidentity maps, unsupported sorts,
    /// foreign graph identities and exhausted exact resources.
    pub fn from_reading(
        graph: Rc<Cas>,
        reading: &PhysicalReading,
        budget: &mut Budget,
    ) -> Result<Self, AdmissionError> {
        let mut observation = Observation::new("homogeneous selected reading");
        let at = Location::new("homogeneous selected reading");
        budget.work(1, at)?;
        let _syntax = graph.describe_syntax(reading.node(), budget)?;
        let remainder = selected_remainder(reading, budget, at)?;
        budget.work(remainder, at)?;
        let count = reading.entries().len();
        let recipe = HomogeneousRecipe::check(
            reading
                .entries()
                .iter()
                .map(|entry| Some(entry.descriptor())),
            count,
        )?;
        for entry in reading.entries() {
            observation.compared();
            recipe.check_descriptor(entry.descriptor())?;
        }
        identity(reading, &mut observation)?;
        let shape = match reading.sort() {
            Sort::Value(AtomicSort::Scalar(Field::Real)) => [1, 1],
            Sort::Value(AtomicSort::Matrix {
                field: Field::Real,
                rows: Extent::Literal(rows),
                columns: Extent::Literal(columns),
            }) => [*rows, *columns],
            _ => return Err(AdmissionError::UnsupportedRecipe),
        };
        let symbol = QuantitySymbol(Rc::new(graph::SymbolData {
            graph: graph::Authority::Reading(graph),
            node: reading.node().clone(),
            sort: reading.sort().clone(),
            shape,
            quantity: recipe.descriptor().clone(),
            kind: SymbolKind::Value,
            companions: [false, false],
            relation: Some(reading.node().clone()),
            target: Some(reading.family().root().clone()),
            named_point: None,
            lineage: None,
            reading: Some(reading.clone()),
        }));
        let result = Self::check(symbol, None, None);
        observation.accepted = result.is_ok();
        result
    }
}

/// Convert an occurrence count without truncation.
fn count(length: usize) -> Result<u64, AdmissionError> {
    u64::try_from(length).map_err(|_| AdmissionError::ResourceLimit)
}

/// Accumulate a request measure without saturation.
fn add(total: &mut u64, amount: u64) -> Result<(), AdmissionError> {
    *total = total
        .checked_add(amount)
        .ok_or(AdmissionError::ResourceLimit)?;
    Ok(())
}

/// Price the supplied entries, map slots and descriptor extents.
fn selected_remainder(
    reading: &PhysicalReading,
    budget: &Budget,
    at: Location,
) -> Result<u64, AdmissionError> {
    let entries = count(reading.entries().len())?;
    let coefficients = count(reading.map().coefficients().len())?;
    let offsets = count(reading.map().offsets().len())?;
    for length in [entries, coefficients, offsets] {
        budget.check(BudgetKind::MatrixEntries, length, at)?;
    }
    let mut remainder = 2_u64; // graph and reading handles
    for length in [entries, coefficients, offsets] {
        add(&mut remainder, length)?;
    }
    for entry in reading.entries() {
        add(
            &mut remainder,
            entry
                .descriptor()
                .logical_extent()
                .ok_or(AdmissionError::ResourceLimit)?,
        )?;
    }
    Ok(remainder)
}

/// Apply the existing element ceiling before visiting a collection.
fn bounded(length: usize, budget: &Budget, at: Location) -> Result<u64, AdmissionError> {
    let length = count(length)?;
    budget.check(BudgetKind::MatrixEntries, length, at)?;
    Ok(length)
}

/// Count the supplied rational components without an ABI size.
fn rational_bytes(value: &Rational) -> Result<u64, AdmissionError> {
    let (numerator, denominator) = value.component_bits();
    numerator
        .div_ceil(8)
        .checked_add(denominator.div_ceil(8))
        .ok_or(AdmissionError::ResourceLimit)
}

/// Price both expanded and original family meaning occurrences.
fn family_inventory(
    family: &CoordinateFamily,
    budget: &Budget,
    at: Location,
) -> Result<(u64, u64), AdmissionError> {
    let mut slots = 5_u64; // context, root, node, and two shape fields
    let mut extent = 0_u64;
    for entries in [family.entries(), family.original_entries()] {
        add(&mut slots, bounded(entries.len(), budget, at)?)?;
        for entry in entries {
            add(
                &mut extent,
                entry
                    .logical_extent()
                    .ok_or(AdmissionError::ResourceLimit)?,
            )?;
        }
    }
    Ok((slots, extent))
}

/// Price every field compared in one retained reading occurrence.
fn reading_inventory(
    reading: &PhysicalReading,
    budget: &Budget,
    at: Location,
) -> Result<(u64, u64), AdmissionError> {
    let (mut slots, mut extent) = family_inventory(reading.family(), budget, at)?;
    add(&mut slots, 8)?; // three handles, three sort fields and two map dimensions
    for length in [
        reading.selection().indices().len(),
        reading.map().coefficients().len(),
        reading.map().offsets().len(),
        reading.entries().len(),
    ] {
        add(&mut slots, bounded(length, budget, at)?)?;
    }
    for value in reading
        .map()
        .coefficients()
        .iter()
        .chain(reading.map().offsets())
    {
        add(&mut extent, rational_bytes(value)?)?;
    }
    for entry in reading.entries() {
        add(
            &mut extent,
            entry
                .logical_extent()
                .ok_or(AdmissionError::ResourceLimit)?,
        )?;
    }
    Ok((slots, extent))
}

/// Every original coefficient and offset is checked, including entries multiplied by zero.
fn identity(
    reading: &PhysicalReading,
    observation: &mut Observation,
) -> Result<(), AdmissionError> {
    let map = reading.map();
    observation.compared();
    if map.inputs() != map.outputs() {
        return Err(AdmissionError::UnsupportedRecipe);
    }
    let count = usize::try_from(map.inputs()).map_err(|_| AdmissionError::ResourceLimit)?;
    for (index, value) in map.coefficients().iter().enumerate() {
        observation.compared();
        let expected = if index / count == index % count {
            Rational::one()
        } else {
            Rational::zero()
        };
        if value != &expected {
            return Err(AdmissionError::UnsupportedRecipe);
        }
    }
    for value in map.offsets() {
        observation.compared();
        if !value.is_zero() {
            return Err(AdmissionError::UnsupportedRecipe);
        }
    }
    Ok(())
}

impl BindingSymbols {
    /// Attach the original identity radius definitions to a selected homogeneous reading.
    ///
    /// Parameter storage contains these output coordinates; a nonidentity source map
    /// requires its separately checked execution and cannot be read as an identity.
    /// # Errors
    /// Refuses substituted targets, duplicate kinds, nonidentity maps and missing totals.
    pub fn with_reading_companions(
        mut self,
        companions: &[&crate::readings::CompanionReading],
        budget: &mut Budget,
    ) -> Result<Self, AdmissionError> {
        let mut observation = Observation::new("selected companion attachment");
        let at = Location::new("selected companion inventory");
        budget.work(1, at)?;
        let companion_count = count(companions.len())?;
        budget.check(BudgetKind::Vertices, companion_count, at)?;
        let mut remainder = 1_u64; // self handle
        add(&mut remainder, companion_count)?;
        if !companions.is_empty() {
            let reading = self
                .value
                .reading()
                .ok_or(AdmissionError::UnsupportedRecipe)?;
            let (slots, extent) = reading_inventory(reading, budget, at)?;
            let mut per_companion = slots;
            add(&mut per_companion, extent)?;
            add(
                &mut per_companion,
                self.value
                    .descriptor()
                    .logical_extent()
                    .ok_or(AdmissionError::ResourceLimit)?,
            )?;
            add(
                &mut remainder,
                per_companion
                    .checked_mul(companion_count)
                    .ok_or(AdmissionError::ResourceLimit)?,
            )?;
            for companion in companions {
                add(
                    &mut remainder,
                    bounded(companion.targets().len(), budget, at)?,
                )?;
                for length in [
                    companion.map().coefficients().len(),
                    companion.map().offsets().len(),
                ] {
                    add(&mut remainder, bounded(length, budget, at)?)?;
                }
                for value in companion
                    .map()
                    .coefficients()
                    .iter()
                    .chain(companion.map().offsets())
                {
                    add(&mut remainder, rational_bytes(value)?)?;
                }
            }
        }
        budget.work(remainder, at)?;
        for companion in companions {
            let kind = match companion.kind() {
                crate::readings::CompanionReadingKind::Radius(kind) => kind,
                crate::readings::CompanionReadingKind::Covariance => {
                    return Err(AdmissionError::UnsupportedRecipe);
                }
            };
            let channel = match kind {
                super::CompanionKind::DeterministicBound => &mut self.bound,
                super::CompanionKind::NumericalError => &mut self.error,
            };
            if channel.is_some() {
                return Err(AdmissionError::CompanionMismatch);
            }
            *channel = Some(radius_symbol(
                &self.value,
                companion,
                kind,
                &mut observation,
            )?);
        }
        if self.error.is_some() && self.bound.is_none() {
            return Err(AdmissionError::CompanionMismatch);
        }
        Rc::make_mut(&mut self.value.0).companions = [self.bound.is_some(), self.error.is_some()];
        self.validate()?;
        observation.accepted = true;
        Ok(self)
    }
}

/// Preserve the exact parameter definition and target, independently of the numerical ticket.
fn radius_symbol(
    value: &QuantitySymbol,
    companion: &crate::readings::CompanionReading,
    kind: super::CompanionKind,
    observation: &mut Observation,
) -> Result<QuantitySymbol, AdmissionError> {
    let reading = value.reading().ok_or(AdmissionError::UnsupportedRecipe)?;
    let [target] = companion.targets() else {
        return Err(AdmissionError::CompanionMismatch);
    };
    observation.compared();
    if target != reading || companion.map() != reading.map() {
        return Err(AdmissionError::UnsupportedRecipe);
    }
    // The witness carries one radius per logical column-major position in a
    // single CAS vector. Keep its actual sort and the target's native rectangle.
    let [height, width] = value.shape();
    let count = height
        .checked_mul(width)
        .ok_or(AdmissionError::ResourceLimit)?;
    Ok(QuantitySymbol(Rc::new(graph::SymbolData {
        graph: value.0.graph.clone(),
        node: companion.node().clone(),
        sort: Sort::Value(AtomicSort::Matrix {
            field: Field::Real,
            rows: Extent::Literal(count),
            columns: Extent::Literal(1),
        }),
        shape: value.shape(),
        quantity: crate::uncertainty(
            crate::UncertaintyMode::Radius,
            value.descriptor(),
            None,
            None,
        )?,
        kind: SymbolKind::Companion(kind),
        companions: [false, false],
        relation: Some(companion.node().clone()),
        target: Some(value.node().clone()),
        named_point: None,
        lineage: None,
        reading: None,
    })))
}

impl BindingSymbols {
    /// Declare a restored homogeneous projection of the original mixed coordinate reading.
    ///
    /// Both maps are identities and every selected position retains the original family,
    /// entry meaning and fixed reference. The numerical owner must execute restoration,
    /// retain its original companions and publish both generated radius channels together.
    /// # Errors
    /// Refuses unrelated families, reordered or substituted positions, unsupported meanings
    /// and exhausted exact resources. These derived declarations cannot be imported.
    pub fn restored_reading(
        graph: Rc<Cas>,
        original: &PhysicalReading,
        selected: &PhysicalReading,
        positions: &[usize],
        budget: &mut Budget,
    ) -> Result<Self, AdmissionError> {
        let mut observation = Observation::new("restored reading projection");
        let at = Location::new("restored reading projection");
        budget.work(1, at)?;
        let mut remainder = 3_u64; // graph, original and selected handles
        for length in [
            positions.len(),
            original.entries().len(),
            original.map().coefficients().len(),
            original.map().offsets().len(),
            selected.entries().len(),
            selected.selection().indices().len(),
        ] {
            bounded(length, budget, at)?;
        }
        add(&mut remainder, count(positions.len())?)?;
        add(&mut remainder, count(original.map().coefficients().len())?)?;
        add(&mut remainder, count(original.map().offsets().len())?)?;
        add(&mut remainder, count(selected.selection().indices().len())?)?;
        add(&mut remainder, count(selected.entries().len())?)?;
        let (family_slots, family_extent) = family_inventory(selected.family(), budget, at)?;
        add(&mut remainder, family_slots)?;
        add(&mut remainder, family_extent)?;
        for entry in selected.entries() {
            add(
                &mut remainder,
                entry
                    .logical_extent()
                    .ok_or(AdmissionError::ResourceLimit)?,
            )?;
        }
        budget.work(remainder, at)?;
        identity(original, &mut observation)?;
        observation.compared();
        if original.family() != selected.family() || positions.len() != selected.entries().len() {
            return Err(AdmissionError::ValueMismatch);
        }
        for ((&position, entry), index) in positions
            .iter()
            .zip(selected.entries())
            .zip(selected.selection().indices())
        {
            observation.compared();
            if original.entries().get(position) != Some(entry)
                || original.selection().indices().get(position) != Some(index)
            {
                return Err(AdmissionError::ValueMismatch);
            }
        }
        let source = Self::from_reading(graph, selected, budget)?;
        let result = graph::declare(
            source.value().descriptor(),
            source.value().shape(),
            [true, true],
            Some(source.value()),
            budget,
        );
        observation.accepted = result.is_ok();
        result
    }
}
