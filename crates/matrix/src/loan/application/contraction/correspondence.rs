// SPDX-License-Identifier: AGPL-3.0-only
//! Reconstruct the original operations before numerical preparation.

use crate::{AffineAdapter, ExactCoefficient, OperatorAdapter};
use nrz_bindings::{
    Budget, Rational,
    readings::{
        AffineOperation, OperatorApplication, ReadingOperationError,
        algebra::{Cas, Handle, proof::VerifiedWitness, readings::AffineMap},
    },
};

/// Never substitute a rounded export or a nonrational definition for an original term.
pub(in crate::loan) fn check_definition(
    actual: &ExactCoefficient,
    original: &Rational,
) -> Result<(), ReadingOperationError> {
    if actual.exact_map().scale.as_rational() != Some(original) {
        return Err(ReadingOperationError::Result);
    }
    Ok(())
}

/// A replay bound to the exact adapter and its ordered original storage tickets.
///
/// Construct while the original graph can still accept replay. Numerical qualification
/// can then borrow this proof after reading declarations have frozen that graph.
/// This does not grant payload access or claim a result has been published.
#[derive(Debug)]
pub struct ContractionReplay<'a, T> {
    /// Original admission, unavailable to callers constructing arbitrary evidence.
    operation: Origin<'a, T>,
    /// Original scales and offsets stay borrowed through the last consumer.
    definitions: &'a [ExactCoefficient],
}

/// Borrow the exact original adapters across the graph freeze.
#[derive(Debug)]
enum Origin<'a, T> {
    /// Ordered map equation, including the offset.
    Affine(&'a AffineAdapter<T>),
    /// Exact native result node.
    Product(&'a OperatorAdapter<T>),
}

impl<T> ContractionReplay<'_, T> {
    /// Original row-major scales followed by all offsets, empty for an operator.
    #[must_use]
    pub const fn definitions(&self) -> &[ExactCoefficient] {
        self.definitions
    }

    /// Exact affine profile, if this certificate authorizes a fixed map.
    #[must_use]
    pub const fn affine(&self) -> Option<&AffineAdapter<T>> {
        match self.operation {
            Origin::Affine(value) => Some(value),
            Origin::Product(_) => None,
        }
    }

    /// Exact ordered axes and coefficient identities for a native application.
    #[must_use]
    pub const fn product(&self) -> Option<&OperatorAdapter<T>> {
        match self.operation {
            Origin::Affine(_) => None,
            Origin::Product(value) => Some(value),
        }
    }

    /// Original equation result in its exact graph authority.
    #[must_use]
    pub const fn node(&self) -> &Handle {
        match self.operation {
            Origin::Affine(value) => value.operation().output().node(),
            Origin::Product(value) => value.operation().node(),
        }
    }

    /// The original verified equation or definedness evidence used by a computed operator.
    #[must_use]
    pub const fn witness(&self) -> &VerifiedWitness {
        match self.operation {
            Origin::Affine(value) => value.operation().witness(),
            Origin::Product(value) => value.operation().witness(),
        }
    }

    /// Resolve symbolic tickets to live versions after the checked graph is frozen.
    ///
    /// Value declarations hold shared graph authority. This step therefore uses
    /// the original immutable witness and expression identity without requiring
    /// another mutable store borrow. The supplied adapter already checked the
    /// complete ordered numerical inventory against its original operation.
    /// # Errors
    /// Refuses a different equation, changed graph, substituted witness or exhausted Work.
    pub fn bind_affine<'a, U>(
        &'a self,
        adapter: &'a AffineAdapter<U>,
        budget: &mut Budget,
    ) -> Result<ContractionReplay<'a, U>, ReadingOperationError> {
        budget.work(1, super::super::super::AT)?;
        let original = self
            .affine()
            .ok_or(ReadingOperationError::Result)?
            .operation();
        let actual = adapter.operation();
        let entry = super::super::super::AT;
        for reading in [
            original.input(),
            actual.input(),
            original.output(),
            actual.output(),
        ] {
            budget.work(
                u64::try_from(reading.entries().len())
                    .map_err(|_| ReadingOperationError::Result)?,
                entry,
            )?;
        }
        if original.expression() != actual.expression()
            || original.input().entries() != actual.input().entries()
            || original.output().entries() != actual.output().entries()
            || original.input().node() != actual.input().node()
            || original.output().node() != actual.output().node()
            || original.witness().proof() != actual.witness().proof()
        {
            return Err(ReadingOperationError::Result);
        }
        Ok(ContractionReplay {
            operation: Origin::Affine(adapter),
            definitions: self.definitions,
        })
    }

    /// Resolve product positions while preserving the original native application.
    /// # Errors
    /// Refuses another operator, changed coefficient source, axis, argument,
    /// result, witness or exhausted qualification limits.
    pub fn bind_product<'a, U>(
        &'a self,
        adapter: &'a OperatorAdapter<U>,
        budget: &mut Budget,
    ) -> Result<ContractionReplay<'a, U>, ReadingOperationError> {
        budget.work(1, super::super::super::AT)?;
        let original = self
            .product()
            .ok_or(ReadingOperationError::Result)?
            .operation();
        let actual = adapter.operation();
        for size in [
            original.entries().len(),
            actual.entries().len(),
            original.operator().entries().len(),
            actual.operator().entries().len(),
        ] {
            budget.work(
                u64::try_from(size).map_err(|_| ReadingOperationError::Result)?,
                super::super::super::AT,
            )?;
        }
        if original.operator().axes() != actual.operator().axes()
            || original.axes() != actual.axes()
            || original.input().axes() != actual.input().axes()
        {
            return Err(ReadingOperationError::Axis);
        }
        if original.node() != actual.node()
            || original.operator().domain() != actual.operator().domain()
            || original.operator().codomain() != actual.operator().codomain()
            || original.input().reading().entries() != actual.input().reading().entries()
            || original.entries() != actual.entries()
            || original.operator().node() != actual.operator().node()
            || original.input().reading().node() != actual.input().reading().node()
            || original.witness().proof() != actual.witness().proof()
            || original
                .operator()
                .source_witness()
                .map(VerifiedWitness::proof)
                != actual
                    .operator()
                    .source_witness()
                    .map(VerifiedWitness::proof)
        {
            return Err(ReadingOperationError::Result);
        }
        Ok(ContractionReplay {
            operation: Origin::Product(adapter),
            definitions: &[],
        })
    }

    /// Original ordered result incidences retained through symbol preparation.
    #[must_use]
    pub fn entries(&self) -> &[crate::EntryTicket<T>] {
        match self.operation {
            Origin::Affine(value) => value.output().entries(),
            Origin::Product(value) => value.result(),
        }
    }
}

impl<T: Eq> OperatorAdapter<T> {
    /// Replay and check the exact origin of the ordered coefficient inventory.
    ///
    /// Pass no producer for a host declaration. A computed operator requires
    /// the exact producing replay including its original ticket order.
    /// # Errors
    /// Refuses missing or extra producer evidence, substituted axes or proof,
    /// another result or exhausted correspondence limits.
    pub fn prepare_ordered_contraction(
        &self,
        cas: &mut Cas,
        bytes: &[u8],
        producer: Option<&ContractionReplay<'_, T>>,
        budget: &mut Budget,
    ) -> Result<ContractionReplay<'_, T>, ReadingOperationError> {
        budget.work(1, super::super::super::AT)?;
        match producer.map(|source| &source.operation) {
            Some(Origin::Affine(value)) => self.check_affine_coefficients(value, budget)?,
            Some(Origin::Product(value)) => self.check_product_coefficients(value, budget)?,
            None if self.operation().operator().source_witness().is_none() => {}
            None => return Err(ReadingOperationError::Input),
        }
        let replayed = self.replay_ordered_contraction(cas, bytes, budget)?;
        if cas.export_witness(self.operation().witness(), budget)? != bytes
            || replayed.node() != self.operation().node()
        {
            return Err(ReadingOperationError::Result);
        }
        Ok(ContractionReplay {
            operation: Origin::Product(self),
            definitions: &[],
        })
    }
    /// Match a published affine reading used as the ordered coefficient matrix.
    ///
    /// The caller authenticates current occupations separately. Repeated gathers
    /// must first resolve through the original ordered reading selection.
    /// # Errors
    /// Refuses a declared host operator, another result, another proof or reordered tickets.
    pub fn check_affine_coefficients(
        &self,
        upstream: &AffineAdapter<T>,
        budget: &mut Budget,
    ) -> Result<(), ReadingOperationError> {
        self.check_computed_source(
            upstream.operation().output().node(),
            upstream.operation().witness(),
            upstream.output().entries(),
            budget,
        )
    }

    /// Match an earlier product in the exact left position of the next native product.
    /// # Errors
    /// Refuses another expression, another proof, reordered axes or substituted result entries.
    pub fn check_product_coefficients(
        &self,
        upstream: &Self,
        budget: &mut Budget,
    ) -> Result<(), ReadingOperationError> {
        self.check_computed_source(
            upstream.operation().node(),
            upstream.operation().witness(),
            upstream.result(),
            budget,
        )?;
        if self.operation().operator().axes() != upstream.operation().axes() {
            return Err(ReadingOperationError::Axis);
        }
        Ok(())
    }

    /// Retain the source equation independently of the downstream product's definedness.
    fn check_computed_source(
        &self,
        node: &Handle,
        witness: &VerifiedWitness,
        tickets: &[crate::EntryTicket<T>],
        budget: &mut Budget,
    ) -> Result<(), ReadingOperationError> {
        let at = super::super::super::AT;
        budget.work(1, at)?;
        let operator = self.operation().operator();
        let source = operator
            .source_witness()
            .ok_or(ReadingOperationError::Input)?;
        if operator.node() != node
            || !source.is_discharged()
            || source.proof() != witness.proof()
            || self.coefficients().len() != tickets.len()
        {
            return Err(ReadingOperationError::Input);
        }
        for (original, retained) in self.coefficients().iter().zip(tickets) {
            budget.work(1, at)?;
            if original != retained {
                return Err(ReadingOperationError::Input);
            }
        }
        Ok(())
    }
}

impl<T> AffineAdapter<T> {
    /// Replay the exact fixed law and keep the original ticket inventory immutable.
    /// # Errors
    /// Refuses open evidence, reordered definitions, nonrational factors or failed replay.
    pub fn prepare_fixed_affine<'a>(
        &'a self,
        cas: &mut Cas,
        map: AffineMap,
        definitions: &'a [ExactCoefficient],
        bytes: &[u8],
        budget: &mut Budget,
    ) -> Result<ContractionReplay<'a, T>, ReadingOperationError> {
        let checked = self.replay_fixed_affine(cas, map, definitions, bytes, budget)?;
        if cas.export_witness(self.operation().witness(), budget)? != bytes
            || checked.expression() != self.operation().expression()
        {
            return Err(ReadingOperationError::Result);
        }
        if !self.operation().witness().is_discharged() {
            return Err(ReadingOperationError::Unproved);
        }
        Ok(ContractionReplay {
            operation: Origin::Affine(self),
            definitions,
        })
    }
    /// Authenticate a proposed fixed map against the adapter's original ordered readings.
    ///
    /// The caller transfers the map into replay. The existing tickets select the
    /// operands independently of the serialized equation. Definitions include every
    /// row-major coefficient followed by all offsets, including structural zeros.
    ///
    /// # Errors
    /// Refuses substituted definitions, unsupported factors, wrong domains or exhausted limits.
    pub fn replay_fixed_affine(
        &self,
        cas: &mut Cas,
        map: AffineMap,
        definitions: &[ExactCoefficient],
        bytes: &[u8],
        budget: &mut Budget,
    ) -> Result<AffineOperation, ReadingOperationError> {
        budget.work(1, super::super::super::AT)?;
        let expected = self.operation().map();
        let originals = expected.coefficients().iter().chain(expected.offsets());
        let proposed = map.coefficients().iter().chain(map.offsets());
        if map.inputs() != expected.inputs()
            || map.outputs() != expected.outputs()
            || expected
                .coefficients()
                .len()
                .checked_add(expected.offsets().len())
                != Some(definitions.len())
        {
            return Err(ReadingOperationError::Result);
        }
        for ((original, candidate), definition) in originals.zip(proposed).zip(definitions) {
            budget.work(1, super::super::super::AT)?;
            check_definition(definition, original)?;
            if original != candidate {
                return Err(ReadingOperationError::Result);
            }
        }
        let checked = AffineOperation::replay(
            cas,
            self.input().reading(),
            self.output().reading(),
            map,
            bytes,
            budget,
        )?;
        if !checked.witness().is_discharged() {
            return Err(ReadingOperationError::Unproved);
        }
        if checked.expression() != self.operation().expression() {
            return Err(ReadingOperationError::Result);
        }
        Ok(checked)
    }
}

impl<T> OperatorAdapter<T> {
    /// Replay the ordered native product using the retained coefficient operand.
    ///
    /// Product definedness alone does not establish a computed coefficient's origin.
    /// The upstream publication must separately match the retained source witness.
    ///
    /// # Errors
    /// Refuses another operand order, result identity, domain or exhausted replay budget.
    pub fn replay_ordered_contraction(
        &self,
        cas: &mut Cas,
        bytes: &[u8],
        budget: &mut Budget,
    ) -> Result<OperatorApplication, ReadingOperationError> {
        let expected = self.operation();
        let replayed =
            OperatorApplication::replay(cas, expected.operator(), expected.input(), bytes, budget)?;
        if replayed.node() != expected.node() {
            return Err(ReadingOperationError::Result);
        }
        Ok(replayed)
    }
}
