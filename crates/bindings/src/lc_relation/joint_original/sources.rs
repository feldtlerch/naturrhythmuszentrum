// SPDX-License-Identifier: AGPL-3.0-only
//! Original declaration authority captured before elaborating the receiving question.

use super::{
    LcJointFiniteUnion, LcJointOriginal, LcJointOriginalError, LcJointOriginalRequest,
    LcJointOriginalSource, LcJointPortableConclusion, LcJointVerdictRequest, storage,
};
use crate::{Budget, Descriptor, LcQuantity, ManagedSymbol, SymbolKind};
use nrz_cas::{Rational, limits::BudgetKind};

/// One ordered original input occurrence, including its observation coordinate.
///
/// The symbol identifies the declaration. Its numerical publication is qualified
/// separately by matrix and does not supply the exact interval.
#[derive(Debug)]
pub struct LcJointSourceBinding {
    /// Declared physical role, including any observation index.
    pub role: LcQuantity,
    /// Admitted graph declaration.
    pub symbol: ManagedSymbol,
    /// Column-major logical entry.
    pub entry: usize,
}

/// A question whose ordered declarations were sealed at elaboration.
#[derive(Debug)]
pub struct LcJointBoundOriginal {
    /// Authenticated store and timing declaration.
    original: LcJointOriginal,
    /// Original graph authority checked after borrowed elaboration.
    context: nrz_cas::Handle,
    /// Ordered entry witnesses.
    bindings: Vec<LcJointSourceBinding>,
}

/// Independent lifetime for an authenticated judgment and its exact original.
#[derive(Debug)]
pub struct LcJointOwnedVerdict {
    /// Receiving question and sealed declarations.
    owner: LcJointBoundOriginal,
    /// Complete physical inventory.
    inventory: LcJointFiniteUnion,
    /// Checked statement.
    conclusion: LcJointPortableConclusion,
    /// Elapsed duration authority.
    descriptor: Descriptor,
    /// Canonical receiving receipt.
    wire: Vec<u8>,
}

impl LcJointOriginal {
    /// Seal one ordinary channel entry per ordered input before graph construction.
    ///
    /// # Errors
    /// Refuses missing, substituted or repeated entries and exhausted resources.
    pub fn new_with_sources(
        request: LcJointOriginalRequest<'_>,
        bindings: Vec<LcJointSourceBinding>,
        budget: &mut Budget,
    ) -> Result<LcJointBoundOriginal, LcJointOriginalError> {
        storage::entry(budget)?;
        let LcJointOriginalSource::Plain(source) = &request.source else {
            return Err(LcJointOriginalError::Unsupported);
        };
        let inputs = source.relation().inputs();
        if inputs.len() != bindings.len() {
            return Err(LcJointOriginalError::Mismatch);
        }
        let bytes = bindings
            .capacity()
            .saturating_mul(size_of::<LcJointSourceBinding>());
        budget.check(BudgetKind::OutputBytes, bytes as u64, storage::AT)?;
        for (index, (input, binding)) in inputs.iter().zip(&bindings).enumerate() {
            budget.work(1 + index as u64, storage::AT)?;
            let ManagedSymbol::Quantity(symbol) = &binding.symbol else {
                return Err(LcJointOriginalError::Mismatch);
            };
            let [rows, columns] = symbol.shape();
            if binding.role != input.quantity()
                || symbol.kind() != SymbolKind::Value
                || symbol.descriptor() != input.descriptor()
                || binding.entry as u64 >= u64::from(rows) * u64::from(columns)
                || bindings[..index].iter().any(|prior| {
                    prior.symbol.node() == binding.symbol.node() && prior.entry == binding.entry
                })
            {
                return Err(LcJointOriginalError::Mismatch);
            }
        }
        let original = Self::new(request, budget)?;
        Ok(LcJointBoundOriginal {
            context: original.question.context.clone(),
            original,
            bindings,
        })
    }
}

impl LcJointBoundOriginal {
    /// Elaborate branches and their complete inventory in this receiving store.
    pub const fn original_mut(&mut self) -> &mut LcJointOriginal {
        &mut self.original
    }

    /// Consume the original and inventory together with their canonical judgment.
    ///
    /// # Errors
    /// Refuses foreign evidence, invalid proposals and exhausted resources.
    pub fn into_verdict(
        mut self,
        inventory: LcJointFiniteUnion,
        request: LcJointVerdictRequest<'_>,
        budget: &mut Budget,
    ) -> Result<LcJointOwnedVerdict, LcJointOriginalError> {
        storage::entry(budget)?;
        if self.original.question.context != self.context {
            return Err(LcJointOriginalError::Mismatch);
        }
        let checked = inventory.construct_verdict(&mut self.original, request, budget)?;
        let wire = checked.export(&self.original, budget)?;
        let conclusion = checked.conclusion();
        let descriptor = checked.descriptor().clone();
        let verdict = LcJointOwnedVerdict {
            owner: self,
            inventory,
            conclusion,
            descriptor,
            wire,
        };
        budget.check(
            BudgetKind::OutputBytes,
            verdict
                .retained_payload_bytes()
                .saturating_add(size_of::<LcJointOwnedVerdict>() as u64),
            storage::AT,
        )?;
        Ok(verdict)
    }
}

impl LcJointOwnedVerdict {
    /// Conservative retained allowance outside the inline judgment.
    /// The original store, source and ordered inventory are each charged once.
    #[must_use]
    pub fn retained_payload_bytes(&self) -> u64 {
        let declarations = self
            .owner
            .bindings
            .capacity()
            .saturating_mul(size_of::<LcJointSourceBinding>());
        self.owner
            .original
            .retained_payload_bytes()
            .saturating_add(self.inventory.retained_payload_bytes())
            .saturating_add(self.inventory.source_payload_bytes())
            .saturating_add(declarations as u64)
            .saturating_add(self.wire.capacity() as u64)
            .saturating_add(2_048)
    }

    /// Read the immutable declaration correspondence in original occurrence order.
    #[must_use]
    pub fn sources(&self) -> &[LcJointSourceBinding] {
        &self.owner.bindings
    }

    /// Complete original inventory including its clock and observation declarations.
    #[must_use]
    pub const fn inventory(&self) -> &LcJointFiniteUnion {
        &self.inventory
    }

    /// Exact time from the original epoch at which the question begins.
    #[must_use]
    pub const fn reference(&self) -> &Rational {
        &self.owner.original.reference
    }

    /// Checked duration difference for the reference.
    #[must_use]
    pub const fn descriptor(&self) -> &Descriptor {
        &self.descriptor
    }

    /// Authenticated assertion, including its physical authority.
    #[must_use]
    pub const fn conclusion(&self) -> LcJointPortableConclusion {
        self.conclusion
    }

    /// Canonical evidence exported by the retained receiving store.
    #[must_use]
    pub fn evidence(&self) -> &[u8] {
        &self.wire
    }
}
