// SPDX-License-Identifier: AGPL-3.0-only
//! Ordered analytic sinusoid derivative sums in the original real coordinate.
mod checker;
mod producer;
#[cfg(test)]
mod tests;
mod wire;

use crate::budget::{Budget, BudgetKind};
use crate::graph::{Cas, Handle, LogicalId, size};
use crate::model::Operator;
use crate::{Fault, InvalidCode, Location};

/// Original request and correspondence validation.
const AT: Location = Location::new("sinusoid derivative");
/// Closed application of the scalar derivative rules.
pub(super) const SCHEMA: crate::emptiness::LemmaSchema = crate::emptiness::LemmaSchema {
    name: "enclosure.sinusoid-derivative",
    label: "thm:cas:sinusoid-derivative",
    version: 1,
    standing: crate::proof::Standing::Lemma(crate::proof::LemmaProvenance::CasChecked),
    statement: "The ordered first or second derivative sum agrees with the original finite real sinusoid sum differentiated on the original domain.",
    premises: "Original domain, premise-free definedness of every offset, level, epoch, frequency, amplitude and phase, zero time derivatives of offset, level, epoch, frequencies and amplitudes, and ordered transported derivative witnesses for every requested pass.",
};

/// A single mode in source order. Multiplicity and zero frequencies are significant.
#[derive(Clone, Debug)]
pub struct Mode {
    /// Original coherent phase rate.
    pub rate: Handle,
    /// Multiplier of the cosine.
    pub cosine: Handle,
    /// Multiplier of the sine.
    pub sine: Handle,
}

/// Number of successive applications of the first derivative correspondence.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Order {
    /// First time derivative.
    First,
    /// Derivative of the checked first derivative.
    Second,
}

/// Independently expected endpoints in one store. Sums fold from the offset,
/// adding the cosine product then the sine product for each mode.
#[derive(Debug)]
pub struct Question<'a> {
    /// Original real context including the admissible region.
    pub context: &'a Handle,
    /// Declared free real coordinate.
    pub time: &'a Handle,
    /// Time origin shared by every mode.
    pub epoch: &'a Handle,
    /// Original constant term.
    pub offset: &'a Handle,
    /// Level retained even when differentiation erases it.
    pub level: &'a Handle,
    /// Complete original ordered sequence.
    pub modes: &'a [Mode],
    /// Original graph expression.
    pub source: &'a Handle,
    /// Expected transformed graph expression.
    pub target: &'a Handle,
    /// Requested derivative order.
    pub order: Order,
}

/// Evidence outside the independently expected claim.
const fn invalid() -> Fault {
    Fault::invalid(InvalidCode::EndpointMismatch, AT)
}

/// Independently expected endpoints authenticated against retained evidence.
#[derive(Debug)]
pub struct CheckedClaim<'a>(&'a Question<'a>);

impl<'a> CheckedClaim<'a> {
    /// Complete checked question in the caller's store.
    #[must_use]
    pub const fn question(&self) -> &'a Question<'a> {
        self.0
    }
}

impl Cas {
    /// Authenticate an existing judgment against an independent local request.
    /// # Errors
    /// Refuses stale citations, different endpoints and insufficient resources.
    pub fn sinusoid_derivative_claim<'a>(
        &self,
        handle: &Handle,
        expected: &'a Question<'a>,
        budget: &mut Budget,
    ) -> Result<CheckedClaim<'a>, Fault> {
        budget.with_work_phase("sinusoid derivative", "claim", |budget| {
            budget.work(1, AT)?;
            budget.check(BudgetKind::ProofNodes, size(expected.modes.len(), AT)?, AT)?;
            let wire = self.sinusoid_derivative_wire(handle, expected.context, budget)?;
            budget.check(BudgetKind::WitnessBytes, size(wire.len(), AT)?, AT)?;
            let prefix = wire::question(self, expected, budget)?;
            budget.check(
                BudgetKind::StagedPayloadBytes,
                size(prefix.capacity(), AT)?,
                AT,
            )?;
            budget.work(size(prefix.len(), AT)?, AT)?;
            if !wire.starts_with(&prefix) {
                return Err(invalid());
            }
            Ok(CheckedClaim(expected))
        })
    }

    /// Produce and check an ordered analytic derivative certificate.
    /// # Errors
    /// Refuses unproved coefficients, wrong endpoints and exhausted resources.
    pub fn prove_sinusoid_derivative(
        &mut self,
        q: &Question<'_>,
        budget: &mut Budget,
    ) -> Result<Vec<u8>, Fault> {
        budget.with_work_phase("sinusoid derivative", "generate", |budget| {
            self.transaction(budget, |cas, budget| checker::run(cas, q, None, budget))
        })
    }

    /// Check portable evidence against independently supplied local endpoints.
    /// # Errors
    /// Refuses malformed evidence, mismatched questions or insufficient resources.
    pub fn replay_sinusoid_derivative(
        &mut self,
        q: &Question<'_>,
        bytes: &[u8],
        budget: &mut Budget,
    ) -> Result<Handle, Fault> {
        budget.with_work_phase("sinusoid derivative", "expected replay", |budget| {
            self.transaction(budget, |cas, budget| {
                let key = budget.with_retained_payload(size(bytes.len(), AT)?, AT, |budget| {
                    checker::run(cas, q, Some(bytes), budget)
                })?;
                budget.with_retained_payload(size(key.capacity(), AT)?, AT, |budget| {
                    cas.retain_sinusoid_derivative(q.context, bytes, budget)
                })
            })
        })
    }
}
