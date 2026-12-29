// SPDX-License-Identifier: AGPL-3.0-only
//! Frozen homogeneous declarations share checked environments without sharing value identities.

use std::sync::Arc;

use super::{AdmissionError, BindingSymbols, graph};
use crate::Descriptor;
use nrz_cas::{Location, domain::FrozenEnvironment, limits::Budget};

/// One checked physical and mathematical declaration schema, reusable across fresh graph owners.
#[derive(Clone, Debug)]
pub struct SymbolSchema(pub(crate) Arc<Data>);

/// The schema retains its complete physical meaning beside the shared checked CAS environment.
#[derive(Debug)]
pub(crate) struct Data {
    /// Complete exact physical descriptor, not a printable key.
    pub(crate) quantity: Descriptor,
    /// Ordered mathematical rectangle.
    pub(crate) shape: [u32; 2],
    /// Complete deterministic-bound and numerical-error inventory.
    pub(crate) companions: [bool; 2],
    /// Independently validated sorted declaration table and canonical signature.
    pub(crate) environment: FrozenEnvironment,
}

/// One explicit location for bounded compatibility checks.
const AT: Location = Location::new("symbol schema compatibility");

impl SymbolSchema {
    /// Freeze the complete checked declaration environment once on the caller's ledger.
    /// # Errors
    /// Refuses invalid companion inventories, descriptors or exhausted CAS limits.
    pub fn freeze(
        quantity: &Descriptor,
        shape: [u32; 2],
        companions: [bool; 2],
        budget: &mut Budget,
    ) -> Result<Self, AdmissionError> {
        let environment = graph::freeze_environment(quantity, shape, companions, budget)?;
        Ok(Self(Arc::new(Data {
            quantity: quantity.clone(),
            shape,
            companions,
            environment,
        })))
    }

    /// Create an independent graph owner and fresh value/companion identities.
    /// # Errors
    /// Refuses changed admission policy or exhausted resources without publishing symbols.
    pub fn declare(&self, budget: &mut Budget) -> Result<BindingSymbols, AdmissionError> {
        graph::declare_schema(self, budget)
    }

    /// Instantiate only the exact requested physical schema and complete companion inventory.
    /// # Errors
    /// Refuses incompatible descriptors/shapes, changed policy or exhausted caller resources.
    pub fn declare_for(
        &self,
        quantity: &Descriptor,
        shape: [u32; 2],
        companions: [bool; 2],
        budget: &mut Budget,
    ) -> Result<BindingSymbols, AdmissionError> {
        if !self.matches(quantity, shape, companions, budget)? {
            return Err(AdmissionError::ValueMismatch);
        }
        self.declare(budget)
    }

    /// Compare every physical key field and the ordered symbol inventory with bounded Work.
    /// # Errors
    /// Refuses exhausted comparison Work without changing the retained schema.
    pub fn matches(
        &self,
        quantity: &Descriptor,
        shape: [u32; 2],
        companions: [bool; 2],
        budget: &mut Budget,
    ) -> Result<bool, AdmissionError> {
        let mut comparisons = 0_u64;
        let result: Result<bool, AdmissionError> = (|| {
            budget.work(1, AT)?;
            let extent = quantity
                .logical_extent()
                .ok_or(AdmissionError::ResourceLimit)?;
            budget.work(extent, AT)?;
            comparisons = 1;
            if shape != self.0.shape || companions != self.0.companions {
                return Ok(false);
            }
            comparisons = 2;
            Ok(self.0.quantity == *quantity)
        })();
        tracing::event!(name: "nrz.layout", target: "nrz::work", tracing::Level::TRACE,
            family = "bindings.admission", operation = "symbol schema compatibility",
            tariff_revision = 1_u64, phase = "validation", action = "identity-comparison",
            count = comparisons, unit = "comparisons",
            outcome = if result.is_ok() { "completed" } else { "refused" },
            complete = true, loss = false);
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use nrz_cas::limits::Limits;
    use std::sync::{
        Arc,
        atomic::{AtomicUsize, Ordering},
    };
    use tracing::{Event, Metadata, Subscriber, span};

    struct LayoutEvents(Arc<AtomicUsize>);

    impl Subscriber for LayoutEvents {
        fn enabled(&self, _: &Metadata<'_>) -> bool {
            true
        }
        fn new_span(&self, _: &span::Attributes<'_>) -> span::Id {
            span::Id::from_u64(1)
        }
        fn record(&self, _: &span::Id, _: &span::Record<'_>) {}
        fn record_follows_from(&self, _: &span::Id, _: &span::Id) {}
        fn event(&self, event: &Event<'_>) {
            if event.metadata().name() == "nrz.layout" && event.metadata().target() == "nrz::work" {
                self.0.fetch_add(1, Ordering::Relaxed);
            }
        }
        fn enter(&self, _: &span::Id) {}
        fn exit(&self, _: &span::Id) {}
    }

    /// Schema comparison emits a bounded exit while observer scopes preserve the ledger.
    /// ´test:unit:schema-comparison-observer-equivalence´
    #[test]
    fn schema_comparison_observer_equivalence() -> Result<(), Box<dyn std::error::Error>> {
        let descriptor = Descriptor::ratio();
        let schema = SymbolSchema::freeze(
            &descriptor,
            [1, 1],
            [false, false],
            &mut Budget::new(Limits::default())?,
        )?;
        let run = || -> Result<(bool, u64, u64), Box<dyn std::error::Error>> {
            let mut exact = Budget::new(Limits::default())?;
            let matched = schema.matches(&descriptor, [1, 1], [false, false], &mut exact)?;
            let mut refused = Budget::new(Limits {
                work: 1,
                ..Limits::default()
            })?;
            assert!(matches!(
                schema.matches(&descriptor, [1, 1], [false, false], &mut refused),
                Err(AdmissionError::Algebra(_))
            ));
            Ok((matched, exact.usage().work, refused.usage().work))
        };
        let events = Arc::new(AtomicUsize::new(0));
        let enabled =
            crate::observer_dispatch::with_observer(LayoutEvents(Arc::clone(&events)), run)?;
        assert!(events.load(Ordering::Relaxed) > 0);
        let disabled =
            crate::observer_dispatch::with_observer(tracing::subscriber::NoSubscriber::new(), run)?;
        assert_eq!(enabled, disabled);
        Ok(())
    }
}
