// SPDX-License-Identifier: AGPL-3.0-only
//! Inspect aggregate phase admission observations without count pins.

use std::sync::{
    Arc,
    atomic::{AtomicUsize, Ordering},
};

/// Track completion and refusal exits for one declared layout operation.
#[derive(Clone)]
pub(super) struct LayoutObserver {
    /// Expected operation.
    operation: &'static str,
    /// Expected action.
    action: &'static str,
    /// Expected phase.
    phase: &'static str,
    /// Completed exits.
    completed: Arc<AtomicUsize>,
    /// Refused exits.
    refused: Arc<AtomicUsize>,
}

/// Validated fields of one observed layout exit.
#[derive(Default)]
#[expect(
    clippy::struct_excessive_bools,
    reason = "each event field is checked independently"
)]
struct Fields {
    /// The intended family.
    family: bool,
    /// The intended operation.
    operation: bool,
    /// Admission phase.
    phase: bool,
    /// The intended action.
    action: bool,
    /// Revision one.
    revision: bool,
    /// Some count was supplied without pinning its value.
    count: bool,
    /// Record unit.
    unit: bool,
    /// Exit outcome.
    outcome: Option<bool>,
    /// The event is complete.
    complete: bool,
    /// The event reports no loss.
    loss: bool,
    /// Expected operation.
    expected_operation: &'static str,
    /// Expected action.
    expected_action: &'static str,
    /// Expected phase.
    expected_phase: &'static str,
}

impl LayoutObserver {
    /// Observe one family/operation/action combination.
    pub(super) fn new(operation: &'static str, action: &'static str) -> Self {
        Self {
            operation,
            action,
            phase: "admission",
            completed: Arc::new(AtomicUsize::new(0)),
            refused: Arc::new(AtomicUsize::new(0)),
        }
    }

    /// Observe a later bounded native phase.
    pub(super) fn for_phase(
        operation: &'static str,
        action: &'static str,
        phase: &'static str,
    ) -> Self {
        Self {
            phase,
            ..Self::new(operation, action)
        }
    }

    /// Require at least one exit of each kind.
    pub(super) fn assert_both(&self) {
        assert!(self.completed.load(Ordering::Relaxed) > 0);
        assert!(self.refused.load(Ordering::Relaxed) > 0);
    }
}

impl tracing::field::Visit for Fields {
    fn record_str(&mut self, field: &tracing::field::Field, value: &str) {
        match field.name() {
            "family" => {
                self.family = value
                    == if self.expected_operation == "complex phase components" {
                        "bindings.phase"
                    } else {
                        "matrix.loan"
                    }
            }
            "operation" => self.operation = value == self.expected_operation,
            "phase" => self.phase = value == self.expected_phase,
            "action" => self.action = value == self.expected_action,
            "unit" => self.unit = value == "records",
            "outcome" => {
                self.outcome = match value {
                    "completed" => Some(true),
                    "refused" => Some(false),
                    _ => None,
                }
            }
            _ => {}
        }
    }

    fn record_u64(&mut self, field: &tracing::field::Field, value: u64) {
        match field.name() {
            "tariff_revision" => self.revision = value == 1,
            "count" => self.count = true,
            _ => {}
        }
    }

    fn record_bool(&mut self, field: &tracing::field::Field, value: bool) {
        match field.name() {
            "complete" => self.complete = value,
            "loss" => self.loss = !value,
            _ => {}
        }
    }

    fn record_debug(&mut self, _field: &tracing::field::Field, _value: &dyn std::fmt::Debug) {}
}

impl tracing::Subscriber for LayoutObserver {
    fn enabled(&self, metadata: &tracing::Metadata<'_>) -> bool {
        metadata.name() == "nrz.layout" && metadata.target() == "nrz::work"
    }

    fn new_span(&self, _attributes: &tracing::span::Attributes<'_>) -> tracing::span::Id {
        tracing::span::Id::from_u64(1)
    }

    fn record(&self, _span: &tracing::span::Id, _values: &tracing::span::Record<'_>) {}
    fn record_follows_from(&self, _span: &tracing::span::Id, _follows: &tracing::span::Id) {}

    fn event(&self, event: &tracing::Event<'_>) {
        let mut fields = Fields {
            expected_operation: self.operation,
            expected_action: self.action,
            expected_phase: self.phase,
            ..Fields::default()
        };
        event.record(&mut fields);
        if !fields.operation {
            return;
        }
        assert!(fields.family && fields.phase && fields.action);
        assert!(fields.revision && fields.count && fields.unit);
        assert!(fields.complete && fields.loss);
        match fields.outcome {
            Some(true) => {
                self.completed.fetch_add(1, Ordering::Relaxed);
            }
            Some(false) => {
                self.refused.fetch_add(1, Ordering::Relaxed);
            }
            None => panic!("layout outcome is neither completed nor refused"),
        }
    }

    fn enter(&self, _span: &tracing::span::Id) {}
    fn exit(&self, _span: &tracing::span::Id) {}
}
