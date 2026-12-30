// SPDX-License-Identifier: AGPL-3.0-only
#![doc = include_str!("../README.md")]

mod context;
mod conversion;
mod enclosure;
mod error;
mod finite;
mod format;
mod fused;
mod kernel;
#[expect(
    clippy::redundant_pub_crate,
    reason = "literal tokens and work counters are shared only inside private decoder modules"
)]
mod literal;

/// Request precision in binary digits.
const fn precision_digits<P: Scalar>() -> u64 {
    match P::PRECISION {
        Precision::F32 => 24,
        Precision::F64 => 53,
    }
}

/// One bounded phase receipt under the enclosing request span.
fn observe(
    operation: &'static str,
    phase: &'static str,
    unit: &'static str,
    count: u64,
    success: bool,
) {
    tracing::trace!(target: "nrz::work", request = ?tracing::Span::current().id(), attempt = "current call", operation, tariff_revision = 1_u64, realization_revision = 1_u64,
        phase, unit, count, outcome = if success {"completed"} else {"refused"},
        interval = "phase", loss = false, complete = success || phase != "grammar", role = "scalar", "nrz.layout");
}
mod pi;
mod prepared_dyadic_power;
mod prepared_expm1;
mod prepared_phase;
mod prepared_sincos;
#[expect(
    clippy::redundant_pub_crate,
    reason = "rounded primitives are shared only between private arithmetic modules"
)]
mod primitive;
mod reduction;

pub use context::ArithmeticContext;
pub use conversion::{PrecisionChange, narrow, widen};
pub use enclosure::Enclosure;
pub use error::ArithmeticFailure;
pub use finite::Finite;
pub use format::{Precision, Scalar};
pub use kernel::{
    Dyadic, DyadicInterval, KernelBudget, KernelCertificate, KernelError, KernelEvaluation,
    KernelLaw, KernelUsage,
};
pub use literal::{DecodedLiteral, LiteralLimits, NumericLiteral};
pub use pi::{PiBounds, PiBudget, PiEnclosure, PiError, PiLimits, PiUsage};
pub use prepared_dyadic_power::{
    DyadicPowerFailure, DyadicPowerLimits, DyadicPowerOutput, DyadicPowerProgram,
};
pub use prepared_expm1::{ExpFailure, ExpInput, ExpOutput, ExpProgram};
pub use prepared_expm1::{Expm1Failure, Expm1Input, Expm1Output, Expm1Parameters, Expm1Program};
pub use prepared_expm1::{SigmoidFailure, SigmoidInput, SigmoidOutput, SigmoidProgram};
pub use prepared_phase::{
    PhaseCandidate, PhaseChartProgram, PhaseCoefficients, PhaseFailure, PhaseNativeEvaluation,
    PhaseNativeTrace, PhaseRatioStages, PhaseRecipe, PhaseRow, PhaseSearch, PhaseShift,
};
pub use prepared_sincos::{
    SincosAlternative, SincosCoefficients, SincosCriticalGuard, SincosCriticalStatus,
    SincosFailure, SincosInputStratum, SincosOutput, SincosProgram,
};
pub use reduction::{dot, norm_upper, sum};

#[cfg(any(doc, doctest))]
#[path = "../tests/conformance/type_twins.rs"]
mod type_twins;

pub use prepared_expm1::{TanhFailure, TanhInput, TanhOutput, TanhProgram};

#[cfg(test)]
mod tariff_tests {
    use super::*;
    use std::sync::{
        Arc, LazyLock,
        atomic::{AtomicU8, Ordering},
    };
    use tracing::{Dispatch, Event, Metadata, Subscriber, span, subscriber};

    /// Keep a second dispatcher registered while scoped attempts run.
    static FALLBACK: LazyLock<Dispatch> =
        LazyLock::new(|| Dispatch::new(subscriber::NoSubscriber::default()));

    /// Record field presence without retaining requests.
    #[derive(Debug)]
    struct Capture(Arc<AtomicU8>);

    impl tracing::field::Visit for Capture {
        fn record_debug(&mut self, _: &tracing::field::Field, _: &dyn core::fmt::Debug) {}
        fn record_str(&mut self, field: &tracing::field::Field, value: &str) {
            if field.name() == "operation" {
                let flag = match value {
                    "literal" => 1,
                    "pi" => 2,
                    "half pi" => 4,
                    "kernel" => 8,
                    _ => 0,
                };
                self.0.fetch_or(flag, Ordering::Relaxed);
            }
        }
    }

    impl Subscriber for Capture {
        fn enabled(&self, meta: &Metadata<'_>) -> bool {
            meta.target() == "nrz::work"
        }
        fn new_span(&self, _: &span::Attributes<'_>) -> span::Id {
            span::Id::from_u64(1)
        }
        fn record(&self, _: &span::Id, _: &span::Record<'_>) {}
        fn record_follows_from(&self, _: &span::Id, _: &span::Id) {}
        fn enter(&self, _: &span::Id) {}
        fn exit(&self, _: &span::Id) {}
        fn event(&self, event: &Event<'_>) {
            let fields = event.metadata().fields();
            if [
                "operation",
                "phase",
                "unit",
                "interval",
                "loss",
                "complete",
                "outcome",
            ]
            .iter()
            .all(|key| fields.field(key).is_some())
            {
                event.record(&mut Self(Arc::clone(&self.0)));
            }
        }
    }

    /// Scoped tracing preserves reusable attempts and partial admission.
    /// ´test:unit:scoped-attempts´
    #[test]
    fn scoped_attempts() -> Result<(), Box<dyn std::error::Error>> {
        LazyLock::force(&FALLBACK);
        let context = ArithmeticContext::new()?;
        let run = || -> Result<_, Box<dyn std::error::Error>> {
            let mut ledger = PiBudget::new(PiLimits {
                work: 108,
                steps: 0,
                staged_bytes: 1024,
                output_bytes: 1024,
            });
            let circle = PiEnclosure::new(Finite::new(2.0_f64)?, &context, &mut ledger)?;
            let half = circle.half_enclosure(&mut ledger)?;
            let mut receipt = u64::MAX;
            let literal = NumericLiteral::new_with_work(
                "-00.50e+0001/2",
                LiteralLimits::default(),
                &mut receipt,
            )?;
            let intake = receipt;
            let first = literal.decode_with_work::<f32>(&context, &mut receipt)?;
            let second = literal.decode_with_work::<f64>(&context, &mut receipt)?;
            assert_eq!(intake, 15);
            assert_eq!(first.work_used(), 46);
            assert_eq!(receipt, 75);
            let mut kernel = KernelBudget::new(123);
            let value = KernelEvaluation::<f64>::rational(
                1,
                10,
                LiteralLimits::default(),
                &context,
                &mut kernel,
            )?;
            let record = value.export(&mut kernel)?;
            let refusal = value.export(&mut kernel);
            assert_eq!(refusal, Err(KernelError::WorkLimit));
            Ok((
                first.center(),
                second.center(),
                receipt,
                circle,
                half,
                ledger.usage(),
                (value.enclosure(), record, refusal, kernel.usage()),
            ))
        };
        let seen = Arc::new(AtomicU8::new(0));
        let enabled = subscriber::with_default(Capture(Arc::clone(&seen)), run)?;
        assert_eq!(seen.load(Ordering::Relaxed), 15);
        assert_eq!(
            enabled,
            subscriber::with_default(subscriber::NoSubscriber::default(), run)?
        );
        let mut receipt = 999;
        let mut refused =
            NumericLiteral::new_with_work("1e000", LiteralLimits::new(1, 0, 5), &mut receipt);
        assert!(refused.is_err());
        assert_eq!(receipt, 1);
        refused = NumericLiteral::new_with_work("1e000", LiteralLimits::new(1, 0, 6), &mut receipt);
        assert!(
            refused?
                .decode_with_work::<f32>(&context, &mut receipt)
                .is_err()
        );
        assert_eq!(receipt, 6);
        for (tiny, price) in [(f64::from_bits(1), 1128), (f64::from_bits(2), 1127)] {
            let mut pi = PiBudget::new(PiLimits {
                work: price,
                steps: 0,
                staged_bytes: 256,
                output_bytes: 80,
            });
            assert_eq!(
                PiEnclosure::new(Finite::new(tiny)?, &context, &mut pi),
                Err(PiError::StepLimit)
            );
            assert_eq!(pi.usage().work, price);
        }
        Ok(())
    }
}
