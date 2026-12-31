// SPDX-License-Identifier: AGPL-3.0-only
//! Equal dimensions must preserve their named physical meaning.
use super::{Order, Tag, derivative};
use crate::{AdmissionError, LcWaveformPosition};

/// ´test:unit:sinusoid-derivative-positions´
#[test]
fn sinusoid_derivative_positions() -> Result<(), AdmissionError> {
    for sample in [
        Tag::VoltageSample,
        Tag::CurrentSample,
        Tag::ChargeSample,
        Tag::FluxSample,
    ] {
        for order in [Order::First, Order::Second] {
            let (_, role) = derivative(sample, order)?;
            let descriptor = role.descriptor()?;
            assert!(descriptor.kind().is_waveform_kind());
            LcWaveformPosition::new(role, 0, None, None, None, descriptor)?;
        }
    }
    for (role, other) in [
        (Tag::ChargeDerivative, Tag::CurrentSample),
        (Tag::FluxDerivative, Tag::VoltageSample),
        (Tag::ChargeSecondDerivative, Tag::CurrentDerivative),
        (Tag::FluxSecondDerivative, Tag::VoltageDerivative),
    ] {
        let wrong = other.descriptor()?;
        assert_eq!(role.descriptor()?.dimension(), wrong.dimension());
        assert!(LcWaveformPosition::new(role, 0, None, None, None, wrong).is_err());
    }
    assert!(derivative(Tag::Rate, Order::First).is_err());
    Ok(())
}
