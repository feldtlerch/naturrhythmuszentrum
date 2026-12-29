// SPDX-License-Identifier: AGPL-3.0-only
//! Independent corner, exact metadata, and cumulative admission controls.

use super::support::{TestResult, input, integer, ledger, number, pi_certificate, relation};
use crate::integration::pi_conversion::pi;
use nrz_bindings::readings::algebra::{FaultKind, Location, limits::BudgetKind};
use nrz_bindings::{
    Budget, ForwardArcEndpoint, LcCertainty, LcForwardCover, LcPhaseEndpoint, LcQuantity as Q,
    Limits,
};
use nrz_matrix::{LcForwardProjection, LcProjectionError};
use nrz_scalar::{ArithmeticContext, LiteralLimits, Precision, Scalar};

fn roots(
    elements: [&str; 2],
    capacitors: [&str; 2],
    time: [&str; 2],
    phase: [&str; 2],
    cycles: [i64; 2],
    attempts: u32,
) -> TestResult<LcForwardCover> {
    let relation = relation(vec![
        input(Q::Inductance, elements)?,
        input(Q::Capacitance, capacitors)?,
        input(Q::InitialPhase, phase)?,
    ])?;
    let mut certificate = pi_certificate()?;
    certificate.lower = number("640/205")?;
    certificate.upper = number("640/203")?;
    Ok(relation.forward_cover(
        input(Q::Time(0), time)?,
        [integer(cycles[0])?, integer(cycles[1])?],
        [number("1")?, number("3")?],
        &certificate,
        attempts,
        &mut ledger()?,
    )?)
}

/// Signed corner oracles are computed separately in binary64, including a negative lift.
/// ´test:integration:forward-root-numerical-corners´
#[test]
fn forward_root_numerical_corners() -> TestResult {
    corners::<f32>()?;
    corners::<f64>()
}

fn corners<P: Scalar + 'static>() -> TestResult {
    let context = ArithmeticContext::new()?;
    let circle = pi::<P>(&context, &mut ledger()?)?;
    for (elements, capacitors, times, cycles, expected) in [
        (
            ["4", "5"],
            ["1", "1"],
            ["1", "1"],
            [0, 0],
            [1.0 / 5.0_f64.sqrt(), 0.5],
        ),
        (
            ["2", "2"],
            ["1", "1"],
            ["1", "1"],
            [0, 0],
            [std::f64::consts::FRAC_1_SQRT_2; 2],
        ),
        (
            ["2", "3"],
            ["1", "2"],
            ["-2", "-1"],
            [-1, -1],
            [
                std::f64::consts::TAU - 2.0_f64.sqrt(),
                std::f64::consts::TAU - 1.0 / 6.0_f64.sqrt(),
            ],
        ),
        (
            ["2", "5"],
            ["1", "1"],
            ["-1", "1"],
            [-1, 0],
            [
                std::f64::consts::TAU - std::f64::consts::FRAC_1_SQRT_2,
                std::f64::consts::FRAC_1_SQRT_2,
            ],
        ),
        (
            ["2", "3"],
            ["1", "2"],
            ["1", "2"],
            [0, 0],
            [1.0 / 6.0_f64.sqrt(), 2.0_f64.sqrt()],
        ),
        (["2", "2"], ["1", "1"], ["0", "0"], [0, 0], [0.0, 0.0]),
    ] {
        let cover = roots(elements, capacitors, times, ["0", "0"], cycles, 0)?;
        let native = LcForwardProjection::new(
            cover,
            circle.clone(),
            LiteralLimits::default(),
            &context,
            &mut ledger()?,
        )?;
        let first = native.arcs().first().ok_or("first candidate")?;
        let last = native.arcs().last().ok_or("last candidate")?;
        for (bound, value) in [first.endpoints()[0], last.endpoints()[1]]
            .into_iter()
            .zip(expected)
        {
            let width = bound.upper().get().to_f64() - bound.lower().get().to_f64();
            let eps = match P::PRECISION {
                Precision::F32 => f64::from(f32::EPSILON),
                Precision::F64 => f64::EPSILON,
            };
            assert!(width <= 32.0 * eps * value.abs().max(1.0));
            assert!(bound.lower().get().to_f64() <= value && value <= bound.upper().get().to_f64());
        }
        assert_eq!(
            native.arcs().len(),
            usize::try_from(cycles[1] - cycles[0] + 1)?
        );
        assert!(native.pi().same_region(&circle));
    }
    Ok(())
}

fn query() -> TestResult<LcForwardCover> {
    roots(["2", "2"], ["1", "1"], ["1", "1"], ["0", "11/2"], [0, 1], 0)
}

/// Boundaries for a two-cell family containing a lifted root and unresolved outer faces.
/// ´test:integration:forward-root-family-resources´
#[test]
fn forward_root_family_resources() -> TestResult {
    boundaries::<f32>()?;
    boundaries::<f64>()
}

fn boundaries<P: Scalar + 'static>() -> TestResult {
    let exact = query()?;
    let context = ArithmeticContext::new()?;
    let circle = pi::<P>(&context, &mut ledger()?)?;
    let project = |budget: &mut Budget| {
        LcForwardProjection::new(
            exact.clone(),
            circle.clone(),
            LiteralLimits::default(),
            &context,
            budget,
        )
    };
    let mut measured = ledger()?;
    let result = project(&mut measured)?;
    assert_eq!(result.cover().certainty(), LcCertainty::Undecided);
    let [first, last] = result.arcs() else {
        return Err("candidate count".into());
    };
    assert_eq!(first.exact().nonempty(), Some(true));
    assert!(first.exact().endpoints().1.coefficients().is_none());
    let refined = exact.refine(
        [number("1")?, number("3")?],
        &{
            let mut cert = pi_certificate()?;
            cert.lower = number("640/205")?;
            cert.upper = number("640/203")?;
            cert
        },
        4,
        &mut ledger()?,
    )?;
    let resolved = LcForwardProjection::new(
        refined,
        circle.clone(),
        LiteralLimits::default(),
        &context,
        &mut ledger()?,
    )?;
    assert_eq!(resolved.cover().certainty(), LcCertainty::Certified);
    assert_eq!(resolved.arcs().len(), 2);
    assert_eq!(resolved.arcs()[1].exact().nonempty(), Some(false));
    assert_eq!(last.exact().nonempty(), None);
    assert!(matches!(
        first.exact().endpoints().0,
        LcPhaseEndpoint::Cut(ForwardArcEndpoint::Lifted { .. })
    ));
    assert!(matches!(
        last.exact().endpoints().0,
        LcPhaseEndpoint::Cut(ForwardArcEndpoint::Outer { .. })
    ));
    let (work, output, staged) = match P::PRECISION {
        Precision::F32 => (8_591, 37_984, 65_210),
        Precision::F64 => (8_910, 38_032, 65_290),
    };
    assert_eq!(measured.usage().work, work);
    assert_eq!(result.owned_bytes(), output);
    for (w, o, s, pass) in [
        (work, output, staged, true),
        (work - 1, output, staged, false),
        (work, output - 1, staged, false),
        (work, output, staged - 1, false),
    ] {
        let mut account = Budget::new(Limits {
            work: w + 17,
            output_bytes: o,
            staged_payload_bytes: s,
            ..Limits::default()
        })?;
        account.work(17, Location::new("forward query prefix"))?;
        let result = project(&mut account);
        assert_eq!(result.is_ok(), pass);
        if let Err(failure) = result {
            check_prefix::<P>(
                failure,
                account.usage().work,
                [w, o, s],
                [work, output, staged],
            )?;
        }
        assert!(account.usage().work > 17);
        if pass {
            assert_eq!(account.usage().work, work + 17);
        }
        assert_eq!(exact.cycles(), &[integer(0)?, integer(1)?]);
    }
    Ok(())
}

/// Original affine spelling, multiplication and addition must produce identical endpoint bits.
/// ´test:integration:forward-square-affine-bits´
#[test]
fn forward_square_affine_bits() -> TestResult {
    affine_bits::<f32>()?;
    affine_bits::<f64>()
}

fn affine_bits<P: Scalar + 'static>() -> TestResult {
    let context = ArithmeticContext::new()?;
    let circle = pi::<P>(&context, &mut ledger()?)?;
    let exact = super::support::cover(["2", "2"], [0, 1])?;
    let next = exact.refine(
        [number("1/4")?, number("1")?],
        &pi_certificate()?,
        0,
        &mut ledger()?,
    )?;
    assert_eq!(next.certainty(), LcCertainty::Certified);
    assert_eq!(next.cycles(), exact.cycles());
    assert_eq!(
        next.lifted().each_ref().map(|value| value.rational()),
        exact.lifted().each_ref().map(|value| value.rational())
    );

    let native = LcForwardProjection::new(
        exact,
        circle.clone(),
        LiteralLimits::default(),
        &context,
        &mut ledger()?,
    )?;
    for arc in native.arcs() {
        let pair = arc.exact().outer().endpoints();
        for (endpoint, actual) in <[_; 2]>::from(pair).into_iter().zip(arc.endpoints()) {
            let (a, b) = endpoint.coefficients();
            let decode = |r: &nrz_bindings::Rational| -> TestResult<nrz_scalar::Enclosure<P>> {
                let spelling = r.exact_string(&mut ledger()?)?;
                let mut used = 0;
                Ok(nrz_scalar::NumericLiteral::new_with_work(
                    &spelling,
                    LiteralLimits::default(),
                    &mut used,
                )?
                .decode_with_work::<P>(&context, &mut used)?
                .enclosure())
            };
            let expected =
                decode(a)?.add(decode(b)?.mul(circle.pi().enclosure(), &context)?, &context)?;
            assert!(expected.lower().get().same_bits(actual.lower().get()));
            assert!(expected.upper().get().same_bits(actual.upper().get()));
        }
    }
    Ok(())
}

/// Distinguish the final addition, output reservation and nested exact cut.
/// Prefixes include the caller's original seventeen units.
fn check_prefix<P: Scalar>(
    failure: LcProjectionError,
    retained: u64,
    [w, o, s]: [u64; 3],
    [work, output, staged]: [u64; 3],
) -> TestResult {
    let (spent, kind, required) = if w < work {
        (work - 15, BudgetKind::Work, work + 17)
    } else if o < output {
        (850, BudgetKind::OutputBytes, output)
    } else {
        (
            if P::PRECISION == Precision::F32 {
                6054
            } else {
                6257
            },
            BudgetKind::StagedPayloadBytes,
            2967,
        )
    };
    let fault = match failure {
        LcProjectionError::Resources(fault) if w < work || o < output => fault,
        LcProjectionError::Declaration(nrz_bindings::LcRelationError::Algebra(fault))
            if s < staged =>
        {
            fault
        }
        other => return Err(format!("unexpected projection refusal: {other:?}").into()),
    };
    assert!(
        matches!(fault.kind, FaultKind::Exhausted { budget, needed, .. } if budget == kind && needed == required)
    );
    assert_eq!(retained, spent);
    Ok(())
}
