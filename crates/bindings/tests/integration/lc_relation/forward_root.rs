// SPDX-License-Identifier: AGPL-3.0-only
//! Exact signed reciprocal-root controls using the original independent supports.

use super::{
    Q,
    support::{TestResult, input, ledger, number},
};
use nrz_bindings::{
    Budget, ForwardArcEndpoint, ForwardCutDisposition, LcCertainty, LcForwardCover, LcInput,
    LcPhaseEndpoint, LcRelation, Limits,
};
use nrz_cas::{Rational, pi_bounds::PiBoundCertificate};

fn r(value: &str) -> TestResult<Rational> {
    Ok(Rational::parse(value, &mut ledger()?)?)
}
fn pair(values: [&str; 2]) -> TestResult<[Rational; 2]> {
    Ok([r(values[0])?, r(values[1])?])
}
fn interval(q: Q, values: [&str; 2]) -> TestResult<LcInput> {
    input(q, Some(number(values[0])?), Some(number(values[1])?))
}
fn pi() -> TestResult<PiBoundCertificate> {
    Ok(PiBoundCertificate {
        version: 1,
        terms: [2, 1],
        sums: pair(["74/375", "1/239"])?,
        lower: r("640/205")?,
        upper: r("640/203")?,
    })
}
fn original(elements: [&str; 2], phase: [&str; 2]) -> TestResult<LcRelation> {
    Ok(LcRelation::new(
        "root epoch".into(),
        0,
        vec![
            interval(Q::Inductance, ["1", "9"])?,
            interval(Q::Inductance, elements)?,
            interval(Q::Capacitance, ["1", "1"])?,
            interval(Q::InitialPhase, phase)?,
            interval(Q::Energy, ["0", "1"])?,
        ],
        &mut ledger()?,
    )?)
}
fn candidate(b: u32, budget: &mut Budget) -> TestResult<LcForwardCover> {
    Ok(original(["2", "2"], ["0", "11/2"])?.forward_cover(
        interval(Q::Time(0), ["1", "1"])?,
        pair(["0", "1"])?,
        pair(["1", "3"])?,
        &pi()?,
        b,
        budget,
    )?)
}

/// Attained corners follow signed time even with repeated declarations and energy.
/// ´test:integration:forward-root-signed-extrema´
#[test]
fn forward_root_signed_extrema() -> TestResult {
    let relation = original(["2", "5"], ["0", "0"])?;
    for (times, cycles, products) in [
        (["-3", "-1"], ["-1", "-1"], ["2", "5"]),
        (["-1", "1"], ["-1", "0"], ["2", "2"]),
        (["0", "0"], ["0", "0"], ["5", "2"]),
        (["1", "3"], ["0", "0"], ["5", "2"]),
    ] {
        let cover = relation.forward_cover(
            interval(Q::Time(0), times)?,
            pair(cycles)?,
            pair(["1", "3"])?,
            &pi()?,
            0,
            &mut ledger()?,
        )?;
        assert_eq!(cover.relation().inputs().len(), 5);
        for ((endpoint, time), product) in cover.lifted().iter().zip(times).zip(products) {
            assert_eq!(endpoint.parts(), (&r("0")?, &r(time)?, &r(product)?));
        }
        assert_eq!(cover.certainty(), LcCertainty::Certified);
        for rate in ["-1", "0", "1/4", "1"] {
            assert!(cover.witness(r(rate)?, r("0")?, &mut ledger()?).is_err());
        }
        cover.witness(r("1/2")?, r("0")?, &mut ledger()?)?;
    }
    Ok(())
}

/// Opposing signs and equality use the exact zero face even with broad outer support.
/// ´test:integration:forward-root-zero-face´
#[test]
fn forward_root_zero_face() -> TestResult {
    for (alpha, time, expected) in [
        ("-1", "1", "-1"),
        ("-1", "2", "0"),
        ("1", "-1", "0"),
        ("1", "-2", "-1"),
        ("0", "0", "0"),
    ] {
        let relation = original(["2", "2"], [alpha, alpha])?;
        let cycles = match (alpha, time) {
            ("0", "0") | ("1", "-1") => ["0", "0"],
            _ => ["-1", "0"],
        };
        let cover = relation.forward_cover(
            interval(Q::Time(0), [time, time])?,
            pair(cycles)?,
            pair(["1", "3"])?,
            &pi()?,
            0,
            &mut ledger()?,
        )?;
        assert_eq!(cover.certainty(), LcCertainty::Certified);
        assert_eq!(
            cover.arc(r(expected)?, &mut ledger()?)?.nonempty(),
            Some(true)
        );
        if cycles[0] != cycles[1] {
            let other = if expected == "0" { "-1" } else { "0" };
            assert_eq!(
                cover.arc(r(other)?, &mut ledger()?)?.nonempty(),
                Some(false)
            );
        }
    }
    Ok(())
}

/// An unresolved upper face retains both candidates through exhausted and failed proposals.
/// ´test:integration:forward-root-refinement´
#[test]
fn forward_root_refinement() -> TestResult {
    let cover = candidate(0, &mut ledger()?)?;
    assert_eq!(cover.certainty(), LcCertainty::Undecided);
    assert_eq!(cover.outer_lifted(), &pair(["1/3", "13/2"])?);
    assert_eq!(cover.arc(r("1")?, &mut ledger()?)?.nonempty(), None);
    let arc = cover.arc(r("0")?, &mut ledger()?)?;
    assert!(matches!(
        arc.endpoints().1,
        LcPhaseEndpoint::Cut(ForwardArcEndpoint::Outer {
            cut: ForwardCutDisposition::Unresolved,
            ..
        })
    ));
    let mut exhausted = Budget::new(Limits {
        work: 75_000,
        ..Limits::default()
    })?;
    assert!(
        cover
            .refine(pair(["1", "3"])?, &pi()?, 4, &mut exhausted)
            .is_err()
    );
    assert!(
        exhausted.usage().work > cover.usage()[1].work.saturating_sub(cover.usage()[0].work) / 2
    );
    assert_eq!(cover.certainty(), LcCertainty::Undecided);
    let next = cover.refine(pair(["1", "3"])?, &pi()?, 4, &mut ledger()?)?;
    assert_eq!(next.certainty(), LcCertainty::Certified);
    assert_eq!(next.cycles(), cover.cycles());
    assert_eq!(next.arc(r("1")?, &mut ledger()?)?.nonempty(), Some(false));
    assert_eq!(cover.certainty(), LcCertainty::Undecided);
    for bracket in [
        ["0", "3"],
        ["1", "-3"],
        ["2", "1"],
        ["3/2", "2"],
        ["1", "4/3"],
    ] {
        assert!(
            cover
                .refine(pair(bracket)?, &pi()?, 3, &mut ledger()?)
                .is_err()
        );
    }
    for elements in [["1", "4"], ["2", "5"]] {
        let relation = original(elements, ["0", "0"])?;
        let make = |bracket, certificate: &PiBoundCertificate| -> TestResult {
            relation.forward_cover(
                interval(Q::Time(0), ["1", "1"])?,
                pair(["0", "0"])?,
                pair(bracket)?,
                certificate,
                0,
                &mut ledger()?,
            )?;
            Ok(())
        };
        for bracket in [
            ["-1", "3"],
            ["1", "-3"],
            ["2", "1"],
            ["1", "3/2"],
            ["3/2", "3"],
        ] {
            assert!(make(bracket, &pi()?).is_err());
        }
        let mut damaged = pi()?;
        damaged.version += 1;
        assert!(make(["1", "3"], &damaged).is_err());
        damaged = pi()?;
        damaged.upper = r("3")?;
        assert!(make(["1", "3"], &damaged).is_err());
    }
    Ok(())
}

/// Work, output and staged boundaries are independently reproducible.
/// ´test:integration:forward-root-admission´
#[test]
fn forward_root_admission() -> TestResult {
    for proposals in [0, 4] {
        let mut measured = ledger()?;
        let cover = candidate(proposals, &mut measured)?;
        let (work, output, staged) = if proposals == 0 {
            (76_452, 23_692, 61_047)
        } else {
            (106_343, 23_692, 61_047)
        };
        assert_eq!(measured.usage().work, work);
        assert_eq!(
            cover.retained_payload_bytes() + cover.relation().retained_payload_bytes(),
            output
        );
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
            account.work(17, nrz_cas::Location::new("forward query prefix"))?;
            assert_eq!(candidate(proposals, &mut account).is_ok(), pass);
            assert!(account.usage().work > 17);
            if pass {
                assert_eq!(account.usage().work, work + 17);
            }
        }
    }
    Ok(())
}
