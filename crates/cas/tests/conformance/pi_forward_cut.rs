// SPDX-License-Identifier: AGPL-3.0-only
//! Public reciprocal-root forward cut conformance.

use nrz_cas::lattice::PiIntervalCover;
use nrz_cas::limits::{Budget, Limits};
use nrz_cas::pi_bounds::PiBoundCertificate;
use nrz_cas::{
    Fault, FaultKind, InvalidCode, Location, PiForwardCutCover, Rational, ReciprocalRootEndpoint,
};

const AT: Location = Location::new("reciprocal-root pi forward cut test");

fn budget() -> Result<Budget, Fault> {
    Budget::new(Limits::default())
}
fn r(text: &str, budget: &mut Budget) -> Result<Rational, Fault> {
    Rational::parse(text, budget)
}
fn pi(budget: &mut Budget) -> Result<PiBoundCertificate, Fault> {
    Ok(PiBoundCertificate {
        version: 1,
        terms: [2, 1],
        sums: [r("74/375", budget)?, r("1/239", budget)?],
        lower: r("640/205", budget)?,
        upper: r("640/203", budget)?,
    })
}
fn endpoint(
    alpha: &str,
    time: &str,
    product: &str,
    budget: &mut Budget,
) -> Result<ReciprocalRootEndpoint, Fault> {
    ReciprocalRootEndpoint::check(
        r(alpha, budget)?,
        r(time, budget)?,
        r(product, budget)?,
        budget,
    )
}
fn cover(
    endpoints: [ReciprocalRootEndpoint; 2],
    products: [&str; 2],
    outer: [&str; 2],
    cycles: [&str; 2],
    attempts: u32,
    pi: &PiBoundCertificate,
    budget: &mut Budget,
) -> Result<PiForwardCutCover, Fault> {
    PiForwardCutCover::check(
        endpoints,
        [r(products[0], budget)?, r(products[1], budget)?],
        [
            [r("1", budget)?, r("3", budget)?],
            [r("1", budget)?, r("3", budget)?],
        ],
        [r(outer[0], budget)?, r(outer[1], budget)?],
        [r(cycles[0], budget)?, r(cycles[1], budget)?],
        pi,
        attempts,
        budget,
    )
}

/// Exercises the public forward cut contract.
/// ´test:integration:pi-forward-cut-rational-squares-use-exact-lift-even-with-wide-bracket´
#[test]
fn rational_squares_use_exact_lift_even_with_wide_bracket() -> Result<(), Fault> {
    let mut b = budget()?;
    let certificate = pi(&mut b)?;
    for product in ["4", "9/4"] {
        let endpoints = [
            endpoint("0", "0", "2", &mut b)?,
            endpoint("0", "1", product, &mut b)?,
        ];
        let result = cover(
            endpoints,
            ["2", "4"],
            ["0", "2"],
            ["0", "0"],
            0,
            &certificate,
            &mut b,
        )?;
        assert!(result.all_cuts_resolved());
        let exact = result.endpoints()[1]
            .rational()
            .ok_or_else(|| Fault::invalid(InvalidCode::EndpointMismatch, AT))?;
        let comparison = PiIntervalCover::check(
            [Rational::zero(), exact.clone()],
            [Rational::zero(), Rational::zero()],
            &certificate,
            &mut b,
        )?;
        let first = result.arc(Rational::zero(), &mut b)?;
        let second = comparison.arc(Rational::zero(), &mut b)?;
        assert_eq!(first.nonempty(), Some(true));
        assert_eq!(
            first.outer().endpoints().0.coefficients(),
            second.endpoints().0.coefficients()
        );
        assert_eq!(
            first.outer().endpoints().1.coefficients(),
            second.endpoints().1.coefficients()
        );
    }
    Ok(())
}

/// Exercises the public forward cut contract.
/// ´test:integration:pi-forward-cut-signed-nonsquare-arcs-and-refinement´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "shared signed and failed-refinement controls"
)]
fn signed_nonsquare_arcs_and_refinement() -> Result<(), Fault> {
    let mut b = budget()?;
    let certificate = pi(&mut b)?;
    let positive = [
        endpoint("0", "1", "2", &mut b)?,
        endpoint("11/2", "1", "2", &mut b)?,
    ];
    let unresolved = cover(
        positive,
        ["2", "2"],
        ["0", "7"],
        ["0", "1"],
        0,
        &certificate,
        &mut b,
    )?;
    assert!(!unresolved.all_cuts_resolved());
    assert_eq!(
        unresolved.arc(Rational::zero(), &mut b)?.nonempty(),
        Some(true)
    );
    let bracket = [
        [r("1", &mut b)?, r("3", &mut b)?],
        [r("1", &mut b)?, r("3", &mut b)?],
    ];
    let resolved = unresolved.refine(bracket.clone(), &certificate, 4, &mut b)?;
    assert!(resolved.all_cuts_resolved());
    assert_ne!(
        resolved.tightened_brackets(),
        unresolved.tightened_brackets()
    );
    assert_eq!(resolved.product_bounds(), unresolved.product_bounds());
    assert_eq!(
        resolved.arc(Rational::zero(), &mut b)?.nonempty(),
        Some(true)
    );
    let excluded = resolved.arc(r("1", &mut b)?, &mut b)?;
    assert_eq!(excluded.nonempty(), Some(false));
    assert!(matches!(
        excluded.endpoints()[1],
        nrz_cas::ForwardArcEndpoint::Outer {
            cut: nrz_cas::ForwardCutDisposition::Resolved(nrz_cas::ForwardCutRelation::Below),
            ..
        }
    ));
    let bad = [[r("2", &mut b)?, r("3", &mut b)?], bracket[1].clone()];
    assert!(unresolved.refine(bad, &certificate, 4, &mut b).is_err());
    let mut corrupt = certificate.clone();
    corrupt.version = 0;
    assert!(
        unresolved
            .refine(bracket.clone(), &corrupt, 4, &mut b)
            .is_err()
    );
    let weak = PiBoundCertificate {
        version: 1,
        terms: [0, 0],
        sums: [Rational::zero(), Rational::zero()],
        lower: r("-1", &mut b)?,
        upper: r("4", &mut b)?,
    };
    assert!(
        unresolved
            .refine(bracket.clone(), &weak, 4, &mut b)
            .is_err()
    );
    let mut limited = Budget::new(Limits {
        work: 20,
        ..Limits::default()
    })?;
    limited.work(7, AT)?;
    let prior = limited.usage().work;
    assert!(
        unresolved
            .refine(bracket, &certificate, 4, &mut limited)
            .is_err()
    );
    assert!(limited.usage().work > prior);
    assert!(!unresolved.all_cuts_resolved());

    let negative = [
        endpoint("0", "-1", "2", &mut b)?,
        endpoint("0", "-1", "2", &mut b)?,
    ];
    let result = cover(
        negative,
        ["2", "2"],
        ["-1", "-1/3"],
        ["-1", "-1"],
        4,
        &certificate,
        &mut b,
    )?;
    assert_eq!(result.arc(r("-1", &mut b)?, &mut b)?.nonempty(), Some(true));
    let crossing = [
        endpoint("0", "-1", "2", &mut b)?,
        endpoint("0", "1", "2", &mut b)?,
    ];
    let result = cover(
        crossing,
        ["2", "2"],
        ["-1", "1"],
        ["-1", "0"],
        4,
        &certificate,
        &mut b,
    )?;
    assert_eq!(result.arc(r("-1", &mut b)?, &mut b)?.nonempty(), Some(true));
    assert_eq!(result.arc(Rational::zero(), &mut b)?.nonempty(), Some(true));
    Ok(())
}

/// Exercises the public forward cut contract.
/// ´test:integration:pi-forward-cut-malformed-evidence-and-arc-indices-refuse´
#[test]
fn malformed_evidence_and_arc_indices_refuse() -> Result<(), Fault> {
    let mut b = budget()?;
    let certificate = pi(&mut b)?;
    let endpoints = [
        endpoint("0", "1", "2", &mut b)?,
        endpoint("0", "1", "2", &mut b)?,
    ];
    for (root, products, outer, cycles) in [
        (["0", "3"], ["2", "2"], ["0", "1"], ["0", "0"]),
        (["3", "1"], ["2", "2"], ["0", "1"], ["0", "0"]),
        (["2", "3"], ["2", "2"], ["0", "1"], ["0", "0"]),
        (["1", "1"], ["2", "2"], ["0", "1"], ["0", "0"]),
        (["1", "3"], ["3", "2"], ["0", "1"], ["0", "0"]),
        (["1", "3"], ["2", "2"], ["1", "0"], ["0", "0"]),
        (["1", "3"], ["2", "2"], ["0", "1/2"], ["0", "0"]),
        (["1", "3"], ["2", "2"], ["0", "1"], ["1/2", "0"]),
        (["1", "3"], ["2", "2"], ["0", "1"], ["1", "1"]),
    ] {
        let bracket = [r(root[0], &mut b)?, r(root[1], &mut b)?];
        let checked = PiForwardCutCover::check(
            endpoints.clone(),
            [r(products[0], &mut b)?, r(products[1], &mut b)?],
            [bracket.clone(), bracket],
            [r(outer[0], &mut b)?, r(outer[1], &mut b)?],
            [r(cycles[0], &mut b)?, r(cycles[1], &mut b)?],
            &certificate,
            0,
            &mut b,
        );
        assert!(checked.is_err());
    }
    let reversed = [
        endpoint("1", "1", "2", &mut b)?,
        endpoint("0", "1", "2", &mut b)?,
    ];
    assert!(
        cover(
            reversed,
            ["2", "2"],
            ["0", "2"],
            ["0", "0"],
            4,
            &certificate,
            &mut b,
        )
        .is_err()
    );
    let unproved_order = [
        endpoint("0", "1", "2", &mut b)?,
        endpoint("0", "1", "3", &mut b)?,
    ];
    let result = cover(
        unproved_order,
        ["2", "3"],
        ["0", "1"],
        ["0", "0"],
        4,
        &certificate,
        &mut b,
    )?;
    assert!(!result.all_cuts_resolved());
    assert_eq!(result.arc(Rational::zero(), &mut b)?.nonempty(), None);
    assert!(endpoint("0", "1", "0", &mut b).is_err());
    assert!(endpoint("0", "1", "-2", &mut b).is_err());
    let valid = cover(
        endpoints,
        ["2", "2"],
        ["0", "1"],
        ["0", "0"],
        0,
        &certificate,
        &mut b,
    )?;
    assert!(valid.arc(r("1/2", &mut b)?, &mut b).is_err());
    assert!(valid.arc(r("1", &mut b)?, &mut b).is_err());
    Ok(())
}

/// Exercises the public forward cut contract.
/// ´test:integration:pi-forward-cut-work-and-output-boundaries-retain-prior-spend´
#[test]
fn work_and_output_boundaries_retain_prior_spend() -> Result<(), Fault> {
    let mut setup = budget()?;
    let certificate = pi(&mut setup)?;
    let endpoints = [
        endpoint("0", "1", "2", &mut setup)?,
        endpoint("0", "1", "2", &mut setup)?,
    ];
    let products = [r("2", &mut setup)?, r("2", &mut setup)?];
    let brackets = [
        [r("1", &mut setup)?, r("3", &mut setup)?],
        [r("1", &mut setup)?, r("3", &mut setup)?],
    ];
    let outer = [r("0", &mut setup)?, r("1", &mut setup)?];
    let cycles = [r("0", &mut setup)?, r("0", &mut setup)?];
    let mut b = budget()?;
    b.work(7, AT)?;
    let result = PiForwardCutCover::check(
        endpoints.clone(),
        products.clone(),
        brackets.clone(),
        outer.clone(),
        cycles.clone(),
        &certificate,
        0,
        &mut b,
    )?;
    let work = b.usage().work;
    assert_eq!((work, result.retained_payload_bytes()), (54_395, 5_334));
    let mut at_work = Budget::new(Limits {
        work,
        ..Limits::default()
    })?;
    at_work.work(7, AT)?;
    PiForwardCutCover::check(
        endpoints.clone(),
        products.clone(),
        brackets.clone(),
        outer.clone(),
        cycles.clone(),
        &certificate,
        0,
        &mut at_work,
    )?;
    assert_eq!(at_work.usage().work, work);
    let limits = Limits {
        work: work - 1,
        ..Limits::default()
    };
    let mut below = Budget::new(limits)?;
    below.work(7, AT)?;
    assert!(
        PiForwardCutCover::check(
            endpoints.clone(),
            products.clone(),
            brackets.clone(),
            outer.clone(),
            cycles.clone(),
            &certificate,
            0,
            &mut below,
        )
        .is_err()
    );
    assert!(below.usage().work >= 7);
    let mut at_output = Budget::new(Limits {
        output_bytes: result.retained_payload_bytes(),
        ..Limits::default()
    })?;
    PiForwardCutCover::check(
        endpoints.clone(),
        products.clone(),
        brackets.clone(),
        outer.clone(),
        cycles.clone(),
        &certificate,
        0,
        &mut at_output,
    )?;
    let limits = Limits {
        output_bytes: result.retained_payload_bytes() - 1,
        ..Limits::default()
    };
    let mut below = Budget::new(limits)?;
    assert!(
        PiForwardCutCover::check(
            endpoints,
            products,
            brackets,
            outer,
            cycles,
            &certificate,
            0,
            &mut below,
        )
        .is_err()
    );
    Ok(())
}

/// Exercises the public forward cut contract.
/// ´test:integration:pi-forward-cut-varied-products-and-staged-boundary´
#[test]
fn varied_products_and_staged_boundary() -> Result<(), Fault> {
    let mut setup = budget()?;
    let certificate = pi(&mut setup)?;
    for product in ["3", "5"] {
        let endpoints = [
            endpoint("0", "1", product, &mut setup)?,
            endpoint("0", "1", product, &mut setup)?,
        ];
        let result = cover(
            endpoints,
            [product, product],
            ["0", "1"],
            ["0", "0"],
            4,
            &certificate,
            &mut setup,
        )?;
        assert!(result.all_cuts_resolved());
        assert_eq!(
            result.arc(Rational::zero(), &mut setup)?.nonempty(),
            Some(true)
        );
    }
    let endpoints = [
        endpoint("0", "1", "2", &mut setup)?,
        endpoint("0", "1", "2", &mut setup)?,
    ];
    let products = [r("2", &mut setup)?, r("2", &mut setup)?];
    let brackets = [
        [r("1", &mut setup)?, r("3", &mut setup)?],
        [r("1", &mut setup)?, r("3", &mut setup)?],
    ];
    let outer = [r("0", &mut setup)?, r("1", &mut setup)?];
    let cycles = [r("0", &mut setup)?, r("0", &mut setup)?];
    let pi_bytes = certificate.check(&mut setup)?.retained_bytes();
    let scratch = 64_u64.div_ceil(8).saturating_mul(64).saturating_add(2_048);
    let rational_bytes = |value: &Rational| {
        let (n, d) = value.component_bits();
        n.div_ceil(8)
            .saturating_add(d.div_ceil(8))
            .saturating_add(128)
    };
    let owned = endpoints
        .iter()
        .flat_map(|endpoint| {
            let (alpha, time, product) = endpoint.parts();
            let values: [&Rational; 3] = (alpha, time, product).into();
            values.into_iter().chain(endpoint.rational())
        })
        .chain(products.iter())
        .chain(brackets.iter().flatten())
        .chain(&outer)
        .chain(&cycles)
        .fold(512_u64, |sum, value| {
            sum.saturating_add(rational_bytes(value))
        })
        .saturating_add(
            (64_u64.div_ceil(8).saturating_mul(2).saturating_add(128)).saturating_mul(4),
        );
    let staged = owned.saturating_add(pi_bytes).saturating_add(scratch);
    assert_eq!(staged, 6_403);
    let mut at_limit = Budget::new(Limits {
        staged_payload_bytes: staged,
        component_bits: 64,
        ..Limits::default()
    })?;
    PiForwardCutCover::check(
        endpoints.clone(),
        products.clone(),
        brackets.clone(),
        outer.clone(),
        cycles.clone(),
        &certificate,
        0,
        &mut at_limit,
    )?;
    let mut below = Budget::new(Limits {
        staged_payload_bytes: staged - 1,
        component_bits: 64,
        ..Limits::default()
    })?;
    assert!(
        PiForwardCutCover::check(
            endpoints,
            products,
            brackets,
            outer,
            cycles,
            &certificate,
            0,
            &mut below,
        )
        .is_err()
    );
    Ok(())
}

/// Keeps an unresolved upper cut as an outer endpoint after proving a nonempty arc.
/// ´test:integration:pi-forward-cut-unresolved-upper-stays-outer´
#[test]
fn unresolved_upper_stays_outer() -> Result<(), Fault> {
    let mut b = budget()?;
    let certificate = pi(&mut b)?;
    let result = cover(
        [
            endpoint("0", "1", "2", &mut b)?,
            endpoint("557/100", "1", "2", &mut b)?,
        ],
        ["2", "2"],
        ["0", "7"],
        ["0", "1"],
        4,
        &certificate,
        &mut b,
    )?;
    let arc = result.arc(Rational::zero(), &mut b)?;
    assert_eq!(arc.nonempty(), Some(true));
    assert!(matches!(
        arc.endpoints()[1],
        nrz_cas::ForwardArcEndpoint::Outer {
            cut: nrz_cas::ForwardCutDisposition::Unresolved,
            ..
        }
    ));
    Ok(())
}

/// Resolves both sides of a mixed rational and irrational interval.
/// ´test:integration:pi-forward-cut-mixed-rational-endpoint-resolves´
#[test]
fn mixed_rational_endpoint_resolves() -> Result<(), Fault> {
    let mut b = budget()?;
    let certificate = pi(&mut b)?;
    let result = cover(
        [
            endpoint("0", "0", "2", &mut b)?,
            endpoint("0", "1", "2", &mut b)?,
        ],
        ["2", "2"],
        ["0", "1"],
        ["0", "0"],
        0,
        &certificate,
        &mut b,
    )?;
    assert!(result.all_cuts_resolved());
    assert_eq!(result.arc(Rational::zero(), &mut b)?.nonempty(), Some(true));
    Ok(())
}

/// Resolves faces from supplied bounds and exact zero comparisons before proposals.
/// ´test:integration:pi-forward-cut-supplied-bounds-and-zero-need-no-proposals´
#[test]
fn supplied_bounds_and_zero_need_no_proposals() -> Result<(), Fault> {
    let mut b = budget()?;
    let certificate = pi(&mut b)?;
    let positive = cover(
        [
            endpoint("0", "1", "2", &mut b)?,
            endpoint("0", "1", "2", &mut b)?,
        ],
        ["2", "2"],
        ["0", "1"],
        ["0", "0"],
        0,
        &certificate,
        &mut b,
    )?;
    assert!(positive.all_cuts_resolved());
    let crossing = cover(
        [
            endpoint("0", "-1", "2", &mut b)?,
            endpoint("0", "1", "2", &mut b)?,
        ],
        ["2", "2"],
        ["-1", "1"],
        ["-1", "0"],
        0,
        &certificate,
        &mut b,
    )?;
    assert!(crossing.all_cuts_resolved());
    Ok(())
}

/// Keeps a complete range when a broad pi certificate cannot separate a face.
/// ´test:integration:pi-forward-cut-coarse-pi-retains-all-cycles-at-large-cap´
#[test]
fn coarse_pi_retains_all_cycles_at_large_cap() -> Result<(), Fault> {
    let mut b = budget()?;
    let certificate = pi(&mut b)?;
    let result = cover(
        [
            endpoint("0", "1", "2", &mut b)?,
            endpoint("557/100", "1", "2", &mut b)?,
        ],
        ["2", "2"],
        ["0", "7"],
        ["0", "1"],
        200,
        &certificate,
        &mut b,
    )?;
    assert_eq!(
        result.candidate_cycles(),
        &[r("0", &mut b)?, r("1", &mut b)?]
    );
    assert!(!result.all_cuts_resolved());
    assert!(result.cuts().len() <= 4);
    Ok(())
}

/// Proves endpoint order from coordinatewise rational and reciprocal-root terms.
/// ´test:integration:pi-forward-cut-termwise-order-proves-shared-positive-terms´
#[test]
fn termwise_order_proves_shared_positive_terms() -> Result<(), Fault> {
    let mut b = budget()?;
    let certificate = pi(&mut b)?;
    let first = cover(
        [
            endpoint("0", "1", "3", &mut b)?,
            endpoint("0", "1", "3/2", &mut b)?,
        ],
        ["3/2", "3"],
        ["0", "2"],
        ["0", "0"],
        0,
        &certificate,
        &mut b,
    )?;
    assert_eq!(first.arc(Rational::zero(), &mut b)?.nonempty(), Some(true));
    let second = cover(
        [
            endpoint("0", "1", "2", &mut b)?,
            endpoint("1/10", "1", "2", &mut b)?,
        ],
        ["2", "2"],
        ["0", "2"],
        ["0", "0"],
        0,
        &certificate,
        &mut b,
    )?;
    assert_eq!(second.arc(Rational::zero(), &mut b)?.nonempty(), Some(true));
    Ok(())
}

/// Classifies malformed product, outer containment, pi and arc index evidence.
/// ´test:integration:pi-forward-cut-invalid-evidence-has-specific-codes´
#[test]
fn invalid_evidence_has_specific_codes() -> Result<(), Fault> {
    let mut b = budget()?;
    let certificate = pi(&mut b)?;
    let endpoints = [
        endpoint("0", "1", "3", &mut b)?,
        endpoint("0", "1", "3", &mut b)?,
    ];
    let bracket = [r("1", &mut b)?, r("3", &mut b)?];
    let wrong_product = PiForwardCutCover::check(
        endpoints,
        [r("2", &mut b)?, r("2", &mut b)?],
        [bracket.clone(), bracket.clone()],
        [r("0", &mut b)?, r("1", &mut b)?],
        [r("0", &mut b)?, r("0", &mut b)?],
        &certificate,
        0,
        &mut b,
    );
    assert!(matches!(
        wrong_product,
        Err(Fault {
            kind: FaultKind::Invalid(InvalidCode::DecisionBox),
            ..
        })
    ));
    let endpoints = [
        endpoint("0", "1", "2", &mut b)?,
        endpoint("0", "1", "2", &mut b)?,
    ];
    let bad_outer = PiForwardCutCover::check(
        endpoints.clone(),
        [r("2", &mut b)?, r("2", &mut b)?],
        [bracket.clone(), bracket],
        [r("0", &mut b)?, r("1/2", &mut b)?],
        [r("0", &mut b)?, r("0", &mut b)?],
        &certificate,
        0,
        &mut b,
    );
    assert!(matches!(
        bad_outer,
        Err(Fault {
            kind: FaultKind::Invalid(InvalidCode::EndpointMismatch),
            ..
        })
    ));
    let valid = cover(
        endpoints,
        ["2", "2"],
        ["0", "1"],
        ["0", "0"],
        0,
        &certificate,
        &mut b,
    )?;
    let bad_index = valid.arc(r("1/2", &mut b)?, &mut b);
    assert!(matches!(
        bad_index,
        Err(Fault {
            kind: FaultKind::Invalid(InvalidCode::DecisionIntegerRange),
            ..
        })
    ));
    let mut corrupt = certificate;
    corrupt.version = 0;
    let bad_pi = cover(
        [
            endpoint("0", "1", "2", &mut b)?,
            endpoint("0", "1", "2", &mut b)?,
        ],
        ["2", "2"],
        ["0", "1"],
        ["0", "0"],
        0,
        &corrupt,
        &mut b,
    );
    assert!(matches!(
        bad_pi,
        Err(Fault {
            kind: FaultKind::Invalid(InvalidCode::UnsupportedVersion),
            ..
        })
    ));
    Ok(())
}

/// Pins cumulative Work when root proposals are enabled.
/// ´test:integration:pi-forward-cut-proposal-work-is-exact´
#[test]
fn proposal_work_is_exact() -> Result<(), Fault> {
    let mut setup = budget()?;
    let certificate = pi(&mut setup)?;
    let endpoints = [
        endpoint("0", "1", "2", &mut setup)?,
        endpoint("11/2", "1", "2", &mut setup)?,
    ];
    let products = [r("2", &mut setup)?, r("2", &mut setup)?];
    let brackets = [
        [r("1", &mut setup)?, r("3", &mut setup)?],
        [r("1", &mut setup)?, r("3", &mut setup)?],
    ];
    let outer = [r("0", &mut setup)?, r("7", &mut setup)?];
    let cycles = [r("0", &mut setup)?, r("1", &mut setup)?];
    let mut b = budget()?;
    b.work(7, AT)?;
    let cover = PiForwardCutCover::check(
        endpoints,
        products,
        brackets,
        outer,
        cycles,
        &certificate,
        4,
        &mut b,
    )?;
    assert!(cover.all_cuts_resolved());
    assert_eq!(b.usage().work, 98_688);
    Ok(())
}

/// Counts the delegated arc and cloned endpoint limbs at exact output boundaries.
/// ´test:integration:pi-forward-cut-arc-output-boundary-counts-clones´
#[test]
fn arc_output_boundary_counts_clones() -> Result<(), Fault> {
    let mut setup = budget()?;
    let certificate = pi(&mut setup)?;
    let cover = cover(
        [
            endpoint("0", "1", "2", &mut setup)?,
            endpoint("0", "1", "2", &mut setup)?,
        ],
        ["2", "2"],
        ["0", "1"],
        ["0", "0"],
        0,
        &certificate,
        &mut setup,
    )?;
    let index = Rational::zero();
    let outer = cover.arc(index.clone(), &mut setup)?;
    let rbytes = |value: &Rational| {
        let (n, d) = value.component_bits();
        n.div_ceil(8)
            .saturating_add(d.div_ceil(8))
            .saturating_add(128)
    };
    let mut bytes = 768_u64.saturating_add(rbytes(&index));
    for endpoint in [outer.outer().endpoints().0, outer.outer().endpoints().1] {
        let (value, coefficient) = endpoint.coefficients();
        bytes = bytes
            .saturating_add(rbytes(value))
            .saturating_add(rbytes(coefficient));
    }
    for endpoint in cover.endpoints() {
        let (alpha, time, product) = endpoint.parts();
        let values: [&Rational; 3] = (alpha, time, product).into();
        for value in values {
            bytes = bytes.saturating_add(rbytes(value));
        }
        if let Some(value) = endpoint.rational() {
            bytes = bytes.saturating_add(rbytes(value));
        }
        bytes = bytes.saturating_add(rbytes(&index)).saturating_add(256);
    }
    let mut exact = Budget::new(Limits {
        output_bytes: bytes,
        ..Limits::default()
    })?;
    cover.arc(index.clone(), &mut exact)?;
    let mut below = Budget::new(Limits {
        output_bytes: bytes - 1,
        ..Limits::default()
    })?;
    assert!(matches!(
        cover.arc(index, &mut below),
        Err(Fault {
            kind: FaultKind::Exhausted {
                budget: nrz_cas::limits::BudgetKind::OutputBytes,
                ..
            },
            ..
        })
    ));
    Ok(())
}

/// Retains full product evidence so refinement can continue after a tight proposal.
/// ´test:integration:pi-forward-cut-refinement-after-tightening´
#[test]
fn refinement_after_tightening() -> Result<(), Fault> {
    let mut b = budget()?;
    let certificate = pi(&mut b)?;
    let endpoints = [
        endpoint("0", "1", "3", &mut b)?,
        endpoint("27/5", "1", "3/2", &mut b)?,
    ];
    let original = [r("1", &mut b)?, r("3", &mut b)?];
    let unresolved = PiForwardCutCover::check(
        endpoints,
        [r("3/2", &mut b)?, r("3", &mut b)?],
        [original.clone(), original],
        [r("0", &mut b)?, r("7", &mut b)?],
        [r("0", &mut b)?, r("1", &mut b)?],
        &certificate,
        3,
        &mut b,
    )?;
    assert!(!unresolved.all_cuts_resolved());
    assert_ne!(unresolved.brackets(), unresolved.tightened_brackets());
    let resolved = unresolved.refine(unresolved.brackets().clone(), &certificate, 4, &mut b)?;
    assert!(resolved.all_cuts_resolved());
    Ok(())
}

/// Orders two negative reciprocal-root terms across a product interval.
/// ´test:integration:pi-forward-cut-negative-term-order´
#[test]
fn negative_term_order() -> Result<(), Fault> {
    let mut b = budget()?;
    let certificate = pi(&mut b)?;
    let result = cover(
        [
            endpoint("0", "-1", "3/2", &mut b)?,
            endpoint("0", "-1", "3", &mut b)?,
        ],
        ["3/2", "3"],
        ["-1", "-1/3"],
        ["-1", "-1"],
        0,
        &certificate,
        &mut b,
    )?;
    assert_eq!(result.arc(r("-1", &mut b)?, &mut b)?.nonempty(), Some(true));
    Ok(())
}

/// Keeps the full candidate range when root grid exponent admission stops proposals.
/// ´test:integration:pi-forward-cut-exponent-limited-proposals´
#[test]
fn exponent_limited_proposals() -> Result<(), Fault> {
    let mut setup = budget()?;
    let certificate = pi(&mut setup)?;
    let endpoints = [
        endpoint("0", "1", "2", &mut setup)?,
        endpoint("11/2", "1", "2", &mut setup)?,
    ];
    let products = [r("2", &mut setup)?, r("2", &mut setup)?];
    let brackets = [
        [r("1", &mut setup)?, r("3", &mut setup)?],
        [r("1", &mut setup)?, r("3", &mut setup)?],
    ];
    let outer = [r("0", &mut setup)?, r("7", &mut setup)?];
    let cycles = [r("0", &mut setup)?, r("1", &mut setup)?];
    let mut b = Budget::new(Limits {
        integer_exponent: 4,
        ..Limits::default()
    })?;
    let result = PiForwardCutCover::check(
        endpoints,
        products,
        brackets,
        outer,
        cycles,
        &certificate,
        4,
        &mut b,
    )?;
    assert!(!result.all_cuts_resolved());
    assert_eq!(
        result.candidate_cycles(),
        &[r("0", &mut b)?, r("1", &mut b)?]
    );
    Ok(())
}
