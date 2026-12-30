// SPDX-License-Identifier: AGPL-3.0-only
//! Complete-operation measurements include the full independent checking lifecycle.

use crate::testing::common::TestResult;

/// The composed object has independent cold and retained admission boundaries.
/// ´test:integration:compose-object-admission-boundaries´
#[test]
fn compose_object_admission_boundaries() -> TestResult {
    use crate::testing::series_work::{KINDS, attempt_values, attempt_values_detail};
    use nrz_cas::limits::BudgetKind;
    use nrz_cas::{Exhaustion, FaultKind};
    for (warm, ceilings, prefixes) in [
        (
            false,
            [1631, 6837, 5229, 12, 21, 12, 21, 2, 3, 4, 0],
            [1629, 1625, 1625, 1625, 1625, 1625, 1625, 1452, 37, 37, 0],
        ),
        (
            true,
            [1625, 6901, 93, 0, 8, 12, 21, 2, 3, 4, 0],
            [1538, 130, 122, 0, 1452, 130, 130, 1452, 37, 37, 0],
        ),
    ] {
        for ((dimension, ceiling), prefix) in KINDS.into_iter().zip(ceilings).zip(prefixes) {
            assert_eq!(
                attempt_values(warm, dimension, ceiling, &["0", "1", "0", "-2"])?,
                (true, ceilings[0])
            );
            if ceiling > 0 {
                let (success, work, fault) =
                    attempt_values_detail(warm, dimension, ceiling - 1, &["0", "1", "0", "-2"])?;
                assert_eq!((success, work), (false, prefix));
                let needed = if dimension == BudgetKind::StagedPayloadBytes {
                    ceiling - 113
                } else {
                    ceiling
                };
                assert_eq!(
                    fault.ok_or("admission fault")?.kind,
                    FaultKind::Exhausted {
                        reason: if dimension == BudgetKind::ComponentBits {
                            Exhaustion::ArithmeticRange
                        } else {
                            Exhaustion::Limit
                        },
                        budget: dimension,
                        limit: needed - 1,
                        needed,
                    }
                );
            }
        }
    }
    Ok(())
}

/// Complete ceilings and spent refusal prefixes for each mode and input.
const BOUNDARIES: [(usize, usize, [u64; 18], [u64; 18]); 15] = [
    (
        0,
        13,
        [
            38, 85_506, 18_497, 21, 61, 21, 61, 3442, 8678, 1, 5409, 1, 2, 3, 98, 1, 0, 3,
        ],
        [
            37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 0, 38,
        ],
    ),
    (
        1,
        13,
        [
            413_496, 341_282, 17_904, 20, 56, 20, 56, 3442, 8678, 1, 6252, 1, 2, 3, 149, 1, 0, 3,
        ],
        [
            413_492, 73_788, 170_471, 170_471, 164_933, 170_471, 164_933, 413_492, 164_932, 29_791,
            399_285, 156_126, 16_509, 38, 155_901, 170_477, 0, 17_086,
        ],
    ),
    (
        2,
        13,
        [
            413_335, 350_088, 2755, 17, 62, 20, 62, 3442, 17_356, 1, 6251, 1, 2, 3, 149, 1, 0, 3,
        ],
        [
            413_331, 73_639, 164_785, 400_314, 164_784, 29_102, 164_784, 413_331, 164_783, 29_791,
            399_124, 155_977, 16_509, 38, 155_752, 170_316, 0, 17_086,
        ],
    ),
    (
        3,
        13,
        [
            3479, 3555, 0, 0, 0, 0, 0, 3442, 3442, 0, 0, 0, 1, 0, 0, 0, 0, 1,
        ],
        [37, 37, 0, 0, 0, 0, 0, 37, 37, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ),
    (
        4,
        13,
        [
            3479, 85_506, 21_353, 27, 73, 27, 73, 3442, 8678, 1, 6193, 1, 2, 3, 110, 1, 3442, 3,
        ],
        [
            37, 3479, 3479, 3479, 3479, 3479, 3479, 3479, 3479, 3479, 3479, 3479, 3479, 3479, 3479,
            3479, 37, 3479,
        ],
    ),
    (
        0,
        14,
        [
            40, 31_405, 11_130, 20, 53, 20, 53, 1331, 2892, 2, 996, 5, 1, 2, 26, 3, 0, 2,
        ],
        [
            37, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 40, 0, 40, 40, 40, 0, 40,
        ],
    ),
    (
        1,
        14,
        [
            105_588, 45_613, 10_537, 19, 48, 19, 48, 1331, 2892, 2, 1047, 3, 1, 2, 28, 2, 0, 2,
        ],
        [
            105_584, 101_759, 34_638, 34_638, 33_490, 34_638, 33_490, 105_584, 33_489, 31_934,
            96_407, 31_934, 0, 38, 31_709, 34_644, 0, 4279,
        ],
    ),
    (
        2,
        14,
        [
            105_576, 47_770, 560, 17, 56, 19, 56, 1331, 5049, 2, 1047, 3, 1, 2, 28, 2, 0, 2,
        ],
        [
            105_572, 101_747, 33_491, 90_906, 33_490, 8221, 33_490, 105_572, 33_489, 31_934,
            96_395, 31_934, 0, 38, 31_709, 34_632, 0, 4279,
        ],
    ),
    (
        3,
        14,
        [
            1368, 1444, 0, 0, 0, 0, 0, 1331, 1331, 0, 0, 0, 1, 0, 0, 0, 0, 1,
        ],
        [37, 37, 0, 0, 0, 0, 0, 37, 37, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ),
    (
        4,
        14,
        [
            1368, 31_405, 13_986, 26, 65, 26, 65, 1331, 2892, 2, 1122, 4, 1, 2, 27, 2, 1331, 2,
        ],
        [
            37, 1368, 1368, 1368, 1368, 1368, 1368, 1368, 1368, 1368, 1368, 1368, 0, 1368, 1368,
            1368, 37, 1368,
        ],
    ),
    (
        0,
        15,
        [
            38, 17_110, 9232, 19, 45, 19, 45, 707, 1013, 1, 181, 1, 3, 0, 5, 1, 0, 4,
        ],
        [
            37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 0, 38, 38, 0, 38,
        ],
    ),
    (
        1,
        15,
        [
            37_990, 19_638, 8639, 18, 40, 18, 40, 707, 1013, 1, 204, 1, 3, 0, 8, 1, 0, 4,
        ],
        [
            37_986, 36_002, 8695, 8695, 8267, 8695, 8267, 37_986, 8266, 2128, 32_971, 7871, 537, 0,
            7646, 8701, 0, 793,
        ],
    ),
    (
        2,
        15,
        [
            37_978, 20_779, 200, 14, 46, 18, 46, 707, 2026, 1, 204, 1, 3, 0, 8, 1, 0, 4,
        ],
        [
            37_974, 35_990, 8268, 34_149, 8267, 1436, 8267, 37_974, 8266, 2128, 32_959, 7871, 537,
            0, 7646, 8689, 0, 793,
        ],
    ),
    (
        3,
        15,
        [744, 820, 0, 0, 0, 0, 0, 707, 707, 0, 0, 0, 1, 0, 0, 0, 0, 1],
        [37, 37, 0, 0, 0, 0, 0, 37, 37, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ),
    (
        4,
        15,
        [
            744, 17_110, 12_088, 25, 57, 25, 57, 707, 1013, 1, 219, 1, 3, 0, 7, 1, 707, 4,
        ],
        [
            37, 744, 744, 744, 744, 744, 744, 744, 744, 744, 744, 744, 744, 0, 744, 744, 37, 744,
        ],
    ),
];

/// Literal full-operation ceilings retain prior spend and check exact refusal prefixes.
/// ´test:integration:compose-complete-resource-boundaries´
#[test]
fn compose_complete_resource_boundaries() -> TestResult {
    use crate::testing::series_boundaries::{KINDS, attempt, attempt_detail};
    use nrz_cas::limits::BudgetKind;
    use nrz_cas::{Exhaustion, FaultKind};
    for (mode, kind, ceilings, prefixes) in BOUNDARIES {
        for ((dimension, n), prefix) in KINDS.into_iter().zip(ceilings).zip(prefixes) {
            assert!(
                attempt(mode, kind, dimension, n)?.0,
                "{mode}/{kind} {dimension:?} at {n}"
            );
            if n > 0 {
                let (success, work, fault) = attempt_detail(mode, kind, dimension, n - 1)?;
                assert_eq!(
                    (success, work),
                    (false, prefix),
                    "mode {mode} kind {kind} {dimension:?}"
                );
                if let Some(fault) = fault {
                    let needed = if dimension == BudgetKind::StagedPayloadBytes {
                        match (mode, kind) {
                            (3, 13) => 3442,
                            (3, 14) => 1331,
                            (3, 15) => 707,
                            (2, 13) => 93_559,
                            (2, 14) => 32_937,
                            (2, 15) => 17_498,
                            (_, 13) => 84_881,
                            (_, 14) => 30_780,
                            (_, 15) => 16_485,
                            _ => return Err("fixture".into()),
                        }
                    } else {
                        n
                    };
                    assert_eq!(
                        fault.kind,
                        FaultKind::Exhausted {
                            reason: if matches!(
                                dimension,
                                BudgetKind::ComponentBits | BudgetKind::IntermediateBits
                            ) {
                                Exhaustion::ArithmeticRange
                            } else {
                                Exhaustion::Limit
                            },
                            budget: dimension,
                            limit: needed - 1,
                            needed,
                        },
                        "mode {mode} kind {kind} {dimension:?}"
                    );
                }
            }
        }
    }
    Ok(())
}

/// Each searched ceiling is replayed at N and N−1 with canonical rollback and prior usage.
/// ´test:integration:compose-measure-resources´
#[test]
#[ignore = "development measurement of complete operation boundaries"]
#[expect(
    clippy::print_stdout,
    reason = "Explicit development measurements emit the complete resource table"
)]
fn compose_measure_resources() -> TestResult {
    for kind in 13..16 {
        for mode in 0..5 {
            let (ceilings, prefixes) = crate::testing::series_boundaries::measure(mode, kind)?;
            println!("COMPOSE-RESOURCE {mode} {kind} {ceilings:?} {prefixes:?}");
            for (index, (dimension, n)) in crate::testing::series_boundaries::KINDS
                .into_iter()
                .zip(ceilings)
                .enumerate()
            {
                if n > 0 {
                    let (_, _, fault) = crate::testing::series_boundaries::attempt_detail(
                        mode,
                        kind,
                        dimension,
                        n - 1,
                    )?;
                    if let Some(fault) = fault {
                        println!("COMPOSE-FAULT {mode} {kind} {index} {:?}", fault.kind);
                    }
                }
            }
        }
    }
    for warm in [false, true] {
        let mut ceilings = Vec::new();
        let mut prefixes = Vec::new();
        for dimension in crate::testing::series_work::KINDS {
            let mut low = if dimension == nrz_cas::limits::BudgetKind::Work {
                37
            } else {
                0
            };
            let mut high = crate::testing::common::default_budget()?
                .limits()
                .get(dimension);
            while low < high {
                let middle = low + (high - low) / 2;
                if crate::testing::series_work::attempt_values(
                    warm,
                    dimension,
                    middle,
                    &["0", "1", "0", "-2"],
                )?
                .0
                {
                    high = middle;
                } else {
                    low = middle + 1;
                }
            }
            ceilings.push(low);
            if low > 0 {
                let (_, _, fault) = crate::testing::series_work::attempt_values_detail(
                    warm,
                    dimension,
                    low - 1,
                    &["0", "1", "0", "-2"],
                )?;
                println!(
                    "COMPOSE_ADMISSION_FAULT {warm} {dimension:?} {:?}",
                    fault.ok_or("admission fault")?.kind
                );
            }
            prefixes.push(if low > 0 {
                crate::testing::series_work::attempt_values(
                    warm,
                    dimension,
                    low - 1,
                    &["0", "1", "0", "-2"],
                )?
                .1
            } else {
                0
            });
        }
        println!("COMPOSE_ADMISSION {warm} {ceilings:?} {prefixes:?}");
    }
    Ok(())
}
