// SPDX-License-Identifier: AGPL-3.0-only
//! Complete residual operations retain buffers and prior ledger spend at every boundary.

use crate::testing::common::{TestResult, default_budget};
use crate::testing::series_residual::{Fixture, Term, binary, member, rational};
use nrz_cas::limits::{Budget, BudgetKind};
use nrz_cas::syntax::Operator;
use nrz_cas::{Exhaustion, FaultKind, InvalidCode, Location};

/// Independent resource ceilings include solving dimensions and exponent preflight.
const KINDS: [BudgetKind; 18] = [
    BudgetKind::Work,
    BudgetKind::StagedPayloadBytes,
    BudgetKind::PayloadBytes,
    BudgetKind::WitnessBytes,
    BudgetKind::OutputBytes,
    BudgetKind::Depth,
    BudgetKind::ArithmeticSteps,
    BudgetKind::ConditionSteps,
    BudgetKind::ComponentBits,
    BudgetKind::JetOrder,
    BudgetKind::JetEntries,
    BudgetKind::ProofNodes,
    BudgetKind::ReplayWork,
    BudgetKind::IntermediateBits,
    BudgetKind::SolveIdentities,
    BudgetKind::LinearPivots,
    BudgetKind::MatrixEntries,
    BudgetKind::IntegerExponent,
];

/// Every attempt fixes the graph setup, allocation order, retained buffers and unrelated ceilings.
#[expect(
    clippy::too_many_lines,
    reason = "each complete attempt fixes setup, lifetime and rollback in one place"
)]
fn attempt(
    mode: usize,
    reversed: bool,
    dimension: BudgetKind,
    amount: u64,
) -> TestResult<(bool, u64)> {
    let mut limits = crate::testing::half_pi_limits::ceiling(dimension, amount);
    match dimension {
        BudgetKind::JetOrder => limits.jet_order = amount,
        BudgetKind::JetEntries => limits.jet_entries = amount,
        BudgetKind::SolveIdentities => limits.solve_identities = amount,
        BudgetKind::LinearPivots => limits.linear_pivots = amount,
        BudgetKind::MatrixEntries => limits.matrix_entries = amount,
        BudgetKind::IntegerExponent => limits.integer_exponent = amount,
        _ => {}
    }
    if matches!(
        dimension,
        BudgetKind::ComponentBits | BudgetKind::IntermediateBits
    ) && amount == 0
    {
        assert_eq!(
            Budget::new(limits).expect_err("zero bit ceiling").kind,
            FaultKind::Invalid(InvalidCode::Policy)
        );
        return Ok((false, 0));
    }
    let mut f = Fixture::new(&["1", "0"], "0", reversed, false)?;
    let subject = f.compose()?;
    let term = binary(
        Operator::Sub,
        Term::Power(Box::new(Term::Y(0)), 2),
        Term::Q(if mode == 2 { "2" } else { "1" }),
    );
    let (expression, rows) = f.term(&term, 2)?;
    let solving = if mode == 2 {
        f.linear(&[rational("-1")?, rational("0")?])?
    } else {
        member()
    };
    let source_bytes = f.cas.export_witness(&subject, &mut default_budget()?)?;
    let mut retained = 2 * u64::try_from(source_bytes.len())? + 113;
    let saved = if mode >= 3 {
        Some(f.cas.check_evaluated_residual(
            &subject,
            &expression,
            &f.y,
            &rows,
            if mode == 5 { None } else { Some(&solving) },
            &mut default_budget()?,
        )?)
    } else {
        None
    };
    let mut receiver = Fixture::new(&["1", "0"], "0", !reversed, false)?;
    let (expected_residual, expected_solve) =
        receiver.expectations(&term, &[rational("0")?, rational("0")?], 0)?;
    let mut bytes = Vec::new();
    if let Some((residual, solve)) = &saved {
        let witness = if mode == 5 {
            residual
        } else {
            solve.as_ref().ok_or("saved Member")?
        };
        bytes = f.cas.export_witness(witness, &mut default_budget()?)?;
        retained += u64::try_from(
            bytes.len()
                + residual.exported_byte_len()
                + solve
                    .as_ref()
                    .map_or(0, nrz_cas::proof::VerifiedWitness::exported_byte_len),
        )?;
    }
    let before = if mode >= 5 {
        receiver.cas.canonical_snapshot(&mut default_budget()?)?
    } else {
        f.cas.canonical_snapshot(&mut default_budget()?)?
    };
    let export_witness = saved.as_ref().and_then(|(_, solve)| solve.as_ref());
    let mut budget = Budget::new(limits)?;
    budget.work(37, Location::new("residual prior spend"))?;
    let result = budget.with_retained_payload(
        retained,
        Location::new("residual caller buffers"),
        |budget| match mode {
            0..=3 => f
                .cas
                .check_evaluated_residual(
                    &subject,
                    &expression,
                    &f.y,
                    &rows,
                    if mode == 0 { None } else { Some(&solving) },
                    budget,
                )
                .map(|_| ()),
            4 => f
                .cas
                .export_witness(
                    export_witness.ok_or_else(|| {
                        nrz_cas::Fault::invalid(
                            nrz_cas::InvalidCode::Rule,
                            Location::new("missing fixture witness"),
                        )
                    })?,
                    budget,
                )
                .map(|_| ()),
            5 => receiver
                .cas
                .replay(&bytes, &expected_residual, budget)
                .map(|_| ()),
            _ => receiver
                .cas
                .replay_evaluated_residual(&bytes, &expected_residual, &expected_solve, budget)
                .map(|_| ()),
        },
    );
    if let Err(fault) = &result {
        let needed = if dimension == BudgetKind::StagedPayloadBytes {
            match mode {
                2 => 58_668,
                4 => 2088,
                5 | 6 => 58_006,
                _ => 55_836,
            }
        } else {
            amount + 1
        };
        let expected = FaultKind::Exhausted {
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
        };
        if matches!(dimension, BudgetKind::Work | BudgetKind::ReplayWork) {
            assert!(
                matches!(fault.kind, FaultKind::Exhausted { reason: Exhaustion::Limit, budget, limit, .. } if budget == dimension && limit == amount),
                "{mode} {dimension:?} {amount}"
            );
        } else {
            assert_eq!(fault.kind, expected, "{mode} {dimension:?} {amount}");
        }
        let after = if mode >= 5 {
            receiver.cas.canonical_snapshot(&mut default_budget()?)?
        } else {
            f.cas.canonical_snapshot(&mut default_budget()?)?
        };
        assert_eq!(before, after);
        assert_eq!(
            source_bytes,
            f.cas.export_witness(&subject, &mut default_budget()?)?
        );
        assert!(f.cas.expression(&f.y, &mut default_budget()?).is_ok());
    }
    Ok((result.is_ok(), budget.usage().work))
}

/// Measured complete-operation minima, in KINDS order. Work includes the prior 37 units.
/// Direct and retained routes each schedule twenty first keys, adding
/// 20 * (four for lookup + four for insertion) = 160 Work. Fresh and paired
/// replay each schedule 32 first keys, adding 256; export schedules none.
const CEILINGS: [[u64; 18]; 7] = [
    [
        131_034, 80_257, 14_411, 1931, 3641, 3, 783, 2, 1, 1, 30, 2, 0, 2, 0, 0, 0, 2,
    ],
    [
        237_042, 80_321, 15_942, 2088, 3641, 3, 1135, 4, 1, 1, 30, 3, 0, 2, 1, 0, 0, 2,
    ],
    [
        251_953, 82_876, 17_704, 2311, 3644, 3, 1502, 4, 2, 1, 30, 3, 0, 3, 1, 1, 2, 2,
    ],
    [
        236_874, 86_684, 533, 2088, 5240, 3, 1135, 4, 1, 1, 30, 3, 0, 2, 1, 0, 0, 2,
    ],
    [
        2125, 10_544, 0, 2088, 2088, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0,
    ],
    [
        1968, 67_309, 14_812, 1931, 3641, 3, 1878, 3, 1, 1, 64, 2, 1931, 2, 0, 0, 0, 2,
    ],
    [
        611_869, 69_554, 15_942, 2088, 3641, 3, 2563, 5, 1, 1, 64, 3, 611_832, 2, 1, 0, 0, 2,
    ],
];

/// Work consumed when the corresponding ceiling is one less, including the prior spend.
/// Each first key reached before a resource refusal adds eight Work; direct
/// prefixes reach 1, 3, 4, 12 or 20 keys, replay up to 32. Work and `ReplayWork`
/// one-below boundaries move the refusal point and have their own measured pins.
const PREFIXES: [[u64; 18]; 7] = [
    [
        131_030, 24_597, 35_569, 131_030, 34_856, 347, 106_870, 33_611, 0, 38, 33_386, 35_575, 0,
        25_308, 0, 0, 0, 347,
    ],
    [
        237_038, 24_597, 136_617, 237_038, 34_856, 347, 217_178, 136_325, 0, 38, 33_386, 136_623,
        0, 25_308, 136_325, 0, 0, 347,
    ],
    [
        251_949, 243_159, 144_174, 251_949, 35_252, 352, 240_504, 143_814, 368, 38, 33_781,
        144_180, 0, 32_434, 143_814, 143_814, 139_034, 352,
    ],
    [
        236_870, 24_459, 1892, 236_870, 34_718, 347, 217_010, 136_169, 0, 38, 33_248, 35_425, 0,
        25_170, 136_169, 0, 0, 347,
    ],
    [37, 37, 0, 37, 37, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [
        37, 1968, 1968, 1968, 1968, 1968, 1968, 1968, 0, 1968, 1968, 1968, 37, 1968, 0, 0, 0, 1968,
    ],
    [
        611_865, 192_016, 310_395, 38, 202_275, 2135, 599_747, 310_103, 0, 2127, 200_805, 2974,
        611_865, 91_551, 310_103, 0, 0, 2135,
    ],
];

/// Construction, Member, contradiction, retained hit, export, fresh and paired replay boundaries.
/// ´test:integration:residual-resource-measurements´
#[test]
fn residual_resource_measurements() -> TestResult {
    for reversed in [false, true] {
        for (mode, ceilings) in CEILINGS.iter().enumerate() {
            for (index, kind) in KINDS.into_iter().enumerate() {
                let ceiling = ceilings[index];
                assert!(
                    attempt(mode, reversed, kind, ceiling)?.0,
                    "mode {mode} {kind:?}"
                );
                if ceiling > 0 {
                    assert_eq!(
                        attempt(mode, reversed, kind, ceiling - 1)?,
                        (false, PREFIXES[mode][index]),
                        "mode {mode} {kind:?}"
                    );
                }
            }
        }
    }
    Ok(())
}

/// Growth varies exactly one original syntax dimension, keeping unrelated ceilings fixed.
fn growth(kind: usize, level: usize, reversed: bool, work: u64) -> TestResult<(bool, u64, u64)> {
    let n = if kind == 0 { level + 1 } else { 5 };
    let mut f = Fixture::new(&vec!["1"; n], "0", reversed, false)?;
    let subject = f.compose()?;
    let mut term = Term::Y(if kind == 1 { u32::try_from(level)? } else { 0 });
    if kind == 2 {
        for _ in 0..level {
            term = binary(Operator::Add, term, Term::Y(0));
        }
    }
    if kind == 3 {
        term = Term::Power(Box::new(term), u32::try_from(level)?);
    }
    let order = n - if kind == 1 { level } else { 0 };
    let (expression, rows) = f.term(&term, order)?;
    let before = f.cas.canonical_snapshot(&mut default_budget()?)?;
    let old_bytes = f.cas.export_witness(&subject, &mut default_budget()?)?;
    let mut budget = Budget::new(nrz_cas::limits::Limits {
        work,
        ..nrz_cas::limits::Limits::default()
    })?;
    let result =
        f.cas
            .check_evaluated_residual(&subject, &expression, &f.y, &rows, None, &mut budget);
    if let Err(fault) = &result {
        assert!(matches!(
            fault.kind,
            FaultKind::Exhausted {
                budget: BudgetKind::Work,
                ..
            }
        ));
        assert_eq!(before, f.cas.canonical_snapshot(&mut default_budget()?)?);
        assert_eq!(
            old_bytes,
            f.cas.export_witness(&subject, &mut default_budget()?)?
        );
        assert!(f.cas.expression(&f.y, &mut default_budget()?).is_ok());
    }
    Ok((
        result.is_ok(),
        budget.usage().work,
        budget.usage().jet_entries,
    ))
}

/// Original order, derivative depth, repeated occurrences and exponent each change complete costs.
/// ´test:integration:residual-resource-growth´
#[test]
fn residual_resource_growth() -> TestResult {
    // Each schedule call adds four Work for its key lookup; each first key adds
    // four for insertion. Thus the delta is 4N + 4U for N occurrences and U
    // unique (identity, remaining Depth) keys in one schedule.
    // Five independent preflights occur per complete growth fixture. The four
    // rows have (N,U) of (1,1), (level+1,level+1),
    // (2 * level + 1, 2 * level) for positive Add levels, and (2,2).
    let measured = [
        [
            [(65_573, 5), (103_512, 10), (178_480, 15), (307_438, 20)],
            [(505_146, 25), (523_251, 32), (524_493, 33), (520_298, 28)],
            [(505_146, 25), (528_662, 50), (547_347, 75), (566_033, 100)],
            [(519_000, 35), (534_187, 45), (570_316, 55), (590_239, 65)],
        ],
        [
            [(65_573, 5), (103_512, 10), (178_480, 15), (307_438, 20)],
            [(505_146, 25), (523_251, 32), (524_493, 33), (520_298, 28)],
            [(505_146, 25), (528_662, 50), (547_347, 75), (566_033, 100)],
            [(519_000, 35), (534_187, 45), (570_316, 55), (590_239, 65)],
        ],
    ];
    for reversed in [false, true] {
        for (kind, row) in measured[usize::from(reversed)].into_iter().enumerate() {
            for (level, (work, entries)) in row.into_iter().enumerate() {
                assert_eq!(growth(kind, level, reversed, work)?, (true, work, entries));
                assert!(!growth(kind, level, reversed, work - 1)?.0);
            }
        }
    }
    Ok(())
}
