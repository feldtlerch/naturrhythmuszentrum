// SPDX-License-Identifier: AGPL-3.0-only
//! A growing source and a rotating exclusion exercise the public binding boundary.

use super::*;
use crate::{
    Extent, GeneralChannelGeometry, GeneralScalarFormat, GeneralTileDeclaration, HeapLimits,
    Layout, ManagedMembershipOutcome, ManagedMembershipRequest,
};
use nrz_bindings::{
    BindingSymbols, Budget, LcJointBridgeDirection, LcJointFiniteUnionBranch,
    LcJointFiniteUnionRequest, LcJointOriginal, LcJointOriginalRequest, LcJointOriginalSource,
    LcJointRelativeClaim, LcJointSourceBinding, LcJointUnionBranchRequest, LcJointUnionScope,
    LcJointVerdictRequest, LcJointWindowClaim, LcQuantity as Q, LcRelation, LcSampleTimes, Limits,
    ManagedChannel, ManagedInventory,
    readings::algebra::{
        Rational,
        enclosure::{
            UnionGapSelector, UnionGrowthProposal, UnionRelativePeriodProposal,
            UnionWindowProposal, UnionWrapRange, lc_affine_fibre::PiAffine,
        },
        pi_bounds::PiBoundCertificate,
    },
};

/// Original typed errors propagate through the complete example.
type TestResult<T = ()> = Result<T, Box<dyn std::error::Error>>;

/// Supply exact joint ledger data for both precisions.
fn joint_ledger() -> TestResult<Budget> {
    let limits = Limits {
        work: 100_000_000,
        ..Limits::default()
    };
    Ok(Budget::new(limits)?)
}

/// Supply exact rational data for both precisions.
fn rational(value: &str) -> TestResult<Rational> {
    Ok(Rational::parse(value, &mut joint_ledger()?)?)
}

/// Supply exact request data for both precisions.
fn request(source: &LcSampleTimes) -> TestResult<LcJointOriginalRequest<'_>> {
    const TURNS: [i64; 2] = [0, 0];
    const DOMAINS: [[i64; 2]; 2] = [[0, 1], [0, 2]];
    const VERSIONS: [u64; 6] = [1, 2, 3, 4, 5, 6];
    Ok(LcJointOriginalRequest {
        source: LcJointOriginalSource::Plain(source),
        turns: &TURNS,
        turn_domains: &DOMAINS,
        source_versions: &VERSIONS,
        pi: PiBoundCertificate {
            version: 1,
            terms: [2, 1],
            sums: [
                Rational::parse("74/375", &mut joint_ledger()?)?,
                Rational::parse("1/239", &mut joint_ledger()?)?,
            ],
            lower: Rational::parse("31/10", &mut joint_ledger()?)?,
            upper: Rational::parse("22/7", &mut joint_ledger()?)?,
        },
        reference: Rational::one(),
        complete: true,
        deterministic: true,
    })
}

/// Supply exact union ledger data for both precisions.
fn union_ledger() -> TestResult<Budget> {
    Ok(Budget::new(Limits {
        work: 100_000_000,
        ..Limits::blind_cubic()
    })?)
}

/// Supply exact finite proofs data for both precisions.
fn finite_proofs(
    original: &mut LcJointOriginal,
    source: &LcSampleTimes,
    domains: &[[i64; 2]; 2],
    turns: &[[i64; 2]],
    direction: LcJointBridgeDirection,
    reference: &str,
) -> TestResult<(
    Vec<nrz_bindings::LcJointUnionBranchBridge>,
    Vec<nrz_bindings::LcJointProvedUnionBranchBridge>,
)> {
    let mut prepared = Vec::new();
    let mut proved = Vec::new();
    for tuple in turns {
        let mut current = request(source)?;
        current.turn_domains = domains;
        current.reference = rational(reference)?;
        let selection = LcJointUnionBranchRequest {
            original: &current,
            selected_turns: tuple,
            direction,
        };
        let item = original.prepare_union_branch_bridge(&selection, &mut union_ledger()?)?;
        let proof = original.prove_union_branch_bridge(&item, &selection, &mut union_ledger()?)?;
        prepared.push(item);
        proved.push(proof);
    }
    Ok((prepared, proved))
}

/// Supply exact finite entries data for both precisions.
fn finite_entries<'a>(
    turns: &'a [[i64; 2]],
    prepared: &'a [nrz_bindings::LcJointUnionBranchBridge],
    forward: &'a [nrz_bindings::LcJointProvedUnionBranchBridge],
) -> Vec<LcJointFiniteUnionBranch<'a>> {
    turns
        .iter()
        .zip(prepared)
        .zip(forward)
        .map(|((turns, prepared), forward)| LcJointFiniteUnionBranch {
            turns,
            prepared,
            forward,
            lifting: None,
        })
        .collect()
}

/// Supply exact verdict window data for both precisions.
fn verdict_window(growing: bool, reference: &str) -> TestResult<UnionWindowProposal> {
    let start = PiAffine::rational(rational(reference)?);
    let end = PiAffine::rational(rational(if growing {
        if reference == "2" { "201/100" } else { "47/20" }
    } else {
        "21/10"
    })?);
    Ok(UnionWindowProposal {
        start: start.clone(),
        end: end.clone(),
        cuts: vec![start, end],
        wraps: vec![
            UnionWrapRange {
                first: Rational::zero(),
                last: if growing {
                    Rational::one()
                } else {
                    Rational::zero()
                },
            },
            UnionWrapRange {
                first: Rational::zero(),
                last: rational(if growing { "2" } else { "1" })?,
            },
        ],
        max_copies: 5,
    })
}

/// Supply exact periodic exclusion data for both precisions.
fn periodic_exclusion() -> TestResult<UnionRelativePeriodProposal> {
    Ok(UnionRelativePeriodProposal {
        fundamental: verdict_window(false, "2")?,
        period: PiAffine::rational(rational("1/10")?),
        drift: PiAffine::rational(Rational::one()),
        windings: vec![Rational::zero(); 2],
    })
}

/// Two exact observations admit two possible turn domains.
fn question(growing: bool, reference: &str) -> TestResult<LcSampleTimes> {
    let (rate, time, first, second) = if growing {
        (
            if reference == "2" { "5" } else { "9/2" },
            "0",
            ["0", "6"],
            ["-3", "1"],
        )
    } else {
        ("1", "1", ["1", "7"], ["-2", "2"])
    };
    let mut budget = joint_ledger()?;
    let mut inputs = Vec::new();
    let [first_sample, second_sample] = [0, 1];
    for (quantity, [lo, hi]) in [
        (Q::Rate, ["1", rate]),
        (Q::InitialPhase, ["0", "6"]),
        (Q::Time(first_sample), [time, time]),
        (Q::Time(second_sample), [time, time]),
        (Q::Phase(first_sample), first),
        (Q::Phase(second_sample), second),
    ] {
        let bounds = nrz_bindings::LcInterval::new(
            Some(rational(lo)?.into()),
            Some(rational(hi)?.into()),
            &mut budget,
        )?;
        inputs.push(nrz_bindings::LcInput::new(
            quantity,
            &quantity.descriptor()?,
            bounds,
            &mut budget,
        )?);
    }
    let relation = LcRelation::new("reference epoch".into(), 2, inputs, &mut budget)?;
    Ok(LcSampleTimes::new(
        relation,
        vec![rational(time)?; 2],
        &mut budget,
    )?)
}

/// Build the complete two-branch receiving inventory after sealing declarations.
fn evidence(
    source: &LcSampleTimes,
    bindings: Vec<LcJointSourceBinding>,
    growing: bool,
    window: bool,
    reference: &str,
) -> TestResult<LcJointOwnedVerdict> {
    let domains = [[0, 0], [0, 1]];
    let turns = [[0, 0], [0, 1]];
    let mut current = request(source)?;
    current.turn_domains = &domains;
    current.reference = rational(reference)?;
    let mut owner = LcJointOriginal::new_with_sources(current, bindings, &mut union_ledger()?)?;
    let mut current = request(source)?;
    current.turn_domains = &domains;
    current.reference = rational(reference)?;
    let (prepared, forward) = finite_proofs(
        owner.original_mut(),
        source,
        &domains,
        &turns,
        LcJointBridgeDirection::Forward,
        reference,
    )?;
    let mut entries = finite_entries(&turns, &prepared, &forward);
    let proofs;
    if growing {
        proofs = finite_proofs(
            owner.original_mut(),
            source,
            &domains,
            &turns,
            LcJointBridgeDirection::Lifting,
            reference,
        )?;
        for (entry, proof) in entries.iter_mut().zip(&proofs.1) {
            entry.lifting = Some(proof);
        }
    }
    let inventory = owner.original_mut().construct_finite_union(
        &LcJointFiniteUnionRequest {
            original: &current,
            branches: &entries,
        },
        &mut union_ledger()?,
    )?;

    let growth;
    let law;
    let gap = UnionGapSelector::Singleton(0);
    let claim = if growing {
        growth = UnionGrowthProposal {
            window: verdict_window(true, reference)?,
            tail_leaf: 0,
        };
        LcJointVerdictRequest::GrowthRay(&growth, LcJointUnionScope::Physical)
    } else {
        law = periodic_exclusion()?;
        if window {
            LcJointVerdictRequest::Window(&law.fundamental, LcJointWindowClaim::Gap(gap))
        } else {
            LcJointVerdictRequest::RelativePeriod(&law, LcJointRelativeClaim::RecurringGap(gap))
        }
    };
    Ok(owner.into_verdict(inventory, claim, &mut union_ledger()?)?)
}

/// Prepare fresh checked declarations and a common dense row order.
fn native(
    heap: &Heap,
    account: &mut ExecutionAccount,
    channels: Vec<ManagedChannel>,
    format: GeneralScalarFormat,
    uses: Vec<GeneralInputUse>,
    roots: Vec<bool>,
) -> TestResult<GeneralNativeRequest> {
    let mut budget = joint_ledger()?;
    let selected: Vec<_> = channels.iter().map(|item| item.symbol().clone()).collect();
    let inventory = ManagedInventory::check(channels, &mut budget)?;
    let membership = match heap.prepare_managed_membership(
        ManagedMembershipRequest::new(selected.clone(), inventory),
        account,
    ) {
        ManagedMembershipOutcome::Prepared(checked) => checked,
        ManagedMembershipOutcome::Refused(error, _) => return Err(error.into()),
    };
    let rows = roots.len() / selected.len();
    let axis = heap.create_cell_axis(rows, &mut budget)?;
    let geometry = (0..selected.len())
        .map(|_| {
            Ok(GeneralChannelGeometry::new(
                axis,
                Layout::contiguous(Extent::new(rows, 1)?)?,
                format,
            ))
        })
        .collect::<Result<Vec<_>, LoanError>>()?;
    Ok(GeneralNativeRequest::new(
        GeneralTileDeclaration::from_membership(membership),
        selected,
        geometry,
        roots,
        uses,
        Vec::new(),
    ))
}

/// A full set of independently admitted declaration uses for the receiving question.
fn candidate<P: Scalar + 'static>(
    heap: &mut Heap,
    account: &mut ExecutionAccount,
    format: GeneralScalarFormat,
    growing: bool,
    window: bool,
) -> TestResult<LcHorizonUnionRequest<P>> {
    questions::<P>(heap, account, format, &[(growing, window, "2")])
}

/// Retain disjoint declaration authority for each question in display order.
fn questions<P: Scalar + 'static>(
    heap: &mut Heap,
    account: &mut ExecutionAccount,
    format: GeneralScalarFormat,
    cases: &[(bool, bool, &str)],
) -> TestResult<LcHorizonUnionRequest<P>> {
    let count = cases.len();
    let mut uses = Vec::new();
    let mut locations = Vec::with_capacity(6 * count);
    let mut proofs = Vec::with_capacity(count);
    for &(growing, window, reference) in cases {
        proofs.push(publish_inputs::<P>(
            heap,
            account,
            format,
            growing,
            window,
            reference,
            &mut uses,
            &mut locations,
        )?);
    }
    let judgment = proofs.first().ok_or("missing judgment")?;
    let mut values = Vec::new();
    let mut errors = Vec::new();
    for channel in 0..2 {
        let pair = BindingSymbols::declare(
            judgment.descriptor(),
            [u32::try_from(count)?, 1],
            [true, true],
            &mut joint_ledger()?,
        )?;
        values.push(ManagedChannel::new(
            ManagedSymbol::Quantity(pair.value().clone()),
            ManagedRole::Value,
            vec![vec![]; count],
        ));
        errors.push(ManagedChannel::new(
            ManagedSymbol::Quantity(pair.error().ok_or("missing error")?.clone()),
            ManagedRole::NumericalError,
            (0..count)
                .map(|entry| vec![ManagedTarget::Local { channel, entry }])
                .collect(),
        ));
    }
    values.extend(errors);
    let output = native(
        heap,
        account,
        values,
        format,
        uses,
        cases
            .iter()
            .map(|case| case.0)
            .cycle()
            .take(count * 4)
            .collect(),
    )?;
    Ok(LcHorizonUnionRequest::new(
        output,
        proofs,
        locations,
        6 * count,
        0,
    ))
}

/// Move each declaration use alongside the physical question it authenticates.
#[expect(
    clippy::too_many_arguments,
    reason = "qualified uses and locations have distinct owners"
)]
fn publish_inputs<P: Scalar + 'static>(
    heap: &mut Heap,
    account: &mut ExecutionAccount,
    format: GeneralScalarFormat,
    growing: bool,
    window: bool,
    reference: &str,
    uses: &mut Vec<GeneralInputUse>,
    locations: &mut Vec<ExternalPinSelection>,
) -> TestResult<LcJointOwnedVerdict> {
    let source = question(growing, reference)?;
    let mut bindings = Vec::new();
    let base = uses.len();
    for (index, input) in source.relation().inputs().iter().enumerate() {
        let symbols = BindingSymbols::declare(
            input.descriptor(),
            [1, 1],
            [false, false],
            &mut joint_ledger()?,
        )?;
        let symbol = ManagedSymbol::Quantity(symbols.value().clone());
        let pin = publish_symbol::<P>(heap, account, format, &symbol, Vec::new())?;
        bindings.push(LcJointSourceBinding {
            role: input.quantity(),
            symbol,
            entry: 0,
        });
        uses.push(GeneralInputUse::General(pin));
        locations.push(ExternalPinSelection::new(
            base + index,
            GeneralTargetChannel::General(0),
        ));
    }
    evidence(&source, bindings, growing, window, reference)
}

/// Physical and conditional results retain their exact receiving evidence.
fn exercise<P: Scalar + 'static>(format: GeneralScalarFormat) -> TestResult {
    let mut heap = Heap::new(HeapLimits::default())?;
    let mut account = ExecutionAccount::new(union_ledger()?)?;
    let context = ArithmeticContext::new()?;
    let mut scratch = [None; 6];
    for (growing, window) in [(true, false), (false, true), (false, false)] {
        let mut request = candidate::<P>(&mut heap, &mut account, format, growing, window)?;
        let GeneralInputUse::General(first) = &request.native.external[0] else {
            return Err("missing publication".into());
        };
        let retained = heap.retain_general_pin(first, &mut account)?;
        request.native.external.swap(0, 1);
        let HorizonAdmission::Refused(LoanError::TargetMismatch, mut request) =
            heap.request_horizon_union(request, &mut scratch, &mut account)
        else {
            return Err("accepted reordered declarations".into());
        };
        request.native.external.swap(0, 1);
        let mut loan = match heap.request_horizon_union(request, &mut scratch, &mut account) {
            HorizonAdmission::Granted(loan) => loan,
            HorizonAdmission::Refused(error, _) => return Err(error.into()),
        };
        if growing {
            let HorizonHandback::Repair(LoanError::CoverageMismatch, candidate) =
                heap.handback_horizon_union(loan, &mut scratch, &mut account)
            else {
                return Err("missing endpoints accepted".into());
            };
            loan = candidate;
        }
        loan.export(
            LiteralLimits::new(128, 4096, 100_000),
            &context,
            &mut account,
        )?;
        let publication = match heap.handback_horizon_union(loan, &mut scratch, &mut account) {
            HorizonHandback::Published(tile) => tile,
            HorizonHandback::Repair(error, _) => return Err(error.into()),
        };
        let reader = publication.reader(&heap, &mut scratch, &mut account)?;
        let (proof, kind, status) = reader.outcome(0).ok_or("missing proof")?;
        assert!(proof.evidence().starts_with(b"NRZLFUV1"));
        if growing {
            assert_eq!(kind, HorizonOutcome::SufficientStart);
            assert_eq!(status, HorizonStatus::Ready);
            let two = P::ONE + P::ONE;
            assert_eq!(
                reader.endpoints(0, &mut account)?,
                Some([two, two, P::ZERO, P::ZERO])
            );
        } else {
            assert_eq!(
                kind,
                if window {
                    HorizonOutcome::Symbolic
                } else {
                    HorizonOutcome::ConditionalInfinity
                }
            );
            assert_eq!(reader.endpoints(0, &mut account)?, None);
        }
        heap.supersede_horizon_source(&retained, &mut account)?;
        assert!(matches!(
            publication.reader(&heap, &mut scratch, &mut account),
            Err(LoanError::StaleOccupation)
        ));
        let pin = publication.into_pin();
        let past = pin.historical_reader(&mut account)?;
        assert_eq!(past.endpoints(0, &mut account)?.is_some(), growing);
    }
    Ok(())
}

/// Both native precisions keep symbolic judgments off numerical storage.
/// ´test:unit:loan-horizon-union-publication´
#[test]
fn loan_horizon_union_publication() -> TestResult {
    exercise::<f32>(GeneralScalarFormat::Binary32)?;
    exercise::<f64>(GeneralScalarFormat::Binary64)
}

/// A detached candidate can always release its exact use after invalidation.
fn refusal<P: Scalar + 'static>(format: GeneralScalarFormat) -> TestResult {
    let mut heap = Heap::new(HeapLimits::default())?;
    let mut account = ExecutionAccount::new(union_ledger()?)?;
    let request = candidate::<P>(&mut heap, &mut account, format, true, false)?;
    let GeneralInputUse::General(first) = &request.native.external[0] else {
        return Err("missing source".into());
    };
    let retained = heap.retain_general_pin(first, &mut account)?;
    let mut stale = candidate::<P>(&mut heap, &mut account, format, true, false)?;
    let GeneralInputUse::General(stale_source) = &stale.native.external[0] else {
        return Err("missing live input".into());
    };
    heap.supersede_horizon_source(stale_source, &mut account)?;
    let mut small = [None; 6];
    let HorizonAdmission::Refused(LoanError::StaleOccupation, returned) =
        heap.request_horizon_union(stale, &mut small, &mut account)
    else {
        return Err("withdrawn occupation admitted".into());
    };
    stale = returned;
    stale.native.external[0] =
        GeneralInputUse::General(heap.retain_general_pin(&retained, &mut account)?);
    assert!(matches!(
        heap.request_horizon_union(stale, &mut small, &mut account),
        HorizonAdmission::Refused(LoanError::TargetMismatch, _)
    ));
    let mut scratch = [None; 6];
    let HorizonAdmission::Granted(mut loan) =
        heap.request_horizon_union(request, &mut scratch, &mut account)
    else {
        return Err("live declaration refused".into());
    };
    loan.export(
        LiteralLimits::new(0, 0, 0),
        &ArithmeticContext::new()?,
        &mut account,
    )?;
    assert_eq!(loan.member.states[0].1, HorizonStatus::Refused);
    let HorizonHandback::Published(tile) =
        heap.handback_horizon_union(loan, &mut scratch, &mut account)
    else {
        return Err("symbolic export refused".into());
    };
    let reader = tile.reader(&heap, &mut scratch, &mut account)?;
    assert_eq!(reader.endpoints(0, &mut account)?, None);
    let proof = reader.outcome(0).ok_or("lost proof")?.0;
    assert!(proof.evidence().starts_with(b"NRZLFUV1"));

    let request = candidate::<P>(&mut heap, &mut account, format, true, false)?;
    let GeneralInputUse::General(first) = &request.native.external[0] else {
        return Err("missing source".into());
    };
    let other = heap.retain_general_pin(first, &mut account)?;
    let HorizonAdmission::Granted(mut loan) =
        heap.request_horizon_union(request, &mut scratch, &mut account)
    else {
        return Err("second source refused".into());
    };
    loan.export(
        LiteralLimits::new(128, 4096, 100_000),
        &ArithmeticContext::new()?,
        &mut account,
    )?;
    heap.supersede_horizon_source(&other, &mut account)?;
    let HorizonHandback::Repair(LoanError::StaleOccupation, loan) =
        heap.handback_horizon_union(loan, &mut scratch, &mut account)
    else {
        return Err("superseded proof installed".into());
    };
    let prior = account.usage().work;
    heap.cancel_horizon_union(loan, &mut account)
        .map_err(|(error, _)| error)?;
    assert_eq!(account.usage().work, prior);
    heap.supersede_horizon_source(&retained, &mut account)?;
    let past = tile.into_pin();
    assert!(past.historical_reader(&mut account)?.outcome(0).is_some());
    Ok(())
}

/// Refused conversion and publication preserve exact authority at each ownership transfer.
/// ´test:unit:loan-horizon-union-refusal´
#[test]
fn loan_horizon_union_refusal() -> TestResult {
    refusal::<f32>(GeneralScalarFormat::Binary32)?;
    refusal::<f64>(GeneralScalarFormat::Binary64)
}

/// Consume one reference from the authenticated use list through publication.
fn boundary<P: Scalar + 'static>(
    format: GeneralScalarFormat,
    limits: Limits,
) -> TestResult<[u64; 4]> {
    let mut heap = Heap::new(HeapLimits::default())?;
    let mut budget = Budget::new(limits)?;
    budget.work(17, super::super::AT)?;
    let mut account = ExecutionAccount::new(budget)?;
    let request = candidate::<P>(&mut heap, &mut account, format, true, false)?;
    let mut scratch = [None; 6];
    let proof = &request.member.evidence[0];
    let payload = proof.retained_payload_bytes()
        + size_of::<LcJointOwnedVerdict>() as u64
        + request.member.dependencies.capacity() as u64 * size_of::<ExternalPinSelection>() as u64
        + 2
        + 112
        + 4 * crate::heap::resources::slab_bytes::<P>(1)? as u64;
    let staged = payload + size_of_val(&scratch) as u64;
    let before = account.usage().work;
    let mut loan = match heap.request_horizon_union(request, &mut scratch, &mut account) {
        HorizonAdmission::Granted(loan) => loan,
        HorizonAdmission::Refused(error, _) => return Err(error.into()),
    };
    loan.export(
        LiteralLimits::new(128, 4096, 100_000),
        &ArithmeticContext::new()?,
        &mut account,
    )?;
    match heap.handback_horizon_union(loan, &mut scratch, &mut account) {
        HorizonHandback::Published(_) => Ok([before, account.usage().work, payload, staged]),
        HorizonHandback::Repair(error, owner) => {
            heap.cancel_horizon_union(owner, &mut account)
                .map_err(|(reason, _)| reason)?;
            Err(error.into())
        }
    }
}

/// One reference through both native formats with an initial debit.
/// ´test:unit:loan-horizon-union-resources´
#[test]
fn loan_horizon_union_resources() -> TestResult {
    assert_eq!(size_of::<HorizonStatus>(), 1);
    assert_eq!(size_of::<HorizonOutcome>(), 1);
    assert_eq!(size_of::<LcJointOwnedVerdict>(), 4_880);
    assert_eq!(size_of::<ExternalPinSelection>(), 24);
    verify_ceilings::<f32>(
        GeneralScalarFormat::Binary32,
        [158, 400, 1_164_814, 1_165_246],
    )?;
    verify_ceilings::<f64>(
        GeneralScalarFormat::Binary64,
        [158, 429, 1_164_814, 1_165_246],
    )
}

/// Compare inclusive admission and each independent immediate predecessor.
fn verify_ceilings<P: Scalar + 'static>(
    format: GeneralScalarFormat,
    expected: [u64; 4],
) -> TestResult {
    let [_, work, output_bytes, staged_payload_bytes] = expected;
    let limits = Limits {
        work,
        output_bytes,
        staged_payload_bytes,
        ..Limits::blind_cubic()
    };
    assert_eq!(boundary::<P>(format, limits.clone())?, expected);
    for short in [
        Limits {
            work: work - 1,
            ..limits.clone()
        },
        Limits {
            output_bytes: output_bytes - 1,
            ..limits.clone()
        },
        Limits {
            staged_payload_bytes: staged_payload_bytes - 1,
            ..limits
        },
    ] {
        let Err(error) = boundary::<P>(format, short.clone()) else {
            return Err(format!(
                "admitted below {} / {} / {}",
                short.work, short.output_bytes, short.staged_payload_bytes
            )
            .into());
        };
        assert!(matches!(
            error.downcast_ref::<LoanError>(),
            Some(LoanError::Budget(_))
        ));
    }
    Ok(())
}

/// At magnitude two the two adjacent faces use an exact power-of-two grid.
/// Scaling by the grid and three leaves only small integer comparisons.
fn mixed<P: Scalar + Into<f64> + 'static>(
    format: GeneralScalarFormat,
    scale: f64,
    residue: f64,
) -> TestResult {
    let mut heap = Heap::new(HeapLimits::default())?;
    let mut account = ExecutionAccount::new(union_ledger()?)?;
    let request = questions::<P>(
        &mut heap,
        &mut account,
        format,
        &[(true, false, "7/3"), (false, true, "2")],
    )?;
    let mut scratch = [None; 12];
    let mut loan = match heap.request_horizon_union(request, &mut scratch, &mut account) {
        HorizonAdmission::Granted(loan) => loan,
        HorizonAdmission::Refused(error, _) => return Err(error.into()),
    };
    loan.export(
        LiteralLimits::new(128, 4096, 100_000),
        &ArithmeticContext::new()?,
        &mut account,
    )?;
    let publication = match heap.handback_horizon_union(loan, &mut scratch, &mut account) {
        HorizonHandback::Published(tile) => tile,
        HorizonHandback::Repair(error, _) => return Err(error.into()),
    };
    let reader = publication.reader(&heap, &mut scratch, &mut account)?;
    let (_, kind, state) = reader.outcome(0).ok_or("missing duration")?;
    assert_eq!(
        (kind, state),
        (HorizonOutcome::SufficientStart, HorizonStatus::Ready)
    );
    let faces = reader.endpoints(0, &mut account)?.ok_or("missing faces")?;
    let [lower, upper, left, right] = faces.map(Into::<f64>::into);
    // The integer grid indices are below 2^53. Each scaled face and its
    // distance in whole grid steps is exact in binary64, even for binary32.
    let floor = 7.0_f64.mul_add(scale, -residue) / 3.0;
    let ceil = 7.0_f64.mul_add(scale, 3.0 - residue) / 3.0;
    let below = lower.mul_add(-scale, floor);
    let above = upper.mul_add(scale, -ceil);
    assert!(below >= 0.0 && above >= 0.0);
    assert!(left > 0.0 && right > 0.0);
    assert!(below.mul_add(3.0, residue) <= 3.0 * left * scale);
    assert!(above.mul_add(3.0, 3.0 - residue) <= 3.0 * right * scale);
    let (_, kind, state) = reader.outcome(1).ok_or("lost symbolic row")?;
    assert_eq!(
        (kind, state),
        (HorizonOutcome::Symbolic, HorizonStatus::Symbolic)
    );
    assert_eq!(reader.endpoints(1, &mut account)?, None);
    Ok(())
}

/// One exact nonbinary reference next to one purely symbolic assertion.
/// ´test:unit:loan-horizon-union-directed-errors´
#[test]
fn loan_horizon_union_directed_errors() -> TestResult {
    mixed::<f32>(GeneralScalarFormat::Binary32, 4_194_304.0, 1.0)?;
    mixed::<f64>(GeneralScalarFormat::Binary64, 2_251_799_813_685_248.0, 2.0)
}

/// Preserve the moved publications in a normal source bundle.
fn publish_symbol<P: Scalar + 'static>(
    heap: &mut Heap,
    account: &mut ExecutionAccount,
    format: GeneralScalarFormat,
    symbol: &ManagedSymbol,
    parents: Vec<GeneralInputUse>,
) -> TestResult<GeneralBundlePin> {
    let request = native(
        heap,
        account,
        vec![ManagedChannel::new(
            symbol.clone(),
            ManagedRole::Value,
            vec![vec![]],
        )],
        format,
        parents,
        vec![true],
    )?;
    let mut loan = match heap.request_general_loan(request, account) {
        GeneralLoanRequest::Granted(loan) => loan,
        GeneralLoanRequest::Refused(error, _) => return Err(error.into()),
    };
    loan.write(0, 0, 0, P::ZERO, account)?;
    let tile = match heap.handback_general_loan(loan, account) {
        super::super::GeneralHandbackOutcome::Published(tile) => tile,
        super::super::GeneralHandbackOutcome::Repair(error, _) => return Err(error.into()),
    };
    Ok(tile.into_pin())
}

/// Retain an independent use of the oldest publication across the two dependencies.
fn descendant<P: Scalar + 'static>(
    heap: &mut Heap,
    account: &mut ExecutionAccount,
    format: GeneralScalarFormat,
) -> TestResult<(LcHorizonUnionRequest<P>, GeneralBundlePin)> {
    let mut request = candidate::<P>(heap, account, format, true, false)?;
    let symbols = BindingSymbols::declare(
        request.member.evidence[0].descriptor(),
        [1, 1],
        [false, false],
        &mut joint_ledger()?,
    )?;
    let ancestor = publish_symbol::<P>(
        heap,
        account,
        format,
        &ManagedSymbol::Quantity(symbols.value().clone()),
        Vec::new(),
    )?;
    let retained = heap.retain_general_pin(&ancestor, account)?;
    let source = &request.member.evidence[0].sources()[0];
    let direct = publish_symbol::<P>(
        heap,
        account,
        format,
        &source.symbol,
        vec![GeneralInputUse::General(ancestor)],
    )?;
    request.native.external[0] = GeneralInputUse::General(direct);
    request.member.allowance = (7, 1);
    Ok((request, retained))
}

/// A withdrawn root fails every live barrier before a historical owner drains.
fn ancestry<P: Scalar + 'static>(format: GeneralScalarFormat) -> TestResult {
    let mut heap = Heap::new(HeapLimits::default())?;
    let mut account = ExecutionAccount::new(union_ledger()?)?;
    let mut scratch = [None; 7];
    let context = ArithmeticContext::new()?;
    for stage in 0..3 {
        let (request, old) = descendant::<P>(&mut heap, &mut account, format)?;
        let ticket = old.ticket()?;
        heap.take_general_producer_outcome(ticket, &mut account)?;
        if stage == 0 {
            heap.supersede_horizon_source(&old, &mut account)?;
            assert!(matches!(
                heap.request_horizon_union(request, &mut scratch, &mut account),
                HorizonAdmission::Refused(LoanError::StaleOccupation, _)
            ));
            continue;
        }
        let mut loan = match heap.request_horizon_union(request, &mut scratch, &mut account) {
            HorizonAdmission::Granted(loan) => loan,
            HorizonAdmission::Refused(error, _) => return Err(error.into()),
        };
        loan.export(
            LiteralLimits::new(128, 4096, 100_000),
            &context,
            &mut account,
        )?;
        if stage == 1 {
            heap.supersede_horizon_source(&old, &mut account)?;
            let HorizonHandback::Repair(LoanError::StaleOccupation, owner) =
                heap.handback_horizon_union(loan, &mut scratch, &mut account)
            else {
                return Err("expired ancestor published".into());
            };
            heap.cancel_horizon_union(owner, &mut account)
                .map_err(|(error, _)| error)?;
            continue;
        }
        let publication = match heap.handback_horizon_union(loan, &mut scratch, &mut account) {
            HorizonHandback::Published(tile) => tile,
            HorizonHandback::Repair(error, _) => return Err(error.into()),
        };
        heap.supersede_horizon_source(&old, &mut account)?;
        assert!(matches!(
            publication.reader(&heap, &mut scratch, &mut account),
            Err(LoanError::StaleOccupation)
        ));
        let historical = publication.into_pin();
        assert!(
            historical
                .historical_reader(&mut account)?
                .endpoints(0, &mut account)?
                .is_some()
        );
        drop(historical);
    }
    Ok(())
}

/// A retained grandparent participates in every current authorization.
/// ´test:unit:loan-horizon-union-ancestry´
#[test]
fn loan_horizon_union_ancestry() -> TestResult {
    ancestry::<f32>(GeneralScalarFormat::Binary32)?;
    ancestry::<f64>(GeneralScalarFormat::Binary64)
}

/// Only the final pin release makes a historical source reclaimable.
/// ´test:unit:loan-horizon-union-reclaim´
#[test]
fn loan_horizon_union_reclaim() -> TestResult {
    let mut heap = Heap::new(HeapLimits::default())?;
    let mut account = ExecutionAccount::new(union_ledger()?)?;
    let pair = BindingSymbols::declare(
        &nrz_bindings::Descriptor::ratio(),
        [1, 1],
        [false, false],
        &mut joint_ledger()?,
    )?;
    let source = publish_symbol::<f64>(
        &mut heap,
        &mut account,
        GeneralScalarFormat::Binary64,
        &ManagedSymbol::Quantity(pair.value().clone()),
        Vec::new(),
    )?;
    let ticket = source.ticket()?;
    heap.take_general_producer_outcome(ticket, &mut account)?;
    heap.supersede_horizon_source(&source, &mut account)?;
    assert!(matches!(
        heap.reclaim(&mut account, 4096, None),
        crate::ScanOutcome::Complete
    ));
    assert!(
        source
            .historical_reader(&mut account)?
            .contains(0, 0, &mut account)?
    );
    drop(source);
    let mut cursor = None;
    for _ in 0..4 {
        match heap.reclaim(&mut account, 4096, cursor) {
            crate::ScanOutcome::Complete => break,
            crate::ScanOutcome::Pending(next) => cursor = Some(next),
            other => return Err(format!("reclamation stopped {other:?}").into()),
        }
    }
    assert!(matches!(
        heap.take_general_producer_outcome(ticket, &mut account),
        Err(LoanError::StaleOccupation)
    ));
    Ok(())
}
