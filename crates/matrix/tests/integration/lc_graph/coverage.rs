// SPDX-License-Identifier: AGPL-3.0-only
//! Producer-first refusal preserves zero-capacity and mixed cancellation causes.
use super::{
    drive,
    fixture::{self, Result, Setup},
};
use nrz_bindings::{
    Limits,
    readings::algebra::{FaultKind, limits::BudgetKind},
};
use nrz_matrix::*;
use nrz_scalar::Scalar;

pub(super) fn run<P: Scalar + 'static>() -> Result {
    for zero in [false, true] {
        let Setup {
            mut heap,
            mut account,
            inventory,
            axes,
            registry,
            radian,
            certificate,
            ..
        } = Setup::<P>::with_limits(
            false,
            false,
            Limits::default(),
            [if zero { 0 } else { 2 }, 3, 2],
        )?;
        let mut attempts = [8; 12];
        if !zero {
            attempts[0] = 0;
        }
        let selected = (0..axes.combined.axis().capacity()).collect::<Vec<_>>();
        let (mut owner, _) = fixture::admit_attempts(
            &inventory,
            &axes,
            &registry,
            &radian,
            &mut heap,
            &mut account,
            ((&certificate, &selected, false), attempts),
        )?;
        let omega = owner.handle(10, &mut account)?;
        assert_eq!(
            owner.partial_numerical_producers(omega, &heap, &mut account)?,
            PartialNumerical::Waiting
        );
        for position in 0..5 {
            issue(&mut owner, position, zero, &mut heap, &mut account)?;
        }
        assert!(
            drive::drain(
                &mut owner,
                LcGraphState::DependencyRefused(5),
                false,
                &mut heap,
                &mut account
            )?
            .is_none()
        );
    }
    let (output, staged) = if size_of::<P>() == 4 {
        (236_570, 284_002)
    } else {
        (245_786, 293_218)
    };
    for (dimension, exact) in [(0, 432_979), (1, output), (2, staged)] {
        trial::<P, true>(1, dimension, exact)?;
        let error = trial::<P, true>(1, dimension, exact - 1).expect_err("one below");
        if dimension == 0 {
            let native = error
                .downcast_ref::<LcGraphError>()
                .ok_or("expected graph Work failure")?;
            assert!(
                matches!(native, LcGraphError::Native(LoanError::Budget(fault))
                if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, .. }))
            );
        } else {
            let transport = error
                .downcast_ref::<LcGraphNativeFailure>()
                .ok_or("expected native byte failure")?;
            assert!(
                matches!(transport, LcGraphNativeFailure::Native(LoanError::Heap(
                HeapError::ResourceBytes { staged, used, limit }
            )) if *staged == (dimension == 2) && *used == exact && *limit == exact - 1)
            );
        }
    }
    gathered::<P, false>(1)?;
    gathered::<P, true>(1)?;
    gathered::<P, true>(0)?;
    trial::<P, true>(1, 4, 0)
}

/// Two original instances span 132 cells. The unused final position covers only
/// the first instance, including the first two bits of the second word.
fn gathered<P: Scalar + 'static, const PARTIAL: bool>(instances: usize) -> Result {
    trial::<P, PARTIAL>(instances, 3, 0)
}

fn trial<P: Scalar + 'static, const PARTIAL: bool>(
    instances: usize,
    dimension: usize,
    limit: u64,
) -> Result {
    let mut limits = Limits::default();
    let mut remaining = None;
    match dimension {
        0 => remaining = Some(limit),
        1 => limits.payload_bytes = limit,
        2 => limits.staged_payload_bytes = limit,
        _ => {}
    }
    let Setup {
        mut heap,
        mut account,
        inventory,
        axes,
        registry,
        radian,
        certificate,
        ..
    } = Setup::<P>::with_remaining(false, false, limits, [2, 33, 2], remaining)?;
    assert!(account.usage().work > 0);
    let selected: &[usize] = if dimension == 4 {
        &[]
    } else {
        &[0, 3, 63, 64, 65, 66, 127, 128, 131]
    };
    let (mut owner, masks) = fixture::admit(
        &inventory,
        &axes,
        &registry,
        &radian,
        &mut heap,
        &mut account,
        (&certificate, selected, false),
    )?;
    let historical = if PARTIAL && dimension == 3 {
        Some(owner.handle(0, &mut account)?)
    } else {
        None
    };
    drive::issue(&mut owner, instances, &mut heap, &mut account)?;
    let top = 1_u64 << 63;
    let mut words = [(top | 9, top | 9), (top | 7, 3), (9, 0)];
    if selected.is_empty() {
        words.fill((0, 0));
    } else if instances == 0 {
        for pair in &mut words {
            pair.1 = 0;
        }
    }
    let expected = if PARTIAL {
        LcGraphState::Published
    } else {
        LcGraphState::UnsupportedPartial
    };
    let outside = drive::drain_words::<P, PARTIAL>(
        &mut owner,
        expected,
        &mut heap,
        &mut account,
        &words,
        132,
    )?;
    assert_eq!(outside.is_some(), PARTIAL);
    if let Some(reader) = outside {
        if let Some(handle) = historical {
            super::renewal::run(
                &owner,
                handle,
                &inventory,
                &axes,
                &registry,
                &mut heap,
                &mut account,
            )?;
            let historical = reader.current_reader(&heap, &mut account)?;
            assert_eq!(
                historical.outcome(66, &mut account)?.kind,
                LcOutcomeKind::MissingInput
            );
            if instances > 0 {
                drive::enclosure(&historical, 0, &mut account)?;
            }
        }
        reader.release(&mut account).map_err(|(_, error)| error)?;
    }
    fixture::retire(masks, &mut heap, &mut account)?;
    drive::complete(&owner, &mut heap, &mut account)
}
fn issue<P: Scalar + 'static>(
    owner: &mut LcGraphOwner<'_, P, 5>,
    position: usize,
    zero: bool,
    heap: &mut Heap,
    account: &mut ExecutionAccount,
) -> Result {
    let handle = owner.handle(position, account)?;
    if !zero && position == 1 {
        let LcGraphEvent::Terminal {
            evidence, control, ..
        } = owner.cancel_node(handle, heap, account)?
        else {
            return Err("explicit expectation cancellation".into());
        };
        control?;
        owner.acknowledge_outcome(handle, evidence, heap, account)?;
        return Ok(());
    }
    match owner.request_input(handle, heap, account, &[])? {
        LcGraphInputRequest::Granted {
            mut loan,
            evidence: Ok(evidence),
            control,
        } => {
            control?;
            owner.acknowledge_probe(evidence, account)?;
            fixture::fill(&mut loan, position, if zero { 0 } else { 2 }, account)?;
            let LcGraphInputReturn::Published { control } =
                owner.return_input(handle, loan, heap, account)
            else {
                return Err("partial native handback".into());
            };
            control?;
        }
        LcGraphInputRequest::AttemptsExhausted {
            evidence, control, ..
        } if !zero && position == 0 => {
            control?;
            owner.acknowledge_probe(evidence, account)?;
        }
        other => return Err(format!("mixed input: {other:?}").into()),
    }
    Ok(())
}
