// SPDX-License-Identifier: AGPL-3.0-only
//! Layout controls keep the new member within existing owner and use strides.

mod complex;
mod layout_events;
mod real_pair;

use super::{Attachment, RetainedPhase};

/// Phase owner handles and application attachments occupy one machine word.
/// ´test:unit:retained-phase-pointer-layout´
#[test]
fn retained_phase_pointer_layout() {
    use std::mem::size_of;

    assert_eq!(size_of::<RetainedPhase>(), size_of::<usize>());
    assert_eq!(size_of::<Attachment>(), size_of::<usize>());
    assert_eq!(
        size_of::<super::super::retained_law::RetainedLawAttachment>(),
        16,
    );
    assert_eq!(size_of::<Option<super::super::registry::Debit>>(), 264);
    assert_eq!(size_of::<super::super::registry::GeneralBundleOwner>(), 352);
    assert_eq!(size_of::<super::super::registry::GeneralBundle>(), 344);
    assert_eq!(
        size_of::<super::super::retained_sincos::payload::NativeRecords>(),
        104
    );
    assert_eq!(
        size_of::<super::super::retained_sincos::payload::RetainedPayload>(),
        352,
    );
    assert_eq!(
        size_of::<super::super::retained_sincos::payload::Detached>(),
        80,
    );
}

/// Evaluation prepayment counts every alternative and ready parent once.
/// ´test:unit:retained-phase-evaluation-work-formula´
#[test]
fn retained_phase_evaluation_work_formula() -> Result<(), crate::loan::LoanError> {
    use super::application::PhasePlan;

    let plan = PhasePlan {
        capacity: 2,
        alternatives: 2,
        parent_words: 1,
        declared_ready: 2,
    };
    let empty = PhasePlan {
        capacity: 0,
        alternatives: 0,
        parent_words: 0,
        declared_ready: 0,
    };
    assert_eq!(empty.evaluation_work(1, 1, 2, 0)?, 0);
    assert_eq!(plan.evaluation_work(1, 1, 2, 0)?, 7);
    assert_eq!(plan.evaluation_work(1, 1, 2, 1)?, 614);
    assert_eq!(plan.evaluation_work(1, 1, 2, 2)?, 1_221);
    assert!(matches!(
        plan.evaluation_work(1, 1, 2, 3),
        Err(crate::loan::LoanError::LayoutMismatch)
    ));
    Ok(())
}

// Wrapper budgets are request-local; the owner has no live pin selection here.

/// Owner admission preserves prior Work and accepts exact byte ceilings.
/// ´test:unit:retained-phase-owner-boundaries´
#[test]
fn retained_phase_owner_boundaries() -> Result<(), Box<dyn std::error::Error>> {
    use super::admission::Plan;
    use crate::{Heap, HeapLimits};
    use nrz_bindings::{
        Budget, Limits,
        readings::algebra::{FaultKind, Location, limits::BudgetKind},
    };

    let heap = Heap::new(HeapLimits::default())?;
    let at = Location::new("retained phase prior work");
    let mut exact = Budget::new(Limits {
        work: 20,
        ..Limits::default()
    })?;
    exact.work(7, at)?;
    let _ = Plan::new(&heap, 1, Some(0), 2, &mut exact)?;
    assert_eq!(exact.usage().work, 20);

    let mut short = Budget::new(Limits {
        work: 19,
        ..Limits::default()
    })?;
    short.work(7, at)?;
    assert!(matches!(
        Plan::new(&heap, 1, Some(0), 2, &mut short),
        Err(crate::loan::LoanError::Budget(fault))
            if matches!(fault.kind, FaultKind::Exhausted {
                budget: BudgetKind::Work, ..
            })
    ));
    assert_eq!(short.usage().work, 14);

    let mut low = 0_u64;
    let mut high = 1_000_000_u64;
    while low + 1 < high {
        let middle = low + (high - low) / 2;
        let mut budget = Budget::new(Limits {
            staged_payload_bytes: middle,
            ..Limits::default()
        })?;
        if Plan::new(&heap, 1, Some(0), 2, &mut budget).is_ok() {
            high = middle;
        } else {
            low = middle;
        }
    }
    let mut exact_bytes = Budget::new(Limits {
        staged_payload_bytes: high,
        ..Limits::default()
    })?;
    let _ = Plan::new(&heap, 1, Some(0), 2, &mut exact_bytes)?;
    let mut short_bytes = Budget::new(Limits {
        staged_payload_bytes: high - 1,
        ..Limits::default()
    })?;
    assert!(matches!(
        Plan::new(&heap, 1, Some(0), 2, &mut short_bytes),
        Err(crate::loan::LoanError::Budget(fault))
            if matches!(fault.kind, FaultKind::Exhausted {
                budget: BudgetKind::StagedPayloadBytes, ..
            })
    ));
    assert_eq!(high, 1_928);
    Ok(())
}

// An output cap applies to retained bytes independently of the staging peak.

/// Owner admission refuses one byte below the exact retained allowance.
/// ´test:unit:retained-phase-output-boundary´
#[test]
fn retained_phase_output_boundary() -> Result<(), Box<dyn std::error::Error>> {
    use super::admission::Plan;
    use crate::{Heap, HeapLimits};
    use nrz_bindings::{Budget, Limits};

    let heap = Heap::new(HeapLimits::default())?;
    let mut low = 0_u64;
    let mut high = 1_000_000_u64;
    while low + 1 < high {
        let middle = low + (high - low) / 2;
        let mut budget = Budget::new(Limits {
            output_bytes: middle,
            ..Limits::default()
        })?;
        if Plan::new(&heap, 1, Some(0), 2, &mut budget).is_ok() {
            high = middle;
        } else {
            low = middle;
        }
    }
    let mut exact = Budget::new(Limits {
        output_bytes: high,
        ..Limits::default()
    })?;
    let _ = Plan::new(&heap, 1, Some(0), 2, &mut exact)?;
    let mut short = Budget::new(Limits {
        output_bytes: high - 1,
        ..Limits::default()
    })?;
    assert!(matches!(
        Plan::new(&heap, 1, Some(0), 2, &mut short),
        Err(crate::loan::LoanError::Heap(
            crate::HeapError::ResourceBytes { staged: false, .. }
        ))
    ));
    assert_eq!(high, 1_928);
    Ok(())
}
