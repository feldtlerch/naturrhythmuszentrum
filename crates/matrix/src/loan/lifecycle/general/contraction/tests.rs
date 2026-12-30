// SPDX-License-Identifier: AGPL-3.0-only
//! Exercise the native demand, closure and reader owners together.

use super::{Demand, Outcome, Schedule};
use crate::loan::application::contraction::traversal::FIRST_CELL_LOADS;
use crate::loan::{
    ExecutionAccount, GeneralChannelGeometry, GeneralLoanRequest, GeneralNativeRequest,
    GeneralTileDeclaration, ManagedMembershipOutcome, ManagedMembershipRequest,
};
use crate::{
    Extent, Heap, HeapLimits, Layout,
    kernels::{arithmetic::singleton, lowering::Coefficient},
    storage::Format,
};
use nrz_bindings::{
    BindingSymbols, Budget, Descriptor, Limits, ManagedChannel, ManagedInventory, ManagedRole,
    ManagedSymbol, ManagedTarget,
};
use nrz_scalar::{ArithmeticContext, Scalar};

mod replay;

type TestResult<T = ()> = Result<T, Box<dyn std::error::Error>>;

/// Each component of each companion selects its own original value component.
fn destination<P: Scalar + 'static>(
    heap: &Heap,
    account: &mut ExecutionAccount,
) -> TestResult<GeneralNativeRequest> {
    let mut budget = Budget::new(Limits::default())?;
    let symbols = BindingSymbols::declare(&Descriptor::ratio(), [3, 2], [true, true], &mut budget)?;
    let quantities = [
        symbols.value(),
        symbols.bound().ok_or("bound")?,
        symbols.error().ok_or("error")?,
    ];
    let original = quantities
        .map(|symbol| ManagedSymbol::Quantity(symbol.clone()))
        .to_vec();
    let mut channels = Vec::new();
    let mut geometry = Vec::new();
    let extent = Extent::new(3, 2)?;
    let axis = heap.create_cell_axis(3, &mut budget)?;
    for (symbol, role) in original.iter().zip([
        ManagedRole::Value,
        ManagedRole::DeterministicBound,
        ManagedRole::NumericalError,
    ]) {
        let targets = (0..6)
            .map(|entry| {
                if role == ManagedRole::Value {
                    Vec::new()
                } else {
                    vec![ManagedTarget::Local { channel: 0, entry }]
                }
            })
            .collect();
        channels.push(ManagedChannel::new(symbol.clone(), role, targets));
        geometry.push(GeneralChannelGeometry {
            axis,
            layout: Layout::contiguous(extent)?,
            format: Format::of::<P>(),
        });
    }
    let inventory = ManagedInventory::check(channels, &mut budget)?;
    let membership = match heap.prepare_managed_membership(
        ManagedMembershipRequest::new(original.clone(), inventory),
        account,
    ) {
        ManagedMembershipOutcome::Prepared(membership) => membership,
        ManagedMembershipOutcome::Refused(error, _) => return Err(error.into()),
    };
    Ok(GeneralNativeRequest::new(
        GeneralTileDeclaration::from_membership(membership),
        original,
        geometry,
        vec![true, false, true, true, false, true, true, false, true],
        Vec::new(),
        Vec::new(),
    ))
}

/// No input edge is required for a rectangular affine offset with zero source extent.
fn execute<P: Scalar + 'static>(short: bool) -> TestResult {
    let mut heap = Heap::new(HeapLimits::default())?;
    let mut account = ExecutionAccount::new(Budget::new(Limits::default())?)?;
    let request = destination::<P>(&heap, &mut account)?;
    let mut loan = match heap.request_general_loan(request, &mut account) {
        GeneralLoanRequest::Granted(loan) => loan,
        GeneralLoanRequest::Refused(error, _) => return Err(error.into()),
    };
    let context = ArithmeticContext::new()?;
    let offset = Coefficient {
        center: P::ONE,
        enclosure: singleton(P::ONE)?,
    };
    let offsets = [offset; 2];
    let mut demand = std::array::from_fn::<_, 3, _>(|_| Demand {
        schedule: Schedule::FixedAffine(&offsets, &[]),
        outcome: Outcome::Outside,
    });
    let before = account.usage().work;
    if short {
        let remaining = account.limits().work - before;
        account
            .ledger
            .work(remaining - 99, super::super::super::super::AT)?;
        let prefix = account.usage().work;
        assert!(matches!(
            loan.evaluate_contraction(&mut demand, 0, &context, &mut account),
            Err(crate::LoanError::Budget(_))
        ));
        assert_eq!(account.usage().work - prefix, 19);
        assert!(matches!(
            heap.cancel_general_loan(loan, &mut account),
            crate::GeneralCancelOutcome::Cancelled(_)
        ));
        return Ok(());
    }
    loan.evaluate_contraction(&mut demand, 0, &context, &mut account)?;
    // Entry, three formats, three masks, four rows at 15 and three seven-unit clears.
    assert_eq!(account.usage().work - before, 100);
    assert_eq!(
        demand.map(|item| item.outcome),
        [Outcome::Complete, Outcome::Outside, Outcome::Complete]
    );
    let tile = match heap.handback_general_loan(loan, &mut account) {
        crate::GeneralHandbackOutcome::Published(tile) => tile,
        crate::GeneralHandbackOutcome::Repair(error, _) => return Err(error.into()),
    };
    let reader = tile.reader(&heap, &mut account)?;
    for role in 0..3 {
        for cell in 0..3 {
            assert_eq!(reader.contains(role, cell, &mut account)?, cell != 1);
        }
    }
    let pins = [crate::GeneralInputUse::General(tile.into_pin()).into_record()];
    inspect::<P>(&pins)?;
    Ok(())
}

/// Check gathered entry roles before the native reductions, including the final hole.
fn inspect<P: Scalar + 'static>(pins: &[crate::loan::registry::GeneralExternalUse]) -> TestResult {
    use crate::loan::application::contraction::traversal::Position;
    let left = Position {
        parent: 0,
        channels: [0, 1, 2],
        cell: 2,
        component: 1,
    };
    let right = Position {
        cell: 0,
        component: 0,
        ..left
    };
    let missing = Position { cell: 1, ..right };
    let terms = [(left, right), (left, left), (right, right), (right, left)];
    let schedule = Schedule::<P>::OrderedContraction(&terms);
    assert!(schedule.preflight(pins, 2, 2)?);
    let context = ArithmeticContext::new()?;
    for row in 0..2 {
        let result = schedule
            .evaluate(pins, row, 2, &context)?
            .ok_or("finite product")?;
        assert_eq!(result[0], P::ONE + P::ONE);
    }
    let hole = [(left, right), (right, missing)];
    assert!(!Schedule::<P>::OrderedContraction(&hole).preflight(pins, 1, 2)?);
    for channels in [[1, 0, 2], [0, 2, 1], [0, 1, 1]] {
        let wrong = [(left, Position { channels, ..right })];
        assert!(matches!(
            Schedule::<P>::OrderedContraction(&wrong).preflight(pins, 1, 1),
            Err(crate::LoanError::TargetMismatch)
        ));
    }
    Ok(())
}

/// Publish a sparse tile with ordered retained uses independent of companion closure.
fn vertex<P: Scalar + 'static>(
    heap: &mut Heap,
    account: &mut ExecutionAccount,
    parents: Vec<crate::loan::GeneralBundlePin>,
) -> TestResult<crate::loan::GeneralBundlePin> {
    let mut request = destination::<P>(heap, account)?;
    request.external = parents
        .into_iter()
        .map(crate::GeneralInputUse::General)
        .collect();
    let mut loan = match heap.request_general_loan(request, account) {
        GeneralLoanRequest::Granted(loan) => loan,
        GeneralLoanRequest::Refused(error, _) => return Err(error.into()),
    };
    for channel in 0..3 {
        for cell in [0, 2] {
            for component in 0..2 {
                if Format::of::<P>() == Format::Binary32 {
                    let value = if (channel, cell, component) == (0, 0, 1) {
                        f32::MAX
                    } else {
                        1.0
                    };
                    loan.write_f32(channel, cell, component, value, account)?;
                } else {
                    let value = if (channel, cell, component) == (0, 0, 1) {
                        f64::MAX
                    } else {
                        1.0
                    };
                    loan.write_f64(channel, cell, component, value, account)?;
                }
            }
        }
    }
    match heap.handback_general_loan(loan, account) {
        crate::GeneralHandbackOutcome::Published(tile) => Ok(tile.into_pin()),
        crate::GeneralHandbackOutcome::Repair(error, _) => Err(error.into()),
    }
}

/// Keep a valid prefix private on numerical rejection and skip the whole cell
/// when only the last structural incidence is outside qualified coverage.
fn suppressed<P: Scalar + 'static>(missing: bool) -> TestResult {
    let mut heap = Heap::new(HeapLimits::default())?;
    let mut account = ExecutionAccount::new(Budget::new(Limits::default())?)?;
    let source = vertex::<P>(&mut heap, &mut account, Vec::new())?;
    let ticket = source.ticket()?;
    let declaration = &source
        .record
        .bundle
        .payload
        .get()
        .ok_or("source")?
        .declaration;
    let [
        ManagedSymbol::Quantity(center),
        ManagedSymbol::Quantity(total),
        ManagedSymbol::Quantity(error),
    ] = declaration.original()
    else {
        return Err("inventory".into());
    };
    let quantities = [center.clone(), total.clone(), error.clone()];
    let mut request = destination::<P>(&heap, &mut account)?;
    request
        .external
        .push(crate::GeneralInputUse::General(source));
    let loan = match heap.request_general_loan(request, &mut account) {
        GeneralLoanRequest::Granted(loan) => loan,
        GeneralLoanRequest::Refused(error, _) => return Err(error.into()),
    };
    let context = ArithmeticContext::new()?;
    qualify_gather::<P>(&loan, quantities.each_ref(), ticket, &mut account)?;
    execute_suppression::<P>(heap, account, loan, missing, &context)
}

/// Exact groups remain distinct across gathers and compatible layouts.
fn qualify_gather<P: Scalar + 'static>(
    loan: &crate::loan::OwnedGeneralLoan,
    original: [&nrz_bindings::QuantitySymbol; 3],
    ticket: crate::loan::GeneralLoanTicket,
    account: &mut ExecutionAccount,
) -> TestResult {
    let before = account.usage().work;
    let entry = crate::EntryTicket {
        region: ticket,
        index: 5,
    };
    assert!(loan.check_contraction_input::<P>(0, [0, 1, 2], original, &entry, account)?);
    assert_eq!(account.usage().work - before, 7);
    let absent = crate::EntryTicket { index: 4, ..entry };
    assert!(!loan.check_contraction_input::<P>(0, [0, 1, 2], original, &absent, account)?);
    let forged = crate::EntryTicket {
        region: loan.ticket(),
        index: 5,
    };
    assert!(matches!(
        loan.check_contraction_input::<P>(0, [0, 1, 2], original, &forged, account),
        Err(crate::LoanError::WrongLoan)
    ));
    let [center, total, error] = original;
    assert!(matches!(
        loan.check_contraction_input::<P>(0, [0, 1, 2], [center, error, total], &entry, account),
        Err(crate::LoanError::TargetMismatch)
    ));
    Ok(())
}

/// Test sparse and failed native demand after the original use is resolved.
fn execute_suppression<P: Scalar + 'static>(
    mut heap: Heap,
    mut account: ExecutionAccount,
    mut loan: crate::loan::OwnedGeneralLoan,
    missing: bool,
    context: &ArithmeticContext,
) -> TestResult {
    use crate::loan::application::contraction::traversal::{Position, Term};
    use nrz_accuracy::Nonnegative;
    let offset = Coefficient {
        center: P::ZERO,
        enclosure: singleton(P::ZERO)?,
    };
    let offsets = [offset; 2];
    let two = P::ONE + P::ONE;
    let coefficient = Coefficient {
        center: two,
        enclosure: singleton(two)?,
    };
    let magnitude = Nonnegative::new(two)?;
    let terms = |cell| {
        [0, 1].map(|component| Term {
            position: Position {
                parent: 0,
                channels: [0, 1, 2],
                cell,
                component,
            },
            coefficient,
            magnitude,
        })
    };
    let mut bad = terms(0);
    if missing {
        bad[1].position.cell = 1;
        bad[1].coefficient = offset;
        bad[1].magnitude = Nonnegative::ZERO;
    }
    let valid = terms(2);
    let mut demand = [&bad, &valid, &valid].map(|entries| Demand {
        schedule: Schedule::FixedAffine(&offsets, entries),
        outcome: Outcome::Outside,
    });
    let before = account.usage().work;
    FIRST_CELL_LOADS.set(0);
    loan.evaluate_contraction(&mut demand, 1, context, &mut account)?;
    if missing {
        assert_eq!(FIRST_CELL_LOADS.get(), 0);
    } else {
        assert!(FIRST_CELL_LOADS.get() > 0);
    }
    assert_eq!(
        account.usage().work - before,
        if missing { 106 } else { 160 }
    );
    let failure = if missing {
        Outcome::MissingInput
    } else {
        Outcome::Refused(1)
    };
    assert_eq!(
        demand.map(|item| item.outcome),
        [failure, Outcome::Outside, Outcome::Complete]
    );
    let tile = match heap.handback_general_loan(loan, &mut account) {
        crate::GeneralHandbackOutcome::Published(tile) => tile,
        crate::GeneralHandbackOutcome::Repair(error, _) => return Err(error.into()),
    };
    let reader = tile.reader(&heap, &mut account)?;
    for role in 0..3 {
        assert!(!reader.contains(role, 0, &mut account)?);
        assert!(reader.contains(role, 2, &mut account)?);
    }
    Ok(())
}

/// Two sparse intermediate images at different offsets feed a two-term product.
/// The two rows reverse their inputs so both gather order and term count are observable.
fn computed_vertex<P: Scalar + 'static>(
    heap: &mut Heap,
    account: &mut ExecutionAccount,
    parents: Vec<crate::loan::GeneralBundlePin>,
    bias: P,
) -> TestResult<crate::loan::GeneralBundlePin> {
    use crate::loan::application::contraction::traversal::{Position, Term};
    use nrz_accuracy::Nonnegative;
    let product = parents.len() == 2;
    let mut request = if product {
        product_request::<P>(heap, account)?
    } else {
        destination::<P>(heap, account)?
    };
    request.external = parents
        .into_iter()
        .map(crate::GeneralInputUse::General)
        .collect();
    let planned = request.declaration.original().to_vec();
    let mut loan = match heap.request_general_loan(request, account) {
        GeneralLoanRequest::Granted(loan) => loan,
        GeneralLoanRequest::Refused(error, _) => return Err(error.into()),
    };
    let mut result = std::array::from_fn::<_, 6, _>(|index| crate::EntryTicket {
        region: loan.ticket(),
        index: index as u64,
    });
    loan.check_contraction_destination::<P>(&planned, &result, account)?;
    result.swap(0, 5);
    assert!(matches!(
        loan.check_contraction_destination::<P>(&planned, &result, account),
        Err(crate::LoanError::TargetMismatch)
    ));
    result.swap(0, 5);
    let mut changed = planned.clone();
    changed.swap(1, 2);
    assert!(matches!(
        loan.check_contraction_destination::<P>(&changed, &result, account),
        Err(crate::LoanError::TargetMismatch)
    ));
    let parents: &[(usize, usize)] = if product { &[(2, 1); 2] } else { &[(1, 0)] };
    let mut scratch = [None; 3];
    let distinct = if product { 3 } else { 1 };
    let allowance = if product { 9 } else { 3 };
    let before = account.usage().work;
    assert_eq!(
        loan.check_held_contraction_ancestry(heap, parents, &mut scratch, account)?,
        distinct
    );
    assert_eq!(account.usage().work - before, allowance);
    let context = ArithmeticContext::new()?;
    let unit = Coefficient {
        center: P::ONE,
        enclosure: singleton(P::ONE)?,
    };
    let offsets = [
        Coefficient {
            center: bias,
            enclosure: singleton(bias)?,
        },
        unit,
    ];
    let position = |parent, component| Position {
        parent,
        component,
        channels: [0, 1, 2],
        cell: 2,
    };
    let magnitude = Nonnegative::new(P::ONE)?;
    let affine = [0, 1].map(|component| Term {
        position: position(0, component),
        coefficient: unit,
        magnitude,
    });
    let terms = [(0, 0), (1, 1), (0, 1), (1, 0)].map(|(i, j)| (position(0, i), position(1, j)));
    let mut demand = std::array::from_fn::<_, 3, _>(|_| Demand {
        schedule: if product {
            Schedule::OrderedContraction(&terms)
        } else {
            Schedule::FixedAffine(&offsets, &affine)
        },
        outcome: Outcome::Outside,
    });
    loan.evaluate_contraction(&mut demand, if product { 2 } else { 1 }, &context, account)?;
    assert_eq!(
        demand.map(|item| item.outcome),
        [Outcome::Complete, Outcome::Outside, Outcome::Complete]
    );
    loan.check_contraction_destination::<P>(&planned, &result, account)?;
    scratch.fill(None);
    let before = account.usage().work;
    assert_eq!(
        loan.check_held_contraction_ancestry(heap, parents, &mut scratch, account)?,
        distinct
    );
    assert_eq!(account.usage().work - before, allowance);
    match heap.handback_general_loan(loan, account) {
        crate::GeneralHandbackOutcome::Published(tile) => Ok(tile.into_pin()),
        crate::GeneralHandbackOutcome::Repair(error, _) => Err(error.into()),
    }
}

/// Two distinct intermediate publications retain independent uses of one original.
fn diamond<P: Scalar + 'static>() -> TestResult {
    use crate::loan::GeneralBundlePin;
    let mut heap = Heap::new(HeapLimits::default())?;
    let mut account = ExecutionAccount::new(Budget::new(Limits::default())?)?;
    let source = vertex::<P>(&mut heap, &mut account, Vec::new())?;
    let original = source.ticket()?;
    let second = heap.retain_general_pin(&source, &mut account)?;
    let left = computed_vertex::<P>(&mut heap, &mut account, vec![source], P::ZERO)?;
    let right = computed_vertex::<P>(&mut heap, &mut account, vec![second], P::ONE + P::ONE)?;
    let parents = [(&left, 2, 1), (&right, 2, 1)];
    let mut scratch = [None; 4];
    let before = account.usage().work;
    assert_eq!(
        GeneralBundlePin::check_contraction_ancestry(&heap, &parents, &mut scratch, &mut account)?,
        3
    );
    assert_eq!(account.usage().work - before, 9);
    assert_eq!(
        scratch,
        [
            Some(left.ticket()?),
            Some(right.ticket()?),
            Some(original),
            None
        ]
    );
    let result = computed_vertex::<P>(&mut heap, &mut account, vec![left, right], P::ZERO)?;
    let next = [(&result, 4, 4)];
    let before = account.usage().work;
    assert_eq!(
        GeneralBundlePin::check_contraction_ancestry(&heap, &next, &mut scratch, &mut account)?,
        4
    );
    assert_eq!(account.usage().work - before, 10);
    assert_eq!(scratch[3], Some(original));

    // Simulate reuse of the ancestor's slot while the other three roots stay current.
    let slot = original.identity.root.slot;
    let root = heap.loans.groups[slot]
        .as_mut()
        .and_then(|entry| entry.general_mut())
        .ok_or("root")?;
    root.identity.root.generation += 1;
    let before = account.usage().work;
    assert!(matches!(
        GeneralBundlePin::check_contraction_ancestry(&heap, &next, &mut scratch, &mut account),
        Err(crate::LoanError::StaleOccupation)
    ));
    assert_eq!(account.usage().work - before, 10);
    let historical = result.historical_reader(&mut account)?;
    // [1,2] dot [3,2] and [1,2] dot [2,3] after the ancestor changes.
    for (component, expected) in [7.0, 8.0].into_iter().enumerate() {
        let actual = if Format::of::<P>() == Format::Binary32 {
            f64::from(historical.read_f32(0, 2, component, &mut account)?)
        } else {
            historical.read_f64(0, 2, component, &mut account)?
        };
        assert_eq!(actual, expected);
    }
    assert!(historical.contains(0, 2, &mut account)?);
    assert!(!historical.contains(0, 1, &mut account)?);
    Ok(())
}

/// Both limits reach the same final prepaid acquisition after the initial metadata check.
fn work_boundary<P: Scalar + 'static>() -> TestResult {
    for allowance in [72, 73] {
        let mut heap = Heap::new(HeapLimits::default())?;
        let mut account = ExecutionAccount::new(Budget::new(Limits::default())?)?;
        let request = destination::<P>(&heap, &mut account)?;
        let remaining = account.limits().work - account.usage().work;
        account
            .ledger
            .work(remaining - allowance, super::super::super::super::AT)?;
        let prefix = account.usage().work;
        match heap.request_general_loan(request, &mut account) {
            GeneralLoanRequest::Granted(loan) if allowance == 73 => {
                assert_eq!(account.usage().work - prefix, 73);
                assert!(matches!(
                    heap.cancel_general_loan(loan, &mut account),
                    crate::GeneralCancelOutcome::Cancelled(_)
                ));
            }
            GeneralLoanRequest::Refused(crate::LoanError::Budget(_), returned)
                if allowance == 72 =>
            {
                assert_eq!(account.usage().work - prefix, 1);
                assert_eq!(returned.geometry.len(), 3);
                assert!(heap.loans.groups.is_empty());
            }
            other => return Err(format!("unexpected admission: {other:?}").into()),
        }
    }
    Ok(())
}

/// Native destination reservation is separate from replay, map and kernel costs.
fn reservation<P: Scalar + 'static>() -> TestResult {
    use crate::{GeneralCancelOutcome, HeapError, LoanError};
    for (bytes, staged) in [(22_818, false), (34_483, true)] {
        for limit in [bytes, bytes - 1] {
            let mut heap = Heap::new(HeapLimits::default())?;
            let mut account = ExecutionAccount::new(Budget::new(Limits {
                output_bytes: if staged { u64::MAX } else { limit },
                staged_payload_bytes: if staged { limit } else { u64::MAX },
                ..Limits::default()
            })?)?;
            let request = destination::<P>(&heap, &mut account)?;
            let before = account.usage().work;
            let result = heap.request_general_loan(request, &mut account);
            assert_eq!(account.usage().work - before, 73);
            match result {
                GeneralLoanRequest::Granted(loan) if limit == bytes => {
                    assert!(matches!(
                        heap.cancel_general_loan(loan, &mut account),
                        GeneralCancelOutcome::Cancelled(_)
                    ));
                }
                GeneralLoanRequest::Refused(
                    LoanError::Heap(HeapError::ResourceBytes {
                        staged: phase,
                        used,
                        limit: cap,
                    }),
                    returned,
                ) => {
                    assert_eq!((phase, used, cap), (staged, bytes, bytes - 1));
                    assert_eq!(returned.geometry.len(), 3);
                    assert!(heap.loans.groups.is_empty());
                }
                other => return Err(format!("unexpected destination grant: {other:?}").into()),
            }
        }
    }
    Ok(())
}

/// Empty reductions publish complete selected offset rows in both scalar partitions.
/// ´test:unit:loan-contraction-empty-affine-native-closure´
#[test]
fn loan_contraction_empty_affine_native_closure() -> TestResult {
    replay::execute::<f32>()?;
    replay::execute::<f64>()?;
    negative_term::<f32>()?;
    negative_term::<f64>()?;
    work_boundary::<f32>()?;
    work_boundary::<f64>()?;
    reservation::<f32>()?;
    reservation::<f64>()?;
    diamond::<f32>()?;
    diamond::<f64>()?;
    for short in [false, true] {
        suppressed::<f32>(short)?;
        suppressed::<f64>(short)?;
        execute::<f32>(short)?;
        execute::<f64>(short)?;
    }
    Ok(())
}

/// Reject a negative partial radius at the same gate as the other companions.
fn negative_term<P: Scalar + 'static>() -> TestResult {
    let heap = Heap::new(HeapLimits::default())?;
    let mut account = ExecutionAccount::new(Budget::new(Limits::default())?)?;
    let request = product_request::<P>(&heap, &mut account)?;
    let mut budget = Budget::new(Limits::default())?;
    super::check_output(&request.declaration, 6, &mut budget)?;
    assert!(matches!(
        super::check_output(&request.declaration, 3, &mut budget),
        Err(crate::LoanError::TargetMismatch)
    ));
    reject_negative::<P>(heap, account, request)
}

/// Bind all six original quantities to the native geometry.
fn product_request<P: Scalar + 'static>(
    heap: &Heap,
    account: &mut ExecutionAccount,
) -> TestResult<GeneralNativeRequest> {
    use nrz_bindings::ProductContributionKind::{Interaction, LeftLinear, RightLinear};
    let mut request = destination::<P>(heap, account)?;
    let mut budget = Budget::new(Limits::default())?;
    let (symbols, terms) =
        BindingSymbols::declare_product(&Descriptor::ratio(), [3, 2], &mut budget)?;

    let mut quantities = vec![
        symbols.value().clone(),
        symbols.bound().ok_or("bound")?.clone(),
        symbols.error().ok_or("error")?.clone(),
    ];
    quantities.extend(terms);
    let roles = [
        ManagedRole::Value,
        ManagedRole::DeterministicBound,
        ManagedRole::NumericalError,
        ManagedRole::ProductContribution(RightLinear),
        ManagedRole::ProductContribution(LeftLinear),
        ManagedRole::ProductContribution(Interaction),
    ];
    let original = quantities
        .into_iter()
        .map(ManagedSymbol::Quantity)
        .collect::<Vec<_>>();
    let channels = original
        .iter()
        .zip(roles)
        .map(|(symbol, role)| {
            let edges = (0..6)
                .map(|entry| {
                    if role == ManagedRole::Value {
                        vec![]
                    } else {
                        vec![ManagedTarget::Local { channel: 0, entry }]
                    }
                })
                .collect();
            ManagedChannel::new(symbol.clone(), role, edges)
        })
        .collect();
    let inventory = ManagedInventory::check(channels, &mut budget)?;
    let membership = match heap.prepare_managed_membership(
        ManagedMembershipRequest::new(original.clone(), inventory),
        account,
    ) {
        ManagedMembershipOutcome::Prepared(membership) => membership,
        ManagedMembershipOutcome::Refused(error, _) => return Err(error.into()),
    };
    request.declaration = GeneralTileDeclaration::from_membership(membership);
    request.selected = original;
    for _ in 0..3 {
        request.geometry.push(GeneralChannelGeometry {
            axis: request.geometry[0].axis,
            layout: Layout::contiguous(Extent::new(3, 2)?)?,
            format: Format::of::<P>(),
        });
    }
    request.roots.extend_from_within(0..9);
    Ok(request)
}

/// Check the publication closure on a fully initialized product.
fn reject_negative<P: Scalar + 'static>(
    mut heap: Heap,
    mut account: ExecutionAccount,
    request: GeneralNativeRequest,
) -> TestResult {
    let mut loan = match heap.request_general_loan(request, &mut account) {
        GeneralLoanRequest::Granted(loan) => loan,
        GeneralLoanRequest::Refused(error, _) => return Err(error.into()),
    };
    for role in 0..6 {
        for cell in [0, 2] {
            for component in 0..2 {
                let negative = (role, cell, component) == (5, 2, 1);
                if Format::of::<P>() == Format::Binary32 {
                    loan.write_f32(
                        role,
                        cell,
                        component,
                        if negative { -1.0 } else { 1.0 },
                        &mut account,
                    )?;
                } else {
                    loan.write_f64(
                        role,
                        cell,
                        component,
                        if negative { -1.0 } else { 1.0 },
                        &mut account,
                    )?;
                }
            }
        }
    }
    let loan = match heap.handback_general_loan(loan, &mut account) {
        crate::GeneralHandbackOutcome::Repair(
            crate::LoanError::InvalidGeneralPayload {
                ordinal: 5,
                cell: 2,
                component: 1,
            },
            loan,
        ) => loan,
        other => return Err(format!("invalid contribution accepted: {other:?}").into()),
    };
    assert!(matches!(
        heap.cancel_general_loan(loan, &mut account),
        crate::GeneralCancelOutcome::Cancelled(_)
    ));
    Ok(())
}
