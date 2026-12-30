// SPDX-License-Identifier: AGPL-3.0-only
//! Prepare proofs before freezing physical declarations. Resolve heap versions afterwards.

use super::*;
use crate::loan::{
    AffineLowering, ContractionAttempt, ContractionInputs, GeneralBundlePin, GeneralScalarFormat,
};
use crate::reading_testing::{Fixture, ledger, matrix};
use crate::{AffineAdapter, EntryTicket, OperatorAdapter, ReadingAdapter};
use nrz_bindings::readings::algebra::readings::{EntryIndex, EntryOrder};
use nrz_bindings::readings::{
    AffineOperation, CompanionParameters, CompanionReading, CompanionReadingKind, CoordinateFamily,
    EntryMeaning, LinearOperator, OperatorApplication, PhysicalReading, ReadingAxis, ReadingShape,
    Representation, RepresentationDefinition,
    algebra::{
        readings::{AffineMap, SelectionSpec},
        syntax::{AtomicSort, Sort},
    },
};
use nrz_bindings::{
    CompanionKind, ExponentPolicy, Kind, Measure, ReferenceDefinition, Registry, Role,
};
use std::rc::Rc;

/// All exact roles share one immutable graph when membership begins.
struct Case {
    /// Mutable only until the independently checked replays.
    fixture: Fixture,
    /// Original right operand.
    x: PhysicalReading,
    /// The two companion equations over the original input.
    companions: Vec<CompanionReading>,
    /// Original projection.
    affine: AffineOperation,
    /// Ordered computed product with the affine law on the left.
    product: OperatorApplication,
    /// A further numerical consumer of the published product.
    downstream: OperatorApplication,
    /// Original complete storage laws.
    layouts: [Representation; 2],
}

/// One physical entry and no projection ambiguity.
#[expect(
    clippy::too_many_lines,
    reason = "a single CAS authority owns equation construction through final replay"
)]
fn graph() -> TestResult<Case> {
    let mut budget = ledger()?;
    let mut fixture = Fixture::new(&[
        ("root", matrix(1, 1)),
        ("x", matrix(1, 1)),
        ("y", matrix(1, 1)),
        ("axis", Sort::Value(AtomicSort::Integer)),
        ("xa", matrix(1, 1)),
        ("ya", matrix(1, 1)),
        ("total", matrix(1, 1)),
        ("error", matrix(1, 1)),
        ("t", matrix(1, 1)),
        ("e", matrix(1, 1)),
    ])?;
    let descriptor = Descriptor::new(Kind::Ratio, Measure::coherent(), Role::Difference)?;
    let reference = ReferenceDefinition::unit("ratio", &descriptor)?;
    let entry = EntryMeaning::new(descriptor, reference, None, &mut budget)?;
    let family = CoordinateFamily::new(
        &fixture.cas,
        &fixture.context,
        &fixture.symbol("root")?,
        vec![entry.clone()],
        &mut budget,
    )?;
    let mut define = |symbol| {
        fixture.define(
            &family,
            symbol,
            SelectionSpec::Column(0),
            AffineMap::identity(1, &mut budget)?,
            vec![entry.clone()],
        )
    };
    let x = define("x")?;
    let y = define("y")?;
    let mut companions = Vec::new();
    for (parameters, name, kind) in [
        ("total", "t", CompanionKind::DeterministicBound),
        ("error", "e", CompanionKind::NumericalError),
    ] {
        let parameters = CompanionParameters::new(
            &fixture.cas,
            &fixture.context,
            &fixture.symbol(parameters)?,
            CompanionReadingKind::Radius(kind),
            std::slice::from_ref(&x),
            &mut budget,
        )?;
        let symbol = fixture.symbol(name)?;
        companions.push(CompanionReading::define(
            &mut fixture.cas,
            &symbol,
            &parameters,
            std::slice::from_ref(&x),
            &mut budget,
        )?);
    }
    let mut representation = |reading: &PhysicalReading, name| {
        let symbol = fixture.symbol(name)?;
        Representation::prove(
            &mut fixture.cas,
            reading,
            RepresentationDefinition::Defined {
                symbol,
                expansion: AffineMap::identity(1, &mut budget)?,
            },
            &mut budget,
        )
        .map_err(Into::<Box<dyn std::error::Error>>::into)
    };
    let layouts = [representation(&x, "xa")?, representation(&y, "ya")?];
    let axis = ReadingAxis::new(
        &fixture.cas,
        &fixture.context,
        &fixture.symbol("axis")?,
        vec![0],
        vec![1],
        &mut budget,
    )?;
    let orientation = [axis.clone(), axis];
    let shape = ReadingShape::new(
        &x,
        orientation.clone(),
        &[SelectionSpec::Block {
            row: 0,
            column: 0,
            rows: 1,
            columns: 1,
        }],
        &mut budget,
    )?;
    let ordered_operand = ReadingShape::new(
        &y,
        orientation.clone(),
        &[SelectionSpec::Block {
            row: 0,
            column: 0,
            rows: 1,
            columns: 1,
        }],
        &mut budget,
    )?;
    let affine = AffineOperation::prove(
        &mut fixture.cas,
        &x,
        &y,
        AffineMap::identity(1, &mut budget)?,
        &mut budget,
    )?;
    let registry = Registry::new(ExponentPolicy::Rational);
    let operator = LinearOperator::from_affine(
        &fixture.cas,
        &registry,
        &affine,
        orientation,
        vec![entry.clone()],
        vec![entry.clone()],
        &mut budget,
    )?;
    let product =
        OperatorApplication::define(&mut fixture.cas, &operator, &ordered_operand, &mut budget)?;
    let next = LinearOperator::from_application(
        &fixture.cas,
        &registry,
        &product,
        vec![entry.clone()],
        vec![entry],
        &mut budget,
    )?;
    let downstream = OperatorApplication::define(&mut fixture.cas, &next, &shape, &mut budget)?;
    Ok(Case {
        fixture,
        x,
        companions,
        affine,
        product,
        downstream,
        layouts,
    })
}

/// The same operation may receive concrete occupations only after allocation.
fn adapter<T: Eq + Copy>(
    operation: &AffineOperation,
    layouts: &[Representation; 2],
    source: T,
    target: T,
) -> TestResult<AffineAdapter<T>> {
    let mut budget = ledger()?;
    let input = ReadingAdapter::new(layouts[0].clone(), entries(source), &mut budget)?;
    let output = ReadingAdapter::new(layouts[1].clone(), entries(target), &mut budget)?;
    Ok(AffineAdapter::new(
        operation.clone(),
        input,
        output,
        &mut budget,
    )?)
}

/// Single original physical ticket.
fn entries<T>(region: T) -> Vec<EntryTicket<T>> {
    vec![EntryTicket { region, index: 0 }]
}

/// Retain the claimed native product ordering independently from its proof.
fn application<T: Eq + Copy>(
    product: &OperatorApplication,
    layout: &Representation,
    left: T,
    right: T,
    out: T,
) -> TestResult<OperatorAdapter<T>> {
    let mut budget = ledger()?;
    let input = ReadingAdapter::new(layout.clone(), entries(right), &mut budget)?;
    Ok(OperatorAdapter::new(
        product.clone(),
        entries(left),
        input,
        entries(out),
        &mut budget,
    )?)
}

/// One ordinary destination or one full ordered contribution inventory.
fn reserve<P: Scalar + 'static>(
    heap: &mut Heap,
    account: &mut ExecutionAccount,
    symbols: &BindingSymbols,
    terms: &[nrz_bindings::QuantitySymbol],
    parents: Vec<GeneralBundlePin>,
) -> TestResult<(crate::loan::OwnedGeneralLoan, Vec<ManagedSymbol>)> {
    use nrz_bindings::ProductContributionKind::{Interaction, LeftLinear, RightLinear};
    let mut budget = ledger()?;
    let mut original = vec![
        symbols.value().clone(),
        symbols.bound().ok_or("total")?.clone(),
        symbols.error().ok_or("error")?.clone(),
    ];
    original.extend_from_slice(terms);
    let declarations = original
        .into_iter()
        .map(ManagedSymbol::Quantity)
        .collect::<Vec<_>>();
    let roles = [
        ManagedRole::Value,
        ManagedRole::DeterministicBound,
        ManagedRole::NumericalError,
        ManagedRole::ProductContribution(RightLinear),
        ManagedRole::ProductContribution(LeftLinear),
        ManagedRole::ProductContribution(Interaction),
    ];
    let [height, width] = symbols.value().shape();
    let rows = usize::try_from(height)?;
    let columns = usize::try_from(width)?;
    let channels = declarations
        .iter()
        .zip(roles)
        .map(|(symbol, role)| {
            let targets = (0..rows * columns)
                .map(|entry| {
                    if role == ManagedRole::Value {
                        Vec::new()
                    } else {
                        vec![ManagedTarget::Local { channel: 0, entry }]
                    }
                })
                .collect();
            ManagedChannel::new(symbol.clone(), role, targets)
        })
        .collect();
    let inventory = ManagedInventory::check(channels, &mut budget)?;
    let membership = match heap.prepare_managed_membership(
        ManagedMembershipRequest::new(declarations.clone(), inventory),
        account,
    ) {
        ManagedMembershipOutcome::Prepared(membership) => membership,
        ManagedMembershipOutcome::Refused(error, _) => return Err(error.into()),
    };
    let axis = heap.create_cell_axis(rows, &mut budget)?;
    let mut geometry = Vec::new();
    for _ in &declarations {
        geometry.push(GeneralChannelGeometry::new(
            axis,
            Layout::contiguous(Extent::new(rows, columns)?)?,
            if Format::of::<P>() == Format::Binary32 {
                GeneralScalarFormat::Binary32
            } else {
                GeneralScalarFormat::Binary64
            },
        ));
    }
    let parents_count = parents.len();
    let request = GeneralNativeRequest::new(
        GeneralTileDeclaration::from_membership(membership),
        declarations.clone(),
        geometry,
        vec![true; declarations.len() * rows],
        parents
            .into_iter()
            .map(crate::GeneralInputUse::General)
            .collect(),
        Vec::new(),
    );
    admit(heap, account, request, declarations, parents_count)
}

/// Refuse each acquisition prefix and recover the same input authority.
fn admit(
    heap: &mut Heap,
    account: &mut ExecutionAccount,
    request: GeneralNativeRequest,
    declarations: Vec<ManagedSymbol>,
    parents_count: usize,
) -> TestResult<(crate::loan::OwnedGeneralLoan, Vec<ManagedSymbol>)> {
    let mut request = request;
    if declarations.len() == 6 && account.limits().output_bytes == 100_000 && parents_count == 2 {
        let ticket = match &request.external[0] {
            crate::GeneralInputUse::General(pin) => pin.ticket()?,
            _ => return Err("unexpected fixed input".into()),
        };
        for index in 0..256 {
            let injection = crate::loan::fault::Injection::after(index);
            let decision = heap.request_general_loan(request, account);
            drop(injection);
            match decision {
                GeneralLoanRequest::Granted(loan) => return Ok((loan, declarations)),
                GeneralLoanRequest::Refused(
                    crate::LoanError::AllocationRefused
                    | crate::LoanError::Heap(crate::HeapError::Capacity),
                    returned,
                ) => {
                    let crate::GeneralInputUse::General(pin) = &returned.external[0] else {
                        return Err("lost coefficient authority".into());
                    };
                    assert_eq!(pin.ticket()?, ticket);
                    request = returned;
                }
                GeneralLoanRequest::Refused(error, _) => return Err(error.into()),
            }
        }
        return Err("admission prefix exceeded".into());
    }
    match heap.request_general_loan(request, account) {
        GeneralLoanRequest::Granted(loan) => Ok((loan, declarations)),
        GeneralLoanRequest::Refused(error, _) => {
            Err(format!("{} channel refusal: {error:?}", declarations.len()).into())
        }
    }
}

/// One original numerical scope whose center and companions are qualified together.
fn quantities(
    symbols: &BindingSymbols,
) -> TestResult<([usize; 3], [&nrz_bindings::QuantitySymbol; 3])> {
    Ok((
        [0, 1, 2],
        [
            symbols.value(),
            symbols.bound().ok_or("total")?,
            symbols.error().ok_or("error")?,
        ],
    ))
}

/// No arithmetic witness is issued by the host path.
fn original<P: Scalar + 'static>(
    heap: &mut Heap,
    account: &mut ExecutionAccount,
    symbols: &BindingSymbols,
) -> TestResult<GeneralBundlePin> {
    let (mut owner, _) = reserve::<P>(heap, account, symbols, &[], Vec::new())?;
    for (role, value) in [2.0, 0.5, 0.25].into_iter().enumerate() {
        if Format::of::<P>() == Format::Binary32 {
            owner.write_f32(
                role,
                0,
                0,
                if role == 0 {
                    2.0
                } else if role == 1 {
                    0.5
                } else {
                    0.25
                },
                account,
            )?;
        } else {
            owner.write_f64(role, 0, 0, value, account)?;
        }
    }
    match heap.handback_general_loan(owner, account) {
        crate::GeneralHandbackOutcome::Published(tile) => Ok(tile.into_pin()),
        crate::GeneralHandbackOutcome::Repair(error, _) => Err(error.into()),
    }
}

/// Complete the full replay and native handback path with one exact source.
pub(super) fn execute<P: Scalar + 'static>() -> TestResult {
    use crate::loan::NumericalErrorScope::{HostInput, LocalOperation};
    for (out, stage, reason) in [
        (34_067, 214_778, "staged: false, used: 34068"),
        (34_068, 214_777, "staged: true, used: 214778"),
    ] {
        let error = scenario::<P>(HostInput, out, stage, false).expect_err("native byte limit");
        assert!(error.to_string().contains(reason), "{error}");
    }
    lowering_work::<P>()?;
    rectangles::<P>()?;
    scenario::<P>(HostInput, 34_068, 214_778, false)?;
    scenario::<P>(LocalOperation, 100_000, 500_000, false)?;
    scenario::<P>(HostInput, 100_000, 500_000, false)?;
    scenario::<P>(LocalOperation, 34_068, 214_778, true)?;
    scenario::<P>(HostInput, 34_068, 214_778, true)
}

/// Keep every checked adapter alive through the last consumer without a global table.
#[expect(
    clippy::too_many_lines,
    reason = "the immutable result borrows the entire proof chain until its last live use"
)]
fn scenario<P: Scalar + 'static>(
    host_scope: crate::loan::NumericalErrorScope,
    output_bytes: u64,
    staged_payload_bytes: u64,
    limited: bool,
) -> TestResult {
    use crate::loan::NumericalErrorScope;
    let scope = if host_scope == NumericalErrorScope::HostInput {
        NumericalErrorScope::PropagatedInput
    } else {
        NumericalErrorScope::PropagatedLocal
    };
    let Case {
        mut fixture,
        x,
        companions,
        affine,
        product,
        downstream,
        layouts,
    } = graph()?;
    let mut budget = ledger()?;
    let mut heap = Heap::new(HeapLimits::default())?;
    let mut account = ExecutionAccount::new(Budget::new(Limits {
        output_bytes,
        staged_payload_bytes,
        ..Limits::default()
    })?)?;
    let law = adapter(&affine, &layouts, 1, 2)?;
    let ordered = application(&product, &layouts[1], 2, 4, 3)?;
    let definitions = [
        crate::ExactCoefficient::unit(&Descriptor::ratio())?,
        crate::ExactCoefficient::zero(&Descriptor::ratio())?,
    ];
    let bytes = fixture.cas.export_witness(affine.witness(), &mut budget)?;
    let checked = law.prepare_fixed_affine(
        &mut fixture.cas,
        AffineMap::identity(1, &mut budget)?,
        &definitions,
        &bytes,
        &mut budget,
    )?;
    let proof = fixture.cas.export_witness(product.witness(), &mut budget)?;
    let applied = ordered.prepare_ordered_contraction(
        &mut fixture.cas,
        &proof,
        Some(&checked),
        &mut budget,
    )?;
    let follow = application(&downstream, &layouts[0], 3, 1, 5)?;
    let wire = fixture
        .cas
        .export_witness(downstream.witness(), &mut budget)?;
    let final_law =
        follow.prepare_ordered_contraction(&mut fixture.cas, &wire, Some(&applied), &mut budget)?;
    assert_eq!([bytes.len(), proof.len(), wire.len()], [1294, 1077, 1302]);
    assert_eq!(
        [
            size_of_val(&definitions),
            size_of_val(&checked),
            size_of_val(&law),
            size_of_val(&ordered),
            size_of::<crate::EntryTicket<crate::loan::GeneralLoanTicket>>()
        ],
        [1760, 32, 3120, 2744, 72]
    );
    let input = BindingSymbols::from_reading(Rc::new(fixture.cas), &x, &mut budget)?
        .with_reading_companions(&companions.iter().collect::<Vec<_>>(), &mut budget)?;
    let output = BindingSymbols::declare(&Descriptor::ratio(), [1, 1], [true, true], &mut budget)?;
    let (result, terms) =
        BindingSymbols::declare_product(&Descriptor::ratio(), [1, 1], &mut budget)?;
    let pin = original::<P>(&mut heap, &mut account, &input)?;
    let source = pin.ticket()?;
    let retained = heap.retain_general_pin(&pin, &mut account)?;
    let other = heap.retain_general_pin(&pin, &mut account)?;
    let historical = heap.retain_general_pin(&pin, &mut account)?;
    let start = account.usage();
    let (loan, declared) = reserve::<P>(&mut heap, &mut account, &output, &[], vec![pin])?;
    let first = adapter(&affine, &layouts, source, loan.ticket())?;
    let reading = checked.bind_affine(&first, &mut budget)?;
    let context = ArithmeticContext::new()?;
    let pi = constant::<P>(&context, &mut budget)?;
    let policy = AffineLowering {
        pi: &pi,
        exact: &nrz_bindings::LimitsOverride::default(),
        literals: nrz_scalar::LiteralLimits::default(),
    };
    let mut scratch = [None; 6];
    let mut loan = loan;
    if output_bytes > 34_068 {
        for index in 0..=4 {
            let injection = crate::loan::fault::Injection::after(index);
            let request = ContractionInputs {
                host_scope,
                channels: &[quantities(&input)?],
                destination: &declared,
                inventory: &[(1, 0)],
                scratch: &mut scratch,
                producer: None,
                argument: None,
            };
            let short = AffineLowering {
                pi: &pi,
                exact: policy.exact,
                literals: nrz_scalar::LiteralLimits::new(0, 0, 0),
            };
            let lowering = if index == 4 { &short } else { &policy };
            let ticket = loan.ticket();
            let ContractionAttempt::Repair(reason, returned) = loan.publish_contraction::<P>(
                &mut heap,
                &reading,
                request,
                Some(lowering),
                &context,
                &mut account,
            ) else {
                return Err("failed preparation published".into());
            };
            assert_eq!(returned.ticket(), ticket);
            if index == 4 {
                assert!(matches!(reason, crate::LoanError::UnsupportedContract));
            } else {
                assert!(matches!(
                    reason,
                    crate::LoanError::AllocationRefused
                        | crate::LoanError::Heap(crate::HeapError::Capacity)
                ));
            }
            drop(injection);
            loan = returned;
        }
    }
    let evidence = ContractionInputs {
        host_scope,
        channels: &[quantities(&input)?],
        destination: &declared,
        inventory: &[(1, 0)],
        scratch: &mut scratch,
        producer: None,
        argument: None,
    };
    let prefix = account.usage();
    let parent = match loan.publish_contraction::<P>(
        &mut heap,
        &reading,
        evidence,
        Some(&policy),
        &context,
        &mut account,
    ) {
        ContractionAttempt::Published(owner) => owner,
        ContractionAttempt::Repair(error, _) => return Err(error.into()),
    };
    let after = account.usage();
    let (work, staged) = if Format::of::<P>() == Format::Binary32 {
        (285, 124)
    } else {
        (343, 152)
    };
    if output_bytes == 34_068 {
        assert_eq!(prefix.work - start.work, 35);
    }
    assert_eq!(
        (after.work - prefix.work, parent.numerical_staging()),
        (work, staged)
    );
    assert_eq!(parent.publication_work(), work);
    assert_eq!(parent.error_scope(), scope);
    let (loan, dst) = reserve::<P>(&mut heap, &mut account, &output, &[], vec![other])?;
    let sibling = adapter(&affine, &layouts, source, loan.ticket())?;
    let parallel = checked.bind_affine(&sibling, &mut budget)?;
    let info = ContractionInputs {
        host_scope,
        channels: &[quantities(&input)?],
        destination: &dst,
        inventory: &[(1, 0)],
        scratch: &mut scratch,
        producer: None,
        argument: None,
    };
    let sibling = match loan.publish_contraction::<P>(
        &mut heap,
        &parallel,
        info,
        Some(&policy),
        &context,
        &mut account,
    ) {
        ContractionAttempt::Published(owner) => owner,
        ContractionAttempt::Repair(error, _) => return Err(error.into()),
    };
    let other = heap.retain_general_pin(sibling.tile().pin(), &mut account)?;
    let right = other.ticket()?;
    let left = heap.retain_general_pin(parent.tile().pin(), &mut account)?;
    let version = left.ticket()?;
    let start = account.usage();
    let (loan, symbols) =
        reserve::<P>(&mut heap, &mut account, &result, &terms, vec![left, other])?;
    let concrete = application(&product, &layouts[1], version, right, loan.ticket())?;
    let ordered = applied.bind_product(&concrete, &mut budget)?;
    let evidence = ContractionInputs {
        host_scope,
        channels: &[quantities(&output)?, quantities(&output)?],
        destination: &symbols,
        inventory: &[(2, 1), (2, 1)],
        scratch: &mut scratch,
        producer: Some(&parent),
        argument: Some(&sibling),
    };
    let prefix = account.usage();
    let tile = match loan.publish_contraction::<P>(
        &mut heap,
        &ordered,
        evidence,
        None,
        &context,
        &mut account,
    ) {
        ContractionAttempt::Published(owner) => owner,
        ContractionAttempt::Repair(error, _) => return Err(error.into()),
    };
    let after = account.usage();
    if output_bytes <= 34_068 {
        assert_eq!(prefix.work - start.work, 69);
    }
    assert_eq!(
        (after.work - prefix.work, tile.numerical_staging()),
        (201, 144)
    );
    assert_eq!(tile.publication_work(), 201);
    assert_eq!(tile.error_scope(), scope);
    let mut visits = [None; 4];
    assert_eq!(
        GeneralBundlePin::check_contraction_ancestry(
            &heap,
            &[(tile.tile().pin(), 4, 4)],
            &mut visits,
            &mut account
        )?,
        4
    );
    assert_eq!(visits[3], Some(source));
    let coefficient = heap.retain_general_pin(tile.tile().pin(), &mut account)?;
    let (last, targets) = reserve::<P>(
        &mut heap,
        &mut account,
        &result,
        &terms,
        vec![coefficient, historical],
    )?;
    let actual = application(
        &downstream,
        &layouts[0],
        tile.tile().pin().ticket()?,
        source,
        last.ticket(),
    )?;
    let active = final_law.bind_product(&actual, &mut budget)?;
    let roles = quantities(&result)?;
    let substitution = ContractionInputs {
        host_scope,
        channels: &[roles, quantities(&input)?],
        destination: &targets,
        inventory: &[(4, 4), (1, 0)],
        scratch: &mut scratch,
        producer: Some(&parent),
        argument: None,
    };
    let ContractionAttempt::Repair(crate::LoanError::TargetMismatch, last) = last
        .publish_contraction::<P>(
            &mut heap,
            &active,
            substitution,
            None,
            &context,
            &mut account,
        )
    else {
        return Err("substituted producer".into());
    };
    let spare = heap.retain_general_pin(tile.tile().pin(), &mut account)?;

    let info = ContractionInputs {
        host_scope: NumericalErrorScope::HostInput,
        channels: &[roles, quantities(&input)?],
        destination: &targets,
        inventory: &[(4, 4), (1, 0)],
        scratch: &mut scratch,
        producer: Some(&tile),
        argument: None,
    };
    let budget_used = account.usage().work;
    let allowance = if host_scope == NumericalErrorScope::HostInput {
        205
    } else {
        204
    };
    let remaining = account.limits().work - budget_used;
    if limited {
        account
            .ledger
            .work(remaining - allowance, crate::loan::AT)?;
    }
    if limited && host_scope == NumericalErrorScope::LocalOperation {
        let before = account.usage().work;
        let ContractionAttempt::Repair(crate::LoanError::Budget(_), rejected) =
            last.publish_contraction::<P>(&mut heap, &active, info, None, &context, &mut account)
        else {
            return Err("Work one below returned result".into());
        };
        let spent = account.usage().work - before;
        assert!(matches!(
            heap.cancel_general_loan(rejected, &mut account),
            crate::GeneralCancelOutcome::Cancelled(_)
        ));
        assert_eq!(spent, 183);
        return Ok(());
    }
    let before = account.usage().work;
    let finished =
        match last.publish_contraction::<P>(&mut heap, &active, info, None, &context, &mut account)
        {
            ContractionAttempt::Published(owner) => owner,
            ContractionAttempt::Repair(error, _) => return Err(error.into()),
        };
    assert_eq!(account.usage().work - before, 205);
    assert_eq!(finished.error_scope(), scope);
    if limited {
        return Ok(());
    }
    if host_scope == NumericalErrorScope::LocalOperation {
        let outside = heap.retain_general_pin(parent.tile().pin(), &mut account)?;
        drop((spare, retained, finished, tile, parent, sibling));
        for _ in 0..8 {
            assert!(matches!(
                heap.residence(&mut account, 100_000)?,
                crate::Residence::Pending { .. }
            ));
        }
        assert_eq!(outside.ticket()?, version);
        assert!(
            outside
                .historical_reader(&mut account)?
                .contains(0, 0, &mut account)?
        );
        drop(outside);
        for _ in 0..8 {
            if matches!(
                heap.residence(&mut account, 100_000)?,
                crate::Residence::Empty { .. }
            ) {
                let renewed = original::<P>(&mut heap, &mut account, &input)?;
                let current = renewed.ticket()?;
                assert_eq!(current.identity.root.slot, source.identity.root.slot);
                assert_ne!(
                    current.identity.root.generation,
                    source.identity.root.generation
                );
                let (attempt, targets) =
                    reserve::<P>(&mut heap, &mut account, &output, &[], vec![renewed])?;
                let prior = adapter(&affine, &layouts, source, attempt.ticket())?;
                let stale = checked.bind_affine(&prior, &mut budget)?;
                let request = ContractionInputs {
                    host_scope,
                    channels: &[quantities(&input)?],
                    destination: &targets,
                    inventory: &[(1, 0)],
                    scratch: &mut scratch,
                    producer: None,
                    argument: None,
                };
                let ContractionAttempt::Repair(_, loan) = attempt.publish_contraction::<P>(
                    &mut heap,
                    &stale,
                    request,
                    Some(&policy),
                    &context,
                    &mut account,
                ) else {
                    return Err("retired generation accepted".into());
                };
                assert!(matches!(
                    heap.cancel_general_loan(loan, &mut account),
                    crate::GeneralCancelOutcome::Cancelled(_)
                ));
                return Ok(());
            }
        }
        return Err("unreleased computed coefficient".into());
    }
    if output_bytes <= 34_068 {
        let (pending, _) = reserve::<P>(
            &mut heap,
            &mut account,
            &result,
            &terms,
            vec![spare, retained],
        )?;
        assert!(matches!(
            heap.cancel_general_loan(pending, &mut account),
            crate::GeneralCancelOutcome::Cancelled(_)
        ));
        return Ok(());
    }
    let replacement = original::<P>(&mut heap, &mut account, &input)?;
    assert_ne!(replacement.ticket()?, source);
    let heap_pin = heap.retain_general_pin(tile.tile().pin(), &mut account)?;
    let (attempt, targets) = reserve::<P>(
        &mut heap,
        &mut account,
        &result,
        &terms,
        vec![heap_pin, replacement],
    )?;
    let replacement_claim = application(
        &downstream,
        &layouts[0],
        tile.tile().pin().ticket()?,
        source,
        attempt.ticket(),
    )?;
    let old = final_law.bind_product(&replacement_claim, &mut budget)?;
    let inputs = ContractionInputs {
        host_scope,
        channels: &[roles, quantities(&input)?],
        destination: &targets,
        inventory: &[(4, 4), (1, 0)],
        scratch: &mut scratch,
        producer: Some(&tile),
        argument: None,
    };
    let ContractionAttempt::Repair(_, returned) =
        attempt.publish_contraction::<P>(&mut heap, &old, inputs, None, &context, &mut account)
    else {
        return Err("new input accepted under historical ticket".into());
    };
    assert!(matches!(
        heap.cancel_general_loan(returned, &mut account),
        crate::GeneralCancelOutcome::Cancelled(_)
    ));
    let (fresh, rebound) = reserve::<P>(
        &mut heap,
        &mut account,
        &result,
        &terms,
        vec![spare, retained],
    )?;
    let claim = application(
        &downstream,
        &layouts[0],
        tile.tile().pin().ticket()?,
        source,
        fresh.ticket(),
    )?;
    let checked = final_law.bind_product(&claim, &mut budget)?;
    let retry = ContractionInputs {
        host_scope,
        channels: &[roles, quantities(&input)?],
        destination: &rebound,
        inventory: &[(4, 4), (1, 0)],
        scratch: &mut scratch,
        producer: Some(&tile),
        argument: None,
    };
    let slot = source.identity.root.slot;
    let group = heap.loans.groups[slot]
        .as_mut()
        .and_then(|owner| owner.general_mut())
        .ok_or("lost root")?;
    group.identity.root.generation += 1;
    let before = account.usage().work;
    let ContractionAttempt::Repair(crate::LoanError::StaleOccupation, back) =
        fresh.publish_contraction::<P>(&mut heap, &checked, retry, None, &context, &mut account)
    else {
        return Err("retired original accepted".into());
    };
    assert_eq!(account.usage().work - before, 12);
    assert!(matches!(
        heap.cancel_general_loan(back, &mut account),
        crate::GeneralCancelOutcome::Cancelled(_)
    ));
    let reader = finished.tile().pin().historical_reader(&mut account)?;
    for role in 0..6 {
        assert!(reader.contains(role, 0, &mut account)?);
    }
    if Format::of::<P>() == Format::Binary32 {
        assert_eq!(reader.read_f32(0, 0, 0, &mut account)?, 8.0);
    } else {
        assert_eq!(reader.read_f64(0, 0, 0, &mut account)?, 8.0);
    }
    Ok(())
}

/// Original shared constant owner for qualified lowering.
fn constant<P: Scalar + 'static>(
    context: &ArithmeticContext,
    budget: &mut Budget,
) -> TestResult<crate::PiConstant<P>> {
    let (tolerance, work, steps, staged_bytes, output_bytes) = match P::PRECISION {
        nrz_scalar::Precision::F32 => ("0.0000003", 668, 5, 240, 64),
        nrz_scalar::Precision::F64 => ("0.0000000000000005", 2054, 11, 256, 80),
    };
    Ok(crate::PiConstant::new(
        nrz_scalar::Finite::new(P::parse_nearest(tolerance).ok_or("tolerance")?)?,
        nrz_scalar::PiLimits {
            work,
            steps,
            staged_bytes,
            output_bytes,
        },
        context,
        budget,
    )?)
}
/// Exact small integer images shared by both storage formats.
fn whole(value: i64, budget: &mut Budget) -> TestResult<nrz_bindings::readings::algebra::Rational> {
    Ok(nrz_bindings::readings::algebra::Rational::from_ratio(
        value, 1, budget,
    )?)
}

/// A full block preserves the declared column order.
fn block(rows: u32, columns: u32) -> SelectionSpec {
    SelectionSpec::Block {
        row: 0,
        column: 0,
        rows,
        columns,
    }
}

/// Independent affine and product declarations in one frozen authority.
struct Rectangles {
    /// Physical inputs followed by the physical destination impostor.
    inputs: Vec<PhysicalReading>,
    /// Bound radii.
    companions: Vec<Vec<CompanionReading>>,
    /// Authoritative exact owner.
    cas: nrz_bindings::readings::algebra::Cas,
    /// Original proof and exported equation.
    affine: AffineOperation,
    /// Exact host application.
    product: OperatorApplication,
    /// Original adapters in input, output and argument order.
    layouts: [Representation; 3],
    /// Checked coefficients and translation.
    map: AffineMap,
    /// Original proof streams.
    proofs: [Vec<u8>; 2],
}

/// Construct independent witnesses before freezing symbol ownership.
#[expect(
    clippy::too_many_lines,
    reason = "a single CAS context must issue both rectangular operations before freezing the common graph"
)]
fn rectangular_graph() -> TestResult<Rectangles> {
    let mut budget = ledger()?;
    let mut fixture = Fixture::new(&[
        ("base", matrix(3, 1)),
        ("x", matrix(3, 1)),
        ("y", matrix(2, 1)),
        ("image", matrix(2, 1)),
        ("op", matrix(2, 3)),
        ("left", matrix(2, 3)),
        ("permuted", matrix(6, 1)),
        ("data", matrix(3, 2)),
        ("right", matrix(3, 2)),
        ("xrep", matrix(3, 1)),
        ("yrep", matrix(2, 1)),
        ("rrep", matrix(3, 2)),
        ("axis", Sort::Value(AtomicSort::Integer)),
        ("xt", matrix(3, 1)),
        ("xe", matrix(3, 1)),
        ("xp", matrix(3, 1)),
        ("xq", matrix(3, 1)),
        ("yt", matrix(2, 1)),
        ("ye", matrix(2, 1)),
        ("yp", matrix(2, 1)),
        ("yq", matrix(2, 1)),
        ("lt", matrix(6, 1)),
        ("le", matrix(6, 1)),
        ("lp", matrix(6, 1)),
        ("lq", matrix(6, 1)),
        ("st", matrix(6, 1)),
        ("se", matrix(6, 1)),
        ("sp", matrix(6, 1)),
        ("sq", matrix(6, 1)),
        ("rt", matrix(6, 1)),
        ("re", matrix(6, 1)),
        ("rp", matrix(6, 1)),
        ("rq", matrix(6, 1)),
    ])?;
    let descriptor = Descriptor::new(Kind::Ratio, Measure::coherent(), Role::Difference)?;
    let meaning = EntryMeaning::new(
        descriptor.clone(),
        ReferenceDefinition::unit("ratio", &descriptor)?,
        None,
        &mut budget,
    )?;
    let mut family = |name, n| -> TestResult<CoordinateFamily> {
        Ok(CoordinateFamily::new(
            &fixture.cas,
            &fixture.context,
            &fixture.symbol(name)?,
            vec![meaning.clone(); n],
            &mut budget,
        )?)
    };
    let base = family("base", 3)?;
    let operator = family("op", 6)?;
    let data = family("data", 6)?;
    let numbers = [1, -2, 0, 3, 0, 4, 5, -6]
        .into_iter()
        .map(|n| whole(n, &mut budget))
        .collect::<TestResult<Vec<_>>>()?;
    let map = AffineMap::new(
        3,
        2,
        numbers[..6].to_vec(),
        numbers[6..].to_vec(),
        &mut budget,
    )?;
    let x = fixture.define(
        &base,
        "x",
        SelectionSpec::Column(0),
        AffineMap::identity(3, &mut budget)?,
        vec![meaning.clone(); 3],
    )?;
    let symbol = fixture.symbol("image")?;
    let image = base.expand(
        &mut fixture.cas,
        &symbol,
        &map,
        vec![meaning.clone(); 2],
        &mut budget,
    )?;
    let y = fixture.define(
        &image,
        "y",
        SelectionSpec::Column(0),
        AffineMap::identity(2, &mut budget)?,
        vec![meaning.clone(); 2],
    )?;
    let left = fixture.define(
        &operator,
        "left",
        block(2, 3),
        AffineMap::identity(6, &mut budget)?,
        vec![meaning.clone(); 6],
    )?;
    let order = SelectionSpec::Entries {
        entries: [1, 0, 2, 3, 4, 5]
            .map(|i| EntryIndex {
                row: i % 2,
                column: i / 2,
            })
            .to_vec(),
        order: EntryOrder::Given,
    };
    let permuted = fixture.define(
        &operator,
        "permuted",
        order,
        AffineMap::identity(6, &mut budget)?,
        vec![meaning.clone(); 6],
    )?;
    let right = fixture.define(
        &data,
        "right",
        block(3, 2),
        AffineMap::identity(6, &mut budget)?,
        vec![meaning.clone(); 6],
    )?;
    let affine = AffineOperation::prove(&mut fixture.cas, &x, &y, map.clone(), &mut budget)?;
    let product = rectangular_product(&mut fixture, &right, &meaning)?;
    let mut layout = |reading: &PhysicalReading, name, count| -> TestResult<Representation> {
        let symbol = fixture.symbol(name)?;
        Ok(Representation::prove(
            &mut fixture.cas,
            reading,
            RepresentationDefinition::Defined {
                symbol,
                expansion: AffineMap::identity(count, &mut budget)?,
            },
            &mut budget,
        )?)
    };
    let layouts = [
        layout(&x, "xrep", 3)?,
        layout(&y, "yrep", 2)?,
        layout(&right, "rrep", 6)?,
    ];
    let proofs = [
        fixture.cas.export_witness(affine.witness(), &mut budget)?,
        fixture.cas.export_witness(product.witness(), &mut budget)?,
    ];
    let readings = [x, y, left, permuted, right];
    let mut companions = Vec::new();
    for (reading, names) in readings.iter().zip([
        ["xt", "xe", "xp", "xq"],
        ["yt", "ye", "yp", "yq"],
        ["lt", "le", "lp", "lq"],
        ["st", "se", "sp", "sq"],
        ["rt", "re", "rp", "rq"],
    ]) {
        let mut pair = Vec::new();
        for (index, kind) in [
            CompanionKind::DeterministicBound,
            CompanionKind::NumericalError,
        ]
        .into_iter()
        .enumerate()
        {
            let parameters = CompanionParameters::new(
                &fixture.cas,
                &fixture.context,
                &fixture.symbol(names[index])?,
                CompanionReadingKind::Radius(kind),
                std::slice::from_ref(reading),
                &mut budget,
            )?;
            let symbol = fixture.symbol(names[index + 2])?;
            pair.push(CompanionReading::define(
                &mut fixture.cas,
                &symbol,
                &parameters,
                std::slice::from_ref(reading),
                &mut budget,
            )?);
        }
        companions.push(pair);
    }
    Ok(Rectangles {
        inputs: readings.into_iter().collect(),
        companions,
        cas: fixture.cas,
        affine,
        product,
        layouts,
        map,
        proofs,
    })
}

/// The two inner axes use identical ordered coordinates.
fn rectangular_product(
    fixture: &mut Fixture,
    right: &PhysicalReading,
    meaning: &EntryMeaning,
) -> TestResult<OperatorApplication> {
    let mut budget = ledger()?;
    let index = fixture.symbol("axis")?;
    let mut axis = |count| {
        ReadingAxis::new(
            &fixture.cas,
            &fixture.context,
            &index,
            (0..count).collect(),
            vec![count],
            &mut budget,
        )
    };
    let pair = axis(2)?;
    let triple = axis(3)?;
    let shape = ReadingShape::new(
        right,
        [triple.clone(), pair.clone()],
        &[block(3, 2)],
        &mut budget,
    )?;
    let operator = LinearOperator::declare(
        &fixture.cas,
        &fixture.context,
        &fixture.symbol("op")?,
        [pair, triple],
        vec![meaning.clone(); 3],
        vec![meaning.clone(); 2],
        &mut budget,
    )?;
    Ok(OperatorApplication::define(
        &mut fixture.cas,
        &operator,
        &shape,
        &mut budget,
    )?)
}

/// Retain physical indices independently of logical adapter order.
fn tickets<T: Copy>(region: T, count: u32, swap: bool) -> Vec<EntryTicket<T>> {
    let mut list = (0..count)
        .map(|index| EntryTicket {
            region,
            index: u64::from(index),
        })
        .collect::<Vec<_>>();
    if swap {
        list.swap(0, 1);
    }
    list
}

/// Publish a dense host image with exact zero radius channels.
fn host_image<P: Scalar + 'static>(
    heap: &mut Heap,
    account: &mut ExecutionAccount,
    symbols: &BindingSymbols,
    values: &[i16],
) -> TestResult<GeneralBundlePin> {
    let (mut owner, _) = reserve::<P>(heap, account, symbols, &[], vec![])?;
    let rows = usize::try_from(symbols.value().shape()[0])?;
    for (index, &value) in values.iter().enumerate() {
        for role in 0..3 {
            let point = if role == 0 { value } else { 0 };
            if Format::of::<P>() == Format::Binary32 {
                owner.write_f32(role, index % rows, index / rows, f32::from(point), account)?;
            } else {
                owner.write_f64(role, index % rows, index / rows, f64::from(point), account)?;
            }
        }
    }
    match heap.handback_general_loan(owner, account) {
        crate::GeneralHandbackOutcome::Published(tile) => Ok(tile.into_pin()),
        crate::GeneralHandbackOutcome::Repair(error, _) => Err(error.into()),
    }
}

/// Check column-major destinations through historical authority.
fn image<P: Scalar + 'static>(
    pin: &GeneralBundlePin,
    expected: &[i16],
    account: &mut ExecutionAccount,
) -> TestResult {
    let reader = pin.historical_reader(account)?;
    for (index, &value) in expected.iter().enumerate() {
        let actual = if Format::of::<P>() == Format::Binary32 {
            f64::from(reader.read_f32(0, index % 2, index / 2, account)?)
        } else {
            reader.read_f64(0, index % 2, index / 2, account)?
        };
        assert_eq!(actual, f64::from(value));
    }
    Ok(())
}

/// Replay the rectangular projection across the public handback.
fn rectangular_affine<P: Scalar + 'static>(swap: bool, reading_target: bool) -> TestResult {
    let mut heap = Heap::new(HeapLimits::default())?;
    let mut budget = ledger()?;
    let mut account = ExecutionAccount::new(ledger()?)?;
    let mut case = rectangular_graph().map_err(|error| format!("rectangular proof: {error}"))?;
    let dummy = make_affine(&case.layouts, &case.affine, 1, 2, swap)?;
    let definitions = [1, -2, 0, 3, 0, 4, 5, -6]
        .into_iter()
        .map(|value| -> TestResult<_> {
            Ok(crate::ExactCoefficient::new(
                &Descriptor::ratio(),
                &nrz_bindings::Conversion {
                    scale: whole(value, &mut budget)?.into(),
                    shift: whole(0, &mut budget)?.into(),
                },
            )?)
        })
        .collect::<TestResult<Vec<_>>>()?;
    let checked = dummy.prepare_fixed_affine(
        &mut case.cas,
        case.map.clone(),
        &definitions,
        &case.proofs[0],
        &mut budget,
    )?;
    let cas = Rc::new(case.cas);
    let input = qualified(&cas, &case.inputs[0], &case.companions[0])?;
    let pin = host_image::<P>(&mut heap, &mut account, &input, &[2, 1, -1])?;
    let dest = if reading_target {
        qualified(&cas, &case.inputs[1], &case.companions[1])?
    } else {
        BindingSymbols::declare(&Descriptor::ratio(), [2, 1], [true, true], &mut budget)?
    };
    let from = pin.ticket()?;
    let (loan, declared) = reserve::<P>(&mut heap, &mut account, &dest, &[], vec![pin])?;
    let actual = make_affine(&case.layouts, &case.affine, from, loan.ticket(), swap)?;
    let proof = checked.bind_affine(&actual, &mut budget)?;
    let context = ArithmeticContext::new()?;
    let pi = constant::<P>(&context, &mut budget)?;
    let lowering = AffineLowering {
        pi: &pi,
        exact: &nrz_bindings::LimitsOverride::default(),
        literals: nrz_scalar::LiteralLimits::default(),
    };
    let request = ContractionInputs {
        host_scope: crate::loan::NumericalErrorScope::HostInput,
        channels: &[quantities(&input)?],
        destination: &declared,
        inventory: &[(1, 0)],
        scratch: &mut [None; 1],
        producer: None,
        argument: None,
    };
    match loan.publish_contraction::<P>(
        &mut heap,
        &proof,
        request,
        Some(&lowering),
        &context,
        &mut account,
    ) {
        ContractionAttempt::Published(owner) if !swap && !reading_target => {
            image::<P>(owner.tile().pin(), &[5, -4], &mut account)
        }
        ContractionAttempt::Repair(crate::LoanError::TargetMismatch, loan)
            if swap || reading_target =>
        {
            assert!(matches!(
                heap.cancel_general_loan(loan, &mut account),
                crate::GeneralCancelOutcome::Cancelled(_)
            ));
            Ok(())
        }
        ContractionAttempt::Repair(error, _) => Err(error.into()),
        ContractionAttempt::Published(_) => Err("affine substitution published".into()),
    }
}

/// Freeze the original radius expressions together with their physical reading.
fn qualified(
    cas: &Rc<nrz_bindings::readings::algebra::Cas>,
    reading: &PhysicalReading,
    pair: &[CompanionReading],
) -> TestResult<BindingSymbols> {
    let mut budget = ledger()?;
    Ok(
        BindingSymbols::from_reading(cas.clone(), reading, &mut budget)?
            .with_reading_companions(&[&pair[0], &pair[1]], &mut budget)?,
    )
}

/// A shape-correct adapter may still misidentify logical host positions.
fn make_affine<T: Copy + Eq>(
    layouts: &[Representation; 3],
    operation: &AffineOperation,
    from: T,
    to: T,
    swap: bool,
) -> TestResult<AffineAdapter<T>> {
    let mut budget = ledger()?;
    let input = ReadingAdapter::new(layouts[0].clone(), tickets(from, 3, swap), &mut budget)?;
    let output = ReadingAdapter::new(layouts[1].clone(), tickets(to, 2, false), &mut budget)?;
    Ok(AffineAdapter::new(
        operation.clone(),
        input,
        output,
        &mut budget,
    )?)
}

/// Bind the declared coefficient order independently of the original right reading.
fn make_product<T: Copy + Eq>(
    layout: &Representation,
    operation: &OperatorApplication,
    regions: [T; 3],
    swap: usize,
) -> TestResult<OperatorAdapter<T>> {
    let mut budget = ledger()?;
    let [left, right, out] = regions;
    let input = ReadingAdapter::new(layout.clone(), tickets(right, 6, swap == 2), &mut budget)?;
    Ok(OperatorAdapter::new(
        operation.clone(),
        tickets(left, 6, swap == 1),
        input,
        tickets(out, 4, false),
        &mut budget,
    )?)
}

/// Column-major coefficients and arguments have unrelated physical identities.
fn rectangular_product_image<P: Scalar + 'static>(swap: usize) -> TestResult {
    let mut case = rectangular_graph().map_err(|error| format!("rectangular proof: {error}"))?;
    let mut heap = Heap::new(HeapLimits::default())?;
    let mut budget = ledger()?;
    let mut account = ExecutionAccount::new(ledger()?)?;
    let dummy = make_product(&case.layouts[2], &case.product, [1, 2, 3], swap)?;
    let checked =
        dummy.prepare_ordered_contraction(&mut case.cas, &case.proofs[1], None, &mut budget)?;
    let cas = Rc::new(case.cas);
    let which = if swap == 3 { 3 } else { 2 };
    let left = qualified(&cas, &case.inputs[which], &case.companions[which])?;
    let right = qualified(&cas, &case.inputs[4], &case.companions[4])?;
    let a = host_image::<P>(&mut heap, &mut account, &left, &[1, 4, 2, 5, 3, 6])?;
    let b = host_image::<P>(&mut heap, &mut account, &right, &[7, 9, 11, 8, 10, 12])?;
    let (output, terms) =
        BindingSymbols::declare_product(&Descriptor::ratio(), [2, 2], &mut budget)?;
    let regions = [a.ticket()?, b.ticket()?];
    let (loan, declared) = reserve::<P>(&mut heap, &mut account, &output, &terms, vec![a, b])?;
    let actual = make_product(
        &case.layouts[2],
        &case.product,
        [regions[0], regions[1], loan.ticket()],
        swap,
    )?;
    let proof = checked.bind_product(&actual, &mut budget)?;
    let context = ArithmeticContext::new()?;
    let request = ContractionInputs {
        host_scope: crate::loan::NumericalErrorScope::HostInput,
        channels: &[quantities(&left)?, quantities(&right)?],
        destination: &declared,
        inventory: &[(1, 0), (1, 0)],
        scratch: &mut [None; 2],
        producer: None,
        argument: None,
    };
    match loan.publish_contraction::<P>(&mut heap, &proof, request, None, &context, &mut account) {
        ContractionAttempt::Published(owner) if swap == 0 => {
            image::<P>(owner.tile().pin(), &[58, 139, 64, 154], &mut account)
        }
        ContractionAttempt::Repair(crate::LoanError::TargetMismatch, loan) if swap != 0 => {
            assert!(matches!(
                heap.cancel_general_loan(loan, &mut account),
                crate::GeneralCancelOutcome::Cancelled(_)
            ));
            Ok(())
        }
        ContractionAttempt::Repair(error, _) => Err(error.into()),
        ContractionAttempt::Published(_) => Err("operator substitution published".into()),
    }
}

/// Each mutation reaches the same public numerical authority boundary.
fn rectangles<P: Scalar + 'static>() -> TestResult {
    for (swap, reading) in [(false, false), (true, false), (false, true)] {
        rectangular_affine::<P>(swap, reading)
            .map_err(|error| format!("affine {swap}/{reading}: {error}"))?;
    }
    for swap in 0..4 {
        rectangular_product_image::<P>(swap).map_err(|error| format!("product {swap}: {error}"))?;
    }
    Ok(())
}

/// Exhaust the exact ledger at the native coefficient conversion boundary.
fn lowering_work<P: Scalar + 'static>() -> TestResult {
    let context = ArithmeticContext::new()?;
    let pi = constant::<P>(&context, &mut ledger()?)?;
    let definition = crate::ExactCoefficient::unit(&Descriptor::ratio())?;
    let mut budget = Budget::new(Limits {
        work: 0,
        ..Limits::default()
    })?;
    let result = crate::kernels::lowering::checked_definition(
        &definition,
        &pi,
        &nrz_bindings::LimitsOverride::default(),
        nrz_scalar::LiteralLimits::default(),
        &context,
        &mut budget,
    )
    .map_err(super::super::seal::lowering_error);
    assert!(matches!(result, Err(crate::LoanError::Budget(_))));
    Ok(())
}
