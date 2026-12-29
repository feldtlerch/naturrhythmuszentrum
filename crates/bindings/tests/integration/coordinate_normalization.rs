// SPDX-License-Identifier: AGPL-3.0-only
//! Fixed mixed references, affine origins and exact angle cancellation through checked CAS maps.

use crate::testing::normalization::{check, constant, entries, frame};
use crate::testing::readings::{Fixture, TestResult, ledger};
use nrz_bindings::readings::{CoordinateDirection, CoordinateNormalization, EntryMeaning};
use nrz_bindings::{
    Descriptor, ExponentPolicy, Measure, OriginDefinition, ReferenceDefinition, Registry, Role,
    Scale,
};

/// The LC references retain checked inverses and independently specified per-entry rational maps.
/// ´test:integration:mixed-coordinate-images-retain-reference-inverse´
#[test]
fn mixed_coordinate_images_retain_reference_inverse() -> TestResult {
    let (mut case, coordinates) = frame()?;
    assert!(coordinates.inverse().witness().is_discharged());
    assert!(coordinates.inverse().nonsingularity().is_discharged());
    let normalization = coordinates.image(
        &mut case.cas,
        CoordinateDirection::Normalize,
        &mut ledger()?,
    )?;
    check(
        &normalization.export(&mut ledger()?)?,
        &["1/5", "0", "0", "10"],
        &["0", "0"],
    )?;
    let restoration =
        coordinates.image(&mut case.cas, CoordinateDirection::Restore, &mut ledger()?)?;
    check(
        &restoration.export(&mut ledger()?)?,
        &["5", "0", "0", "1/10"],
        &["0", "0"],
    )?;
    assert_ne!(normalization.reuse_key(), restoration.reuse_key());
    assert!(normalization.source().is_none());
    coordinates.check_entries(
        normalization.target().ok_or("target")?.entries(),
        &mut ledger()?,
    )?;
    let composed = case.cas.compose_reading_maps(
        coordinates.restoration(),
        coordinates.inverse().map(),
        &mut ledger()?,
    )?;
    let oracle = case.cas.constant_reading_map(
        &case.context,
        (2, 2),
        &[
            constant("1")?,
            constant("0")?,
            constant("0")?,
            constant("1")?,
        ],
        &[constant("0")?, constant("0")?],
        &mut ledger()?,
    )?;
    case.cas.prove_reading_equality(
        &case.context,
        composed.expression(),
        oracle.expression(),
        &mut ledger()?,
    )?;
    Ok(())
}

/// Point origins are retained in center maps while the positive reference alone scales differences.
/// ´test:integration:coordinate-images-retain-point-origin´
#[test]
fn coordinate_images_retain_point_origin() -> TestResult {
    let mut case = Fixture::new(&[])?;
    let quantity = Descriptor::new(
        nrz_bindings::Kind::Named(
            "temperature".into(),
            Box::new(nrz_bindings::Dimension::integers([0, 0, 0, 0, 1, 0, 0])?),
        ),
        Measure::coherent(),
        Role::Point,
    )?;
    let origin_descriptor = Descriptor::new(
        quantity.kind().clone(),
        Measure::new(
            "origin",
            Scale::Exact(nrz_cas::Rational::one()),
            nrz_cas::Rational::parse("27315/100", &mut ledger()?)?,
        )?,
        Role::Point,
    )?;
    let reference = ReferenceDefinition::new(
        "temperature-reference",
        &quantity.difference(),
        Scale::Expression(constant("10")?),
    )?;
    let origin = OriginDefinition::new("freezing", &origin_descriptor)?;
    let entry = EntryMeaning::new(quantity, reference, Some(origin), &mut ledger()?)?;
    let coordinates =
        CoordinateNormalization::new(&mut case.cas, &case.context, &[entry], &mut ledger()?)?;
    let normalize = coordinates.image(
        &mut case.cas,
        CoordinateDirection::Normalize,
        &mut ledger()?,
    )?;
    check(
        &normalize.export(&mut ledger()?)?,
        &["1/10"],
        &["-5463/200"],
    )?;
    let restore = coordinates.image(&mut case.cas, CoordinateDirection::Restore, &mut ledger()?)?;
    check(&restore.export(&mut ledger()?)?, &["10"], &["5463/20"])?;
    let original = coordinates.entries().first().ok_or("point")?;
    let changed = EntryMeaning::new(
        original.descriptor().clone(),
        original.reference().clone(),
        Some(OriginDefinition::new("freezing", &origin_descriptor)?),
        &mut ledger()?,
    )?;
    assert!(matches!(
        coordinates.check_entries(&[changed], &mut ledger()?),
        Err(nrz_bindings::readings::ReadingError::Origin)
    ));
    let difference = EntryMeaning::new(
        original.descriptor().difference(),
        original.reference().clone(),
        None,
        &mut ledger()?,
    )?;
    assert!(matches!(
        coordinates.check_entries(&[difference], &mut ledger()?),
        Err(nrz_bindings::readings::ReadingError::Role)
    ));
    Ok(())
}

/// Exact angle scales cancel before export, and remaining pi coefficients refuse by name.
/// ´test:integration:coordinate-degree-turn-cancellation-stays-exact´
#[test]
fn coordinate_degree_turn_cancellation_stays_exact() -> TestResult {
    let mut case = Fixture::new(&[])?;
    let registry = Registry::with_angle_frequency(ExponentPolicy::Rational)?;
    let mut frames = Vec::new();
    for name in ["degree", "turn"] {
        let quantity = registry.measure(name).ok_or("angle measure")?;
        let reference = ReferenceDefinition::unit(name, quantity)?;
        let entry = EntryMeaning::new(quantity.coherent(), reference, None, &mut ledger()?)?;
        frames.push(CoordinateNormalization::new(
            &mut case.cas,
            &case.context,
            &[entry],
            &mut ledger()?,
        )?);
    }
    let source = frames.first().ok_or("degree")?;
    let target = frames.get(1).ok_or("turn")?;
    let conversion = source.conversion_to(&mut case.cas, target, &mut ledger()?)?;
    check(&conversion.export(&mut ledger()?)?, &["1/360"], &["0"])?;
    let restoration = source.image(&mut case.cas, CoordinateDirection::Restore, &mut ledger()?)?;
    assert!(matches!(
        restoration.export(&mut ledger()?),
        Err(nrz_bindings::readings::ReadingError::Units(
            nrz_bindings::UnitError::UnsupportedExactConstantExport
        ))
    ));
    assert!(restoration.scales()[0].as_rational().is_none());
    Ok(())
}

/// Portable mathematical keys do not replace independent physical reference identities.
/// ´test:integration:coordinate-reuse-keeps-physical-definition-identity´
#[test]
fn coordinate_reuse_keeps_physical_definition_identity() -> TestResult {
    let (mut first, original) = frame()?;
    let (mut second, independent) = frame()?;
    assert_eq!(
        original.reuse_key(&mut first.cas, &mut ledger()?)?,
        independent.reuse_key(&mut second.cas, &mut ledger()?)?
    );
    assert!(matches!(
        original.check_entries(independent.entries(), &mut ledger()?),
        Err(nrz_bindings::readings::ReadingError::Reference)
    ));
    original.check_entries(original.entries(), &mut ledger()?)?;
    let mut changed = entries()?;
    changed.reverse();
    assert!(original.check_entries(&changed, &mut ledger()?).is_err());
    Ok(())
}

/// The zero-coordinate identity keeps empty maps without traversing a nonexistent physical axis.
/// ´test:integration:coordinate-empty-frame-is-exact´
#[test]
fn coordinate_empty_frame_is_exact() -> TestResult {
    let mut case = Fixture::new(&[])?;
    let coordinates =
        CoordinateNormalization::new(&mut case.cas, &case.context, &[], &mut ledger()?)?;
    let image = coordinates.image(
        &mut case.cas,
        CoordinateDirection::Normalize,
        &mut ledger()?,
    )?;
    let map = image.export(&mut ledger()?)?;
    assert_eq!(map.inputs(), 0);
    assert_eq!(map.outputs(), 0);
    assert_eq!(map.coefficients(), [] as [nrz_cas::Rational; 0]);
    assert_eq!(map.offsets(), [] as [nrz_cas::Rational; 0]);
    Ok(())
}

/// Restored component declarations retain their original reading and require checked publication.
/// ´test:integration:restored-reading-symbols-retain-original-projection´
#[test]
fn restored_reading_symbols_retain_original_projection() -> TestResult {
    use crate::testing::readings::state_case;
    use nrz_bindings::{AdmissionError, BindingSymbols};
    use std::rc::Rc;
    for index in [0, 1] {
        let case = state_case(index)?;
        let graph = Rc::new(case.fixture.cas);
        let selected = BindingSymbols::restored_reading(
            Rc::clone(&graph),
            &case.whole,
            &case.component,
            &[usize::try_from(index)?],
            &mut ledger()?,
        )?;
        assert_eq!(
            selected
                .value()
                .source()
                .and_then(nrz_bindings::QuantitySymbol::reading),
            Some(&case.component)
        );
        assert_eq!(
            selected.value().descriptor(),
            case.component.entries()[0].descriptor()
        );
        assert_eq!(
            selected.bound().ok_or("total")?.target(),
            Some(selected.value().node())
        );
        assert_eq!(
            selected.error().ok_or("error")?.target(),
            Some(selected.value().node())
        );
        assert!(matches!(
            selected.check_import(),
            Err(AdmissionError::ResultMismatch)
        ));
        assert!(
            BindingSymbols::restored_reading(
                Rc::clone(&graph),
                &case.whole,
                &case.component,
                &[usize::try_from(1 - index)?],
                &mut ledger()?
            )
            .is_err()
        );
        assert!(
            BindingSymbols::restored_reading(
                Rc::clone(&graph),
                &case.whole,
                &case.whole,
                &[0, 1],
                &mut ledger()?
            )
            .is_err()
        );
        assert!(
            BindingSymbols::restored_reading(
                graph,
                &case.whole,
                &case.component,
                &[],
                &mut ledger()?
            )
            .is_err()
        );
    }
    Ok(())
}

/// Identical dimensions and equal source values cannot replace the original exact family or references.
/// ´test:integration:restored-reading-symbols-refuse-substituted-family´
#[test]
fn restored_reading_symbols_refuse_substituted_family() -> TestResult {
    use crate::testing::readings::state_case;
    use nrz_bindings::BindingSymbols;
    use std::rc::Rc;
    let original = state_case(0)?;
    let other = state_case(0)?;
    let graph = Rc::new(original.fixture.cas);
    assert!(
        BindingSymbols::restored_reading(
            graph,
            &original.whole,
            &other.component,
            &[0],
            &mut ledger()?
        )
        .is_err()
    );
    Ok(())
}

/// Selected companion attachment charges two Work for an empty slice.
/// ´test:integration:selected-companion-empty-slice-boundary´
#[test]
fn selected_companion_empty_slice_boundary() -> TestResult {
    use crate::testing::readings::state_case;
    use nrz_bindings::BindingSymbols;
    use nrz_cas::limits::Limits;
    use std::rc::Rc;
    let case = state_case(0)?;
    let graph = Rc::new(case.fixture.cas);
    let selected = BindingSymbols::from_reading(graph, &case.component, &mut ledger()?)?;
    let mut exact = nrz_cas::limits::Budget::new(Limits {
        work: 2,
        ..Limits::default()
    })?;
    let attached = selected.clone().with_reading_companions(&[], &mut exact)?;
    assert!(attached.bound().is_none());
    assert_eq!(exact.usage().work, 2);
    let mut short = nrz_cas::limits::Budget::new(Limits {
        work: 1,
        ..Limits::default()
    })?;
    assert!(selected.with_reading_companions(&[], &mut short).is_err());
    assert_eq!(short.usage().work, 1);
    Ok(())
}

/// Restored projection prepays its local request before rejecting a reordered position.
/// ´test:integration:restored-reading-reordered-position-prefix´
#[test]
fn restored_reading_reordered_position_prefix() -> TestResult {
    use crate::testing::readings::state_case;
    use nrz_bindings::{AdmissionError, BindingSymbols};
    use nrz_cas::limits::{Budget, Limits};
    use std::rc::Rc;
    let case = state_case(0)?;
    let graph = Rc::new(case.fixture.cas);
    let run = |budget: &mut Budget| {
        BindingSymbols::restored_reading(
            Rc::clone(&graph),
            &case.whole,
            &case.component,
            &[1],
            budget,
        )
    };
    let mut measured = Budget::new(Limits::default())?;
    assert!(matches!(
        run(&mut measured),
        Err(AdmissionError::ValueMismatch)
    ));
    let needed = measured.usage().work;
    assert!(needed > 1);
    let mut exact = Budget::new(Limits {
        work: needed,
        ..Limits::default()
    })?;
    assert!(matches!(
        run(&mut exact),
        Err(AdmissionError::ValueMismatch)
    ));
    assert_eq!(exact.usage().work, needed);
    let mut short = Budget::new(Limits {
        work: needed - 1,
        ..Limits::default()
    })?;
    assert!(matches!(run(&mut short), Err(AdmissionError::Algebra(_))));
    assert_eq!(short.usage().work, 1);
    Ok(())
}

/// Both selected constructors retain their full local Work on a semantic refusal.
/// ´test:integration:selected-constructor-post-remainder-refusal´
#[test]
fn selected_constructor_post_remainder_refusal() -> TestResult {
    use crate::testing::readings::state_case;
    use nrz_bindings::BindingSymbols;
    use nrz_cas::limits::{Budget, Limits};
    use std::rc::Rc;
    let case = state_case(0)?;
    let graph = Rc::new(case.fixture.cas);
    for route in 0..2 {
        let run = |budget: &mut Budget| {
            if route == 0 {
                BindingSymbols::from_reading(Rc::clone(&graph), &case.whole, budget)
            } else {
                BindingSymbols::from_numerical_point_reading(
                    Rc::clone(&graph),
                    &case.component,
                    budget,
                )
            }
        };
        let mut measured = Budget::new(Limits::default())?;
        assert!(run(&mut measured).is_err());
        let needed = measured.usage().work;
        let mut syntax = Budget::new(Limits::default())?;
        let reading = if route == 0 {
            &case.whole
        } else {
            &case.component
        };
        graph.describe_syntax(reading.node(), &mut syntax)?;
        let prefix = 1 + syntax.usage().work;
        assert!(needed > prefix);
        let mut exact = Budget::new(Limits {
            work: needed,
            ..Limits::default()
        })?;
        assert!(run(&mut exact).is_err());
        assert_eq!(exact.usage().work, needed);
        let mut short = Budget::new(Limits {
            work: needed - 1,
            ..Limits::default()
        })?;
        assert!(run(&mut short).is_err());
        assert_eq!(short.usage().work, prefix);
    }
    Ok(())
}

/// Selected, companion and restored admission keep identical receipts under observation.
/// ´test:integration:selected-admission-observer-equivalence´
#[test]
fn selected_admission_observer_equivalence() -> TestResult {
    use crate::testing::readings::state_case;
    use nrz_bindings::BindingSymbols;
    use nrz_cas::limits::{Budget, Limits};
    use std::rc::Rc;
    use std::sync::{
        Arc,
        atomic::{AtomicUsize, Ordering},
    };
    struct Enabled(Arc<AtomicUsize>);
    impl tracing::Subscriber for Enabled {
        fn enabled(&self, _: &tracing::Metadata<'_>) -> bool {
            true
        }
        fn new_span(&self, _: &tracing::span::Attributes<'_>) -> tracing::span::Id {
            tracing::span::Id::from_u64(1)
        }
        fn record(&self, _: &tracing::span::Id, _: &tracing::span::Record<'_>) {}
        fn record_follows_from(&self, _: &tracing::span::Id, _: &tracing::span::Id) {}
        fn event(&self, event: &tracing::Event<'_>) {
            if event.metadata().target() == "nrz::work" && event.metadata().name() == "nrz.layout" {
                self.0.fetch_add(1, Ordering::Relaxed);
            }
        }
        fn enter(&self, _: &tracing::span::Id) {}
        fn exit(&self, _: &tracing::span::Id) {}
    }
    let run = || -> TestResult<[(bool, u64); 3]> {
        let case = state_case(0)?;
        let graph = Rc::new(case.fixture.cas);
        let mut constructor = Budget::new(Limits::default())?;
        let refused = BindingSymbols::from_numerical_point_reading(
            Rc::clone(&graph),
            &case.component,
            &mut constructor,
        )
        .is_err();
        let selected = BindingSymbols::from_reading(
            Rc::clone(&graph),
            &case.component,
            &mut Budget::new(Limits::default())?,
        )?;
        let mut companion = Budget::new(Limits::default())?;
        let attached = selected
            .with_reading_companions(&[], &mut companion)
            .is_ok();
        let mut restored = Budget::new(Limits::default())?;
        let mismatched = BindingSymbols::restored_reading(
            graph,
            &case.whole,
            &case.component,
            &[1],
            &mut restored,
        )
        .is_err();
        Ok([
            (refused, constructor.usage().work),
            (attached, companion.usage().work),
            (mismatched, restored.usage().work),
        ])
    };
    let events = Arc::new(AtomicUsize::new(0));
    let observed = crate::observer_dispatch::with_observer(Enabled(Arc::clone(&events)), run)?;
    assert!(events.load(Ordering::Relaxed) > 0);
    let silent =
        crate::observer_dispatch::with_observer(tracing::subscriber::NoSubscriber::new(), run)?;
    assert_eq!(observed, silent);
    assert_eq!(observed[1], (true, 2));
    Ok(())
}
