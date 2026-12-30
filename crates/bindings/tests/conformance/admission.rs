// SPDX-License-Identifier: AGPL-3.0-only
//! Closed symbol relations are checked independently of numerical storage.

use crate::testing::declarations::TestResult;
use nrz_bindings::{
    AdmissionError, BindingSymbols, CompanionKind, Descriptor, HomogeneousRecipe, Kind,
    ManagedChannel, ManagedInventory, ManagedRole, ManagedSymbol, ManagedTarget, Measure,
    PairingWitness, ParameterEntry, ParameterSymbol, ParameterTarget, Role, SymbolKind,
    UncertaintyMode,
};
use nrz_cas::{
    Location, Rational,
    limits::{Budget, Limits},
    syntax::{AtomicSort, Field, Sort},
};

/// Every companion has its own immutable symbol and ordered target edge.
/// ´test:integration:binding-symbols-retain-companion-kinds-and-edges´
#[test]
fn binding_symbols_retain_companion_kinds_and_edges() -> TestResult {
    let mut budget = Budget::new(Limits::default())?;
    let symbols = BindingSymbols::declare(&Descriptor::ratio(), [2, 1], [true, true], &mut budget)?;
    for (symbol, kind) in [
        (symbols.bound(), CompanionKind::DeterministicBound),
        (symbols.error(), CompanionKind::NumericalError),
    ] {
        let symbol = symbol.ok_or("missing companion")?;
        assert_eq!(symbol.kind(), SymbolKind::Companion(kind));
        assert_ne!(symbol, symbols.value());
        assert_eq!(symbol.target(), Some(symbols.value().node()));
        assert_eq!(symbol.descriptor().measure().offset(), &Rational::zero());
        let cas = symbol.cas()?;
        let relation =
            cas.describe_syntax(symbol.relation().ok_or("missing edge")?, &mut budget)?;
        assert_eq!(relation.dependencies.len(), 2);
        assert_eq!(&relation.dependencies[0].target, symbol.node());
        assert_eq!(&relation.dependencies[1].target, symbols.value().node());
    }
    Ok(())
}

/// Keep partial widths distinct even in an identical unit and shape.
fn check_product_terms(budget: &mut Budget) -> TestResult {
    use nrz_bindings::ProductContributionKind::{Interaction, LeftLinear, RightLinear};
    let (symbols, terms) = BindingSymbols::declare_product(&Descriptor::ratio(), [1, 1], budget)?;
    let value = |bundle: &BindingSymbols| {
        ManagedChannel::new(
            ManagedSymbol::Quantity(bundle.value().clone()),
            ManagedRole::Value,
            vec![vec![]],
        )
    };
    let companion = |symbol: &nrz_bindings::QuantitySymbol, role| {
        ManagedChannel::new(
            ManagedSymbol::Quantity(symbol.clone()),
            role,
            vec![vec![ManagedTarget::Local {
                channel: 0,
                entry: 0,
            }]],
        )
    };
    let total = symbols.bound().ok_or("missing total")?;
    let mut channels = vec![
        value(&symbols),
        companion(total, ManagedRole::DeterministicBound),
        companion(
            symbols.error().ok_or("missing error")?,
            ManagedRole::NumericalError,
        ),
    ];
    let foreign = BindingSymbols::declare(&Descriptor::ratio(), [1, 1], [true, true], budget)?;
    for (i, (term, kind)) in terms
        .iter()
        .zip([RightLinear, LeftLinear, Interaction])
        .enumerate()
    {
        assert_eq!(term.kind(), SymbolKind::ProductContribution(kind));
        assert!(term.shares_graph(symbols.value()));
        assert_eq!(term.target(), Some(symbols.value().node()));
        assert!(term.relation().is_none());
        assert_eq!(term.descriptor(), total.descriptor());
        assert!(!terms[..i].contains(term));
        let role = ManagedRole::ProductContribution(kind);
        for bad in [
            companion(term, ManagedRole::DeterministicBound),
            companion(total, role),
            companion(&terms[(i + 1) % 3], role),
        ] {
            assert!(ManagedInventory::check(vec![value(&symbols), bad], budget).is_err());
        }
        let edge = companion(term, role);
        assert!(ManagedInventory::check(vec![value(&foreign), edge.clone()], budget).is_err());
        channels.push(edge);
    }
    assert_eq!(
        ManagedInventory::check(channels, budget)?.channels().len(),
        6
    );
    Ok(())
}

/// General channel targets retain their original ordered symbols and entries.
/// ´test:integration:managed-companion-inventory-targets´
#[test]
fn managed_companion_inventory_targets() -> TestResult {
    let mut budget = Budget::new(Limits::default())?;
    let symbols = BindingSymbols::declare(&Descriptor::ratio(), [2, 1], [true, true], &mut budget)?;
    let value = ManagedChannel::new(
        ManagedSymbol::Quantity(symbols.value().clone()),
        ManagedRole::Value,
        vec![vec![], vec![]],
    );
    let bound = ManagedChannel::new(
        ManagedSymbol::Quantity(symbols.bound().ok_or("bound")?.clone()),
        ManagedRole::DeterministicBound,
        vec![
            vec![ManagedTarget::Local {
                channel: 0,
                entry: 0,
            }],
            vec![ManagedTarget::Local {
                channel: 0,
                entry: 1,
            }],
        ],
    );
    let error = ManagedChannel::new(
        ManagedSymbol::Quantity(symbols.error().ok_or("error")?.clone()),
        ManagedRole::NumericalError,
        vec![
            vec![ManagedTarget::Local {
                channel: 0,
                entry: 0,
            }],
            vec![ManagedTarget::Local {
                channel: 0,
                entry: 1,
            }],
        ],
    );
    let inventory =
        ManagedInventory::check(vec![value.clone(), bound, error.clone()], &mut budget)?;
    assert_eq!(inventory.channels().len(), 3);
    check_product_terms(&mut budget)?;
    let wrong_entry = ManagedChannel::new(
        ManagedSymbol::Quantity(symbols.bound().ok_or("bound")?.clone()),
        ManagedRole::DeterministicBound,
        vec![
            vec![ManagedTarget::Local {
                channel: 0,
                entry: 1,
            }],
            vec![ManagedTarget::Local {
                channel: 0,
                entry: 1,
            }],
        ],
    );
    assert!(matches!(
        ManagedInventory::check(vec![value.clone(), wrong_entry, error.clone()], &mut budget),
        Err(AdmissionError::CompanionMismatch)
    ));
    let foreign =
        BindingSymbols::declare(&Descriptor::ratio(), [2, 1], [false, false], &mut budget)?;
    let wrong_symbol = ManagedChannel::new(
        ManagedSymbol::Quantity(symbols.bound().ok_or("bound")?.clone()),
        ManagedRole::DeterministicBound,
        vec![
            vec![ManagedTarget::External {
                symbol: ManagedSymbol::Quantity(foreign.value().clone()),
                entry: 0,
            }],
            vec![ManagedTarget::Local {
                channel: 0,
                entry: 1,
            }],
        ],
    );
    assert!(matches!(
        ManagedInventory::check(vec![value, wrong_symbol, error], &mut budget),
        Err(AdmissionError::CompanionMismatch)
    ));
    Ok(())
}

/// A numerical parameter error targets the parameter, not its physical operand.
/// ´test:integration:managed-parameter-error-targets´
#[test]
fn managed_parameter_error_targets() -> TestResult {
    let mut budget = Budget::new(Limits::default())?;
    let symbols =
        BindingSymbols::declare(&Descriptor::ratio(), [2, 1], [false, false], &mut budget)?;
    let value = ManagedChannel::new(
        ManagedSymbol::Quantity(symbols.value().clone()),
        ManagedRole::Value,
        vec![vec![], vec![]],
    );
    let targets = (0..2)
        .map(|entry| ParameterTarget::new(symbols.value().clone(), entry))
        .collect::<Result<Vec<_>, _>>()?;
    let parameter = ParameterSymbol::declare(
        [2, 1],
        targets.into_iter().map(ParameterEntry::value).collect(),
        &mut budget,
    )?;
    let errors = ParameterSymbol::declare(
        [2, 1],
        (0..2)
            .map(|entry| ParameterEntry::evaluation(parameter.clone(), entry))
            .collect::<Result<Vec<_>, _>>()?,
        &mut budget,
    )?;
    let parameter_channel = ManagedChannel::new(
        ManagedSymbol::Parameter(parameter),
        ManagedRole::Parameter,
        vec![
            vec![ManagedTarget::Local {
                channel: 0,
                entry: 0,
            }],
            vec![ManagedTarget::Local {
                channel: 0,
                entry: 1,
            }],
        ],
    );
    let error_channel = ManagedChannel::new(
        ManagedSymbol::Parameter(errors.clone()),
        ManagedRole::ParameterError,
        vec![
            vec![ManagedTarget::Local {
                channel: 1,
                entry: 0,
            }],
            vec![ManagedTarget::Local {
                channel: 1,
                entry: 1,
            }],
        ],
    );
    ManagedInventory::check(
        vec![value.clone(), parameter_channel.clone(), error_channel],
        &mut budget,
    )?;
    let wrong_entry = ManagedChannel::new(
        ManagedSymbol::Parameter(errors),
        ManagedRole::ParameterError,
        vec![
            vec![ManagedTarget::Local {
                channel: 1,
                entry: 1,
            }],
            vec![ManagedTarget::Local {
                channel: 1,
                entry: 1,
            }],
        ],
    );
    assert!(matches!(
        ManagedInventory::check(vec![value, parameter_channel, wrong_entry], &mut budget),
        Err(AdmissionError::CompanionMismatch)
    ));
    Ok(())
}

/// A parameter and its error can have distinct extents and nonidentity target entries.
/// ´test:integration:managed-companion-inventory-unequal-targets´
#[test]
fn managed_companion_inventory_unequal_targets() -> TestResult {
    let mut budget = Budget::new(Limits::default())?;
    let source =
        BindingSymbols::declare(&Descriptor::ratio(), [3, 1], [false, false], &mut budget)?;
    let physical = source.value().clone();
    let parameter = ParameterSymbol::declare(
        [2, 1],
        vec![
            ParameterEntry::value(ParameterTarget::new(physical.clone(), 2)?),
            ParameterEntry::value(ParameterTarget::new(physical.clone(), 0)?),
        ],
        &mut budget,
    )?;
    let error = ParameterSymbol::declare(
        [1, 1],
        vec![ParameterEntry::evaluation(parameter.clone(), 1)?],
        &mut budget,
    )?;
    let channels = vec![
        ManagedChannel::new(
            ManagedSymbol::Quantity(physical),
            ManagedRole::Value,
            vec![vec![], vec![], vec![]],
        ),
        ManagedChannel::new(
            ManagedSymbol::Parameter(parameter),
            ManagedRole::Parameter,
            vec![
                vec![ManagedTarget::Local {
                    channel: 0,
                    entry: 2,
                }],
                vec![ManagedTarget::Local {
                    channel: 0,
                    entry: 0,
                }],
            ],
        ),
        ManagedChannel::new(
            ManagedSymbol::Parameter(error),
            ManagedRole::ParameterError,
            vec![vec![ManagedTarget::Local {
                channel: 1,
                entry: 1,
            }]],
        ),
    ];
    ManagedInventory::check(channels, &mut budget)?;
    Ok(())
}

/// Distinct first and second cross-target maps retain their own original order.
/// ´test:integration:managed-companion-inventory-cross-target-order´
#[test]
fn managed_companion_inventory_cross_target_order() -> TestResult {
    let mut budget = Budget::new(Limits::default())?;
    let descriptor = Descriptor::ratio();
    let first = BindingSymbols::declare(&descriptor, [3, 1], [false, false], &mut budget)?;
    let second = BindingSymbols::declare(&descriptor, [4, 1], [false, false], &mut budget)?;
    let pairing = PairingWitness::uncertainty(
        UncertaintyMode::Covariance,
        &descriptor,
        Some(&descriptor),
        None,
    )?;
    let cross = ParameterSymbol::declare(
        [2, 1],
        vec![
            ParameterEntry::paired(
                pairing.clone(),
                ParameterTarget::new(first.value().clone(), 2)?,
                Some(ParameterTarget::new(second.value().clone(), 3)?),
            )?,
            ParameterEntry::paired(
                pairing,
                ParameterTarget::new(first.value().clone(), 0)?,
                Some(ParameterTarget::new(second.value().clone(), 1)?),
            )?,
        ],
        &mut budget,
    )?;
    let value_channels = [
        ManagedChannel::new(
            ManagedSymbol::Quantity(first.value().clone()),
            ManagedRole::Value,
            vec![vec![]; 3],
        ),
        ManagedChannel::new(
            ManagedSymbol::Quantity(second.value().clone()),
            ManagedRole::Value,
            vec![vec![]; 4],
        ),
    ];
    let expected = ManagedChannel::new(
        ManagedSymbol::Parameter(cross.clone()),
        ManagedRole::Parameter,
        vec![
            vec![
                ManagedTarget::Local {
                    channel: 0,
                    entry: 2,
                },
                ManagedTarget::Local {
                    channel: 1,
                    entry: 3,
                },
            ],
            vec![
                ManagedTarget::Local {
                    channel: 0,
                    entry: 0,
                },
                ManagedTarget::Local {
                    channel: 1,
                    entry: 1,
                },
            ],
        ],
    );
    let [first_channel, second_channel] = value_channels.clone();
    ManagedInventory::check(vec![first_channel, second_channel, expected], &mut budget)?;
    let swapped = ManagedChannel::new(
        ManagedSymbol::Parameter(cross),
        ManagedRole::Parameter,
        vec![
            vec![
                ManagedTarget::Local {
                    channel: 1,
                    entry: 3,
                },
                ManagedTarget::Local {
                    channel: 0,
                    entry: 2,
                },
            ],
            vec![
                ManagedTarget::Local {
                    channel: 0,
                    entry: 0,
                },
                ManagedTarget::Local {
                    channel: 1,
                    entry: 1,
                },
            ],
        ],
    );
    let [first_channel, second_channel] = value_channels;
    assert!(matches!(
        ManagedInventory::check(vec![first_channel, second_channel, swapped], &mut budget),
        Err(AdmissionError::CompanionMismatch)
    ));
    Ok(())
}

/// A two-entry channel prepays one header, one channel and two entry visits.
/// ´test:integration:managed-companion-inventory-literal-work-neighbours´
#[test]
fn managed_companion_inventory_literal_work_neighbours() -> TestResult {
    let mut construction = Budget::new(Limits::default())?;
    let symbols = BindingSymbols::declare(
        &Descriptor::ratio(),
        [2, 1],
        [false, false],
        &mut construction,
    )?;
    let channels = vec![ManagedChannel::new(
        ManagedSymbol::Quantity(symbols.value().clone()),
        ManagedRole::Value,
        vec![vec![], vec![]],
    )];
    let at = Location::new("prior request work");
    let mut exact = Budget::new(Limits {
        work: 11,
        ..Limits::default()
    })?;
    exact.work(7, at)?;
    ManagedInventory::check(channels.clone(), &mut exact)?;
    assert_eq!(exact.usage().work, 11);
    let mut short = Budget::new(Limits {
        work: 10,
        ..Limits::default()
    })?;
    short.work(7, at)?;
    assert!(matches!(
        ManagedInventory::check(channels, &mut short),
        Err(AdmissionError::Algebra(_))
    ));
    assert_eq!(short.usage().work, 8);
    Ok(())
}

/// A checked inventory retains only its actual nested vector backings.
/// ´test:integration:managed-companion-inventory-backing-bytes´
#[test]
fn managed_companion_inventory_backing_bytes() -> TestResult {
    let mut budget = Budget::new(Limits::default())?;
    let symbols =
        BindingSymbols::declare(&Descriptor::ratio(), [1, 1], [false, false], &mut budget)?;
    let inventory = ManagedInventory::check(
        vec![ManagedChannel::new(
            ManagedSymbol::Quantity(symbols.value().clone()),
            ManagedRole::Value,
            vec![vec![]],
        )],
        &mut budget,
    )?;
    assert_eq!(
        inventory.backing_bytes(),
        size_of::<ManagedChannel>() + size_of::<Vec<ManagedTarget>>()
    );
    Ok(())
}

/// Inventory intake ceilings refuse malformed requests after the entry Work unit.
/// ´test:integration:managed-inventory-intake-ceilings-precede-semantics´
#[test]
fn managed_inventory_intake_ceilings_precede_semantics() -> TestResult {
    let mut setup = Budget::new(Limits::default())?;
    let symbols =
        BindingSymbols::declare(&Descriptor::ratio(), [1, 1], [false, false], &mut setup)?;
    let value = || ManagedSymbol::Quantity(symbols.value().clone());
    let channel = |targets| ManagedChannel::new(value(), ManagedRole::Value, targets);
    let mut vertices = Budget::new(Limits {
        vertices: 0,
        ..Limits::default()
    })?;
    assert!(matches!(
        ManagedInventory::check(vec![channel(Vec::new())], &mut vertices),
        Err(AdmissionError::Algebra(_))
    ));
    assert_eq!(vertices.usage().work, 1);
    let mut entries = Budget::new(Limits {
        matrix_entries: 0,
        ..Limits::default()
    })?;
    assert!(matches!(
        ManagedInventory::check(vec![channel(vec![Vec::new()])], &mut entries),
        Err(AdmissionError::Algebra(_))
    ));
    assert_eq!(entries.usage().work, 1);
    let mut rows = Budget::new(Limits {
        edges: 0,
        ..Limits::default()
    })?;
    assert!(matches!(
        ManagedInventory::check(vec![channel(vec![Vec::new()])], &mut rows),
        Err(AdmissionError::Algebra(_))
    ));
    assert_eq!(rows.usage().work, 1);
    let mut targets = Budget::new(Limits {
        edges: 1,
        ..Limits::default()
    })?;
    let target = ManagedTarget::Local {
        channel: 0,
        entry: 0,
    };
    assert!(matches!(
        ManagedInventory::check(
            vec![channel(vec![vec![target.clone(), target]])],
            &mut targets
        ),
        Err(AdmissionError::Algebra(_))
    ));
    assert_eq!(targets.usage().work, 1);
    Ok(())
}

struct Enabled(std::sync::Arc<std::sync::atomic::AtomicUsize>);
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
            self.0.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        }
    }
    fn enter(&self, _: &tracing::span::Id) {}
    fn exit(&self, _: &tracing::span::Id) {}
}

/// Empty inventory admission charges one entry and has the same result with observation enabled.
/// ´test:integration:empty-managed-inventory-observation-equivalence´
#[test]
fn empty_managed_inventory_observation_equivalence() -> TestResult {
    let run = || -> TestResult<(u64, usize)> {
        let mut budget = Budget::new(Limits {
            work: 1,
            ..Limits::default()
        })?;
        let inventory = ManagedInventory::check(Vec::new(), &mut budget)?;
        Ok((budget.usage().work, inventory.backing_bytes()))
    };
    let events = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let enabled =
        crate::observer_dispatch::with_observer(Enabled(std::sync::Arc::clone(&events)), run)?;
    assert!(events.load(std::sync::atomic::Ordering::Relaxed) > 0);
    let disabled =
        crate::observer_dispatch::with_observer(tracing::subscriber::NoSubscriber::new(), run)?;
    assert_eq!(enabled, disabled);
    assert_eq!(enabled, (1, 0));
    let mut below = Budget::new(Limits {
        work: 0,
        ..Limits::default()
    })?;
    assert!(matches!(
        ManagedInventory::check(Vec::new(), &mut below),
        Err(AdmissionError::Algebra(_))
    ));
    assert_eq!(below.usage().work, 0);
    Ok(())
}

/// A planned copy has a fresh declared result and fresh companions before any heap exists.
/// ´test:integration:copy-result-symbols-precede-execution´
#[test]
fn copy_result_symbols_precede_execution() -> TestResult {
    let quantity = Descriptor::ratio();
    let recipe = HomogeneousRecipe::check([Some(&quantity)].into_iter(), 1)?;
    let mut budget = Budget::new(Limits::default())?;
    let source = BindingSymbols::declare(&quantity, [2, 1], [true, true], &mut budget)?;
    let result = source.copy_result([1, 1], &mut budget)?;
    recipe.check_copy(&source, &result)?;
    assert_ne!(source.value(), result.value());
    assert_ne!(source.bound(), result.bound());
    assert_ne!(source.error(), result.error());
    assert_eq!(result.value().shape(), [1, 1]);
    assert!(matches!(
        result.value().sort(),
        Sort::Value(AtomicSort::Matrix {
            field: Field::Real,
            ..
        })
    ));
    assert_eq!(result.value().target(), Some(source.value().node()));
    let unrelated = BindingSymbols::declare(&quantity, [2, 1], [true, true], &mut budget)?;
    assert!(matches!(
        recipe.check_copy(&unrelated, &result),
        Err(AdmissionError::ResultMismatch)
    ));
    Ok(())
}

/// Equal dimensions cannot authorize another physical kind or erase an affine role.
/// ´test:integration:homogeneous-recipe-refuses-kind-point-and-formal-substitution´
#[test]
fn homogeneous_recipe_refuses_kind_point_and_formal_substitution() -> TestResult {
    let ratio = Descriptor::ratio();
    let angle = Descriptor::new(Kind::Angle, Measure::coherent(), Role::Difference)?;
    let point = Descriptor::new(Kind::Angle, Measure::coherent(), Role::Point)?;
    assert_eq!(ratio.dimension(), angle.dimension());
    for entries in [
        [Some(&ratio), Some(&angle)],
        [Some(&point), Some(&point)],
        [Some(&ratio), None],
    ] {
        assert!(matches!(
            HomogeneousRecipe::check(entries.into_iter(), 2),
            Err(AdmissionError::UnsupportedRecipe)
        ));
    }
    let recipe = HomogeneousRecipe::check([Some(&ratio)].into_iter(), 1)?;
    assert!(matches!(
        recipe.check_descriptor(&angle),
        Err(AdmissionError::ValueMismatch)
    ));
    Ok(())
}

/// Companion meaning and target identity both matter even with equal numerical units.
/// ´test:integration:binding-symbols-refuse-swapped-and-foreign-companions´
#[test]
fn binding_symbols_refuse_swapped_and_foreign_companions() -> TestResult {
    let mut budget = Budget::new(Limits::default())?;
    let first = BindingSymbols::declare(&Descriptor::ratio(), [1, 1], [true, true], &mut budget)?;
    let second = BindingSymbols::declare(&Descriptor::ratio(), [1, 1], [true, true], &mut budget)?;
    for (bound, error) in [
        (first.error().cloned(), first.bound().cloned()),
        (second.bound().cloned(), first.error().cloned()),
        (first.bound().cloned(), second.error().cloned()),
        (None, first.error().cloned()),
        (None, None),
        (first.bound().cloned(), None),
    ] {
        assert!(matches!(
            BindingSymbols::check(first.value().clone(), bound, error),
            Err(AdmissionError::CompanionMismatch)
        ));
    }
    Ok(())
}

/// The complete homogeneous traversal succeeds at N entries and refuses N minus one.
/// ´test:integration:homogeneous-admission-entry-boundary´
#[test]
fn homogeneous_admission_entry_boundary() -> TestResult {
    let quantity = Descriptor::ratio();
    let entries = [Some(&quantity); 3];
    HomogeneousRecipe::check(entries.into_iter(), 3)?;
    assert!(matches!(
        HomogeneousRecipe::check(entries.into_iter(), 2),
        Err(AdmissionError::ResourceLimit)
    ));
    let empty = HomogeneousRecipe::check([].into_iter(), 0)?;
    assert_eq!(empty.descriptor(), &quantity);
    Ok(())
}

/// One cumulative CAS ledger covers input and copied result construction without reset.
/// ´test:integration:binding-symbol-graph-work-boundary´
#[test]
fn binding_symbol_graph_work_boundary() -> TestResult {
    let mut measured = Budget::new(Limits::default())?;
    construct(&mut measured)?;
    let needed = measured.usage().work;
    let mut exact = Budget::new(Limits {
        work: needed,
        ..Limits::default()
    })?;
    construct(&mut exact)?;
    assert_eq!(exact.usage().work, needed);
    let mut short = Budget::new(Limits {
        work: needed - 1,
        ..Limits::default()
    })?;
    assert!(construct(&mut short).is_err());
    Ok(())
}

/// The same closed graph construction is used at each measured work boundary.
fn construct(budget: &mut Budget) -> TestResult {
    let input = BindingSymbols::declare(&Descriptor::ratio(), [1, 1], [true, true], budget)?;
    input.copy_result([1, 1], budget)?;
    Ok(())
}

/// Opaque associations require complete presence; actual overlap compatibility needs live admission.
/// ´test:integration:symbol-binding-requires-complete-associations´
#[test]
fn symbol_binding_requires_complete_associations() -> TestResult {
    let symbols = BindingSymbols::declare(
        &Descriptor::ratio(),
        [1, 1],
        [true, true],
        &mut Budget::new(Limits::default())?,
    )?;
    for regions in [vec![1, 2, 3], vec![1, 1, 3], vec![1, 2, 2]] {
        nrz_bindings::SymbolBinding::check(symbols.clone(), regions)?;
    }
    for regions in [vec![], vec![1], vec![1, 2], vec![1, 2, 3, 4]] {
        assert!(matches!(
            nrz_bindings::SymbolBinding::check(symbols.clone(), regions),
            Err(AdmissionError::RegionInventory)
        ));
    }
    Ok(())
}

/// Shared environments preserve three fresh symbols and both ordered target relations per result.
/// ´test:integration:frozen-symbol-environments-preserve-fresh-targets´
/// ´claim:bindings:frozen-symbol-freshness´ Two declarations from one frozen environment share no value, companion or relation identity and retain their own exact targets.
#[test]
fn frozen_symbol_environments_preserve_fresh_targets() -> TestResult {
    let schema = nrz_bindings::SymbolSchema::freeze(
        &Descriptor::ratio(),
        [1, 1],
        [true, true],
        &mut Budget::new(Limits::default())?,
    )?;
    let first = schema.declare(&mut Budget::new(Limits::default())?)?;
    let second = schema.declare(&mut Budget::new(Limits::default())?)?;
    assert_ne!(first.value(), second.value());
    let mut inspection = Budget::new(Limits::default())?;
    for (a, b) in [
        (first.bound(), second.bound()),
        (first.error(), second.error()),
    ] {
        let a = a.ok_or("first companion")?;
        let b = b.ok_or("second companion")?;
        assert_ne!(a, b);
        assert_ne!(a.relation(), b.relation());
        assert_eq!(a.target(), Some(first.value().node()));
        assert_eq!(b.target(), Some(second.value().node()));
        for (companion, value) in [(a, first.value()), (b, second.value())] {
            let operands = companion.cas()?.operands(
                companion.relation().ok_or("target relation")?,
                &mut inspection,
            )?;
            assert_eq!(operands, [companion.node().clone(), value.node().clone()]);
        }
    }
    Ok(())
}

/// Equal dimensions and equal numerical scales cannot substitute for the retained descriptor.
/// ´test:integration:frozen-symbol-schema-refuses-incompatible-meaning´
/// ´claim:bindings:frozen-symbol-compatibility´ A frozen ratio schema refuses angle, exact-scale, measure-name, shape and inventory substitutions before symbol publication.
#[test]
fn frozen_symbol_schema_refuses_incompatible_meaning() -> TestResult {
    let schema = nrz_bindings::SymbolSchema::freeze(
        &Descriptor::ratio(),
        [1, 1],
        [true, true],
        &mut Budget::new(Limits::default())?,
    )?;
    let angle = Descriptor::new(Kind::Angle, Measure::coherent(), Role::Difference)?;
    let alias = Descriptor::new(
        Kind::Ratio,
        Measure::new(
            "ratio alias",
            nrz_bindings::Scale::Exact(Rational::one()),
            Rational::zero(),
        )?,
        Role::Difference,
    )?;
    let two = Rational::from_ratio(2, 1, &mut Budget::new(Limits::default())?)?;
    let scaled = Descriptor::new(
        Kind::Ratio,
        Measure::new("SI", nrz_bindings::Scale::Exact(two), Rational::zero())?,
        Role::Difference,
    )?;
    for (descriptor, shape, companions) in [
        (&angle, [1, 1], [true, true]),
        (&scaled, [1, 1], [true, true]),
        (&alias, [1, 1], [true, true]),
        (&Descriptor::ratio(), [2, 1], [true, true]),
        (&Descriptor::ratio(), [1, 1], [false, false]),
    ] {
        let mut budget = Budget::new(Limits::default())?;
        let Err(fault) = schema.declare_for(descriptor, shape, companions, &mut budget) else {
            panic!("changed frozen schema must refuse");
        };
        assert_eq!(fault, AdmissionError::ValueMismatch);
        assert!(budget.usage().work > 0);
    }
    schema.declare_for(
        &Descriptor::ratio(),
        [1, 1],
        [true, true],
        &mut Budget::new(Limits::default())?,
    )?;
    Ok(())
}

/// A policy refusal neither revokes immutable authority nor exposes a partial symbol bundle.
/// ´test:integration:frozen-symbol-schema-refuses-changed-policy´
/// ´claim:bindings:frozen-symbol-policy´ Changed name-comparison policy refuses a retained environment while a compatible fresh owner still accepts it.
#[test]
fn frozen_symbol_schema_refuses_changed_policy() -> TestResult {
    let schema = nrz_bindings::SymbolSchema::freeze(
        &Descriptor::ratio(),
        [1, 1],
        [true, true],
        &mut Budget::new(Limits::default())?,
    )?;
    let first = schema.declare(&mut Budget::new(Limits::default())?)?;
    let before = first
        .value()
        .cas()?
        .canonical_snapshot(&mut Budget::new(Limits::default())?)?;
    let mut budget = Budget::new(Limits {
        name_bytes: 255,
        ..Limits::default()
    })?;
    let Err(AdmissionError::Algebra(fault)) = schema.declare(&mut budget) else {
        panic!("changed frozen environment policy must refuse");
    };
    assert_eq!(
        fault.kind,
        nrz_cas::FaultKind::Invalid(nrz_cas::InvalidCode::Policy)
    );
    assert!(budget.usage().work > 0);
    assert_eq!(
        first
            .value()
            .cas()?
            .canonical_snapshot(&mut Budget::new(Limits::default())?)?,
        before,
    );
    let retained = schema.clone();
    drop(schema);
    let second = retained.declare(&mut Budget::new(Limits::default())?)?;
    assert_ne!(first.value(), second.value());
    Ok(())
}

/// New immutable schema authority remains shareable even though existing quantity owners are local.
/// ´test:integration:frozen-symbol-schema-is-send-and-sync´
/// ´claim:bindings:frozen-symbol-thread-safety´ `SymbolSchema`, `FrozenEnvironment` and `Cas` implement `Send` and `Sync`.
#[test]
fn frozen_symbol_schema_is_send_and_sync() {
    /// Require both auto traits without constructing an owner.
    const fn require_send_sync<T: Send + Sync>() {}
    require_send_sync::<nrz_bindings::SymbolSchema>();
    require_send_sync::<nrz_cas::domain::FrozenEnvironment>();
    require_send_sync::<nrz_cas::Cas>();
}

/// Schema matching prepays the requested descriptor after its entry, including a mismatch.
/// ´test:integration:schema-request-extent-and-prior-spend´
#[test]
fn schema_request_extent_and_prior_spend() -> TestResult {
    let descriptor = Descriptor::ratio();
    let schema = nrz_bindings::SymbolSchema::freeze(
        &descriptor,
        [1, 1],
        [false, false],
        &mut Budget::new(Limits::default())?,
    )?;
    let extent = descriptor
        .logical_extent()
        .ok_or("descriptor extent overflow")?;
    let at = Location::new("prior request work");
    let mut exact = Budget::new(Limits {
        work: 4 + extent,
        ..Limits::default()
    })?;
    exact.work(3, at)?;
    assert!(schema.matches(&descriptor, [1, 1], [false, false], &mut exact)?);
    assert_eq!(exact.usage().work, 4 + extent);
    let mut short = Budget::new(Limits {
        work: 3 + extent,
        ..Limits::default()
    })?;
    short.work(3, at)?;
    assert!(matches!(
        schema.matches(&descriptor, [1, 1], [false, false], &mut short),
        Err(AdmissionError::Algebra(_))
    ));
    assert_eq!(short.usage().work, 4);
    let mut mismatch = Budget::new(Limits::default())?;
    assert!(!schema.matches(&descriptor, [2, 1], [false, false], &mut mismatch)?);
    assert_eq!(mismatch.usage().work, 1 + extent);
    Ok(())
}

/// Requested schema extent is independent of an incumbent and admits deep kind structure.
/// ´test:integration:schema-request-extent-independent-of-incumbent´
#[test]
fn schema_request_extent_independent_of_incumbent() -> TestResult {
    let request = Descriptor::ratio();
    let incumbent = Descriptor::new(
        Kind::Ratio,
        Measure::new(
            "extended retained ratio",
            nrz_bindings::Scale::Exact(Rational::one()),
            Rational::zero(),
        )?,
        Role::Difference,
    )?;
    let freeze = |descriptor: &Descriptor| {
        nrz_bindings::SymbolSchema::freeze(
            descriptor,
            [1, 1],
            [false, false],
            &mut Budget::new(Limits::default())?,
        )
    };
    let smaller = freeze(&request)?;
    let larger = freeze(&incumbent)?;
    for (schema, equal) in [(&smaller, true), (&larger, false)] {
        let mut budget = Budget::new(Limits::default())?;
        assert_eq!(
            schema.matches(&request, [1, 1], [false, false], &mut budget)?,
            equal
        );
        assert_eq!(
            budget.usage().work,
            1 + request.logical_extent().ok_or("request extent")?
        );
    }
    let mut kind = Kind::Ratio;
    for _ in 0..24 {
        kind = Kind::Uncertainty(UncertaintyMode::Radius, Box::new(kind), None);
    }
    let deep = Descriptor::new(kind, Measure::coherent(), Role::Difference)?;
    let schema = freeze(&deep)?;
    let mut budget = Budget::new(Limits::default())?;
    assert!(schema.matches(&deep, [1, 1], [false, false], &mut budget)?);
    assert_eq!(
        budget.usage().work,
        1 + deep.logical_extent().ok_or("deep extent")?
    );
    Ok(())
}

/// Parameter declaration spends its entry before rejecting an incomplete rectangle.
/// ´test:integration:parameter-declaration-entry-before-shape´
#[test]
fn parameter_declaration_entry_before_shape() -> TestResult {
    let mut budget = Budget::new(Limits::default())?;
    assert!(matches!(
        ParameterSymbol::declare([1, 1], Vec::new(), &mut budget),
        Err(AdmissionError::RegionInventory)
    ));
    assert_eq!(budget.usage().work, 1);
    let mut exhausted = Budget::new(Limits {
        work: 0,
        ..Limits::default()
    })?;
    assert!(matches!(
        ParameterSymbol::declare([1, 1], Vec::new(), &mut exhausted),
        Err(AdmissionError::Algebra(_))
    ));
    assert_eq!(exhausted.usage().work, 0);
    Ok(())
}

/// Parameter entry observation leaves the exact refusal prefix unchanged.
/// ´test:integration:parameter-declaration-observer-equivalence´
#[test]
fn parameter_declaration_observer_equivalence() -> TestResult {
    let run = || -> TestResult<(bool, u64)> {
        let mut budget = Budget::new(Limits {
            work: 1,
            ..Limits::default()
        })?;
        let refused = matches!(
            ParameterSymbol::declare([1, 1], Vec::new(), &mut budget),
            Err(AdmissionError::RegionInventory)
        );
        Ok((refused, budget.usage().work))
    };
    let events = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let observed =
        crate::observer_dispatch::with_observer(Enabled(std::sync::Arc::clone(&events)), run)?;
    assert!(events.load(std::sync::atomic::Ordering::Relaxed) > 0);
    let silent =
        crate::observer_dispatch::with_observer(tracing::subscriber::NoSubscriber::new(), run)?;
    assert_eq!(observed, silent);
    assert_eq!(observed, (true, 1));
    Ok(())
}

/// Parameter entry refusal retains prior Work even when adding another entry would overflow.
/// ´test:integration:parameter-declaration-overflow-and-shape-prefix´
#[test]
fn parameter_declaration_overflow_and_shape_prefix() -> TestResult {
    let mut saturated = Budget::new(Limits {
        work: u64::MAX,
        ..Limits::default()
    })?;
    saturated.work(u64::MAX, Location::new("prior parameter owner"))?;
    assert!(matches!(
        ParameterSymbol::declare([0, 0], Vec::new(), &mut saturated),
        Err(AdmissionError::Algebra(_))
    ));
    assert_eq!(saturated.usage().work, u64::MAX);
    let mut large = Budget::new(Limits::default())?;
    assert!(matches!(
        ParameterSymbol::declare([u32::MAX, u32::MAX], Vec::new(), &mut large),
        Err(AdmissionError::RegionInventory)
    ));
    assert_eq!(large.usage().work, 1);
    Ok(())
}

/// A retained schema owns its freeze while each result pays only fresh graph admission.
/// ´test:integration:frozen-symbol-declaration-work-boundaries´
/// ´claim:bindings:frozen-symbol-work´ A schema freezes at 3046 Work and warm declarations require 5686, with atomic refusal at 5685 and unchanged earlier evidence.
#[test]
fn frozen_symbol_declaration_work_boundaries() -> TestResult {
    for limit in [5_686, 5_685] {
        let mut freeze = Budget::new(Limits::default())?;
        let schema = nrz_bindings::SymbolSchema::freeze(
            &Descriptor::ratio(),
            [1, 1],
            [true, true],
            &mut freeze,
        )?;
        assert_eq!(freeze.usage().work, 3_046);
        let first = schema.declare(&mut Budget::new(Limits::default())?)?;
        let before = first
            .value()
            .cas()?
            .canonical_snapshot(&mut Budget::new(Limits::default())?)?;
        let mut budget = Budget::new(Limits {
            work: limit,
            ..Limits::default()
        })?;
        let result = schema.declare(&mut budget);
        if limit == 5_686 {
            let second = result?;
            assert_eq!(budget.usage().work, 5_686);
            assert_ne!(first.value(), second.value());
            assert_ne!(first.bound(), second.bound());
            assert_ne!(first.error(), second.error());
        } else {
            let Err(AdmissionError::Algebra(fault)) = result else {
                panic!("one-below retained declaration must refuse");
            };
            assert!(matches!(
                fault.kind,
                nrz_cas::FaultKind::Exhausted {
                    budget: nrz_cas::limits::BudgetKind::Work,
                    ..
                }
            ));
        }
        assert!(budget.usage().work > 0);
        assert!(budget.usage().work <= limit);
        assert_eq!(
            first
                .value()
                .cas()?
                .canonical_snapshot(&mut Budget::new(Limits::default())?)?,
            before,
        );
    }
    Ok(())
}
