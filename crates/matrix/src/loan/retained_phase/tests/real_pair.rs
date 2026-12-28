// SPDX-License-Identifier: AGPL-3.0-only
//! A varying original Real pair reaches checked phase owner admission.

use super::super::operation::PhaseOperationSource;
use super::super::{PhasePreparationSpec, PhaseSourceSpec, PreparedPhaseOperation};
use crate::loan::ExecutionAccount;
use crate::{Heap, HeapLimits, NumericalInputEnvelope};
use nrz_bindings::readings::algebra as nrz_cas;
use nrz_bindings::readings::{
    CompanionParameters, CompanionReading, CompanionReadingKind, CoordinateFamily, EntryMeaning,
    PhysicalReading, ReadingDefinition,
};
use nrz_bindings::{
    BinaryOp, BindingSymbols, CheckedDeclarations, CheckedExpression, CheckedNumericalInput,
    CheckedNumericalInputSources, CheckedPhaseCorrespondence, CheckedPhaseEndpointPair,
    CheckedPhaseMeaning, CheckedPhasePreparationAuthority, CheckedPhaseSupport, CompanionKind,
    Context, Declaration, Descriptor, Dimension, Evidence, ExponentPolicy, Kind, LcInterval,
    LcQuantity, LcRelation, LcWaveformBinding, LcWaveformDeclaration, LcWaveformDeclarationToken,
    LcWaveformEmbedding, LcWaveformOccurrence, LcWaveformPosition, LcWaveformRole, Limits, Measure,
    NumericalInputNode, NumericalInputRequest, PhaseAuthorityRequest, PhaseAuthorityStore,
    PhaseCorrespondenceError, PhaseEndpointRequest, PhasePreparationRequest, PhasePreparationRow,
    PhaseSupportRequest, ReferenceDefinition, Registry, Role,
};
use nrz_cas::domain::{AmbientDomain, ContextDraft, HeaderDraft, RegionDraft, RegionExpr};
use nrz_cas::limits::{Budget, Limits as CasLimits};
use nrz_cas::proof::{ApplicationDraft, Certificate, DomainContract, Primitive, Statement};
use nrz_cas::readings::{AffineMap, EntryIndex, SelectionSpec};
use nrz_cas::solving::{
    CertificateRealSign, RealSignConclusion, RealSignRule, RealSignStep, SolveCertificate,
    SolveSchema,
};
use nrz_cas::syntax::{
    AtomicSort, Draft, ExpressionDraft, Extent, Field, Operator, PredicateKind, Sort,
};
use nrz_cas::{
    Cas, Handle, PhaseArgument, PhaseArgumentChart, PhaseChart, PhaseCoverEvidence,
    PhaseNormalizationEvidence, PhaseSource, PhaseSourceGuards, Rational, Reference,
    check_phase_chart_signs, check_phase_source,
};
use nrz_scalar::{
    ArithmeticContext, Enclosure, Finite, PhaseRecipe, PhaseRow, PhaseShift, PiLimits,
};
use std::cell::Cell;
use std::rc::Rc;
use std::sync::{
    Arc,
    atomic::{AtomicUsize, Ordering},
};
fn budget() -> Result<Budget, nrz_cas::Fault> {
    Budget::new(CasLimits::default())
}

fn native_budget() -> Result<Budget, nrz_cas::Fault> {
    Budget::new(CasLimits {
        work: 100_000_000_000,
        arithmetic_steps: 10_000_000,
        component_bits: 32_768,
        intermediate_bits: 65_536,
        output_bytes: 65_536,
        ..CasLimits::default()
    })
}

type TestResult<T = ()> = Result<T, Box<dyn std::error::Error>>;

type PhaseProofTuple = (
    nrz_cas::proof::VerifiedWitness,
    nrz_cas::CheckedPhaseChart,
    Handle,
    Handle,
    Handle,
    nrz_cas::proof::VerifiedWitness,
    nrz_cas::proof::VerifiedWitness,
    nrz_cas::proof::VerifiedWitness,
    nrz_cas::proof::VerifiedWitness,
    nrz_cas::proof::VerifiedWitness,
    nrz_cas::proof::VerifiedWitness,
    nrz_cas::proof::VerifiedWitness,
    Option<nrz_cas::proof::VerifiedWitness>,
);

/// Match the static identity of one phase admission span.
#[derive(Default)]
struct AdmissionSpan {
    /// The span belongs to the matrix loan family.
    family: bool,
    /// The span describes phase law admission.
    operation: bool,
}

impl tracing::field::Visit for AdmissionSpan {
    fn record_str(&mut self, field: &tracing::field::Field, value: &str) {
        match field.name() {
            "family" => self.family = value == "matrix.loan",
            "operation" => self.operation = value == "phase law admission",
            _ => {}
        }
    }

    fn record_debug(&mut self, _field: &tracing::field::Field, _value: &dyn std::fmt::Debug) {}
}

/// Count matching phase admission spans without a diagnostic total pin.
struct PhaseObserver(Arc<AtomicUsize>);

impl tracing::Subscriber for PhaseObserver {
    fn enabled(&self, metadata: &tracing::Metadata<'_>) -> bool {
        metadata.name() == "nrz.work.phase"
    }

    fn new_span(&self, attributes: &tracing::span::Attributes<'_>) -> tracing::span::Id {
        let mut span = AdmissionSpan::default();
        attributes.record(&mut span);
        if span.family && span.operation {
            self.0.fetch_add(1, Ordering::Relaxed);
        }
        tracing::span::Id::from_u64(1)
    }

    fn record(&self, _span: &tracing::span::Id, _values: &tracing::span::Record<'_>) {}
    fn record_follows_from(&self, _span: &tracing::span::Id, _follows: &tracing::span::Id) {}
    fn event(&self, _event: &tracing::Event<'_>) {}
    fn enter(&self, _span: &tracing::span::Id) {}
    fn exit(&self, _span: &tracing::span::Id) {}
}

#[expect(
    clippy::too_many_lines,
    reason = "the guarded source theorem shares one store"
)]
fn real_phase_proofs(
    cas: &mut Cas,
    semantic: &Handle,
    a_coordinate: &Handle,
    b_coordinate: &Handle,
    i_coordinate: &Handle,
    chart_kind: PhaseChart,
    need_b_sign: bool,
) -> TestResult<PhaseProofTuple> {
    let domain = cas.admissible_region(semantic, &mut budget()?)?;
    let proof = cas.check_proof(
        semantic,
        &[ApplicationDraft {
            rule: Primitive::RationalIdentity,
            context: semantic.clone(),
            conclusion: Statement::Equality {
                left: b_coordinate.clone(),
                right: i_coordinate.clone(),
                domain: domain.clone(),
                domain_contract: DomainContract::DefinedAndEqual,
            },
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: Certificate::None,
        }],
        &mut budget()?,
    )?;
    assert!(proof.is_unconditional());
    let header = cas.expression_header(a_coordinate, &mut budget()?)?;
    let rho = term(cas, &header, Operator::Free("rho".into()), &[])?;
    let a_square = term(
        cas,
        &header,
        Operator::IntegerPower(2),
        std::slice::from_ref(a_coordinate),
    )?;
    let b_square = term(
        cas,
        &header,
        Operator::IntegerPower(2),
        std::slice::from_ref(b_coordinate),
    )?;
    let rho_square = term(
        cas,
        &header,
        Operator::IntegerPower(2),
        std::slice::from_ref(&rho),
    )?;
    let sum = term(cas, &header, Operator::Add, &[a_square, b_square])?;
    let diff = term(
        cas,
        &header,
        Operator::Sub,
        &[rho_square.clone(), sum.clone()],
    )?;
    let zero = term(cas, &header, Operator::Rational(Rational::zero()), &[])?;
    let a_guard_subject = if chart_kind == PhaseChart::LowerLeft {
        term(
            cas,
            &header,
            Operator::Neg,
            std::slice::from_ref(a_coordinate),
        )?
    } else {
        a_coordinate.clone()
    };
    let mut guards = vec![predicate_term(
        cas,
        &header,
        PredicateKind::Positive,
        std::slice::from_ref(&a_guard_subject),
    )?];
    if chart_kind == PhaseChart::LowerLeft {
        let neg_b = term(
            cas,
            &header,
            Operator::Neg,
            std::slice::from_ref(i_coordinate),
        )?;
        guards.push(predicate_term(
            cas,
            &header,
            PredicateKind::Positive,
            std::slice::from_ref(&neg_b),
        )?);
    }
    if need_b_sign {
        guards.push(predicate_term(
            cas,
            &header,
            PredicateKind::Positive,
            std::slice::from_ref(i_coordinate),
        )?);
    }
    guards.push(predicate_term(
        cas,
        &header,
        PredicateKind::Positive,
        std::slice::from_ref(&rho),
    )?);
    guards.push(predicate_term(
        cas,
        &header,
        PredicateKind::Equal,
        &[diff.clone(), zero],
    )?);
    let mut guarded = domain;
    for predicate in guards {
        guarded = cas
            .admit(
                &[Draft::Region(RegionDraft {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::GuardTrue {
                        base: Reference::Existing(guarded),
                        predicate: Reference::Existing(predicate),
                    },
                })],
                &mut budget()?,
            )?
            .pop()
            .ok_or("guarded phase region")?;
    }
    let k = integer_term(cas, &header, Operator::Free("k".into()), &[])?;
    let zero_int = integer_term(cas, &header, Operator::Rational(Rational::zero()), &[])?;
    let one_int = integer_term(cas, &header, Operator::Rational(Rational::one()), &[])?;
    let range = predicate_term(
        cas,
        &header,
        PredicateKind::IntegerRange,
        &[k.clone(), zero_int.clone(), one_int],
    )?;
    let domain = cas
        .admit(
            &[Draft::Region(RegionDraft {
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::GuardTrue {
                    base: Reference::Existing(guarded.clone()),
                    predicate: Reference::Existing(range),
                },
            })],
            &mut budget()?,
        )?
        .pop()
        .ok_or("phase selector domain")?;
    let equal_k_zero = predicate_term(cas, &header, PredicateKind::Equal, &[k.clone(), zero_int])?;
    let chart_region = cas
        .admit(
            &[Draft::Region(RegionDraft {
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::GuardTrue {
                    base: Reference::Existing(domain.clone()),
                    predicate: Reference::Existing(equal_k_zero),
                },
            })],
            &mut budget()?,
        )?
        .pop()
        .ok_or("phase chart region")?;
    let root = cas
        .admit(
            &[Draft::Context(ContextDraft::Root {
                header: Reference::Existing(header.clone()),
                admissible: Reference::Existing(domain.clone()),
                assumptions: Vec::new(),
            })],
            &mut budget()?,
        )?
        .pop()
        .ok_or("guarded phase context")?;
    let chart_context = cas
        .admit(
            &[Draft::Context(ContextDraft::Root {
                header: Reference::Existing(header),
                admissible: Reference::Existing(chart_region.clone()),
                assumptions: Vec::new(),
            })],
            &mut budget()?,
        )?
        .pop()
        .ok_or("phase chart context")?;
    let equality = cas.check_proof(
        &root,
        &[ApplicationDraft {
            rule: Primitive::Solve(SolveSchema::RealSign),
            context: root.clone(),
            conclusion: Statement::Equality {
                left: rho_square,
                right: sum,
                domain: domain.clone(),
                domain_contract: DomainContract::DefinedAndEqual,
            },
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: Certificate::Solve(Box::new(SolveCertificate::RealSign(
                CertificateRealSign {
                    subject: diff.clone(),
                    region: domain.clone(),
                    steps: vec![RealSignStep {
                        rule: RealSignRule::Hypothesis,
                        subject: diff,
                        conclusion: RealSignConclusion::Zero,
                        arguments: Vec::new(),
                        premises: Vec::new(),
                        exponent: 0,
                    }],
                    root: 0,
                },
            ))),
        }],
        &mut budget()?,
    )?;
    assert!(equality.is_unconditional());
    let coordinate_proof = cas.check_proof(
        &root,
        &[ApplicationDraft {
            rule: Primitive::RationalIdentity,
            context: root.clone(),
            conclusion: Statement::Equality {
                left: b_coordinate.clone(),
                right: i_coordinate.clone(),
                domain: domain.clone(),
                domain_contract: DomainContract::DefinedAndEqual,
            },
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: Certificate::None,
        }],
        &mut budget()?,
    )?;
    assert!(coordinate_proof.is_unconditional());
    let defined_a = cas.defined_total(a_coordinate, &root, &mut budget()?)?;
    let defined_b = cas.defined_total(b_coordinate, &root, &mut budget()?)?;
    let positive_rho = cas.prove_strict_sign(&root, &rho, &mut budget()?)?;
    let chart_a = cas.prove_strict_sign(&chart_context, a_coordinate, &mut budget()?)?;
    let chart_b = if chart_kind == PhaseChart::LowerLeft {
        Some(cas.prove_strict_sign(&chart_context, b_coordinate, &mut budget()?)?)
    } else {
        None
    };
    let row_sign = if need_b_sign {
        Some(cas.prove_strict_sign(&chart_context, b_coordinate, &mut budget()?)?)
    } else {
        None
    };
    let checked_source = check_phase_source(
        cas,
        PhaseSource::RealPair {
            a: a_coordinate.clone(),
            b: b_coordinate.clone(),
        },
        &mut budget()?,
    )?;
    let chart = check_phase_chart_signs(
        cas,
        &checked_source,
        &chart_context,
        chart_kind,
        Some(&chart_a),
        chart_b.as_ref(),
        &mut budget()?,
    )?;
    let cover = cas.check_proof(
        &root,
        &[ApplicationDraft {
            rule: Primitive::RegionDecide,
            context: root.clone(),
            conclusion: Statement::Cover {
                domain: domain.clone(),
                members: vec![chart_region.clone()],
            },
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: Certificate::SelectorPartition(Box::new(
                nrz_cas::enclosure::SelectorPartition {
                    context: root.clone(),
                    base: guarded,
                    domain: domain.clone(),
                    selector: k,
                    lower: Rational::zero(),
                    upper: Rational::zero(),
                    cells: vec![chart_region.clone()],
                },
            )),
        }],
        &mut budget()?,
    )?;
    let subset = region_theorem(
        cas,
        &root,
        Statement::Subset {
            subset: chart_region.clone(),
            superset: domain.clone(),
        },
    )?;
    let argument = PhaseArgument {
        source: PhaseSource::RealPair {
            a: a_coordinate.clone(),
            b: b_coordinate.clone(),
        },
        context: root.clone(),
        domain: domain.clone(),
        rho: rho.clone(),
        charts: vec![PhaseArgumentChart {
            chart: chart_kind,
            context: chart_context,
            region: chart_region,
        }],
    };
    let mut premises = vec![
        defined_a.clone(),
        defined_b.clone(),
        positive_rho.clone(),
        equality.clone(),
        chart_a,
    ];
    if let Some(chart_b) = chart_b {
        premises.push(chart_b);
    }
    premises.push(cover.clone());
    premises.push(subset.clone());
    let witness = cas.trig_phase_argument(argument, &premises, &mut budget()?)?;
    Ok((
        witness,
        chart,
        root,
        domain,
        rho,
        defined_a,
        defined_b,
        positive_rho,
        equality,
        cover,
        subset,
        coordinate_proof,
        row_sign,
    ))
}
fn waveform_pair(
    checked: &[Rc<CheckedExpression>],
    ratio_key: &str,
) -> TestResult<(LcWaveformDeclaration, LcWaveformDeclarationToken)> {
    let mut budget = budget()?;
    let root = LcRelation::new("epoch".into(), 0, vec![], &mut budget)?;
    let roles = [
        LcWaveformRole::Inductance,
        LcWaveformRole::Capacitance,
        LcWaveformRole::InitialVoltage,
        LcWaveformRole::ElementRatio,
        LcWaveformRole::InitialCurrent,
    ];
    let descriptors = [
        LcQuantity::Inductance.descriptor()?,
        LcQuantity::Capacitance.descriptor()?,
        checked[0].descriptor().clone(),
        checked[1].descriptor().clone(),
        checked[2].descriptor().clone(),
    ];
    let mut positions = Vec::new();
    for (index, (role, descriptor)) in roles.iter().copied().zip(descriptors).enumerate() {
        positions.push(LcWaveformPosition::new(
            role,
            0,
            None,
            None,
            (index >= 2).then(|| index - 2),
            descriptor,
        )?);
    }
    let occurrences = (0..3)
        .map(|index| LcWaveformOccurrence {
            position: index + 2,
            source: index,
            support: LcInterval::unbounded(),
        })
        .collect::<Vec<_>>();
    let embeddings = [
        LcWaveformEmbedding {
            position: 0,
            quantity: LcQuantity::Inductance,
            root_input: None,
        },
        LcWaveformEmbedding {
            position: 1,
            quantity: LcQuantity::Capacitance,
            root_input: None,
        },
    ];
    let keys = ["v0", ratio_key, "i0"];
    let mut bindings = Vec::new();
    for (index, key) in keys.into_iter().enumerate() {
        let descriptor = positions[index + 2].descriptor();
        bindings.push(LcWaveformBinding {
            occurrence: index,
            selection: 0,
            symbols: BindingSymbols::declare(descriptor, [1, 1], [false, false], &mut budget)?,
            snapshot: Some(checked[index].snapshot_id().clone()),
            original_key: Some(key.into()),
            conversion: descriptor.conversion_to(&match roles[index + 2] {
                LcWaveformRole::InitialVoltage => LcQuantity::VoltageAmplitude.descriptor()?,
                LcWaveformRole::ElementRatio => LcQuantity::AmplitudeRatio.descriptor()?,
                LcWaveformRole::InitialCurrent => LcQuantity::CurrentAmplitude.descriptor()?,
                _ => return Err("unsupported fixture role".into()),
            })?,
        });
    }
    let declaration = LcWaveformDeclaration::new(
        &root,
        &positions,
        &occurrences,
        &embeddings,
        &bindings,
        &mut budget,
    )?;
    let token = LcWaveformDeclarationToken::admit(&declaration, &bindings, &mut budget)?;
    Ok((declaration, token))
}

fn term(
    cas: &mut Cas,
    header: &Handle,
    operator: Operator,
    operands: &[Handle],
) -> TestResult<Handle> {
    Ok(cas
        .admit(
            &[Draft::Expression(ExpressionDraft {
                header: Reference::Existing(header.clone()),
                space: None,
                operator,
                sort: Sort::Value(AtomicSort::Scalar(Field::Real)),
                scope: Vec::new(),
                binding: None,
                operands: operands.iter().cloned().map(Reference::Existing).collect(),
            })],
            &mut budget()?,
        )?
        .pop()
        .ok_or("phase term")?)
}

fn predicate_term(
    cas: &mut Cas,
    header: &Handle,
    kind: PredicateKind,
    operands: &[Handle],
) -> TestResult<Handle> {
    Ok(cas
        .admit(
            &[Draft::Condition {
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                kind,
                arguments: operands.iter().cloned().map(Reference::Existing).collect(),
            }],
            &mut budget()?,
        )?
        .pop()
        .ok_or("phase predicate")?)
}

fn integer_term(
    cas: &mut Cas,
    header: &Handle,
    operator: Operator,
    operands: &[Handle],
) -> TestResult<Handle> {
    Ok(cas
        .admit(
            &[Draft::Expression(ExpressionDraft {
                header: Reference::Existing(header.clone()),
                space: None,
                operator,
                sort: Sort::Value(AtomicSort::Integer),
                scope: Vec::new(),
                binding: None,
                operands: operands.iter().cloned().map(Reference::Existing).collect(),
            })],
            &mut budget()?,
        )?
        .pop()
        .ok_or("phase integer")?)
}

fn region_theorem(
    cas: &mut Cas,
    context: &Handle,
    conclusion: Statement,
) -> TestResult<nrz_cas::proof::VerifiedWitness> {
    Ok(cas.check_proof(
        context,
        &[ApplicationDraft {
            rule: Primitive::RegionConstruct,
            context: context.clone(),
            conclusion,
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: Certificate::None,
        }],
        &mut budget()?,
    )?)
}

fn direct_source_row(
    owner: &Rc<CheckedDeclarations>,
    original: &Rc<CheckedExpression>,
    role: LcWaveformRole,
    key: &str,
    spare_capacity: usize,
) -> TestResult<(Rc<CheckedNumericalInputSources>, LcWaveformBinding, Handle)> {
    let mut budget = native_budget()?;
    let descriptor = original.descriptor().clone();
    let relation = LcRelation::new("epoch".into(), 0, vec![], &mut budget)?;
    let positions = [
        LcWaveformPosition::new(
            LcWaveformRole::Inductance,
            0,
            None,
            None,
            None,
            LcQuantity::Inductance.descriptor()?,
        )?,
        LcWaveformPosition::new(
            LcWaveformRole::Capacitance,
            0,
            None,
            None,
            None,
            LcQuantity::Capacitance.descriptor()?,
        )?,
        LcWaveformPosition::new(role, 0, None, None, Some(0), descriptor.clone())?,
    ];
    let occurrences = [LcWaveformOccurrence {
        position: 2,
        source: 0,
        support: LcInterval::unbounded(),
    }];
    let embeddings = [
        LcWaveformEmbedding {
            position: 0,
            quantity: LcQuantity::Inductance,
            root_input: None,
        },
        LcWaveformEmbedding {
            position: 1,
            quantity: LcQuantity::Capacitance,
            root_input: None,
        },
    ];
    let binding = LcWaveformBinding {
        occurrence: 0,
        selection: 0,
        symbols: selected_reading_symbols(&descriptor, spare_capacity)?,
        snapshot: Some(owner.id().clone()),
        original_key: Some(key.into()),
        conversion: descriptor.conversion_to(&match role {
            LcWaveformRole::InitialVoltage => LcQuantity::VoltageAmplitude.descriptor()?,
            LcWaveformRole::InitialCurrent => LcQuantity::CurrentAmplitude.descriptor()?,
            _ => return Err("unsupported fixture role".into()),
        })?,
    };
    let declaration = Rc::new(LcWaveformDeclaration::new_with_requested(
        &relation,
        &positions,
        &occurrences,
        &embeddings,
        std::slice::from_ref(&binding),
        std::slice::from_ref(original),
        &mut budget,
    )?);
    let token = LcWaveformDeclarationToken::admit(
        &declaration,
        std::slice::from_ref(&binding),
        &mut budget,
    )?;
    let input = CheckedNumericalInput::new(
        NumericalInputRequest {
            owner: Rc::clone(owner),
            original: Rc::clone(original),
            requested: 0,
            declaration,
            token: &token,
            leaves: std::slice::from_ref(&binding),
            nodes: &[NumericalInputNode::Leaf(0)],
        },
        &mut budget,
    )?;
    let source = Rc::new(input.authenticate_reading_sources(&mut budget)?);
    let root = source.direct_leaf().ok_or("direct source leaf")?.0.clone();
    Ok((source, binding, root))
}

#[expect(
    clippy::too_many_lines,
    reason = "the selected source and its companion rows share one graph"
)]
fn selected_reading_symbols(
    descriptor: &Descriptor,
    spare_capacity: usize,
) -> TestResult<BindingSymbols> {
    let mut budget = native_budget()?;
    let mut cas = Cas::new(CasLimits::default())?;
    let matrix = Sort::Value(AtomicSort::Matrix {
        field: Field::Real,
        rows: Extent::Literal(1),
        columns: Extent::Literal(1),
    });
    let scalar = Sort::Value(AtomicSort::Scalar(Field::Real));
    let mut declarations = [
        ("z", matrix.clone()),
        ("v", scalar.clone()),
        ("p", matrix.clone()),
        ("r", matrix.clone()),
        ("e", matrix.clone()),
        ("q", matrix.clone()),
    ]
    .into_iter()
    .map(|(key, sort)| nrz_cas::syntax::Declaration {
        key: key.into(),
        display_name: key.into(),
        sort,
    })
    .collect::<Vec<_>>();
    declarations.reserve(spare_capacity);
    let environment = nrz_cas::syntax::Environment {
        declarations,
        ..Default::default()
    };
    let nodes = cas.admit(
        &[
            Draft::Header(HeaderDraft::Core(environment)),
            Draft::Region(RegionDraft {
                header: Reference::Local(0),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::Ambient,
            }),
            Draft::Context(ContextDraft::Root {
                header: Reference::Local(0),
                admissible: Reference::Local(1),
                assumptions: Vec::new(),
            }),
        ],
        &mut budget,
    )?;
    let header = nodes[0].clone();
    let context = nodes[2].clone();
    let symbol =
        |cas: &mut Cas, key: &str, sort: Sort, budget: &mut Budget| -> TestResult<Handle> {
            Ok(cas
                .admit(
                    &[Draft::Expression(ExpressionDraft {
                        header: Reference::Existing(header.clone()),
                        space: None,
                        operator: Operator::Free(key.into()),
                        sort,
                        scope: Vec::new(),
                        binding: None,
                        operands: Vec::new(),
                    })],
                    budget,
                )?
                .pop()
                .ok_or("reading symbol")?)
        };
    let z = symbol(&mut cas, "z", matrix.clone(), &mut budget)?;
    let v = symbol(&mut cas, "v", scalar, &mut budget)?;
    let entry = EntryMeaning::new(
        descriptor.clone(),
        ReferenceDefinition::unit("source", descriptor)?,
        None,
        &mut budget,
    )?;
    let family = CoordinateFamily::new(&cas, &context, &z, vec![entry.clone()], &mut budget)?;
    let reading = PhysicalReading::define(
        &mut cas,
        &family,
        ReadingDefinition {
            symbol: v,
            selection: SelectionSpec::Entry(EntryIndex { row: 0, column: 0 }),
            map: AffineMap::identity(1, &mut budget)?,
            entries: vec![entry],
        },
        &mut budget,
    )?;
    let mut companions = Vec::new();
    for (input, output, kind) in [
        ("p", "r", CompanionKind::DeterministicBound),
        ("e", "q", CompanionKind::NumericalError),
    ] {
        let input_symbol = symbol(&mut cas, input, matrix.clone(), &mut budget)?;
        let output_symbol = symbol(&mut cas, output, matrix.clone(), &mut budget)?;
        let parameters = CompanionParameters::new(
            &cas,
            &context,
            &input_symbol,
            CompanionReadingKind::Radius(kind),
            std::slice::from_ref(&reading),
            &mut budget,
        )?;
        companions.push(CompanionReading::define(
            &mut cas,
            &output_symbol,
            &parameters,
            std::slice::from_ref(&reading),
            &mut budget,
        )?);
    }
    let symbols = BindingSymbols::from_reading(Rc::new(cas), &reading, &mut budget)?;
    Ok(symbols.with_reading_companions(&[&companions[0], &companions[1]], &mut budget)?)
}

/// Publish one qualified value and error source without a parameter channel.
fn publish_phase_pin(
    heap: &mut Heap,
    account: &mut ExecutionAccount,
    symbols: &BindingSymbols,
    format: u8,
) -> TestResult<crate::loan::GeneralBundlePin> {
    use crate::loan::{
        GeneralHandbackOutcome, GeneralLoanRequest, GeneralNativeRequest, GeneralTileDeclaration,
        ManagedMembershipOutcome, ManagedMembershipRequest,
        declaration::{GeneralChannelGeometry, GeneralScalarFormat},
    };
    use crate::{Extent as MatrixExtent, Layout};
    use nrz_bindings::{
        ManagedChannel, ManagedInventory, ManagedRole, ManagedSymbol, ManagedTarget,
    };
    let mut budget = native_budget()?;
    let value = ManagedSymbol::Quantity(symbols.value().clone());
    let error = ManagedSymbol::Quantity(symbols.error().ok_or("source error")?.clone());
    let selected = vec![value.clone(), error.clone()];
    let inventory = ManagedInventory::check(
        vec![
            ManagedChannel::new(value, ManagedRole::Value, vec![vec![]]),
            ManagedChannel::new(
                error,
                ManagedRole::NumericalError,
                vec![vec![ManagedTarget::Local {
                    channel: 0,
                    entry: 0,
                }]],
            ),
        ],
        &mut budget,
    )?;
    let membership = match heap.prepare_managed_membership(
        ManagedMembershipRequest::new(selected.clone(), inventory),
        account,
    ) {
        ManagedMembershipOutcome::Prepared(membership) => membership,
        ManagedMembershipOutcome::Refused(error, _) => return Err(error.into()),
    };
    let axis = heap.create_cell_axis(1, &mut budget)?;
    let geometry = (0..2)
        .map(|_| {
            GeneralChannelGeometry::new(
                axis,
                Layout::contiguous(MatrixExtent::new(1, 1).expect("fixed extent"))
                    .expect("fixed layout"),
                if format == 32 {
                    GeneralScalarFormat::Binary32
                } else {
                    GeneralScalarFormat::Binary64
                },
            )
        })
        .collect();
    let request = GeneralNativeRequest::new(
        GeneralTileDeclaration::from_membership(membership),
        selected,
        geometry,
        vec![true; 2],
        Vec::new(),
        Vec::new(),
    );
    let mut loan = match heap.request_general_loan(request, account) {
        GeneralLoanRequest::Granted(loan) => loan,
        GeneralLoanRequest::Refused(error, _) => return Err(error.into()),
    };
    if format == 32 {
        loan.write_f32(0, 0, 0, 1.0, account)?;
        loan.write_f32(1, 0, 0, 0.0, account)?;
    } else {
        loan.write_f64(0, 0, 0, 1.0, account)?;
        loan.write_f64(1, 0, 0, 0.0, account)?;
    }
    match heap.handback_general_loan(loan, account) {
        GeneralHandbackOutcome::Published(tile) => Ok(tile.into_pin()),
        other @ GeneralHandbackOutcome::Repair(..) => {
            Err(format!("phase source publication: {other:?}").into())
        }
    }
}

/// Probe native output, staging and Work ceilings on the same returned request.
#[expect(
    clippy::too_many_lines,
    reason = "the three adjacent boundaries share one owned request"
)]
fn phase_boundary_admission(
    heap: &mut Heap,
    account: &mut ExecutionAccount,
    mut request: crate::loan::GeneralNativeRequest,
) -> TestResult<crate::loan::OwnedGeneralLoan> {
    use crate::loan::{GeneralLoanRequest, LoanError};
    let prior = nrz_cas::Location::new("phase application prior Work");
    let mut limits = native_budget()?.limits().clone();
    limits.output_bytes = 1;
    account.ledger = Budget::new(limits.clone())?;
    account.ledger.work(7, prior)?;
    let output = match heap.request_general_loan(request, account) {
        GeneralLoanRequest::Refused(
            LoanError::Heap(crate::HeapError::ResourceBytes {
                staged: false,
                used,
                ..
            }),
            returned,
        ) => {
            request = returned;
            used
        }
        GeneralLoanRequest::Refused(error, _) => {
            return Err(format!("phase output refusal: {error:?}").into());
        }
        GeneralLoanRequest::Granted(_) => return Err("output probe admitted too early".into()),
    };
    assert_eq!(output, 25_682);
    limits.output_bytes = output - 1;
    account.ledger = Budget::new(limits.clone())?;
    account.ledger.work(7, prior)?;
    request = match heap.request_general_loan(request, account) {
        GeneralLoanRequest::Refused(
            LoanError::Heap(crate::HeapError::ResourceBytes {
                staged: false,
                used,
                limit,
            }),
            returned,
        ) if used == output && limit == output - 1 => returned,
        GeneralLoanRequest::Refused(error, _) => {
            return Err(format!("phase adjacent output refusal: {error:?}").into());
        }
        GeneralLoanRequest::Granted(_) => return Err("adjacent output probe admitted".into()),
    };
    limits.output_bytes = output;
    limits.staged_payload_bytes = 1;
    let mut staged = None;
    for _ in 0..16 {
        account.ledger = Budget::new(limits.clone())?;
        account.ledger.work(7, prior)?;
        match heap.request_general_loan(request, account) {
            GeneralLoanRequest::Refused(LoanError::Budget(fault), returned)
                if matches!(
                    fault.kind,
                    nrz_cas::FaultKind::Exhausted {
                        budget: nrz_cas::limits::BudgetKind::StagedPayloadBytes,
                        ..
                    }
                ) =>
            {
                let nrz_cas::FaultKind::Exhausted { needed, .. } = fault.kind else {
                    unreachable!()
                };
                limits.staged_payload_bytes = needed;
                request = returned;
            }
            GeneralLoanRequest::Refused(
                LoanError::Heap(crate::HeapError::ResourceBytes {
                    staged: true, used, ..
                }),
                returned,
            ) => {
                request = returned;
                staged = Some(used);
                break;
            }
            GeneralLoanRequest::Refused(error, _) => {
                return Err(format!("phase staged refusal: {error:?}").into());
            }
            GeneralLoanRequest::Granted(_) => return Err("stage probe admitted too early".into()),
        }
    }
    let staged = staged.ok_or("stage probe did not reach resource plan")?;
    assert_eq!(staged, 83_174);
    limits.staged_payload_bytes = staged - 1;
    account.ledger = Budget::new(limits.clone())?;
    account.ledger.work(7, prior)?;
    request = match heap.request_general_loan(request, account) {
        GeneralLoanRequest::Refused(
            LoanError::Heap(crate::HeapError::ResourceBytes {
                staged: true,
                used,
                limit,
            }),
            returned,
        ) if used == staged && limit == staged - 1 => returned,
        GeneralLoanRequest::Refused(error, _) => {
            return Err(format!("phase adjacent staged refusal: {error:?}").into());
        }
        GeneralLoanRequest::Granted(_) => return Err("adjacent staged probe admitted".into()),
    };
    limits.staged_payload_bytes = staged;
    limits.work = 44;
    account.ledger = Budget::new(limits.clone())?;
    account.ledger.work(7, prior)?;
    request = match heap.request_general_loan(request, account) {
        GeneralLoanRequest::Refused(LoanError::Budget(fault), returned)
            if matches!(
                fault.kind,
                nrz_cas::FaultKind::Exhausted {
                    budget: nrz_cas::limits::BudgetKind::Work,
                    ..
                }
            ) =>
        {
            returned
        }
        GeneralLoanRequest::Refused(error, _) => {
            return Err(format!("phase Work refusal: {error:?}").into());
        }
        GeneralLoanRequest::Granted(_) => return Err("short Work admitted".into()),
    };
    assert!(account.usage().work > 7);
    limits.work = 45;
    account.ledger = Budget::new(limits)?;
    account.ledger.work(7, prior)?;
    let loan = match heap.request_general_loan(request, account) {
        GeneralLoanRequest::Granted(loan) => loan,
        GeneralLoanRequest::Refused(error, _) => {
            return Err(format!("phase exact admission: {error:?}").into());
        }
    };
    assert_eq!(account.usage().work, 45);
    Ok(loan)
}

/// Refuse every allocation prefix and reconcile the granted phase member.
fn phase_allocation_prefix(
    heap: &mut Heap,
    account: &mut ExecutionAccount,
    mut request: crate::loan::GeneralNativeRequest,
) -> TestResult {
    use crate::loan::{GeneralHandbackOutcome, GeneralLoanRequest};
    account.ledger = native_budget()?;
    let mut after = 0;
    let loan = loop {
        assert!(after < 128);
        let injection = crate::loan::fault::Injection::after(after);
        let outcome = heap.request_general_loan(request, account);
        let [acquired, retained, destroyed] = crate::loan::fault::Injection::prefix();
        drop(injection);
        match outcome {
            GeneralLoanRequest::Refused(
                crate::loan::LoanError::AllocationRefused
                | crate::loan::LoanError::Heap(crate::HeapError::Capacity),
                returned,
            ) => {
                assert_eq!(acquired, retained + destroyed);
                assert_eq!(returned.phase.len(), 1);
                assert_eq!(returned.external.len(), 2);
                request = returned;
                after += 1;
            }
            GeneralLoanRequest::Granted(loan) => break loan,
            GeneralLoanRequest::Refused(error, _) => {
                return Err(format!("phase prefix refusal: {error:?}").into());
            }
        }
    };
    assert!(after > 0);
    let returned = match heap.handback_general_loan(loan, account) {
        GeneralHandbackOutcome::Repair(crate::loan::LoanError::UnsupportedContract, returned) => {
            returned
        }
        other => return Err(format!("phase repair handback: {other:?}").into()),
    };
    assert!(matches!(
        heap.cancel_general_loan(returned, account),
        crate::loan::GeneralCancelOutcome::Cancelled(_)
    ));
    Ok(())
}

/// Mutate the ordered source pair and zero-capacity execution ceiling before admission.
fn phase_request_refusals(
    request: &mut crate::loan::GeneralNativeRequest,
    account: u64,
) -> TestResult {
    use super::super::application::Application;
    use crate::loan::LoanError;
    let member = request.phase.first_mut().ok_or("phase member")?;
    let Application::Binary32(inner) = &mut member.inner else {
        return Err("wrong phase format".into());
    };
    inner.dependencies.swap(0, 1);
    assert!(matches!(
        member.authenticate_sources(&request.external, account, &mut native_budget()?, &mut 0),
        Err(LoanError::TargetMismatch)
    ));
    let Application::Binary32(inner) = &mut member.inner else {
        unreachable!()
    };
    inner.dependencies.swap(0, 1);
    assert!(matches!(
        member.authenticate_sources(
            &request.external,
            account + 1,
            &mut native_budget()?,
            &mut 0
        ),
        Err(LoanError::ForeignAccount)
    ));
    let Application::Binary32(inner) = &mut member.inner else {
        unreachable!()
    };
    let declared_ready = std::mem::replace(&mut inner.declared_ready, 0);
    assert!(matches!(
        member.validate_roots(&[true; 4], true),
        Err(LoanError::LayoutMismatch)
    ));
    let Application::Binary32(inner) = &mut member.inner else {
        unreachable!()
    };
    inner.declared_ready = declared_ready;
    let capacity = std::mem::replace(&mut inner.capacity, 0);
    let ready = std::mem::replace(&mut inner.declared_ready, 0);
    let rows = std::mem::take(&mut inner.rows);
    let limits = std::mem::replace(&mut inner.limits, crate::ExecutionLimits::new(1, 0, 0));
    assert!(matches!(member.plan(), Err(LoanError::UnsupportedContract)));
    let Application::Binary32(inner) = &mut member.inner else {
        unreachable!()
    };
    inner.capacity = capacity;
    inner.declared_ready = ready;
    inner.rows = rows;
    inner.limits = limits;
    assert!(member.plan().is_ok());
    Ok(())
}

/// Build exactly four fresh phase destination channels.
fn phase_channels(selected: &[nrz_bindings::ManagedSymbol]) -> Vec<nrz_bindings::ManagedChannel> {
    use nrz_bindings::{ManagedChannel, ManagedRole, ManagedTarget};
    selected
        .iter()
        .cloned()
        .enumerate()
        .map(|(index, symbol)| {
            let role = if index < 2 {
                ManagedRole::Value
            } else {
                ManagedRole::NumericalError
            };
            let targets = if index < 2 {
                vec![vec![]]
            } else {
                vec![vec![ManagedTarget::Local {
                    channel: index - 2,
                    entry: 0,
                }]]
            };
            ManagedChannel::new(symbol, role, targets)
        })
        .collect()
}

/// Exercise the sealed destination identity independently of heap allocation.
fn assert_phase_destinations(
    member: &crate::loan::PhaseApplicationRequest,
    selected: &[nrz_bindings::ManagedSymbol],
    inventory: &nrz_bindings::ManagedInventory,
    sources: [&BindingSymbols; 2],
    format: u8,
) -> TestResult {
    use nrz_bindings::ManagedSymbol;
    if format == 32 {
        let member_inventory = member.inventory()?;
        assert_eq!(member_inventory.core_bytes, 88);
        assert_eq!(member_inventory.bundle_bytes, 1_354);
        assert_eq!(member_inventory.initialization, 4);
        assert_eq!(member_inventory.allocations, 10);
        assert_eq!(member_inventory.edges, 1);
    }
    let mut aliased = selected.to_vec();
    aliased[0] = ManagedSymbol::Quantity(sources[0].value().clone());
    assert!(matches!(
        member.check_fresh(&aliased, inventory),
        Err(crate::loan::LoanError::TargetMismatch)
    ));
    let mut reordered = selected.to_vec();
    reordered.swap(0, 1);
    assert!(matches!(
        member.check_fresh(&reordered, inventory),
        Err(crate::loan::LoanError::TargetMismatch)
    ));
    let mut swapped_errors = selected.to_vec();
    swapped_errors.swap(2, 3);
    assert!(matches!(
        member.check_fresh(&swapped_errors, inventory),
        Err(crate::loan::LoanError::TargetMismatch)
    ));
    let non_angle = selected_reading_symbols(sources[0].value().descriptor(), 0)?;
    let mut wrong_angle = selected.to_vec();
    wrong_angle[0] = ManagedSymbol::Quantity(non_angle.value().clone());
    assert!(matches!(
        member.check_fresh(&wrong_angle, inventory),
        Err(crate::loan::LoanError::TargetMismatch)
    ));
    Ok(())
}

/// Build the phase request and its four-channel destination declaration.
fn build_phase_request(
    heap: &mut Heap,
    account: &mut ExecutionAccount,
    law: &super::super::RetainedPhase,
    source: PhaseOperationSource<'_>,
    angle: &Descriptor,
    arithmetic: &ArithmeticContext,
    sources: [&BindingSymbols; 2],
) -> TestResult<crate::loan::GeneralNativeRequest> {
    use crate::loan::{
        ExternalPinSelection, GeneralInputUse, GeneralNativeRequest, GeneralTargetChannel,
        GeneralTileDeclaration, ManagedMembershipOutcome, ManagedMembershipRequest,
        PhaseApplicationRequest, PhasePublishedDependency,
        declaration::{GeneralChannelGeometry, GeneralScalarFormat},
    };
    use crate::{Extent as MatrixExtent, Layout};
    use nrz_bindings::{ManagedInventory, ManagedSymbol};
    let format = law.format()?;
    let source_pins = [
        publish_phase_pin(heap, account, sources[0], format)?,
        publish_phase_pin(heap, account, sources[1], format)?,
    ];
    let retained = heap.retain_retained_phase(law, account)?;
    let operation =
        PreparedPhaseOperation::new(&retained, source, angle, arithmetic, &mut native_budget()?)?;
    let lower = selected_reading_symbols(angle, 0)?;
    let upper = selected_reading_symbols(angle, 0)?;
    let selected = [
        lower.value(),
        upper.value(),
        lower.error().ok_or("lower error")?,
        upper.error().ok_or("upper error")?,
    ]
    .map(|symbol| ManagedSymbol::Quantity(symbol.clone()))
    .to_vec();
    let channels = phase_channels(&selected);
    let mut budget = native_budget()?;
    let inventory = ManagedInventory::check(channels, &mut budget)?;
    let test_inventory = inventory.clone();
    let membership = match heap.prepare_managed_membership(
        ManagedMembershipRequest::new(selected.clone(), inventory),
        account,
    ) {
        ManagedMembershipOutcome::Prepared(membership) => membership,
        ManagedMembershipOutcome::Refused(error, _) => return Err(error.into()),
    };
    let axis = heap.create_cell_axis(1, &mut budget)?;
    let layout = Layout::contiguous(MatrixExtent::new(1, 1)?)?;
    let scalar_format = if format == 32 {
        GeneralScalarFormat::Binary32
    } else {
        GeneralScalarFormat::Binary64
    };
    let geometry = (0..4)
        .map(|_| GeneralChannelGeometry::new(axis, layout.clone(), scalar_format))
        .collect();
    let dependency = |ordinal| PhasePublishedDependency {
        value: ExternalPinSelection::new(ordinal, GeneralTargetChannel::General(0)),
        error: ExternalPinSelection::new(ordinal, GeneralTargetChannel::General(1)),
    };
    let member = if format == 32 {
        PhaseApplicationRequest::binary32(
            operation,
            retained,
            1,
            1,
            1,
            1,
            vec![Some(0)],
            [dependency(0), dependency(1)],
            0.01,
            crate::ExecutionLimits::new(1, 1_000_000, 1_000_000),
        )
    } else {
        PhaseApplicationRequest::binary64(
            operation,
            retained,
            1,
            1,
            1,
            1,
            vec![Some(0)],
            [dependency(0), dependency(1)],
            0.01,
            crate::ExecutionLimits::new(1, 1_000_000, 1_000_000),
        )
    };
    assert_phase_destinations(&member, &selected, &test_inventory, sources, format)?;
    let request = GeneralNativeRequest::new(
        GeneralTileDeclaration::from_membership(membership),
        selected,
        geometry,
        vec![true; 4],
        source_pins
            .into_iter()
            .map(GeneralInputUse::General)
            .collect(),
        Vec::new(),
    )
    .with_phase(member)?;
    Ok(request)
}

/// Admit one phase member with direct source dependencies and four fresh targets.
pub(super) fn admit_phase_member(
    heap: &mut Heap,
    account: &mut ExecutionAccount,
    law: &super::super::RetainedPhase,
    source: PhaseOperationSource<'_>,
    angle: &Descriptor,
    arithmetic: &ArithmeticContext,
    sources: [&BindingSymbols; 2],
) -> TestResult {
    let exact_boundaries = matches!(&source, PhaseOperationSource::RealPair { .. });
    let mut request = build_phase_request(heap, account, law, source, angle, arithmetic, sources)?;
    phase_request_refusals(&mut request, account.identity)?;
    let observer = super::layout_events::LayoutObserver::new(
        "general phase source preflight",
        "identity-comparison",
    );
    if exact_boundaries {
        request.external.swap(0, 1);
        let refused = crate::observer_dispatch::with_observer(observer.clone(), || {
            tracing::callsite::rebuild_interest_cache();
            heap.request_general_loan(request, account)
        });
        request = match refused {
            crate::loan::GeneralLoanRequest::Refused(
                crate::loan::LoanError::TargetMismatch,
                returned,
            ) => returned,
            other => return Err(format!("phase source refusal: {other:?}").into()),
        };
        request.external.swap(0, 1);
    }
    let loan = if exact_boundaries {
        let prior_ledger = std::mem::replace(
            &mut account.ledger,
            Budget::new(native_budget()?.limits().clone())?,
        );
        let admitted = crate::observer_dispatch::with_observer(observer.clone(), || {
            tracing::callsite::rebuild_interest_cache();
            phase_boundary_admission(heap, account, request)
        });
        account.ledger = prior_ledger;
        account
            .ledger
            .work(38, nrz_cas::Location::new("phase native admission"))?;
        admitted?
    } else {
        match heap.request_general_loan(request, account) {
            crate::loan::GeneralLoanRequest::Granted(loan) => loan,
            crate::loan::GeneralLoanRequest::Refused(error, _) => {
                return Err(format!("complex phase admission: {error:?}").into());
            }
        }
    };
    if exact_boundaries {
        observer.assert_both();
    }
    let returned = match heap.handback_general_loan(loan, account) {
        crate::loan::GeneralHandbackOutcome::Repair(
            crate::loan::LoanError::UnsupportedContract,
            returned,
        ) => returned,
        other => return Err(format!("phase repair-only handback: {other:?}").into()),
    };
    assert!(matches!(
        heap.cancel_general_loan(returned, account),
        crate::loan::GeneralCancelOutcome::Cancelled(_)
    ));
    Ok(())
}

/// A varying Real source retains checked phase evidence and reports source exits.
/// ´test:unit:retained-phase-real-pair-authority´
#[test]
fn retained_phase_real_pair_authority() -> TestResult {
    exercise_real_pair(PhaseChart::PositiveReal, false, false)?;
    exercise_real_pair(PhaseChart::LowerLeft, false, false)?;
    exercise_real_pair(PhaseChart::PositiveReal, false, true)?;
    exercise_real_pair(PhaseChart::PositiveReal, true, false)?;
    Ok(())
}

#[expect(
    clippy::too_many_lines,
    reason = "the original proof and owner remain in one fixture"
)]
fn exercise_real_pair(chart_kind: PhaseChart, use_b_ratio: bool, axis: bool) -> TestResult {
    let voltage = Kind::Named(
        "voltage".into(),
        Box::new(Dimension::integers([2, 1, -3, -1, 0, 0, 0])?),
    );
    let impedance = Kind::Named(
        "impedance".into(),
        Box::new(Dimension::integers([2, 1, -3, -2, 0, 0, 0])?),
    );
    let current = Kind::Named(
        "current".into(),
        Box::new(Dimension::integers([0, 0, 0, 1, 0, 0, 0])?),
    );
    let mut registry = Registry::new(ExponentPolicy::Rational);
    registry.register_binary(
        BinaryOp::Multiply,
        impedance.clone(),
        current.clone(),
        voltage.clone(),
    )?;
    let environment = nrz_cas::syntax::Environment {
        declarations: ["R", "i0", "j0", "k", "rho", "v0"]
            .into_iter()
            .map(|key| nrz_cas::syntax::Declaration {
                key: key.into(),
                display_name: key.into(),
                sort: if key == "k" {
                    Sort::Value(AtomicSort::Integer)
                } else {
                    Sort::Value(AtomicSort::Scalar(Field::Real))
                },
            })
            .collect(),
        ..Default::default()
    };
    let mut context = Context::with_cas_limits(
        registry,
        Limits::default(),
        environment,
        native_budget()?.limits().clone(),
    )?;
    context.declare(
        "R".into(),
        Declaration::Constant {
            descriptor: Descriptor::new(impedance, Measure::coherent(), Role::Difference)?,
            value: Rational::from_ratio(-1, 1, &mut budget()?)?,
            evidence: Evidence::default(),
        },
    )?;
    for (name, kind) in [("v0", voltage), ("i0", current.clone()), ("j0", current)] {
        context.declare(
            name.into(),
            Declaration::Input {
                descriptor: Descriptor::new(kind, Measure::coherent(), Role::Difference)?,
                nonzero: false,
                evidence: Evidence::default(),
            },
        )?;
    }
    let a = Rc::new(context.check(&context.parse("phase:varying:a", "v0")?)?);
    let r = Rc::new(context.check(&context.parse("phase:varying:r", "R")?)?);
    let b = Rc::new(context.check(&context.parse("phase:varying:b", "-(R*i0)")?)?);
    let i = Rc::new(context.check(&context.parse("phase:varying:i", "i0")?)?);
    let _j = Rc::new(context.check(&context.parse("phase:varying:j", "j0")?)?);

    let (
        witness,
        chart,
        root,
        domain,
        rho,
        defined_a,
        defined_b,
        positive_rho,
        equality,
        cover,
        subset,
        coordinate_proof,
        row_sign,
    ) = context.with_real_phase_source(
        &a,
        &b,
        &[&a, &i],
        &mut native_budget()?,
        |cas, semantic, source, direct, _budget| {
            let PhaseSource::RealPair {
                a: a_coordinate,
                b: b_coordinate,
            } = source.source()
            else {
                return Err(PhaseCorrespondenceError::Source);
            };
            real_phase_proofs(
                cas,
                semantic,
                a_coordinate,
                b_coordinate,
                &direct[1],
                chart_kind,
                use_b_ratio,
            )
            .map_err(|_| PhaseCorrespondenceError::Source)
        },
    )?;
    let owner = Rc::new(context.freeze()?);
    let cas = owner.cas()?;
    let attached = CheckedPhaseCorrespondence::real_pair(&owner, &a, &b, &mut budget()?)?;
    let angle = Descriptor::new(Kind::Angle, Measure::coherent(), Role::Difference)?;
    let meaning =
        CheckedPhaseMeaning::oscillation(&cas, attached, &r, &i, witness, angle, &mut budget()?)?;
    let charts = [chart];
    let subsets = [subset];
    let request = PhaseAuthorityRequest {
        source_guards: PhaseSourceGuards::RealPair {
            a: &defined_a,
            b: &defined_b,
        },
        normalization: PhaseNormalizationEvidence {
            context: &root,
            domain: &domain,
            rho: &rho,
            positive: &positive_rho,
            equality: &equality,
        },
        cover: PhaseCoverEvidence {
            charts: &charts,
            cover: &cover,
            subsets: &subsets,
            disjoint: &[],
        },
    };
    assert!(matches!(
        CheckedPhasePreparationAuthority::new(
            PhaseAuthorityStore::RealPair(Rc::clone(&owner)),
            &meaning,
            request,
            &mut native_budget()?,
        ),
        Err(PhaseCorrespondenceError::Consumer)
    ));
    let unjoined = meaning.clone();
    let waveform_checked = [Rc::clone(&a), Rc::clone(&r), Rc::clone(&i)];
    let (declaration, token) = waveform_pair(&waveform_checked, "R")?;
    let meaning = meaning.join_waveform(&cas, &declaration, &token, &mut budget()?)?;
    let authority = Rc::new(CheckedPhasePreparationAuthority::new(
        PhaseAuthorityStore::RealPair(Rc::clone(&owner)),
        &meaning,
        request,
        &mut native_budget()?,
    )?);
    assert_eq!(authority.cover().charts().len(), 1);
    assert!(matches!(
        authority.check_expected(&unjoined, &mut native_budget()?),
        Err(PhaseCorrespondenceError::Consumer)
    ));

    let (source_a, binding_a, root_a) =
        direct_source_row(&owner, &a, LcWaveformRole::InitialVoltage, "v0", 0)?;
    let (source_i, binding_i, root_i) =
        direct_source_row(&owner, &i, LcWaveformRole::InitialCurrent, "i0", 0)?;
    let bounds = if chart_kind == PhaseChart::LowerLeft {
        [
            [
                Rational::from_ratio(-4, 1, &mut budget()?)?,
                Rational::from_ratio(-3, 1, &mut budget()?)?,
            ],
            [
                Rational::from_ratio(-1, 1, &mut budget()?)?,
                Rational::zero(),
            ],
        ]
    } else {
        [
            [
                Rational::from_ratio(3, 1, &mut budget()?)?,
                Rational::from_ratio(3, 1, &mut budget()?)?,
            ],
            [
                if axis {
                    Rational::zero()
                } else {
                    Rational::from_ratio(4, 1, &mut budget()?)?
                },
                if axis {
                    Rational::zero()
                } else {
                    Rational::from_ratio(4, 1, &mut budget()?)?
                },
            ],
        ]
    };
    let support = Rc::new(CheckedPhaseSupport::with_coordinate_equalities(
        Rc::clone(&authority),
        PhaseSupportRequest {
            sources: [Rc::clone(&source_a), Rc::clone(&source_i)],
            bindings: [&binding_a, &binding_i],
            selected_roots: [&root_a, &root_i],
            bounds,
            chart: 0,
        },
        [None, Some(coordinate_proof.clone())],
        &mut native_budget()?,
    )?);
    assert!(support.is_conditional());
    let arithmetic = ArithmeticContext::new()?;
    let envelopes_a = [NumericalInputEnvelope {
        domain: if chart_kind == PhaseChart::LowerLeft {
            Enclosure::new(-4.0_f32, -3.0)?
        } else {
            Enclosure::new(0.0_f32, 4.0)?
        },
        diameter: if chart_kind == PhaseChart::LowerLeft {
            1.0
        } else {
            4.0
        },
    }];
    let envelopes_i = [NumericalInputEnvelope {
        domain: if chart_kind == PhaseChart::LowerLeft {
            Enclosure::new(-1.0_f32, 0.0)?
        } else {
            Enclosure::new(0.0_f32, 5.0)?
        },
        diameter: if chart_kind == PhaseChart::LowerLeft {
            1.0
        } else {
            5.0
        },
    }];
    let goals = [0.001_f32];
    let graph_mode = Cell::new(0_u8);
    let foreign_graph = Cas::new(native_budget()?.limits().clone())?;
    let admit32 = |limits: Limits,
                   prior_work: u64|
     -> TestResult<(
        Heap,
        ExecutionAccount,
        Result<super::super::RetainedPhase, super::super::RetainedPhaseError>,
    )> {
        let mut heap = Heap::new(HeapLimits::default())?;
        let mut account = ExecutionAccount::new(Budget::new(limits)?)?;
        account
            .ledger
            .work(prior_work, nrz_cas::Location::new("phase prior work"))?;
        match graph_mode.get() {
            1 => authority.with_retained_graph(&mut account.ledger, |_| {
                Ok::<_, crate::loan::LoanError>(())
            })?,
            2 => foreign_graph.with_retained_graph(&mut account.ledger, |_| {
                Ok::<_, crate::loan::LoanError>(())
            })?,
            _ => {}
        }
        let native = if chart_kind == PhaseChart::LowerLeft {
            vec![(-4.0_f32, -1.0_f32), (-4.0, 0.0), (-3.0, -1.0), (-3.0, 0.0)]
        } else {
            vec![(3.0_f32, if axis { 0.0_f32 } else { 4.0_f32 })]
        };
        let corners = native
            .into_iter()
            .enumerate()
            .map(|(corner, (na, nb))| {
                Ok(CheckedPhaseEndpointPair::new(
                    PhaseEndpointRequest {
                        support: Rc::clone(&support),
                        corner,
                        native: [
                            Enclosure::singleton(Finite::new(na)?),
                            Enclosure::singleton(Finite::new(nb)?),
                        ],
                        discrepancy: [Rational::zero(), Rational::zero()],
                    },
                    &mut native_budget()?,
                )?)
            })
            .collect::<TestResult<Vec<_>>>()?;
        let target = if use_b_ratio { 0.1_f32 } else { 0.01_f32 };
        let schedule = PhaseRow {
            recipe: if use_b_ratio {
                PhaseRecipe::BDenominator { positive_b: true }
            } else {
                PhaseRecipe::ADenominator(if chart_kind == PhaseChart::LowerLeft {
                    PhaseShift::NegativePi
                } else {
                    PhaseShift::None
                })
            },
            scale: 1.0,
            denominator_floor: 1.0,
            ratio_cap: 2.0,
            reduced_cap: if use_b_ratio {
                0.79_f32.next_down()
            } else {
                0.34_f32.next_down()
            },
            radius_numerator: if use_b_ratio { 4 } else { 17 },
            radius_denominator: if use_b_ratio { 5 } else { 50 },
            endpoint_error: target,
            target,
        };
        let result = heap.prepare_retained_phase(
            &authority,
            PhasePreparationSpec::Binary32 {
                request: PhasePreparationRequest {
                    goals: &goals,
                    max_degree: if use_b_ratio { 5 } else { 2 },
                    pi_limits: PiLimits {
                        work: 100_000,
                        steps: 100,
                        staged_bytes: 1024,
                        output_bytes: 4096,
                    },
                    rows: vec![PhasePreparationRow {
                        chart: charts[0].clone(),
                        support: Rc::clone(&support),
                        schedule,
                        corners,
                        row_sign: row_sign.clone(),
                    }],
                },
                source: PhaseSourceSpec::RealPair {
                    owner: &owner,
                    coordinates: [&a, &b],
                    semantic: [&source_a, &source_i],
                    bindings: [
                        std::slice::from_ref(&binding_a),
                        std::slice::from_ref(&binding_i),
                    ],
                    envelopes: [&envelopes_a, &envelopes_i],
                },
            },
            &arithmetic,
            &mut account,
        );
        Ok((heap, account, result))
    };
    let mut limits = native_budget()?.limits().clone();
    limits.output_bytes = 16_000_000;
    limits.staged_payload_bytes = 16_000_000;
    let (mut heap, mut account, result) = admit32(limits.clone(), 0)?;
    let law = result?;
    let admission_work = account.usage().work;
    let (expected_work, expected_staged, expected_output) = match (chart_kind, use_b_ratio, axis) {
        (PhaseChart::LowerLeft, false, false) => (156_346_659, 62_606, 18_452),
        (PhaseChart::PositiveReal, true, false) => (366_469_494, 51_271, 18_432),
        (PhaseChart::PositiveReal, false, true) => (30_021_851, 49_119, 18_432),
        (PhaseChart::PositiveReal, false, false) => (38_267_979, 49_119, 18_432),
        _ => unreachable!(),
    };
    assert_eq!(admission_work, expected_work);
    if chart_kind == PhaseChart::PositiveReal && !axis && !use_b_ratio {
        let spans = Arc::new(AtomicUsize::new(0));
        let (mut observed_heap, mut observed_account, observed_result) =
            tracing::subscriber::with_default(PhaseObserver(Arc::clone(&spans)), || {
                admit32(limits.clone(), 0)
            })?;
        let observed_law = observed_result?;
        assert_eq!(observed_account.usage(), account.usage());
        assert!(spans.load(Ordering::Relaxed) > 0);
        observed_heap
            .release_retained_phase(observed_law, &mut observed_account)
            .map_err(|(error, _)| error)?;
    }

    if chart_kind == PhaseChart::LowerLeft {
        let super::super::FrozenLaw::Binary32(frozen) = law.frozen()? else {
            return Err("wrong binary format".into());
        };
        let negative_pi =
            nrz_bindings::decode_binary32((-std::f32::consts::PI).to_bits(), &mut budget()?)?;
        for corner in [1, 3] {
            let output = frozen.preparation.checked()[0][corner].output();
            assert_ne!(
                output[0].compare(&negative_pi, &mut budget()?)?,
                std::cmp::Ordering::Greater
            );
            assert_ne!(
                output[1].compare(&negative_pi, &mut budget()?)?,
                std::cmp::Ordering::Less
            );
        }
        for (lower, upper) in [(-4_i32, -3_i32), (-4, -4)] {
            let bad_support = Rc::new(CheckedPhaseSupport::with_coordinate_equalities(
                Rc::clone(&authority),
                PhaseSupportRequest {
                    sources: [Rc::clone(&source_a), Rc::clone(&source_i)],
                    bindings: [&binding_a, &binding_i],
                    selected_roots: [&root_a, &root_i],
                    bounds: [
                        [
                            Rational::from_ratio(i64::from(lower), 1, &mut budget()?)?,
                            Rational::from_ratio(i64::from(upper), 1, &mut budget()?)?,
                        ],
                        [Rational::zero(), Rational::zero()],
                    ],
                    chart: 0,
                },
                [None, Some(coordinate_proof.clone())],
                &mut native_budget()?,
            )?);
            let lower_native = f32::from(i16::try_from(lower)?);
            let upper_native = f32::from(i16::try_from(upper)?);
            let native = if lower == upper {
                vec![(lower_native, 0.0_f32)]
            } else {
                vec![
                    (lower_native, 0.0_f32),
                    (lower_native, 0.0),
                    (upper_native, 0.0),
                    (upper_native, 0.0),
                ]
            };
            let bad_corners = native
                .into_iter()
                .enumerate()
                .map(|(corner, (na, nb))| {
                    Ok(CheckedPhaseEndpointPair::new(
                        PhaseEndpointRequest {
                            support: Rc::clone(&bad_support),
                            corner,
                            native: [
                                Enclosure::singleton(Finite::new(na)?),
                                Enclosure::singleton(Finite::new(nb)?),
                            ],
                            discrepancy: [Rational::zero(), Rational::zero()],
                        },
                        &mut native_budget()?,
                    )?)
                })
                .collect::<TestResult<Vec<_>>>()?;
            let (_, _, bad_result) = {
                let mut bad_heap = Heap::new(HeapLimits::default())?;
                let mut bad_account = ExecutionAccount::new(Budget::new(limits.clone())?)?;
                let result = bad_heap.prepare_retained_phase(
                    &authority,
                    PhasePreparationSpec::Binary32 {
                        request: PhasePreparationRequest {
                            goals: &goals,
                            max_degree: 2,
                            pi_limits: PiLimits {
                                work: 100_000,
                                steps: 100,
                                staged_bytes: 1024,
                                output_bytes: 4096,
                            },
                            rows: vec![PhasePreparationRow {
                                chart: charts[0].clone(),
                                support: bad_support,
                                schedule: PhaseRow {
                                    recipe: PhaseRecipe::ADenominator(PhaseShift::NegativePi),
                                    scale: 1.0,
                                    denominator_floor: 1.0,
                                    ratio_cap: 2.0,
                                    reduced_cap: 0.34_f32.next_down(),
                                    radius_numerator: 17,
                                    radius_denominator: 50,
                                    endpoint_error: 0.01,
                                    target: 0.01,
                                },
                                corners: bad_corners,
                                row_sign: None,
                            }],
                        },
                        source: PhaseSourceSpec::RealPair {
                            owner: &owner,
                            coordinates: [&a, &b],
                            semantic: [&source_a, &source_i],
                            bindings: [
                                std::slice::from_ref(&binding_a),
                                std::slice::from_ref(&binding_i),
                            ],
                            envelopes: [&envelopes_a, &envelopes_i],
                        },
                    },
                    &arithmetic,
                    &mut bad_account,
                );
                (bad_heap, bad_account, result)
            };
            assert!(bad_result.is_err());
        }
    }

    let mut exact_work = limits.clone();
    exact_work.work = admission_work + 7;
    let (mut exact_heap, mut exact_account, exact_result) = admit32(exact_work, 7)?;
    let exact_law = exact_result?;
    assert_eq!(exact_account.usage().work, admission_work + 7);
    exact_heap
        .release_retained_phase(exact_law, &mut exact_account)
        .map_err(|(error, _)| error)?;
    let mut short_work = limits.clone();
    short_work.work = admission_work + 6;
    let (_, short_account, short_result) = admit32(short_work, 7)?;
    assert!(short_result.is_err());
    assert!(short_account.usage().work > 7);
    for kind in [
        nrz_cas::limits::BudgetKind::StagedPayloadBytes,
        nrz_cas::limits::BudgetKind::OutputBytes,
    ] {
        let mut low = 0_u64;
        let mut high = 16_000_000_u64;
        while low + 1 < high {
            let middle = low + (high - low) / 2;
            let mut probe = limits.clone();
            match kind {
                nrz_cas::limits::BudgetKind::StagedPayloadBytes => {
                    probe.staged_payload_bytes = middle;
                }
                nrz_cas::limits::BudgetKind::OutputBytes => {
                    probe.output_bytes = middle;
                }
                _ => unreachable!(),
            }
            let (_, _, result) = admit32(probe, 0)?;
            if result.is_ok() {
                high = middle;
            } else {
                low = middle;
            }
        }
        let mut exact = limits.clone();
        let mut short = limits.clone();
        match kind {
            nrz_cas::limits::BudgetKind::StagedPayloadBytes => {
                exact.staged_payload_bytes = high;
                short.staged_payload_bytes = low;
            }
            nrz_cas::limits::BudgetKind::OutputBytes => {
                exact.output_bytes = high;
                short.output_bytes = low;
            }
            _ => unreachable!(),
        }
        let (_, _, exact_result) = admit32(exact, 0)?;
        assert!(exact_result.is_ok());
        let (_, short_account, short_result) = admit32(short, 0)?;
        assert!(short_result.is_err());
        assert!(short_account.usage().work > 0);
        assert_eq!(
            high,
            match kind {
                nrz_cas::limits::BudgetKind::StagedPayloadBytes => expected_staged,
                nrz_cas::limits::BudgetKind::OutputBytes => expected_output,
                _ => unreachable!(),
            }
        );
        assert_eq!(low, high - 1);
    }
    if chart_kind == PhaseChart::PositiveReal && !axis && !use_b_ratio {
        for mode in [1_u8, 2_u8] {
            graph_mode.set(mode);
            let mut low = 0_u64;
            let mut high = 16_000_000_u64;
            while low + 1 < high {
                let middle = low + (high - low) / 2;
                let mut probe = limits.clone();
                probe.staged_payload_bytes = middle;
                let succeeds = admit32(probe, 0).is_ok_and(|(_, _, result)| result.is_ok());
                if succeeds {
                    high = middle;
                } else {
                    low = middle;
                }
            }
            let mut exact = limits.clone();
            exact.staged_payload_bytes = high;
            let (_, _, admitted) = admit32(exact, 0)?;
            assert!(admitted.is_ok());
            let mut short = limits.clone();
            short.staged_payload_bytes = low;
            let refused = admit32(short, 0);
            assert!(refused.is_err() || refused.is_ok_and(|(_, _, result)| result.is_err()));
            assert_eq!(low, high - 1);
            assert_eq!(high, if mode == 1 { 49_119 } else { 49_247 });
        }
        graph_mode.set(0);
    }
    assert_eq!(law.format()?, 32);
    let operation = PreparedPhaseOperation::new(
        &law,
        PhaseOperationSource::RealPair {
            owner: &owner,
            coordinates: [&a, &b],
        },
        meaning.angle(),
        &arithmetic,
        &mut native_budget()?,
    )?;
    operation.authenticate(&law, meaning.angle(), &mut native_budget()?)?;
    if chart_kind == PhaseChart::PositiveReal && !axis && !use_b_ratio {
        admit_phase_member(
            &mut heap,
            &mut account,
            &law,
            PhaseOperationSource::RealPair {
                owner: &owner,
                coordinates: [&a, &b],
            },
            meaning.angle(),
            &arithmetic,
            [&binding_a.symbols, &binding_i.symbols],
        )?;
        let request = build_phase_request(
            &mut heap,
            &mut account,
            &law,
            PhaseOperationSource::RealPair {
                owner: &owner,
                coordinates: [&a, &b],
            },
            meaning.angle(),
            &arithmetic,
            [&binding_a.symbols, &binding_i.symbols],
        )?;
        phase_allocation_prefix(&mut heap, &mut account, request)?;
    }
    assert!(matches!(
        PreparedPhaseOperation::new(
            &law,
            PhaseOperationSource::RealPair {
                owner: &owner,
                coordinates: [&b, &a],
            },
            meaning.angle(),
            &arithmetic,
            &mut native_budget()?,
        ),
        Err(super::super::RetainedPhaseError::Loan(
            crate::loan::LoanError::TargetMismatch
        ))
    ));
    let point_angle = Descriptor::new(Kind::Angle, Measure::coherent(), Role::Point)?;
    assert!(
        PreparedPhaseOperation::new(
            &law,
            PhaseOperationSource::RealPair {
                owner: &owner,
                coordinates: [&a, &b],
            },
            &point_angle,
            &arithmetic,
            &mut native_budget()?,
        )
        .is_err()
    );
    let wrong_kind = a.descriptor().clone();
    assert!(
        PreparedPhaseOperation::new(
            &law,
            PhaseOperationSource::RealPair {
                owner: &owner,
                coordinates: [&a, &b],
            },
            &wrong_kind,
            &arithmetic,
            &mut native_budget()?,
        )
        .is_err()
    );
    let source_spec = |coordinates| PhaseSourceSpec::RealPair {
        owner: &owner,
        coordinates,
        semantic: [&source_a, &source_i],
        bindings: [
            std::slice::from_ref(&binding_a),
            std::slice::from_ref(&binding_i),
        ],
        envelopes: [&envelopes_a, &envelopes_i],
    };
    let empty_request = || PhasePreparationRequest {
        goals: &goals,
        max_degree: 2,
        pi_limits: PiLimits {
            work: 100_000,
            steps: 100,
            staged_bytes: 1024,
            output_bytes: 4096,
        },
        rows: vec![],
    };
    assert!(
        heap.prepare_retained_phase(
            &authority,
            PhasePreparationSpec::Binary32 {
                request: empty_request(),
                source: source_spec([&b, &a]),
            },
            &arithmetic,
            &mut account,
        )
        .is_err()
    );
    assert!(matches!(
        heap.prepare_retained_phase(
            &authority,
            PhasePreparationSpec::Binary32 {
                request: empty_request(),
                source: PhaseSourceSpec::RealPair {
                    owner: &owner,
                    coordinates: [&a, &b],
                    semantic: [&source_a, &source_i],
                    bindings: [
                        &[binding_a.clone(), binding_a.clone()],
                        std::slice::from_ref(&binding_i)
                    ],
                    envelopes: [&envelopes_a, &envelopes_i],
                },
            },
            &arithmetic,
            &mut account,
        ),
        Err(super::super::RetainedPhaseError::Loan(
            crate::loan::LoanError::UnsupportedContract
        ))
    ));
    let extra = heap.retain_retained_phase(&law, &mut account)?;
    assert!(
        operation
            .authenticate(&extra, meaning.angle(), &mut native_budget()?)
            .is_err()
    );
    let mut foreign = ExecutionAccount::new(native_budget()?)?;
    let (error, extra) = heap
        .release_retained_phase(extra, &mut foreign)
        .expect_err("foreign account cannot release a funded phase use");
    assert!(matches!(error, crate::loan::LoanError::ForeignAccount));
    heap.release_retained_phase(extra, &mut account)
        .map_err(|(error, _)| error)?;
    let attached = heap.retain_retained_phase(&law, &mut account)?;
    let mut shell = crate::loan::retained_law::RetainedLawAttachment::empty();
    shell.install_phase(attached);
    assert!(shell.phase().is_ok());
    assert!(matches!(
        shell.expm1(),
        Err(crate::loan::LoanError::WrongLoan)
    ));
    assert!(matches!(
        shell.dyadic_power(),
        Err(crate::loan::LoanError::WrongLoan)
    ));
    assert!(matches!(
        shell.sincos(),
        Err(crate::loan::LoanError::WrongLoan)
    ));
    shell.validate_current(&heap)?;
    drop(shell);
    heap.release_retained_phase(law, &mut account)
        .map_err(|(error, _)| error)?;
    let native64 = if chart_kind == PhaseChart::LowerLeft {
        vec![(-4.0_f64, -1.0_f64), (-4.0, 0.0), (-3.0, -1.0), (-3.0, 0.0)]
    } else {
        vec![(3.0_f64, if axis { 0.0_f64 } else { 4.0_f64 })]
    };
    let corners64 = native64
        .into_iter()
        .enumerate()
        .map(|(corner, (na, nb))| {
            Ok(CheckedPhaseEndpointPair::new(
                PhaseEndpointRequest {
                    support: Rc::clone(&support),
                    corner,
                    native: [
                        Enclosure::singleton(Finite::new(na)?),
                        Enclosure::singleton(Finite::new(nb)?),
                    ],
                    discrepancy: [Rational::zero(), Rational::zero()],
                },
                &mut native_budget()?,
            )?)
        })
        .collect::<TestResult<Vec<_>>>()?;
    let envelopes_a64 = [NumericalInputEnvelope {
        domain: if chart_kind == PhaseChart::LowerLeft {
            Enclosure::new(-4.0_f64, -3.0)?
        } else {
            Enclosure::new(0.0_f64, 4.0)?
        },
        diameter: if chart_kind == PhaseChart::LowerLeft {
            1.0
        } else {
            4.0
        },
    }];
    let current_envelopes64 = [NumericalInputEnvelope {
        domain: if chart_kind == PhaseChart::LowerLeft {
            Enclosure::new(-1.0_f64, 0.0)?
        } else {
            Enclosure::new(0.0_f64, 5.0)?
        },
        diameter: if chart_kind == PhaseChart::LowerLeft {
            1.0
        } else {
            5.0
        },
    }];
    let goals64 = [0.001_f64];
    let mut heap64 = Heap::new(HeapLimits::default())?;
    let mut account64 = ExecutionAccount::new(native_budget()?)?;
    let law64 = heap64.prepare_retained_phase(
        &authority,
        PhasePreparationSpec::Binary64 {
            request: PhasePreparationRequest {
                goals: &goals64,
                max_degree: if use_b_ratio { 5 } else { 2 },
                pi_limits: PiLimits {
                    work: 100_000,
                    steps: 100,
                    staged_bytes: 1024,
                    output_bytes: 4096,
                },
                rows: vec![PhasePreparationRow {
                    chart: charts[0].clone(),
                    support: Rc::clone(&support),
                    schedule: PhaseRow {
                        recipe: if use_b_ratio {
                            PhaseRecipe::BDenominator { positive_b: true }
                        } else {
                            PhaseRecipe::ADenominator(if chart_kind == PhaseChart::LowerLeft {
                                PhaseShift::NegativePi
                            } else {
                                PhaseShift::None
                            })
                        },
                        scale: 1.0,
                        denominator_floor: 1.0,
                        ratio_cap: 2.0,
                        reduced_cap: if use_b_ratio {
                            0.79_f64.next_down()
                        } else {
                            0.34_f64.next_down()
                        },
                        radius_numerator: if use_b_ratio { 4 } else { 17 },
                        radius_denominator: if use_b_ratio { 5 } else { 50 },
                        endpoint_error: if use_b_ratio { 0.1 } else { 0.01 },
                        target: if use_b_ratio { 0.1 } else { 0.01 },
                    },
                    corners: corners64,
                    row_sign: row_sign.clone(),
                }],
            },
            source: PhaseSourceSpec::RealPair {
                owner: &owner,
                coordinates: [&a, &b],
                semantic: [&source_a, &source_i],
                bindings: [
                    std::slice::from_ref(&binding_a),
                    std::slice::from_ref(&binding_i),
                ],
                envelopes: [&envelopes_a64, &current_envelopes64],
            },
        },
        &arithmetic,
        &mut account64,
    )?;
    assert_eq!(law64.format()?, 64);
    let operation64 = PreparedPhaseOperation::new(
        &law64,
        PhaseOperationSource::RealPair {
            owner: &owner,
            coordinates: [&a, &b],
        },
        meaning.angle(),
        &arithmetic,
        &mut native_budget()?,
    )?;
    operation64.authenticate(&law64, meaning.angle(), &mut native_budget()?)?;
    assert!(
        operation
            .authenticate(&law64, meaning.angle(), &mut native_budget()?)
            .is_err()
    );
    if chart_kind == PhaseChart::PositiveReal && !axis && !use_b_ratio {
        let request = build_phase_request(
            &mut heap64,
            &mut account64,
            &law64,
            PhaseOperationSource::RealPair {
                owner: &owner,
                coordinates: [&a, &b],
            },
            meaning.angle(),
            &arithmetic,
            [&binding_a.symbols, &binding_i.symbols],
        )?;
        phase_allocation_prefix(&mut heap64, &mut account64, request)?;
    }
    heap64
        .release_retained_phase(law64, &mut account64)
        .map_err(|(error, _)| error)?;
    assert!(matches!(
        heap64.reconcile_detached(&mut account64, 100_000, None),
        crate::loan::ScanOutcome::Complete
    ));
    assert!(matches!(
        heap.reconcile_detached(&mut account, 100_000, None),
        crate::loan::ScanOutcome::Complete
    ));
    Ok(())
}
