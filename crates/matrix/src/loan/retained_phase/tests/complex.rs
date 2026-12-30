// SPDX-License-Identifier: AGPL-3.0-only
//! A complete checked Complex phase reaches managed owner admission.

use super::super::operation::PhaseOperationSource;
use super::super::{PhasePreparationSpec, PhaseSourceSpec, PreparedPhaseOperation};
use crate::loan::ExecutionAccount;
use crate::{Heap, HeapLimits, NumericalInputEnvelope};
use nrz_bindings::readings::algebra as nrz_cas;
use nrz_bindings::readings::{
    CompanionParameters, CompanionReading, CompanionReadingKind, CoordinateFamily, EntryMeaning,
    PhysicalReading, ReadingDefinition, ReadingRelation,
};
use nrz_bindings::{
    BindingSymbols, CheckedComplexPhaseComponents, CheckedPhaseCorrespondence,
    CheckedPhaseEndpointPair, CheckedPhaseMeaning, CheckedPhasePreparationAuthority,
    CheckedPhaseSupport, CompanionKind, ComplexPhaseComponent, Descriptor, Dimension, Kind,
    Measure, PhaseAuthorityRequest, PhaseAuthorityStore, PhaseConsumer, PhaseEndpointRequest,
    PhasePreparationRequest, PhasePreparationRow, ReferenceDefinition, Role,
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
    Cas, FaultKind, Handle, PhaseArgument, PhaseArgumentChart, PhaseChart, PhaseCoverEvidence,
    PhaseNormalizationEvidence, PhaseSource, PhaseSourceGuards, Rational, Reference,
    check_phase_chart_signs_with_equalities, check_phase_source,
};
use nrz_scalar::{
    ArithmeticContext, Enclosure, Finite, PhaseRecipe, PhaseRow, PhaseShift, PiLimits,
};
use std::rc::Rc;

type TestResult<T = ()> = Result<T, Box<dyn std::error::Error>>;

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

/// A guarded Real selection proves Complex projections and reports admission exits.
/// ´test:unit:retained-phase-complex-authority´
#[test]
#[expect(
    clippy::many_single_char_names,
    reason = "algebraic names match the proof"
)]
#[expect(
    clippy::too_many_lines,
    reason = "the guarded physical reading and proof share one store"
)]
fn retained_phase_complex_authority() -> TestResult {
    let mut cas = Cas::new(native_budget()?.limits().clone())?;
    let matrix = Sort::Value(AtomicSort::Matrix {
        field: Field::Real,
        rows: Extent::Literal(2),
        columns: Extent::Literal(1),
    });
    let complex = Sort::Value(AtomicSort::Scalar(Field::Complex));
    let integer = Sort::Value(AtomicSort::Integer);
    let environment = nrz_cas::syntax::Environment {
        field: Field::Real,
        branch: nrz_cas::syntax::Branch::StrictReal,
        declarations: [
            ("z", matrix.clone()),
            ("c", complex.clone()),
            ("k", integer),
            ("v0", Sort::Value(AtomicSort::Scalar(Field::Real))),
            ("v1", matrix.clone()),
            (
                "p0",
                Sort::Value(AtomicSort::Matrix {
                    field: Field::Real,
                    rows: Extent::Literal(1),
                    columns: Extent::Literal(1),
                }),
            ),
            ("p1", matrix.clone()),
            (
                "r0",
                Sort::Value(AtomicSort::Matrix {
                    field: Field::Real,
                    rows: Extent::Literal(1),
                    columns: Extent::Literal(1),
                }),
            ),
            ("r1", matrix.clone()),
            (
                "e0",
                Sort::Value(AtomicSort::Matrix {
                    field: Field::Real,
                    rows: Extent::Literal(1),
                    columns: Extent::Literal(1),
                }),
            ),
            ("e1", matrix.clone()),
            (
                "q0",
                Sort::Value(AtomicSort::Matrix {
                    field: Field::Real,
                    rows: Extent::Literal(1),
                    columns: Extent::Literal(1),
                }),
            ),
            ("q1", matrix.clone()),
        ]
        .into_iter()
        .map(|(key, sort)| nrz_cas::syntax::Declaration {
            key: key.into(),
            display_name: key.into(),
            sort,
        })
        .collect(),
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
        &mut budget()?,
    )?;
    let header = nodes[0].clone();
    let ambient = nodes[1].clone();
    let family_context = nodes[2].clone();
    let symbol = |cas: &mut Cas, key: &str, sort: Sort| -> TestResult<Handle> {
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
                &mut budget()?,
            )?
            .pop()
            .ok_or("symbol")?)
    };
    let z = symbol(&mut cas, "z", matrix.clone())?;
    let c = symbol(&mut cas, "c", complex)?;
    let descriptor = Descriptor::new(
        Kind::Named(
            "impedance".into(),
            Box::new(Dimension::integers([2, 1, -3, -2, 0, 0, 0])?),
        ),
        Measure::coherent(),
        Role::Difference,
    )?;
    let entry = EntryMeaning::new(
        descriptor.clone(),
        ReferenceDefinition::unit("source", &descriptor)?,
        None,
        &mut budget()?,
    )?;
    let family = CoordinateFamily::new(
        &cas,
        &family_context,
        &z,
        vec![entry.clone(), entry.clone()],
        &mut budget()?,
    )?;
    let reading = Rc::new(PhysicalReading::define(
        &mut cas,
        &family,
        ReadingDefinition {
            symbol: c.clone(),
            selection: SelectionSpec::Column(0),
            map: AffineMap::identity(2, &mut budget()?)?,
            entries: vec![entry.clone(), entry],
        },
        &mut budget()?,
    )?);
    let scalar_real = Sort::Value(AtomicSort::Scalar(Field::Real));
    let matrix_one = Sort::Value(AtomicSort::Matrix {
        field: Field::Real,
        rows: Extent::Literal(1),
        columns: Extent::Literal(1),
    });
    let mut component_data = Vec::new();
    for index in 0..2_u32 {
        let component_symbol = symbol(
            &mut cas,
            &format!("v{index}"),
            if index == 1 {
                matrix.clone()
            } else {
                scalar_real.clone()
            },
        )?;
        let component = PhysicalReading::define(
            &mut cas,
            &family,
            ReadingDefinition {
                symbol: component_symbol,
                selection: if index == 1 {
                    SelectionSpec::Column(0)
                } else {
                    SelectionSpec::Entry(EntryIndex {
                        row: index,
                        column: 0,
                    })
                },
                map: AffineMap::identity(if index == 1 { 2 } else { 1 }, &mut budget()?)?,
                entries: if index == 1 {
                    reading.entries().to_vec()
                } else {
                    vec![reading.entries()[usize::try_from(index)?].clone()]
                },
            },
            &mut budget()?,
        )?;
        let mut companions = Vec::new();
        for (input, output, kind) in [
            (
                format!("p{index}"),
                format!("r{index}"),
                CompanionKind::DeterministicBound,
            ),
            (
                format!("e{index}"),
                format!("q{index}"),
                CompanionKind::NumericalError,
            ),
        ] {
            let component_matrix = if index == 1 {
                matrix.clone()
            } else {
                matrix_one.clone()
            };
            let input_symbol = symbol(&mut cas, &input, component_matrix.clone())?;
            let output_symbol = symbol(&mut cas, &output, component_matrix)?;
            let parameters = CompanionParameters::new(
                &cas,
                &family_context,
                &input_symbol,
                CompanionReadingKind::Radius(kind),
                std::slice::from_ref(&component),
                &mut budget()?,
            )?;
            companions.push(CompanionReading::define(
                &mut cas,
                &output_symbol,
                &parameters,
                std::slice::from_ref(&component),
                &mut budget()?,
            )?);
        }
        let left = reading.project(&mut cas, &[index], &mut budget()?)?;
        let right = component.project(&mut cas, &[index], &mut budget()?)?;
        let relation = ReadingRelation::prove(&mut cas, left, right, &mut budget()?)?;
        component_data.push((component, companions, relation));
    }
    let target = reading.node().clone();
    let a = term(
        &mut cas,
        &header,
        Operator::RealPart,
        std::slice::from_ref(&target),
    )?;
    let b = term(
        &mut cas,
        &header,
        Operator::ImagPart,
        std::slice::from_ref(&target),
    )?;
    let x = cas.select_entries(
        &z,
        &SelectionSpec::Entry(EntryIndex { row: 0, column: 0 }),
        &mut budget()?,
    )?;
    let y = cas.select_entries(
        &z,
        &SelectionSpec::Entry(EntryIndex { row: 1, column: 0 }),
        &mut budget()?,
    )?;
    let three = term(
        &mut cas,
        &header,
        Operator::Rational(Rational::from_ratio(3, 1, &mut budget()?)?),
        &[],
    )?;
    let four = term(
        &mut cas,
        &header,
        Operator::Rational(Rational::from_ratio(4, 1, &mut budget()?)?),
        &[],
    )?;
    let zero = term(&mut cas, &header, Operator::Rational(Rational::zero()), &[])?;
    let diff_x = term(
        &mut cas,
        &header,
        Operator::Sub,
        &[x.clone(), three.clone()],
    )?;
    let diff_y = term(&mut cas, &header, Operator::Sub, &[y.clone(), four.clone()])?;
    let mut domain = ambient;
    for diff in [&diff_x, &diff_y] {
        let predicate = predicate_term(
            &mut cas,
            &header,
            PredicateKind::Equal,
            &[diff.clone(), zero.clone()],
        )?;
        domain = cas
            .admit(
                &[Draft::Region(RegionDraft {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::GuardTrue {
                        base: Reference::Existing(domain),
                        predicate: Reference::Existing(predicate),
                    },
                })],
                &mut budget()?,
            )?
            .pop()
            .ok_or("guard")?;
    }
    let guarded = domain;
    let k = integer_term(&mut cas, &header, Operator::Free("k".into()), &[])?;
    let zero_int = integer_term(&mut cas, &header, Operator::Rational(Rational::zero()), &[])?;
    let one_int = integer_term(&mut cas, &header, Operator::Rational(Rational::one()), &[])?;
    let range = predicate_term(
        &mut cas,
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
        .ok_or("selector domain")?;
    let equal_k_zero = predicate_term(
        &mut cas,
        &header,
        PredicateKind::Equal,
        &[k.clone(), zero_int],
    )?;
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
        .ok_or("chart region")?;
    let defined_conditions = [target.clone(), a.clone(), b.clone(), x.clone(), y.clone()]
        .iter()
        .map(|value| {
            predicate_term(
                &mut cas,
                &header,
                PredicateKind::Defined,
                std::slice::from_ref(value),
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
    let root = cas
        .admit(
            &[Draft::Context(ContextDraft::Root {
                header: Reference::Existing(header.clone()),
                admissible: Reference::Existing(domain.clone()),
                assumptions: defined_conditions
                    .iter()
                    .enumerate()
                    .map(|(index, condition)| nrz_cas::domain::AssumptionDraft {
                        key: format!("defined-{index}"),
                        condition: Reference::Existing(condition.clone()),
                    })
                    .collect(),
            })],
            &mut budget()?,
        )?
        .pop()
        .ok_or("root")?;
    let chart_context = cas
        .admit(
            &[Draft::Context(ContextDraft::Root {
                header: Reference::Existing(header.clone()),
                admissible: Reference::Existing(chart_region.clone()),
                assumptions: defined_conditions
                    .iter()
                    .enumerate()
                    .map(|(index, condition)| nrz_cas::domain::AssumptionDraft {
                        key: format!("defined-{index}"),
                        condition: Reference::Existing(condition.clone()),
                    })
                    .collect(),
            })],
            &mut budget()?,
        )?
        .pop()
        .ok_or("chart context")?;
    let five = term(
        &mut cas,
        &header,
        Operator::Rational(Rational::from_ratio(5, 1, &mut budget()?)?),
        &[],
    )?;
    let square = |cas: &mut Cas, value: &Handle| -> TestResult<Handle> {
        term(
            cas,
            &header,
            Operator::IntegerPower(2),
            std::slice::from_ref(value),
        )
    };
    let a2 = square(&mut cas, &a)?;
    let b2 = square(&mut cas, &b)?;
    let three2 = square(&mut cas, &three)?;
    let four2 = square(&mut cas, &four)?;
    let five2 = square(&mut cas, &five)?;
    let sum = term(&mut cas, &header, Operator::Add, &[a2.clone(), b2.clone()])?;
    let mid = term(
        &mut cas,
        &header,
        Operator::Add,
        &[three2.clone(), b2.clone()],
    )?;
    let constants = term(
        &mut cas,
        &header,
        Operator::Add,
        &[three2.clone(), four2.clone()],
    )?;
    let eq = |rule: Primitive,
              left: Handle,
              right: Handle,
              premises: Vec<u32>,
              certificate: Certificate| ApplicationDraft {
        rule,
        context: root.clone(),
        conclusion: Statement::Equality {
            left,
            right,
            domain: domain.clone(),
            domain_contract: DomainContract::DefinedAndEqual,
        },
        premises,
        substitutions: Vec::new(),
        certificate,
    };
    let hypothesis = |slot: u32, predicate: Handle| ApplicationDraft {
        rule: Primitive::ContextHypothesis,
        context: root.clone(),
        conclusion: Statement::PredicateFact {
            region: domain.clone(),
            predicate,
        },
        premises: Vec::new(),
        substitutions: Vec::new(),
        certificate: Certificate::Hypothesis(nrz_cas::domain::HypothesisRef {
            context: root.clone(),
            slot,
        }),
    };
    let sign_zero = |subject: Handle| {
        Certificate::Solve(Box::new(SolveCertificate::RealSign(CertificateRealSign {
            subject: subject.clone(),
            region: domain.clone(),
            steps: vec![RealSignStep {
                rule: RealSignRule::Hypothesis,
                subject,
                conclusion: RealSignConclusion::Zero,
                arguments: Vec::new(),
                premises: Vec::new(),
                exponent: 0,
            }],
            root: 0,
        })))
    };
    let steps = vec![
        hypothesis(3, defined_conditions[3].clone()),
        hypothesis(4, defined_conditions[4].clone()),
        eq(
            Primitive::Solve(SolveSchema::RealSign),
            x.clone(),
            three.clone(),
            vec![0],
            sign_zero(diff_x.clone()),
        ),
        eq(
            Primitive::Solve(SolveSchema::RealSign),
            y.clone(),
            four.clone(),
            vec![1],
            sign_zero(diff_y),
        ),
        eq(
            Primitive::Jets,
            a.clone(),
            x.clone(),
            vec![],
            Certificate::None,
        ),
        eq(Primitive::Jets, b.clone(), y, vec![], Certificate::None),
        eq(
            Primitive::Transitivity,
            a.clone(),
            three.clone(),
            vec![4, 2],
            Certificate::None,
        ),
        eq(
            Primitive::Transitivity,
            b.clone(),
            four,
            vec![5, 3],
            Certificate::None,
        ),
        eq(
            Primitive::Congruence,
            a2,
            three2,
            vec![6],
            Certificate::Congruence(vec![0]),
        ),
        eq(
            Primitive::Congruence,
            b2,
            four2,
            vec![7],
            Certificate::Congruence(vec![0]),
        ),
        eq(
            Primitive::Congruence,
            sum.clone(),
            mid.clone(),
            vec![8],
            Certificate::Congruence(vec![0]),
        ),
        eq(
            Primitive::Congruence,
            mid,
            constants.clone(),
            vec![9],
            Certificate::Congruence(vec![1]),
        ),
        eq(
            Primitive::Transitivity,
            sum.clone(),
            constants.clone(),
            vec![10, 11],
            Certificate::None,
        ),
        eq(
            Primitive::Symmetry,
            constants.clone(),
            sum.clone(),
            vec![12],
            Certificate::None,
        ),
        eq(
            Primitive::RationalIdentity,
            five2,
            constants,
            vec![],
            Certificate::None,
        ),
        eq(
            Primitive::Transitivity,
            square(&mut cas, &five)?,
            sum,
            vec![14, 13],
            Certificate::None,
        ),
    ];
    let normalization = cas.check_proof(&root, &steps, &mut budget()?)?;
    assert_eq!(normalization.judgment().context, root);
    let defined_target = cas.check_proof(
        &root,
        &[hypothesis(0, defined_conditions[0].clone())],
        &mut budget()?,
    )?;
    let defined_a = cas.check_proof(
        &root,
        &[hypothesis(1, defined_conditions[1].clone())],
        &mut budget()?,
    )?;
    let defined_b = cas.check_proof(
        &root,
        &[hypothesis(2, defined_conditions[2].clone())],
        &mut budget()?,
    )?;
    let positive_rho = cas.prove_strict_sign(&root, &five, &mut budget()?)?;
    let chart_a = cas.prove_strict_sign(&chart_context, &three, &mut budget()?)?;
    let chart_steps = [
        ApplicationDraft {
            rule: Primitive::ContextHypothesis,
            context: chart_context.clone(),
            conclusion: Statement::PredicateFact {
                region: chart_region.clone(),
                predicate: defined_conditions[3].clone(),
            },
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: Certificate::Hypothesis(nrz_cas::domain::HypothesisRef {
                context: chart_context.clone(),
                slot: 3,
            }),
        },
        ApplicationDraft {
            rule: Primitive::Solve(SolveSchema::RealSign),
            context: chart_context.clone(),
            conclusion: Statement::Equality {
                left: x.clone(),
                right: three.clone(),
                domain: chart_region.clone(),
                domain_contract: DomainContract::DefinedAndEqual,
            },
            premises: vec![0],
            substitutions: Vec::new(),
            certificate: Certificate::Solve(Box::new(SolveCertificate::RealSign(
                CertificateRealSign {
                    subject: diff_x.clone(),
                    region: chart_region.clone(),
                    steps: vec![RealSignStep {
                        rule: RealSignRule::Hypothesis,
                        subject: diff_x,
                        conclusion: RealSignConclusion::Zero,
                        arguments: Vec::new(),
                        premises: Vec::new(),
                        exponent: 0,
                    }],
                    root: 0,
                },
            ))),
        },
        ApplicationDraft {
            rule: Primitive::Jets,
            context: chart_context.clone(),
            conclusion: Statement::Equality {
                left: a.clone(),
                right: x,
                domain: chart_region.clone(),
                domain_contract: DomainContract::DefinedAndEqual,
            },
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: Certificate::None,
        },
        ApplicationDraft {
            rule: Primitive::Transitivity,
            context: chart_context.clone(),
            conclusion: Statement::Equality {
                left: a.clone(),
                right: three.clone(),
                domain: chart_region.clone(),
                domain_contract: DomainContract::DefinedAndEqual,
            },
            premises: vec![2, 1],
            substitutions: Vec::new(),
            certificate: Certificate::None,
        },
    ];
    let chart_equality = cas.check_proof(&chart_context, &chart_steps, &mut budget()?)?;
    let source = check_phase_source(
        &cas,
        PhaseSource::ComplexTarget {
            target: target.clone(),
            a,
            b,
        },
        &mut budget()?,
    )?;
    let chart = check_phase_chart_signs_with_equalities(
        &cas,
        &source,
        &chart_context,
        PhaseChart::PositiveReal,
        Some(&chart_a),
        Some(&chart_equality),
        None,
        None,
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
        &mut cas,
        &root,
        Statement::Subset {
            subset: chart_region.clone(),
            superset: domain.clone(),
        },
    )?;
    let argument = PhaseArgument {
        source: source.source().clone(),
        context: root.clone(),
        domain: domain.clone(),
        rho: five.clone(),
        charts: vec![PhaseArgumentChart {
            chart: PhaseChart::PositiveReal,
            context: chart_context,
            region: chart_region.clone(),
        }],
    };
    let witness = cas.trig_phase_argument(
        argument.clone(),
        &[
            defined_target.clone(),
            defined_a.clone(),
            defined_b.clone(),
            positive_rho.clone(),
            normalization.clone(),
            chart_a,
            chart_equality,
            cover.clone(),
            subset.clone(),
        ],
        &mut budget()?,
    )?;
    let extra_context = cas
        .admit(
            &[Draft::Context(ContextDraft::Root {
                header: Reference::Existing(header.clone()),
                admissible: Reference::Existing(chart_region),
                assumptions: defined_conditions
                    .iter()
                    .enumerate()
                    .map(|(index, condition)| nrz_cas::domain::AssumptionDraft {
                        key: if index == 3 {
                            "defined-3-foreign".into()
                        } else {
                            format!("defined-{index}")
                        },
                        condition: Reference::Existing(condition.clone()),
                    })
                    .collect(),
            })],
            &mut budget()?,
        )?
        .pop()
        .ok_or("extra chart context")?;
    let mut extra_steps = chart_steps.to_vec();
    for step in &mut extra_steps {
        step.context = extra_context.clone();
    }
    if let Certificate::Hypothesis(reference) = &mut extra_steps[0].certificate {
        reference.context = extra_context.clone();
    }
    let extra_equality = cas.check_proof(&extra_context, &extra_steps, &mut budget()?)?;
    let extra_sign = cas.prove_strict_sign(&extra_context, &three, &mut budget()?)?;
    let extra_chart = check_phase_chart_signs_with_equalities(
        &cas,
        &source,
        &extra_context,
        PhaseChart::PositiveReal,
        Some(&extra_sign),
        Some(&extra_equality),
        None,
        None,
        &mut budget()?,
    )?;
    let fault = nrz_cas::check_phase_chart_cover(
        &cas,
        &source,
        &root,
        &domain,
        PhaseCoverEvidence {
            charts: &[extra_chart],
            cover: &cover,
            subsets: std::slice::from_ref(&subset),
            disjoint: &[],
        },
        &mut budget()?,
    )
    .expect_err("unmatched chart assumption");
    assert!(matches!(
        fault.kind,
        FaultKind::Invalid(nrz_cas::InvalidCode::PhaseChartMismatch)
    ));
    let mut extra_argument = argument;
    extra_argument.charts[0].context = extra_context;
    let fault = cas
        .trig_phase_argument(
            extra_argument,
            &[
                defined_target.clone(),
                defined_a.clone(),
                defined_b.clone(),
                positive_rho.clone(),
                normalization.clone(),
                extra_sign,
                extra_equality,
                cover.clone(),
                subset.clone(),
            ],
            &mut budget()?,
        )
        .expect_err("unmatched phase-argument assumption");
    assert!(matches!(
        fault.kind,
        FaultKind::Invalid(nrz_cas::InvalidCode::Context)
    ));
    let attached =
        CheckedPhaseCorrespondence::complex_reading(&cas, &reading, &source, &mut budget()?)?;
    let angle = Descriptor::new(Kind::Angle, Measure::coherent(), Role::Difference)?;
    let meaning = CheckedPhaseMeaning::impedance(
        &cas,
        attached,
        witness.clone(),
        angle.clone(),
        &mut budget()?,
    )?;
    assert_eq!(meaning.consumer(), PhaseConsumer::Impedance);
    let equal_reading = Rc::new(reading.as_ref().clone());
    let equal_attachment =
        CheckedPhaseCorrespondence::complex_reading(&cas, &equal_reading, &source, &mut budget()?)?;
    let equal_meaning =
        CheckedPhaseMeaning::impedance(&cas, equal_attachment, witness, angle, &mut budget()?)?;
    let swapped = Rc::new(PhysicalReading::define(
        &mut cas,
        &family,
        ReadingDefinition {
            symbol: c,
            selection: SelectionSpec::Column(0),
            map: AffineMap::new(
                2,
                2,
                vec![
                    Rational::zero(),
                    Rational::one(),
                    Rational::one(),
                    Rational::zero(),
                ],
                vec![Rational::zero(), Rational::zero()],
                &mut budget()?,
            )?,
            entries: vec![reading.entries()[0].clone(), reading.entries()[1].clone()],
        },
        &mut budget()?,
    )?);
    assert!(
        CheckedPhaseCorrespondence::complex_reading(&cas, &swapped, &source, &mut budget()?,)
            .is_err()
    );
    let cas = Rc::new(cas);
    let component_symbols = component_data
        .iter()
        .map(|(component, companions, _)| {
            BindingSymbols::from_reading(Rc::clone(&cas), component, &mut budget()?)?
                .with_reading_companions(&[&companions[0], &companions[1]], &mut budget()?)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let charts = [chart];
    let subsets = [subset];
    let authority = Rc::new(CheckedPhasePreparationAuthority::new(
        PhaseAuthorityStore::Complex(Rc::clone(&cas)),
        &meaning,
        PhaseAuthorityRequest {
            source_guards: PhaseSourceGuards::ComplexTarget {
                target: &defined_target,
                a: &defined_a,
                b: &defined_b,
            },
            normalization: PhaseNormalizationEvidence {
                context: &root,
                domain: &domain,
                rho: &five,
                positive: &positive_rho,
                equality: &normalization,
            },
            cover: PhaseCoverEvidence {
                charts: &charts,
                cover: &cover,
                subsets: &subsets,
                disjoint: &[],
            },
        },
        &mut native_budget()?,
    )?);
    let observer =
        super::layout_events::LayoutObserver::new("complex phase components", "metadata-visit");
    let mut component_budget = native_budget()?;
    let components = Rc::new(crate::observer_dispatch::with_observer(
        observer.clone(),
        || {
            tracing::callsite::rebuild_interest_cache();
            CheckedComplexPhaseComponents::new(
                &authority,
                &reading,
                [
                    ComplexPhaseComponent {
                        symbols: &component_symbols[0],
                        entry: 0,
                        relation: &component_data[0].2,
                    },
                    ComplexPhaseComponent {
                        symbols: &component_symbols[1],
                        entry: 1,
                        relation: &component_data[1].2,
                    },
                ],
                &mut component_budget,
            )
        },
    )?);
    assert_eq!(components.selection(1), Some(1));
    assert!(components.direct_bytes() > 0);
    let mut swapped_budget = native_budget()?;
    assert!(
        crate::observer_dispatch::with_observer(observer.clone(), || {
            tracing::callsite::rebuild_interest_cache();
            CheckedComplexPhaseComponents::new(
                &authority,
                &reading,
                [
                    ComplexPhaseComponent {
                        symbols: &component_symbols[1],
                        entry: 1,
                        relation: &component_data[1].2,
                    },
                    ComplexPhaseComponent {
                        symbols: &component_symbols[0],
                        entry: 0,
                        relation: &component_data[0].2,
                    },
                ],
                &mut swapped_budget,
            )
        })
        .is_err()
    );
    observer.assert_both();
    assert!(
        CheckedComplexPhaseComponents::new(
            &authority,
            &equal_reading,
            [
                ComplexPhaseComponent {
                    symbols: &component_symbols[0],
                    entry: 0,
                    relation: &component_data[0].2
                },
                ComplexPhaseComponent {
                    symbols: &component_symbols[1],
                    entry: 1,
                    relation: &component_data[1].2
                },
            ],
            &mut native_budget()?,
        )
        .is_err()
    );
    let three_value = Rational::from_ratio(3, 1, &mut budget()?)?;
    let four_value = Rational::from_ratio(4, 1, &mut budget()?)?;
    let support = Rc::new(CheckedPhaseSupport::complex_reading(
        Rc::clone(&authority),
        0,
        &reading,
        [
            [three_value.clone(), three_value],
            [four_value.clone(), four_value],
        ],
        &mut native_budget()?,
    )?);
    assert!(support.is_conditional());
    support.check_expected(&authority, &mut native_budget()?)?;
    assert!(
        authority
            .check_expected(&equal_meaning, &mut native_budget()?)
            .is_err()
    );
    for replacement in [&equal_reading, &swapped] {
        assert!(
            CheckedPhaseSupport::complex_reading(
                Rc::clone(&authority),
                0,
                replacement,
                std::array::from_fn(|i| std::array::from_fn(|j| (*support.bounds()[i][j]).clone())),
                &mut native_budget()?,
            )
            .is_err()
        );
    }
    let arithmetic = ArithmeticContext::new()?;
    let native = [
        Enclosure::singleton(Finite::new(3.0_f32)?),
        Enclosure::singleton(Finite::new(4.0_f32)?),
    ];
    let endpoint = CheckedPhaseEndpointPair::new(
        PhaseEndpointRequest {
            support: Rc::clone(&support),
            corner: 0,
            native,
            discrepancy: [Rational::zero(), Rational::zero()],
        },
        &mut native_budget()?,
    )?;
    let target = 0.01_f32;
    let schedule = PhaseRow {
        recipe: PhaseRecipe::ADenominator(PhaseShift::None),
        scale: 1.0,
        denominator_floor: 1.0,
        ratio_cap: 2.0,
        reduced_cap: 0.34_f32.next_down(),
        radius_numerator: 17,
        radius_denominator: 50,
        endpoint_error: target,
        target,
    };
    let goals = [0.001_f32];
    let mut heap = Heap::new(HeapLimits::default())?;
    let mut limits = native_budget()?.limits().clone();
    limits.output_bytes = 16_000_000;
    limits.staged_payload_bytes = 16_000_000;
    let mut account = ExecutionAccount::new(Budget::new(limits)?)?;
    let law = heap.prepare_retained_phase(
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
                    support: Rc::clone(&support),
                    schedule,
                    corners: vec![endpoint],
                    row_sign: None,
                }],
            },
            source: PhaseSourceSpec::ComplexReading { reading: &reading },
        },
        &arithmetic,
        &mut account,
    )?;
    assert_eq!(account.usage().work, 38_266_901);
    assert_eq!(law.format()?, 32);
    let operation = PreparedPhaseOperation::new(
        &law,
        PhaseOperationSource::ComplexReading(&reading),
        meaning.angle(),
        &arithmetic,
        &mut native_budget()?,
    )?;
    operation.authenticate(&law, meaning.angle(), &mut native_budget()?)?;
    let rejected_use = heap.retain_retained_phase(&law, &mut account)?;
    let rejected_operation = PreparedPhaseOperation::new(
        &rejected_use,
        PhaseOperationSource::ComplexReading(&reading),
        meaning.angle(),
        &arithmetic,
        &mut native_budget()?,
    )?;
    let rejected_request = crate::loan::PhaseApplicationRequest::binary32(
        rejected_operation,
        rejected_use,
        0,
        0,
        1,
        1,
        Vec::new(),
        Vec::new(),
        0.01,
        crate::ExecutionLimits::new(1, 1_000_000, 1_000_000),
    );
    assert!(matches!(
        rejected_request.authenticate_sources(
            &[] as &[crate::loan::GeneralInputUse; 0],
            account.identity,
            &mut native_budget()?,
            &mut 0,
        ),
        Err(crate::loan::LoanError::UnsupportedContract)
    ));
    let crate::loan::retained_phase::application::Application::Binary32(inner) =
        rejected_request.inner
    else {
        unreachable!()
    };
    heap.release_retained_phase(inner.law, &mut account)
        .map_err(|(error, _)| error)?;
    assert!(
        PreparedPhaseOperation::new(
            &law,
            PhaseOperationSource::ComplexReading(&equal_reading),
            meaning.angle(),
            &arithmetic,
            &mut native_budget()?,
        )
        .is_err()
    );
    assert!(
        PreparedPhaseOperation::new(
            &law,
            PhaseOperationSource::ComplexReading(&swapped),
            meaning.angle(),
            &arithmetic,
            &mut native_budget()?,
        )
        .is_err()
    );
    assert!(
        PreparedPhaseOperation::new(
            &law,
            PhaseOperationSource::ComplexReading(&reading),
            &descriptor,
            &arithmetic,
            &mut native_budget()?,
        )
        .is_err()
    );
    let point_angle = Descriptor::new(Kind::Angle, Measure::coherent(), Role::Point)?;
    assert!(
        PreparedPhaseOperation::new(
            &law,
            PhaseOperationSource::ComplexReading(&reading),
            &point_angle,
            &arithmetic,
            &mut native_budget()?,
        )
        .is_err()
    );
    let next = heap.retain_retained_phase(&law, &mut account)?;
    assert!(
        operation
            .authenticate(&next, meaning.angle(), &mut native_budget()?)
            .is_err()
    );
    let mut foreign = ExecutionAccount::new(native_budget()?)?;
    let prior = foreign.usage().work;
    let (error, next) = heap
        .release_retained_phase(next, &mut foreign)
        .expect_err("foreign account cannot release a funded phase use");
    assert!(matches!(error, crate::loan::LoanError::ForeignAccount));
    assert_eq!(foreign.usage().work, prior + 1);
    heap.release_retained_phase(next, &mut account)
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
    let endpoint64 = CheckedPhaseEndpointPair::new(
        PhaseEndpointRequest {
            support: Rc::clone(&support),
            corner: 0,
            native: [
                Enclosure::singleton(Finite::new(3.0_f64)?),
                Enclosure::singleton(Finite::new(4.0_f64)?),
            ],
            discrepancy: [Rational::zero(), Rational::zero()],
        },
        &mut native_budget()?,
    )?;
    let goals64 = [0.001_f64];
    let law64 = heap.prepare_retained_phase(
        &authority,
        PhasePreparationSpec::Binary64 {
            request: PhasePreparationRequest {
                goals: &goals64,
                max_degree: 2,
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
                        recipe: PhaseRecipe::ADenominator(PhaseShift::None),
                        scale: 1.0,
                        denominator_floor: 1.0,
                        ratio_cap: 2.0,
                        reduced_cap: 0.34_f64.next_down(),
                        radius_numerator: 17,
                        radius_denominator: 50,
                        endpoint_error: 0.01,
                        target: 0.01,
                    },
                    corners: vec![endpoint64],
                    row_sign: None,
                }],
            },
            source: PhaseSourceSpec::ComplexReading { reading: &reading },
        },
        &arithmetic,
        &mut account,
    )?;
    assert_eq!(law64.format()?, 64);
    let operation64 = PreparedPhaseOperation::new(
        &law64,
        PhaseOperationSource::ComplexReading(&reading),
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
    heap.release_retained_phase(law64, &mut account)
        .map_err(|(error, _)| error)?;
    let component_endpoint64 = CheckedPhaseEndpointPair::new(
        PhaseEndpointRequest {
            support: Rc::clone(&support),
            corner: 0,
            native: [
                Enclosure::singleton(Finite::new(3.0_f64)?),
                Enclosure::singleton(Finite::new(4.0_f64)?),
            ],
            discrepancy: [Rational::zero(), Rational::zero()],
        },
        &mut native_budget()?,
    )?;
    let component_law64 = heap.prepare_retained_phase(
        &authority,
        PhasePreparationSpec::Binary64 {
            request: PhasePreparationRequest {
                goals: &goals64,
                max_degree: 2,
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
                        recipe: PhaseRecipe::ADenominator(PhaseShift::None),
                        scale: 1.0,
                        denominator_floor: 1.0,
                        ratio_cap: 2.0,
                        reduced_cap: 0.34_f64.next_down(),
                        radius_numerator: 17,
                        radius_denominator: 50,
                        endpoint_error: 0.01,
                        target: 0.01,
                    },
                    corners: vec![component_endpoint64],
                    row_sign: None,
                }],
            },
            source: PhaseSourceSpec::ComplexComponents {
                reading: &reading,
                components: &components,
                envelopes: [
                    NumericalInputEnvelope {
                        domain: Enclosure::new(0.0_f64, 5.0)?,
                        diameter: 5.0,
                    },
                    NumericalInputEnvelope {
                        domain: Enclosure::new(0.0_f64, 5.0)?,
                        diameter: 5.0,
                    },
                ],
            },
        },
        &arithmetic,
        &mut account,
    )?;
    super::real_pair::admit_phase_member(
        &mut heap,
        &mut account,
        &component_law64,
        PhaseOperationSource::ComplexReading(&reading),
        meaning.angle(),
        &arithmetic,
        [
            components.symbols(0).ok_or("real component")?,
            components.symbols(1).ok_or("imaginary component")?,
        ],
    )?;
    heap.release_retained_phase(component_law64, &mut account)
        .map_err(|(error, _)| error)?;
    let endpoint = CheckedPhaseEndpointPair::new(
        PhaseEndpointRequest {
            support: Rc::clone(&support),
            corner: 0,
            native: [
                Enclosure::singleton(Finite::new(3.0_f32)?),
                Enclosure::singleton(Finite::new(4.0_f32)?),
            ],
            discrepancy: [Rational::zero(), Rational::zero()],
        },
        &mut native_budget()?,
    )?;
    let invalid_endpoint = CheckedPhaseEndpointPair::new(
        PhaseEndpointRequest {
            support: Rc::clone(&support),
            corner: 0,
            native: [
                Enclosure::singleton(Finite::new(3.0_f32)?),
                Enclosure::singleton(Finite::new(4.0_f32)?),
            ],
            discrepancy: [Rational::zero(), Rational::zero()],
        },
        &mut native_budget()?,
    )?;
    assert!(matches!(
        heap.prepare_retained_phase(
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
                        support: Rc::clone(&support),
                        schedule,
                        corners: vec![invalid_endpoint],
                        row_sign: None,
                    }],
                },
                source: PhaseSourceSpec::ComplexComponents {
                    reading: &reading,
                    components: &components,
                    envelopes: [
                        NumericalInputEnvelope {
                            domain: Enclosure::new(0.0_f32, 5.0)?,
                            diameter: f32::NAN,
                        },
                        NumericalInputEnvelope {
                            domain: Enclosure::new(0.0_f32, 5.0)?,
                            diameter: 5.0,
                        },
                    ],
                },
            },
            &arithmetic,
            &mut account,
        ),
        Err(super::super::RetainedPhaseError::Loan(
            crate::loan::LoanError::UnsupportedContract
        ))
    ));
    let component_law = heap.prepare_retained_phase(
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
                    support: Rc::clone(&support),
                    schedule,
                    corners: vec![endpoint],
                    row_sign: None,
                }],
            },
            source: PhaseSourceSpec::ComplexComponents {
                reading: &reading,
                components: &components,
                envelopes: [
                    NumericalInputEnvelope {
                        domain: Enclosure::new(0.0_f32, 5.0)?,
                        diameter: 5.0,
                    },
                    NumericalInputEnvelope {
                        domain: Enclosure::new(0.0_f32, 5.0)?,
                        diameter: 5.0,
                    },
                ],
            },
        },
        &arithmetic,
        &mut account,
    )?;
    let component_operation = PreparedPhaseOperation::new(
        &component_law,
        PhaseOperationSource::ComplexReading(&reading),
        meaning.angle(),
        &arithmetic,
        &mut native_budget()?,
    )?;
    component_operation.authenticate(&component_law, meaning.angle(), &mut native_budget()?)?;
    super::real_pair::admit_phase_member(
        &mut heap,
        &mut account,
        &component_law,
        PhaseOperationSource::ComplexReading(&reading),
        meaning.angle(),
        &arithmetic,
        [
            components.symbols(0).ok_or("real component")?,
            components.symbols(1).ok_or("imaginary component")?,
        ],
    )?;
    heap.release_retained_phase(component_law, &mut account)
        .map_err(|(error, _)| error)?;
    assert!(matches!(
        heap.reconcile_detached(&mut account, 100_000, None),
        crate::loan::ScanOutcome::Complete
    ));
    drop((cas, support, authority));
    Ok(())
}
