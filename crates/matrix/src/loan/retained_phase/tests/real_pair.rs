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
    SolveSchema, SolveStatement, StatementRealSign,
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
#[expect(
    clippy::too_many_arguments,
    reason = "the proof context and chart are distinct"
)]
fn real_phase_proofs(
    cas: &mut Cas,
    semantic: &Handle,
    a_coordinate: &Handle,
    b_coordinate: &Handle,
    i_coordinate: &Handle,
    chart_kind: PhaseChart,
    need_b_sign: bool,
    axis_recipe: bool,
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
        if axis_recipe {
            guards.push(predicate_term(
                cas,
                &header,
                PredicateKind::Equal,
                &[b_coordinate.clone(), zero.clone()],
            )?);
        } else {
            guards.push(predicate_term(
                cas,
                &header,
                PredicateKind::Positive,
                std::slice::from_ref(i_coordinate),
            )?);
        }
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
    let row_sign = if axis_recipe {
        Some(cas.check_proof(
            &chart_context,
            &[ApplicationDraft {
                rule: Primitive::Solve(SolveSchema::RealSign),
                context: chart_context.clone(),
                conclusion: Statement::Solve(Box::new(SolveStatement::RealSign(
                    StatementRealSign {
                        subject: b_coordinate.clone(),
                        region: chart_region.clone(),
                        conclusion: RealSignConclusion::Zero,
                    },
                ))),
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate: Certificate::Solve(Box::new(SolveCertificate::RealSign(
                    CertificateRealSign {
                        subject: b_coordinate.clone(),
                        region: chart_region.clone(),
                        steps: vec![RealSignStep {
                            rule: RealSignRule::Hypothesis,
                            subject: b_coordinate.clone(),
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
        )?)
    } else if need_b_sign {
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

#[derive(Debug)]
struct CutProofs {
    witness: nrz_cas::proof::VerifiedWitness,
    charts: Vec<nrz_cas::CheckedPhaseChart>,
    root: Handle,
    domain: Handle,
    rho: Handle,
    defined_a: nrz_cas::proof::VerifiedWitness,
    defined_b: nrz_cas::proof::VerifiedWitness,
    positive_rho: nrz_cas::proof::VerifiedWitness,
    equality: nrz_cas::proof::VerifiedWitness,
    cover: nrz_cas::proof::VerifiedWitness,
    subsets: Vec<nrz_cas::proof::VerifiedWitness>,
    disjoint: Vec<nrz_cas::proof::VerifiedWitness>,
    coordinate_proof: nrz_cas::proof::VerifiedWitness,
}

fn cut_guard(
    cas: &mut Cas,
    header: &Handle,
    base: &Handle,
    predicate: &Handle,
) -> TestResult<Handle> {
    Ok(cas
        .admit(
            &[Draft::Region(RegionDraft {
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::GuardTrue {
                    base: Reference::Existing(base.clone()),
                    predicate: Reference::Existing(predicate.clone()),
                },
            })],
            &mut budget()?,
        )?
        .pop()
        .ok_or("cut guard")?)
}

fn cut_context(
    cas: &mut Cas,
    header: &Handle,
    region: &Handle,
    assumptions: &[Handle],
) -> TestResult<Handle> {
    Ok(cas
        .admit(
            &[Draft::Context(ContextDraft::Root {
                header: Reference::Existing(header.clone()),
                admissible: Reference::Existing(region.clone()),
                assumptions: assumptions
                    .iter()
                    .enumerate()
                    .map(|(index, condition)| nrz_cas::domain::AssumptionDraft {
                        key: format!("cut{index}"),
                        condition: Reference::Existing(condition.clone()),
                    })
                    .collect(),
            })],
            &mut budget()?,
        )?
        .pop()
        .ok_or("cut context")?)
}

#[expect(
    clippy::too_many_lines,
    reason = "the three exact chart sign regions share one proof graph"
)]
fn three_chart_phase_proofs(
    cas: &mut Cas,
    semantic: &Handle,
    a: &Handle,
    b: &Handle,
    i: &Handle,
) -> TestResult<CutProofs> {
    let base = cas.admissible_region(semantic, &mut budget()?)?;
    let header = cas.expression_header(a, &mut budget()?)?;
    let rho = term(cas, &header, Operator::Free("rho".into()), &[])?;
    let a2 = term(
        cas,
        &header,
        Operator::IntegerPower(2),
        std::slice::from_ref(a),
    )?;
    let b2 = term(
        cas,
        &header,
        Operator::IntegerPower(2),
        std::slice::from_ref(b),
    )?;
    let rho2 = term(
        cas,
        &header,
        Operator::IntegerPower(2),
        std::slice::from_ref(&rho),
    )?;
    let sum = term(cas, &header, Operator::Add, &[a2, b2])?;
    let diff = term(cas, &header, Operator::Sub, &[rho2.clone(), sum.clone()])?;
    let zero = term(cas, &header, Operator::Rational(Rational::zero()), &[])?;
    let negative_a = term(cas, &header, Operator::Neg, std::slice::from_ref(a))?;
    let negative_i = term(cas, &header, Operator::Neg, std::slice::from_ref(i))?;
    let sign_a = predicate_term(
        cas,
        &header,
        PredicateKind::Positive,
        std::slice::from_ref(&negative_a),
    )?;
    let base = cut_guard(cas, &header, &base, &sign_a)?;
    let sign_rho = predicate_term(
        cas,
        &header,
        PredicateKind::Positive,
        std::slice::from_ref(&rho),
    )?;
    let base = cut_guard(cas, &header, &base, &sign_rho)?;
    let normalization = predicate_term(
        cas,
        &header,
        PredicateKind::Equal,
        &[diff.clone(), zero.clone()],
    )?;
    let base = cut_guard(cas, &header, &base, &normalization)?;
    let predicates = [
        predicate_term(
            cas,
            &header,
            PredicateKind::Positive,
            std::slice::from_ref(i),
        )?,
        predicate_term(
            cas,
            &header,
            PredicateKind::Positive,
            std::slice::from_ref(&negative_i),
        )?,
        predicate_term(cas, &header, PredicateKind::Equal, &[i.clone(), zero])?,
    ];
    let regions = predicates
        .iter()
        .map(|p| cut_guard(cas, &header, &base, p))
        .collect::<TestResult<Vec<_>>>()?;
    let domain = cas
        .admit(
            &[Draft::Region(RegionDraft {
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::Union(
                    regions.iter().cloned().map(Reference::Existing).collect(),
                ),
            })],
            &mut budget()?,
        )?
        .pop()
        .ok_or("cut union")?;
    let assumptions = [sign_a.clone(), sign_rho.clone(), normalization.clone()];
    let root = cut_context(cas, &header, &domain, &assumptions)?;
    let contexts = regions
        .iter()
        .map(|r| cut_context(cas, &header, r, &assumptions))
        .collect::<TestResult<Vec<_>>>()?;
    let equality = cas.check_proof(
        &root,
        &[
            ApplicationDraft {
                rule: Primitive::ContextHypothesis,
                context: root.clone(),
                conclusion: Statement::PredicateFact {
                    region: domain.clone(),
                    predicate: normalization.clone(),
                },
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate: Certificate::Hypothesis(nrz_cas::domain::HypothesisRef {
                    context: root.clone(),
                    slot: 2,
                }),
            },
            ApplicationDraft {
                rule: Primitive::Solve(SolveSchema::RealSign),
                context: root.clone(),
                conclusion: Statement::Equality {
                    left: rho2,
                    right: sum,
                    domain: domain.clone(),
                    domain_contract: DomainContract::DefinedAndEqual,
                },
                premises: vec![0],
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
                            premises: vec![0],
                            exponent: 0,
                        }],
                        root: 0,
                    },
                ))),
            },
        ],
        &mut budget()?,
    )?;
    let coordinate_proof = cas.check_proof(
        &root,
        &[ApplicationDraft {
            rule: Primitive::RationalIdentity,
            context: root.clone(),
            conclusion: Statement::Equality {
                left: b.clone(),
                right: i.clone(),
                domain: domain.clone(),
                domain_contract: DomainContract::DefinedAndEqual,
            },
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: Certificate::None,
        }],
        &mut budget()?,
    )?;
    let defined_a = cas.defined_total(a, &root, &mut budget()?)?;
    let defined_b = cas.defined_total(b, &root, &mut budget()?)?;
    let positive_rho = cas.check_proof(
        &root,
        &[
            ApplicationDraft {
                rule: Primitive::ContextHypothesis,
                context: root.clone(),
                conclusion: Statement::PredicateFact {
                    region: domain.clone(),
                    predicate: sign_rho.clone(),
                },
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate: Certificate::Hypothesis(nrz_cas::domain::HypothesisRef {
                    context: root.clone(),
                    slot: 1,
                }),
            },
            ApplicationDraft {
                rule: Primitive::Solve(SolveSchema::RealSign),
                context: root.clone(),
                conclusion: Statement::Solve(Box::new(SolveStatement::RealSign(
                    StatementRealSign {
                        subject: rho.clone(),
                        region: domain.clone(),
                        conclusion: RealSignConclusion::Positive,
                    },
                ))),
                premises: vec![0],
                substitutions: Vec::new(),
                certificate: Certificate::Solve(Box::new(SolveCertificate::RealSign(
                    CertificateRealSign {
                        subject: rho.clone(),
                        region: domain.clone(),
                        steps: vec![RealSignStep {
                            rule: RealSignRule::Hypothesis,
                            subject: rho.clone(),
                            conclusion: RealSignConclusion::Positive,
                            arguments: Vec::new(),
                            premises: vec![0],
                            exponent: 0,
                        }],
                        root: 0,
                    },
                ))),
            },
        ],
        &mut budget()?,
    )?;
    let charts_kind = [
        PhaseChart::UpperLeft,
        PhaseChart::LowerLeft,
        PhaseChart::NegativeRealAxis,
    ];
    let mut charts = Vec::new();
    let mut signs = Vec::new();
    for (index, chart_kind) in charts_kind.into_iter().enumerate() {
        let chart_a = cas.prove_strict_sign(&contexts[index], a, &mut budget()?)?;
        let conclusion = match index {
            0 => RealSignConclusion::Positive,
            1 => RealSignConclusion::Negative,
            _ => RealSignConclusion::Zero,
        };
        let chart_b = cas.check_proof(
            &contexts[index],
            &[
                ApplicationDraft {
                    rule: Primitive::RationalIdentity,
                    context: contexts[index].clone(),
                    conclusion: Statement::Equality {
                        left: i.clone(),
                        right: b.clone(),
                        domain: regions[index].clone(),
                        domain_contract: DomainContract::DefinedAndEqual,
                    },
                    premises: Vec::new(),
                    substitutions: Vec::new(),
                    certificate: Certificate::None,
                },
                ApplicationDraft {
                    rule: Primitive::Solve(SolveSchema::RealSign),
                    context: contexts[index].clone(),
                    conclusion: Statement::Solve(Box::new(SolveStatement::RealSign(
                        StatementRealSign {
                            subject: b.clone(),
                            region: regions[index].clone(),
                            conclusion,
                        },
                    ))),
                    premises: vec![0],
                    substitutions: Vec::new(),
                    certificate: Certificate::Solve(Box::new(SolveCertificate::RealSign(
                        CertificateRealSign {
                            subject: b.clone(),
                            region: regions[index].clone(),
                            steps: vec![
                                RealSignStep {
                                    rule: RealSignRule::Hypothesis,
                                    subject: i.clone(),
                                    conclusion,
                                    arguments: Vec::new(),
                                    premises: Vec::new(),
                                    exponent: 0,
                                },
                                RealSignStep {
                                    rule: RealSignRule::Identity,
                                    subject: b.clone(),
                                    conclusion,
                                    arguments: vec![0],
                                    premises: vec![0],
                                    exponent: 0,
                                },
                            ],
                            root: 1,
                        },
                    ))),
                },
            ],
            &mut budget()?,
        )?;
        let source = check_phase_source(
            cas,
            PhaseSource::RealPair {
                a: a.clone(),
                b: b.clone(),
            },
            &mut budget()?,
        )?;
        charts.push(check_phase_chart_signs(
            cas,
            &source,
            &contexts[index],
            chart_kind,
            Some(&chart_a),
            Some(&chart_b),
            &mut budget()?,
        )?);
        signs.push([chart_a, chart_b]);
    }
    let cover = region_theorem(
        cas,
        &root,
        Statement::Cover {
            domain: domain.clone(),
            members: regions.clone(),
        },
    )?;
    let subsets = regions
        .iter()
        .map(|region| {
            region_theorem(
                cas,
                &root,
                Statement::Subset {
                    subset: region.clone(),
                    superset: domain.clone(),
                },
            )
        })
        .collect::<TestResult<Vec<_>>>()?;
    let mut disjoint = Vec::new();
    for (index, left) in regions.iter().enumerate() {
        for right in regions.iter().skip(index + 1) {
            disjoint.push(region_theorem(
                cas,
                &root,
                Statement::Disjoint {
                    left: left.clone(),
                    right: right.clone(),
                },
            )?);
        }
    }
    let argument = PhaseArgument {
        source: PhaseSource::RealPair {
            a: a.clone(),
            b: b.clone(),
        },
        context: root.clone(),
        domain: domain.clone(),
        rho: rho.clone(),
        charts: charts_kind
            .into_iter()
            .enumerate()
            .map(|(index, chart)| PhaseArgumentChart {
                chart,
                context: contexts[index].clone(),
                region: regions[index].clone(),
            })
            .collect(),
    };
    let mut premises = vec![
        defined_a.clone(),
        defined_b.clone(),
        positive_rho.clone(),
        equality.clone(),
    ];
    for [chart_a, chart_b] in &signs {
        premises.extend([chart_a.clone(), chart_b.clone()]);
    }
    premises.push(cover.clone());
    premises.extend(subsets.iter().cloned());
    premises.extend(disjoint.iter().cloned());
    let witness = cas.trig_phase_argument(argument, &premises, &mut budget()?)?;
    Ok(CutProofs {
        witness,
        charts,
        root,
        domain,
        rho,
        defined_a,
        defined_b,
        positive_rho,
        equality,
        cover,
        subsets,
        disjoint,
        coordinate_proof,
    })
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
    selection: usize,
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
        selection,
        symbols: selected_reading_symbols_at(&descriptor, spare_capacity, selection)?,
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

fn selected_reading_symbols(
    descriptor: &Descriptor,
    spare_capacity: usize,
) -> TestResult<BindingSymbols> {
    selected_reading_symbols_at(descriptor, spare_capacity, 0)
}

/// Build a scalar reading whose original family selection may be nonzero.
#[expect(
    clippy::too_many_lines,
    reason = "the selected source and its companion rows share one graph"
)]
fn selected_reading_symbols_at(
    descriptor: &Descriptor,
    spare_capacity: usize,
    selection: usize,
) -> TestResult<BindingSymbols> {
    let mut budget = native_budget()?;
    let selected_row = u32::try_from(selection)?;
    let family_rows = selected_row.checked_add(1).ok_or("selection overflow")?;
    let mut cas = Cas::new(CasLimits::default())?;
    let matrix = Sort::Value(AtomicSort::Matrix {
        field: Field::Real,
        rows: Extent::Literal(family_rows),
        columns: Extent::Literal(1),
    });
    let scalar = Sort::Value(AtomicSort::Scalar(Field::Real));
    let companion_matrix = Sort::Value(AtomicSort::Matrix {
        field: Field::Real,
        rows: Extent::Literal(1),
        columns: Extent::Literal(1),
    });
    let mut declarations = [
        ("z", matrix.clone()),
        ("v", scalar.clone()),
        ("p", companion_matrix.clone()),
        ("r", companion_matrix.clone()),
        ("e", companion_matrix.clone()),
        ("q", companion_matrix.clone()),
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
    let z = symbol(&mut cas, "z", matrix, &mut budget)?;
    let v = symbol(&mut cas, "v", scalar, &mut budget)?;
    let entry = EntryMeaning::new(
        descriptor.clone(),
        ReferenceDefinition::unit("source", descriptor)?,
        None,
        &mut budget,
    )?;
    let family = CoordinateFamily::new(
        &cas,
        &context,
        &z,
        vec![entry.clone(); selection + 1],
        &mut budget,
    )?;
    let reading = PhysicalReading::define(
        &mut cas,
        &family,
        ReadingDefinition {
            symbol: v,
            selection: SelectionSpec::Entry(EntryIndex {
                row: selected_row,
                column: 0,
            }),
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
        let input_symbol = symbol(&mut cas, input, companion_matrix.clone(), &mut budget)?;
        let output_symbol = symbol(&mut cas, output, companion_matrix.clone(), &mut budget)?;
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
    source_value: Option<f32>,
    source_error: f32,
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
    let entries = usize::try_from(symbols.value().shape()[0])?;
    let inventory = ManagedInventory::check(
        vec![
            ManagedChannel::new(value, ManagedRole::Value, vec![vec![]; entries]),
            ManagedChannel::new(
                error,
                ManagedRole::NumericalError,
                (0..entries)
                    .map(|entry| vec![ManagedTarget::Local { channel: 0, entry }])
                    .collect(),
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
    let axis = heap.create_cell_axis(entries, &mut budget)?;
    let geometry = (0..2)
        .map(|_| {
            GeneralChannelGeometry::new(
                axis,
                Layout::contiguous(MatrixExtent::new(entries, 1).expect("fixed extent"))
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
        vec![source_value.is_some(); 2 * entries],
        Vec::new(),
        Vec::new(),
    );
    let mut loan = match heap.request_general_loan(request, account) {
        GeneralLoanRequest::Granted(loan) => loan,
        GeneralLoanRequest::Refused(error, _) => return Err(error.into()),
    };
    if let Some(source_value) = source_value {
        for entry in 0..entries {
            let value = if entry + 1 == entries {
                source_value
            } else {
                0.0
            };
            if format == 32 {
                loan.write_f32(0, entry, 0, value, account)?;
                loan.write_f32(1, entry, 0, source_error, account)?;
            } else {
                loan.write_f64(0, entry, 0, f64::from(value), account)?;
                loan.write_f64(1, entry, 0, f64::from(source_error), account)?;
            }
        }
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
    assert_eq!(output, 25_745);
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
    assert_eq!(staged, 83_237);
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
    limits.work = 46;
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
    limits.work = 47;
    account.ledger = Budget::new(limits)?;
    account.ledger.work(7, prior)?;
    let loan = match heap.request_general_loan(request, account) {
        GeneralLoanRequest::Granted(loan) => loan,
        GeneralLoanRequest::Refused(error, _) => {
            return Err(format!("phase exact admission: {error:?}").into());
        }
    };
    assert_eq!(account.usage().work, 47);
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
        GeneralHandbackOutcome::Repair(crate::loan::LoanError::CoverageMismatch, returned) => {
            returned
        }
        GeneralHandbackOutcome::Repair(error, _) => {
            return Err(format!("phase repair cause: {error:?}").into());
        }
        GeneralHandbackOutcome::Published(_) => {
            return Err("unevaluated phase published".into());
        }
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
    inner.dependencies[0].swap(0, 1);
    assert!(matches!(
        member.authenticate_sources(&request.external, account, &mut native_budget()?, &mut 0),
        Err(LoanError::TargetMismatch)
    ));
    let Application::Binary32(inner) = &mut member.inner else {
        unreachable!()
    };
    inner.dependencies[0].swap(0, 1);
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
        member.validate_roots(&[true; 4], &[true]),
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
fn phase_channels(
    selected: &[nrz_bindings::ManagedSymbol],
    capacity: usize,
) -> Vec<nrz_bindings::ManagedChannel> {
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
            let targets = (0..capacity)
                .map(|cell| {
                    if index < 2 {
                        Vec::new()
                    } else {
                        vec![ManagedTarget::Local {
                            channel: index - 2,
                            entry: cell,
                        }]
                    }
                })
                .collect();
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
        assert_eq!(member_inventory.bundle_bytes, 1_417);
        assert_eq!(member_inventory.initialization, 4);
        assert_eq!(member_inventory.allocations, 11);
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

/// Check that each parent has its own source coverage and ready limit.
fn assert_phase_parent_readiness<P: nrz_scalar::Scalar + 'static>(
    member: &mut super::super::application::MemberRequest<P>,
) {
    use super::super::application::PhaseRowRequest;
    use std::marker::PhantomData;

    member.capacity = 2;
    member.rows.push(Some(PhaseRowRequest {
        ordinal: 0,
        format: PhantomData,
    }));
    member.dependencies.push(member.dependencies[0]);
    let roots = [true; 8];
    assert!(member.validate_roots(&roots, &[true, false]).is_ok());
    assert!(member.validate_roots(&roots, &[false, true]).is_ok());
    assert!(matches!(
        member.validate_roots(&roots, &[true, true]),
        Err(crate::loan::LoanError::LayoutMismatch)
    ));
    member.dependencies.pop();
    member.dependencies.shrink_to_fit();
    member.rows.pop();
    member.rows.shrink_to_fit();
    member.capacity = 1;
    member.components = 2;
    member.rows.push(Some(PhaseRowRequest {
        ordinal: 0,
        format: PhantomData,
    }));
    let omitted = [true, false, true, false, true, false, true, false];
    assert!(matches!(
        member.validate_roots(&omitted, &[true]),
        Err(crate::loan::LoanError::LayoutMismatch)
    ));
    assert!(member.validate_roots(&[true; 8], &[true]).is_ok());
    member.rows.pop();
    member.rows.shrink_to_fit();
    member.components = 1;
}

/// Publish each parent's two ordered one-cell numerical source uses.
fn publish_source_pairs(
    heap: &mut Heap,
    account: &mut ExecutionAccount,
    sources: [&BindingSymbols; 2],
    format: u8,
    source_values: [&[f32]; 2],
    source_errors: [f32; 2],
) -> TestResult<Vec<crate::loan::GeneralBundlePin>> {
    let mut pins = Vec::new();
    for (a, b) in source_values[0].iter().zip(source_values[1]) {
        pins.push(publish_phase_pin(
            heap,
            account,
            sources[0],
            format,
            a.is_finite().then_some(*a),
            source_errors[0],
        )?);
        pins.push(publish_phase_pin(
            heap,
            account,
            sources[1],
            format,
            b.is_finite().then_some(*b),
            source_errors[1],
        )?);
    }
    Ok(pins)
}

/// Declare one checked pair of fresh endpoint and error destinations.
fn phase_destination_symbols(
    angle: &Descriptor,
    capacity: usize,
) -> TestResult<[BindingSymbols; 2]> {
    if capacity == 1 {
        Ok([
            selected_reading_symbols(angle, 0)?,
            selected_reading_symbols(angle, 0)?,
        ])
    } else {
        let shape = [u32::try_from(capacity)?, 1];
        Ok([
            BindingSymbols::declare(angle, shape, [true, true], &mut native_budget()?)?,
            BindingSymbols::declare(angle, shape, [true, true], &mut native_budget()?)?,
        ])
    }
}

/// Match four destination layouts to the declared parent capacity.
fn phase_geometry(
    heap: &Heap,
    format: u8,
    capacity: usize,
    budget: &mut Budget,
) -> TestResult<Vec<crate::loan::declaration::GeneralChannelGeometry>> {
    use crate::loan::declaration::{GeneralChannelGeometry, GeneralScalarFormat};
    use crate::{Extent as MatrixExtent, Layout};
    let axis = heap.create_cell_axis(capacity, budget)?;
    let layout = Layout::contiguous(MatrixExtent::new(capacity, 1)?)?;
    let scalar_format = if format == 32 {
        GeneralScalarFormat::Binary32
    } else {
        GeneralScalarFormat::Binary64
    };
    Ok((0..4)
        .map(|_| GeneralChannelGeometry::new(axis, layout.clone(), scalar_format))
        .collect())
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
    build_phase_request_values(
        heap,
        account,
        law,
        source,
        angle,
        arithmetic,
        sources,
        [&[3.0], &[4.0]],
    )
}

/// Build ordered parent cells with direct value/error source dependencies.
#[expect(
    clippy::too_many_arguments,
    reason = "the source evidence and values are distinct"
)]
fn build_phase_request_values(
    heap: &mut Heap,
    account: &mut ExecutionAccount,
    law: &super::super::RetainedPhase,
    source: PhaseOperationSource<'_>,
    angle: &Descriptor,
    arithmetic: &ArithmeticContext,
    sources: [&BindingSymbols; 2],
    source_values: [&[f32]; 2],
) -> TestResult<crate::loan::GeneralNativeRequest> {
    build_phase_request_rows_values(
        heap,
        account,
        law,
        source,
        angle,
        arithmetic,
        sources,
        source_values,
        [0.0, 0.0],
        1,
    )
}

/// Build every alternative with the two directly selected source errors.
#[expect(
    clippy::too_many_arguments,
    reason = "the source and row inventories are distinct"
)]
fn build_phase_request_rows_values(
    heap: &mut Heap,
    account: &mut ExecutionAccount,
    law: &super::super::RetainedPhase,
    source: PhaseOperationSource<'_>,
    angle: &Descriptor,
    arithmetic: &ArithmeticContext,
    sources: [&BindingSymbols; 2],
    source_values: [&[f32]; 2],
    source_errors: [f32; 2],
    row_count: usize,
) -> TestResult<crate::loan::GeneralNativeRequest> {
    use crate::loan::{
        ExternalPinSelection, GeneralInputUse, GeneralNativeRequest, GeneralTargetChannel,
        GeneralTileDeclaration, ManagedMembershipOutcome, ManagedMembershipRequest,
        PhaseApplicationRequest, PhasePublishedDependency,
    };
    use nrz_bindings::{ManagedInventory, ManagedSymbol};
    let format = law.format()?;
    let capacity = source_values[0].len();
    let alternatives = capacity * row_count;
    assert_eq!(source_values[1].len(), capacity);
    let source_pins =
        publish_source_pairs(heap, account, sources, format, source_values, source_errors)?;
    let retained = heap.retain_retained_phase(law, account)?;
    let operation =
        PreparedPhaseOperation::new(&retained, source, angle, arithmetic, &mut native_budget()?)?;
    let [lower, upper] = phase_destination_symbols(angle, alternatives)?;
    let selected = [
        lower.value(),
        upper.value(),
        lower.error().ok_or("lower error")?,
        upper.error().ok_or("upper error")?,
    ]
    .map(|symbol| ManagedSymbol::Quantity(symbol.clone()))
    .to_vec();
    let channels = phase_channels(&selected, alternatives);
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
    let geometry = phase_geometry(heap, format, alternatives, &mut budget)?;
    let dependency = |source| PhasePublishedDependency {
        value: ExternalPinSelection::new(source, GeneralTargetChannel::General(0)),
        error: ExternalPinSelection::new(source, GeneralTargetChannel::General(1)),
    };
    let dependencies = (0..capacity)
        .map(|cell| [dependency(2 * cell), dependency(2 * cell + 1)])
        .collect();
    let mut row_map = Vec::with_capacity(alternatives);
    for _ in 0..capacity {
        for row in 0..row_count {
            row_map.push(Some(row));
        }
    }
    let mut member = if format == 32 {
        PhaseApplicationRequest::binary32(
            operation,
            retained,
            capacity,
            capacity,
            1,
            row_count,
            row_map,
            dependencies,
            0.01,
            crate::ExecutionLimits::new(1, 1_000_000, 1_000_000),
        )
    } else {
        PhaseApplicationRequest::binary64(
            operation,
            retained,
            capacity,
            capacity,
            1,
            row_count,
            row_map,
            dependencies,
            0.01,
            crate::ExecutionLimits::new(1, 1_000_000, 1_000_000),
        )
    };
    if capacity == 1 && row_count == 1 {
        assert_phase_destinations(&member, &selected, &test_inventory, sources, format)?;
        match &mut member.inner {
            super::super::application::Application::Binary32(inner) => {
                assert_phase_parent_readiness(inner);
            }
            super::super::application::Application::Binary64(inner) => {
                assert_phase_parent_readiness(inner);
            }
        }
    }
    let request = GeneralNativeRequest::new(
        GeneralTileDeclaration::from_membership(membership),
        selected,
        geometry,
        vec![true; 4 * alternatives],
        source_pins
            .into_iter()
            .map(GeneralInputUse::General)
            .collect(),
        Vec::new(),
    )
    .with_phase(member)?;
    Ok(request)
}

/// Publish a later qualified parent after an earlier refused source row.
fn assert_two_parent_phase(
    heap: &mut Heap,
    account: &mut ExecutionAccount,
    law: &super::super::RetainedPhase,
    source: PhaseOperationSource<'_>,
    angle: &Descriptor,
    arithmetic: &ArithmeticContext,
    sources: [&BindingSymbols; 2],
) -> TestResult {
    use crate::loan::{GeneralHandbackOutcome, GeneralLoanRequest};
    let request = build_phase_request_values(
        heap,
        account,
        law,
        source,
        angle,
        arithmetic,
        sources,
        [&[0.0, 3.0], &[0.0, 4.0]],
    )?;
    let mut loan = match heap.request_general_loan(request, account) {
        GeneralLoanRequest::Granted(loan) => loan,
        GeneralLoanRequest::Refused(error, _) => {
            return Err(format!("two-parent phase admission: {error:?}").into());
        }
    };
    loan.evaluate_masked_phase(arithmetic, account)?;
    assert!(matches!(
        loan.phase_outcome(0)?,
        super::super::payload::PhaseCellOutcome::Refused {
            component: 0,
            row: 0,
            cause: super::super::payload::PhaseRefusalCause::PossibleOrigin,
        }
    ));
    assert_eq!(
        loan.phase_outcome(1)?,
        super::super::payload::PhaseCellOutcome::Complete
    );
    let tile = match heap.handback_general_loan(loan, account) {
        GeneralHandbackOutcome::Published(tile) => tile,
        GeneralHandbackOutcome::Repair(error, _) => {
            return Err(format!("two-parent phase handback: {error:?}").into());
        }
    };
    let current = tile.reader(heap, account)?;
    let rows = current.phase_alternatives()?;
    if law.format()? == 32 {
        assert!(matches!(
            rows.read_f32(0, 0, 0, account),
            Err(crate::loan::LoanError::CoverageMismatch)
        ));
        assert!(rows.read_f32(1, 0, 0, account)?.values()[0] < 2.0);
    } else {
        assert!(matches!(
            rows.read_f64(0, 0, 0, account),
            Err(crate::loan::LoanError::CoverageMismatch)
        ));
        assert!(rows.read_f64(1, 0, 0, account)?.values()[0] < 2.0);
    }
    Ok(())
}

/// A demanded parent without qualified value and error coverage stays missing.
fn assert_missing_phase_source(
    heap: &mut Heap,
    account: &mut ExecutionAccount,
    law: &super::super::RetainedPhase,
    source: PhaseOperationSource<'_>,
    angle: &Descriptor,
    arithmetic: &ArithmeticContext,
    sources: [&BindingSymbols; 2],
) -> TestResult {
    use crate::loan::{GeneralCancelOutcome, GeneralLoanRequest};
    // The test fixture uses NaN only to publish an unfilled source pin.
    let request = build_phase_request_values(
        heap,
        account,
        law,
        source,
        angle,
        arithmetic,
        sources,
        [&[3.0], &[f32::NAN]],
    )?;
    let mut loan = match heap.request_general_loan(request, account) {
        GeneralLoanRequest::Granted(loan) => loan,
        GeneralLoanRequest::Refused(error, _) => return Err(error.into()),
    };
    loan.evaluate_masked_phase(arithmetic, account)?;
    assert_eq!(
        loan.phase_outcome(0)?,
        super::super::payload::PhaseCellOutcome::MissingInput
    );
    assert!(matches!(
        heap.cancel_general_loan(loan, account),
        GeneralCancelOutcome::Cancelled(_)
    ));
    Ok(())
}

/// A frozen lower-left rectangle retains its cut-face closure at publication.
fn assert_lower_left_rectangle(
    heap: &mut Heap,
    account: &mut ExecutionAccount,
    law: &super::super::RetainedPhase,
    source: PhaseOperationSource<'_>,
    angle: &Descriptor,
    arithmetic: &ArithmeticContext,
    sources: [&BindingSymbols; 2],
) -> TestResult {
    use crate::loan::{GeneralHandbackOutcome, GeneralLoanRequest};
    let request = build_phase_request_values(
        heap,
        account,
        law,
        source,
        angle,
        arithmetic,
        sources,
        [&[-3.5], &[-0.5]],
    )?;
    let mut loan = match heap.request_general_loan(request, account) {
        GeneralLoanRequest::Granted(loan) => loan,
        GeneralLoanRequest::Refused(error, _) => return Err(error.into()),
    };
    loan.evaluate_masked_phase(arithmetic, account)?;
    assert_eq!(
        loan.phase_outcome(0)?,
        super::super::payload::PhaseCellOutcome::Complete
    );
    let lower = loan.phase_value::<f32>(0, 0)?;
    let upper = loan.phase_value::<f32>(1, 0)?;
    assert!(lower <= -std::f32::consts::PI);
    assert!(upper > -2.9, "the frozen far corner must be retained");
    let tile = match heap.handback_general_loan(loan, account) {
        GeneralHandbackOutcome::Published(tile) => tile,
        GeneralHandbackOutcome::Repair(error, _) => return Err(error.into()),
    };
    let reader = tile.reader(heap, account)?;
    let alternatives = reader.phase_alternatives()?;
    let alternative = alternatives.read_f32(0, 0, 0, account)?;
    assert_eq!(alternative.values()[0], lower);
    assert_eq!(alternative.values()[1], upper);
    Ok(())
}

/// Execute a retained direct row and keep its historical chart at handback.
#[expect(
    clippy::too_many_arguments,
    reason = "the checked owner, source and sample are distinct"
)]
fn assert_direct_phase_row(
    heap: &mut Heap,
    account: &mut ExecutionAccount,
    law: &super::super::RetainedPhase,
    source: PhaseOperationSource<'_>,
    angle: &Descriptor,
    arithmetic: &ArithmeticContext,
    sources: [&BindingSymbols; 2],
    point: [f32; 2],
    epsilon: f32,
) -> TestResult {
    use crate::loan::{GeneralHandbackOutcome, GeneralLoanRequest};
    let mut request = build_phase_request_values(
        heap,
        account,
        law,
        source,
        angle,
        arithmetic,
        sources,
        [&[point[0]], &[point[1]]],
    )?;
    let super::super::application::Application::Binary32(member) = &mut request.phase[0].inner
    else {
        return Err("wrong direct row format".into());
    };
    member.epsilon = epsilon;
    let mut loan = match heap.request_general_loan(request, account) {
        GeneralLoanRequest::Granted(loan) => loan,
        GeneralLoanRequest::Refused(error, _) => return Err(error.into()),
    };
    loan.evaluate_masked_phase(arithmetic, account)?;
    assert_eq!(
        loan.phase_outcome(0)?,
        super::super::payload::PhaseCellOutcome::Complete
    );
    let tile = match heap.handback_general_loan(loan, account) {
        GeneralHandbackOutcome::Published(tile) => tile,
        GeneralHandbackOutcome::Repair(error, _) => return Err(error.into()),
    };
    let reader = tile.reader(heap, account)?;
    let alternatives = reader.phase_alternatives()?;
    let values = alternatives.read_f32(0, 0, 0, account)?.values();
    assert!(values[0] <= values[1]);
    Ok(())
}

/// A tighter consumer target is a numerical cell refusal after admission.
fn assert_target_phase_refusal(
    heap: &mut Heap,
    account: &mut ExecutionAccount,
    law: &super::super::RetainedPhase,
    source: PhaseOperationSource<'_>,
    angle: &Descriptor,
    arithmetic: &ArithmeticContext,
    sources: [&BindingSymbols; 2],
) -> TestResult {
    use super::super::payload::{PhaseCellOutcome, PhaseRefusalCause};
    use crate::loan::{GeneralCancelOutcome, GeneralLoanRequest};
    let mut request = build_phase_request(heap, account, law, source, angle, arithmetic, sources)?;
    let super::super::application::Application::Binary32(member) = &mut request.phase[0].inner
    else {
        return Err("wrong target refusal format".into());
    };
    member.epsilon = 0.001;
    let mut loan = match heap.request_general_loan(request, account) {
        GeneralLoanRequest::Granted(loan) => loan,
        GeneralLoanRequest::Refused(error, _) => return Err(error.into()),
    };
    loan.evaluate_masked_phase(arithmetic, account)?;
    assert_eq!(
        loan.phase_outcome(0)?,
        PhaseCellOutcome::Refused {
            component: 0,
            row: 0,
            cause: PhaseRefusalCause::Target,
        }
    );
    assert!(matches!(
        heap.cancel_general_loan(loan, account),
        GeneralCancelOutcome::Cancelled(_)
    ));
    Ok(())
}

/// Verify exact traversal prepayment and the four recorded endpoint roles.
fn assert_phase_evaluation(
    loan: &mut crate::loan::OwnedGeneralLoan,
    law: &super::super::RetainedPhase,
    arithmetic: &ArithmeticContext,
    account: &mut ExecutionAccount,
    exact_boundaries: bool,
) -> TestResult {
    let evaluation_work = super::super::application::PhasePlan {
        capacity: 1,
        alternatives: 1,
        parent_words: 1,
        declared_ready: 1,
    }
    .evaluation_work(1, 1, law.evaluation_degree()?, 1)?;
    if exact_boundaries {
        assert_eq!(evaluation_work, 609);
        let prior = account.ledger.usage().work;
        let saved = std::mem::replace(
            &mut account.ledger,
            Budget::new(nrz_bindings::Limits {
                work: prior + evaluation_work,
                ..native_budget()?.limits().clone()
            })?,
        );
        account
            .ledger
            .work(prior, nrz_cas::Location::new("phase prior Work"))?;
        let short = loan.evaluate_masked_phase(arithmetic, account);
        assert!(
            matches!(short, Err(crate::loan::LoanError::Budget(_))),
            "{short:?}"
        );
        assert_eq!(
            loan.phase_outcome(0)?,
            super::super::payload::PhaseCellOutcome::Pending
        );
        account.ledger = saved;
    }
    let observer = super::layout_events::LayoutObserver::for_phase(
        "phase masked evaluation",
        "metadata-visit",
        "execution",
    );
    let before = account.ledger.usage().work;
    crate::observer_dispatch::with_observer(observer.clone(), || {
        tracing::callsite::rebuild_interest_cache();
        loan.evaluate_masked_phase(arithmetic, account)
    })?;
    if exact_boundaries {
        assert_eq!(account.ledger.usage().work - before, evaluation_work + 1);
        let after = account.ledger.usage().work;
        let repeated = crate::observer_dispatch::with_observer(observer.clone(), || {
            tracing::callsite::rebuild_interest_cache();
            loan.evaluate_masked_phase(arithmetic, account)
        });
        assert!(matches!(
            repeated,
            Err(crate::loan::LoanError::UnsupportedContract)
        ));
        assert_eq!(account.ledger.usage().work, after);
        observer.assert_both();
    }
    assert_eq!(
        loan.phase_outcome(0)?,
        super::super::payload::PhaseCellOutcome::Complete
    );
    if law.format()? == 32 {
        assert!(loan.phase_value::<f32>(0, 0)? < loan.phase_value::<f32>(1, 0)?);
        assert!(loan.phase_value::<f32>(2, 0)? > 0.0);
    } else {
        assert!(loan.phase_value::<f64>(0, 0)? < loan.phase_value::<f64>(1, 0)?);
        assert!(loan.phase_value::<f64>(2, 0)? > 0.0);
    }
    Ok(())
}

/// Keep a completed payload through late source and status repair.
fn assert_phase_repairs(
    heap: &mut Heap,
    mut loan: crate::loan::OwnedGeneralLoan,
    account: &mut ExecutionAccount,
    observer: &super::layout_events::LayoutObserver,
) -> TestResult<crate::loan::OwnedGeneralLoan> {
    use super::super::payload::PhaseCellOutcome;
    loan.phase_swap_dependencies(0)?;
    loan = match crate::observer_dispatch::with_observer(observer.clone(), || {
        tracing::callsite::rebuild_interest_cache();
        heap.handback_general_loan(loan, account)
    }) {
        crate::loan::GeneralHandbackOutcome::Repair(
            crate::loan::LoanError::TargetMismatch,
            returned,
        ) => returned,
        other => return Err(format!("phase source repair: {other:?}").into()),
    };
    loan.phase_swap_dependencies(0)?;
    let saved = loan.phase_replace_outcome(0, PhaseCellOutcome::Pending)?;
    assert_eq!(saved, PhaseCellOutcome::Complete);
    loan = match crate::observer_dispatch::with_observer(observer.clone(), || {
        tracing::callsite::rebuild_interest_cache();
        heap.handback_general_loan(loan, account)
    }) {
        crate::loan::GeneralHandbackOutcome::Repair(
            crate::loan::LoanError::CoverageMismatch,
            returned,
        ) => returned,
        other => return Err(format!("phase status repair: {other:?}").into()),
    };
    assert_eq!(
        loan.phase_replace_outcome(0, saved)?,
        PhaseCellOutcome::Pending
    );
    Ok(loan)
}

/// Complete an evaluated loan, preserving the owner through each repair path.
fn finish_phase_publication(
    heap: &mut Heap,
    mut loan: crate::loan::OwnedGeneralLoan,
    account: &mut ExecutionAccount,
    law: &super::super::RetainedPhase,
    publication_boundary: bool,
    publication_observer: &super::layout_events::LayoutObserver,
) -> TestResult {
    if publication_boundary {
        loan = assert_phase_repairs(heap, loan, account, publication_observer)?;
        let prior = account.ledger.usage().work;
        let saved = std::mem::replace(
            &mut account.ledger,
            Budget::new(nrz_bindings::Limits {
                work: prior + 46,
                ..native_budget()?.limits().clone()
            })?,
        );
        account
            .ledger
            .work(prior, nrz_cas::Location::new("phase prior Work"))?;
        loan = match heap.handback_general_loan(loan, account) {
            crate::loan::GeneralHandbackOutcome::Repair(
                crate::loan::LoanError::Budget(_),
                returned,
            ) => returned,
            crate::loan::GeneralHandbackOutcome::Repair(error, _) => {
                return Err(format!("phase one-below cause: {error:?}").into());
            }
            crate::loan::GeneralHandbackOutcome::Published(_) => {
                return Err("phase one-below published".into());
            }
        };
        assert!(account.ledger.usage().work > prior + 7);
        assert!(account.ledger.usage().work <= prior + 46);
        assert_eq!(
            loan.phase_outcome(0)?,
            super::super::payload::PhaseCellOutcome::Complete
        );
        account.ledger = saved;
    }
    let prior = account.ledger.usage().work;
    let tile = match crate::observer_dispatch::with_observer(publication_observer.clone(), || {
        tracing::callsite::rebuild_interest_cache();
        heap.handback_general_loan(loan, account)
    }) {
        crate::loan::GeneralHandbackOutcome::Published(tile) => tile,
        crate::loan::GeneralHandbackOutcome::Repair(error, returned) => {
            assert!(matches!(
                heap.cancel_general_loan(returned, account),
                crate::loan::GeneralCancelOutcome::Cancelled(_)
            ));
            return Err(format!("phase publication: {error:?}").into());
        }
    };
    assert_eq!(account.ledger.usage().work - prior, 47);
    if publication_boundary {
        publication_observer.assert_both();
    }
    {
        let current = tile.reader(heap, account)?;
        let phase = current.phase_alternatives()?;
        if law.format()? == 32 {
            let alternative = phase.read_f32(0, 0, 0, account)?;
            assert!(alternative.values()[0] < alternative.values()[1]);
            assert_eq!(alternative.face_support().chart(), 0);
            assert!(matches!(
                phase.read_f32(0, 0, 1, account),
                Err(crate::loan::LoanError::CoverageMismatch)
            ));
        } else {
            let alternative = phase.read_f64(0, 0, 0, account)?;
            assert!(alternative.values()[0] < alternative.values()[1]);
            assert_eq!(alternative.face_support().chart(), 0);
            assert!(matches!(
                phase.read_f64(0, 0, 1, account),
                Err(crate::loan::LoanError::CoverageMismatch)
            ));
        }
    }
    let historical = tile.pin().historical_reader(account)?;
    let phase = historical.phase_alternatives()?;
    if law.format()? == 32 {
        assert!(phase.read_f32(0, 0, 0, account)?.values()[2] > 0.0);
    } else {
        assert!(phase.read_f64(0, 0, 0, account)?.values()[2] > 0.0);
    }
    Ok(())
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
    let publication_boundary = matches!(&source, PhaseOperationSource::RealPair { .. });
    let exact_boundaries =
        matches!(&source, PhaseOperationSource::RealPair { .. }) && law.format()? == 32;
    let mut request = build_phase_request(heap, account, law, source, angle, arithmetic, sources)?;
    if exact_boundaries {
        phase_request_refusals(&mut request, account.identity)?;
    }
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
            .work(40, nrz_cas::Location::new("phase native admission"))?;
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
    let mut loan = loan;
    assert_phase_evaluation(&mut loan, law, arithmetic, account, exact_boundaries)?;
    let publication_observer = super::layout_events::LayoutObserver::for_phase(
        "phase masked publication",
        "metadata-visit",
        "publication",
    );
    finish_phase_publication(
        heap,
        loan,
        account,
        law,
        publication_boundary,
        &publication_observer,
    )
}

/// A varying Real source retains checked phase evidence and reports source exits.
/// ´test:unit:retained-phase-real-pair-authority´
#[test]
fn retained_phase_real_pair_authority() -> TestResult {
    exercise_real_pair(PhaseChart::PositiveReal, false, false, 0, false)?;
    exercise_real_pair(PhaseChart::LowerLeft, false, false, 0, false)?;
    exercise_real_pair(PhaseChart::PositiveReal, false, true, 0, false)?;
    exercise_real_pair(PhaseChart::PositiveReal, true, false, 0, false)?;
    exercise_real_pair(PhaseChart::PositiveReal, false, false, 1, false)?;
    exercise_real_pair(PhaseChart::PositiveReal, false, true, 0, true)?;
    Ok(())
}

#[expect(
    clippy::too_many_lines,
    reason = "the original proof and owner remain in one fixture"
)]
fn exercise_real_pair(
    chart_kind: PhaseChart,
    use_b_ratio: bool,
    axis: bool,
    source_selection: usize,
    axis_recipe: bool,
) -> TestResult {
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
                use_b_ratio || axis_recipe,
                axis_recipe,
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

    let (source_a, binding_a, root_a) = direct_source_row(
        &owner,
        &a,
        LcWaveformRole::InitialVoltage,
        "v0",
        0,
        source_selection,
    )?;
    let (source_i, binding_i, root_i) = direct_source_row(
        &owner,
        &i,
        LcWaveformRole::InitialCurrent,
        "i0",
        0,
        source_selection,
    )?;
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
            } else if axis_recipe {
                PhaseRecipe::PositiveRealAxis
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
    if axis_recipe {
        assert_direct_phase_row(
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
            [3.0, 0.0],
            0.01,
        )?;
        return Ok(());
    }
    if source_selection == 1 {
        let super::super::FrozenLaw::Binary32(frozen) = law.frozen()? else {
            return Err("wrong binary format".into());
        };
        let maps = frozen.maps.as_ref().ok_or("missing selected maps")?;
        assert_eq!(maps[0].leaves()[0].selection, 1);
        assert_eq!(maps[1].leaves()[0].selection, 1);
        assert_direct_phase_row(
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
            [3.0, 4.0],
            0.1,
        )?;
        return Ok(());
    }
    let admission_work = account.usage().work;
    let (expected_work, expected_staged, expected_output) = match (chart_kind, use_b_ratio, axis) {
        (PhaseChart::LowerLeft, false, false) => (156_317_738, 62_606, 18_452),
        (PhaseChart::PositiveReal, true, false) => (366_454_079, 51_271, 18_432),
        (PhaseChart::PositiveReal, false, true) => (30_013_258, 49_119, 18_432),
        (PhaseChart::PositiveReal, false, false) => (38_259_386, 49_119, 18_432),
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
    if chart_kind == PhaseChart::PositiveReal && (use_b_ratio || axis) {
        assert_direct_phase_row(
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
            [3.0, if axis { 0.0 } else { 4.0 }],
            if use_b_ratio { 0.1 } else { 0.01 },
        )?;
    }
    if chart_kind == PhaseChart::LowerLeft {
        assert_lower_left_rectangle(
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
    }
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
        assert_two_parent_phase(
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
        assert_target_phase_refusal(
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
    if chart_kind == PhaseChart::PositiveReal && !axis && !use_b_ratio {
        assert_missing_phase_source(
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
    }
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
                        } else if axis_recipe {
                            PhaseRecipe::PositiveRealAxis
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
        admit_phase_member(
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
        assert_two_parent_phase(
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
    }
    if chart_kind == PhaseChart::PositiveReal && !axis && !use_b_ratio {
        assert_missing_phase_source(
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

#[expect(
    clippy::too_many_lines,
    reason = "the checked cut cover crosses three preparation rows"
)]
fn three_chart_case(case: u8) -> TestResult {
    use crate::loan::{GeneralHandbackOutcome, GeneralLoanRequest};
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
        declarations: ["R", "i0", "rho", "v0"]
            .into_iter()
            .map(|key| nrz_cas::syntax::Declaration {
                key: key.into(),
                display_name: key.into(),
                sort: Sort::Value(AtomicSort::Scalar(Field::Real)),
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
    for (name, kind) in [("v0", voltage), ("i0", current)] {
        context.declare(
            name.into(),
            Declaration::Input {
                descriptor: Descriptor::new(kind, Measure::coherent(), Role::Difference)?,
                nonzero: false,
                evidence: Evidence::default(),
            },
        )?;
    }
    let a = Rc::new(context.check(&context.parse("phase:cut:a", "v0")?)?);
    let b = Rc::new(context.check(&context.parse("phase:cut:b", "-(R*i0)")?)?);
    let r = Rc::new(context.check(&context.parse("phase:cut:r", "R")?)?);
    let i = Rc::new(context.check(&context.parse("phase:cut:i", "i0")?)?);
    let proof = context.with_real_phase_source(
        &a,
        &b,
        &[&a, &i],
        &mut native_budget()?,
        |cas, semantic, source, direct, _budget| {
            let PhaseSource::RealPair { a, b } = source.source() else {
                return Err(PhaseCorrespondenceError::Source);
            };
            three_chart_phase_proofs(cas, semantic, a, b, &direct[1])
                .map_err(|_| PhaseCorrespondenceError::Source)
        },
    )?;
    assert_eq!(proof.charts.len(), 3);
    let owner = Rc::new(context.freeze()?);
    let cas = owner.cas()?;
    let attached = CheckedPhaseCorrespondence::real_pair(&owner, &a, &b, &mut budget()?)?;
    let angle = Descriptor::new(Kind::Angle, Measure::coherent(), Role::Difference)?;
    let meaning = CheckedPhaseMeaning::oscillation(
        &cas,
        attached,
        &r,
        &i,
        proof.witness.clone(),
        angle,
        &mut budget()?,
    )?;
    let waveform_checked = [Rc::clone(&a), Rc::clone(&r), Rc::clone(&i)];
    let (declaration, token) = waveform_pair(&waveform_checked, "R")?;
    let meaning = meaning.join_waveform(&cas, &declaration, &token, &mut budget()?)?;
    let authority = Rc::new(CheckedPhasePreparationAuthority::new(
        PhaseAuthorityStore::RealPair(Rc::clone(&owner)),
        &meaning,
        PhaseAuthorityRequest {
            source_guards: PhaseSourceGuards::RealPair {
                a: &proof.defined_a,
                b: &proof.defined_b,
            },
            normalization: PhaseNormalizationEvidence {
                context: &proof.root,
                domain: &proof.domain,
                rho: &proof.rho,
                positive: &proof.positive_rho,
                equality: &proof.equality,
            },
            cover: PhaseCoverEvidence {
                charts: &proof.charts,
                cover: &proof.cover,
                subsets: &proof.subsets,
                disjoint: &proof.disjoint,
            },
        },
        &mut native_budget()?,
    )?);
    let (source_a, binding_a, root_a) =
        direct_source_row(&owner, &a, LcWaveformRole::InitialVoltage, "v0", 0, 0)?;
    let (source_i, binding_i, root_i) =
        direct_source_row(&owner, &i, LcWaveformRole::InitialCurrent, "i0", 0, 0)?;
    let number =
        |value| -> TestResult<Rational> { Ok(Rational::from_ratio(value, 1, &mut budget()?)?) };
    let bounds = [
        [
            [
                number(if case == 1 || case == 2 { -3 } else { -4 })?,
                number(-3)?,
            ],
            [number(i64::from(case == 2))?, number(1)?],
        ],
        [
            [number(if case == 1 { -3 } else { -4 })?, number(-3)?],
            [number(-1)?, number(0)?],
        ],
        [
            [number(if case == 1 { -3 } else { -4 })?, number(-3)?],
            [number(0)?, number(0)?],
        ],
    ];
    let mut rows = Vec::new();
    for (index, bounds) in bounds.into_iter().enumerate() {
        let support = Rc::new(CheckedPhaseSupport::with_coordinate_equalities(
            Rc::clone(&authority),
            PhaseSupportRequest {
                sources: [Rc::clone(&source_a), Rc::clone(&source_i)],
                bindings: [&binding_a, &binding_i],
                selected_roots: [&root_a, &root_i],
                bounds,
                chart: index,
            },
            [None, Some(proof.coordinate_proof.clone())],
            &mut native_budget()?,
        )?);
        let x_bounds = [
            if case == 1 || (case == 2 && index == 0) {
                -3.0_f32
            } else {
                -4.0_f32
            },
            -3.0_f32,
        ];
        let y_bounds = if index == 0 {
            [if case == 2 { 1.0_f32 } else { 0.0_f32 }, 1.0_f32]
        } else if index == 1 {
            [-1.0_f32, 0.0_f32]
        } else {
            [0.0_f32, 0.0_f32]
        };
        let native_corners = if (case == 1 && index == 2) || (case == 2 && index == 0) {
            vec![(x_bounds[0], y_bounds[0])]
        } else {
            vec![
                (x_bounds[0], y_bounds[0]),
                (x_bounds[0], y_bounds[1]),
                (x_bounds[1], y_bounds[0]),
                (x_bounds[1], y_bounds[1]),
            ]
        };
        let corners = native_corners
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
        let recipe = match index {
            0 => PhaseRecipe::ADenominator(PhaseShift::PositivePi),
            1 => PhaseRecipe::ADenominator(PhaseShift::NegativePi),
            _ => PhaseRecipe::NegativeRealAxis,
        };
        rows.push(PhasePreparationRow {
            chart: proof.charts[index].clone(),
            support,
            schedule: PhaseRow {
                recipe,
                scale: 1.0_f32,
                denominator_floor: 1.0,
                ratio_cap: 2.0,
                reduced_cap: 0.339_f32,
                radius_numerator: 17,
                radius_denominator: 50,
                endpoint_error: 0.01,
                target: 0.01,
            },
            corners,
            row_sign: None,
        });
    }
    let arithmetic = ArithmeticContext::new()?;
    let envelopes_a = [NumericalInputEnvelope {
        domain: Enclosure::new(-4.0_f32, -3.0)?,
        diameter: 1.0,
    }];
    let envelopes_i = [NumericalInputEnvelope {
        domain: Enclosure::new(-2.0_f32, 2.0)?,
        diameter: 4.0,
    }];
    let mut limits = native_budget()?.limits().clone();
    limits.output_bytes = 16_000_000;
    limits.staged_payload_bytes = 16_000_000;
    let mut heap = Heap::new(HeapLimits::default())?;
    let mut account = ExecutionAccount::new(Budget::new(limits)?)?;
    let law = heap.prepare_retained_phase(
        &authority,
        PhasePreparationSpec::Binary32 {
            request: PhasePreparationRequest {
                goals: &[0.001_f32],
                max_degree: 2,
                pi_limits: PiLimits {
                    work: 100_000,
                    steps: 100,
                    staged_bytes: 1024,
                    output_bytes: 4096,
                },
                rows,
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
    )?;
    let super::super::FrozenLaw::Binary32(frozen) = law.frozen()? else {
        return Err("wrong cut format".into());
    };
    assert_eq!(frozen.preparation.rows().len(), 3);
    let request = build_phase_request_rows_values(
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
        [&[if case == 1 { -3.0_f32 } else { -3.5_f32 }], &[0.0_f32]],
        [0.0, if case == 2 { 0.0 } else { 0.5 }],
        3,
    )?;
    let mut loan = match heap.request_general_loan(request, &mut account) {
        GeneralLoanRequest::Granted(loan) => loan,
        GeneralLoanRequest::Refused(error, _) => return Err(error.into()),
    };
    loan.evaluate_masked_phase(&arithmetic, &mut account)?;
    assert_eq!(
        loan.phase_outcome(0)?,
        super::super::payload::PhaseCellOutcome::Complete
    );
    let tile = match heap.handback_general_loan(loan, &mut account) {
        GeneralHandbackOutcome::Published(tile) => tile,
        GeneralHandbackOutcome::Repair(error, _) => return Err(error.into()),
    };
    let reader = tile.reader(&heap, &mut account)?;
    let alternatives = reader.phase_alternatives()?;
    let upper = alternatives.read_f32(0, 0, 0, &mut account)?;
    let lower = alternatives.read_f32(0, 0, 1, &mut account)?;
    let axis = alternatives.read_f32(0, 0, 2, &mut account)?;
    assert_eq!(upper.chart(), PhaseChart::UpperLeft);
    assert_eq!(lower.chart(), PhaseChart::LowerLeft);
    assert_eq!(axis.chart(), PhaseChart::NegativeRealAxis);
    assert!(upper.values()[0] > 0.0);
    assert!(lower.values()[1] < 0.0);
    assert!(axis.values()[0] <= std::f32::consts::PI);
    assert!(std::f32::consts::PI <= axis.values()[1]);
    if case == 2 {
        let expected = std::f32::consts::PI - (1.0_f32 / 3.0).atan();
        assert!(upper.values()[0] <= expected);
        assert!(expected <= upper.values()[1]);
        assert!(upper.values()[1] < std::f32::consts::PI);
    }
    if case == 0 {
        let request = build_phase_request_rows_values(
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
            [&[-3.5_f32], &[1.5_f32]],
            [0.0, 0.0],
            3,
        )?;
        let mut loan = match heap.request_general_loan(request, &mut account) {
            GeneralLoanRequest::Granted(loan) => loan,
            GeneralLoanRequest::Refused(error, _) => return Err(error.into()),
        };
        loan.evaluate_masked_phase(&arithmetic, &mut account)?;
        assert!(matches!(
            loan.phase_outcome(0)?,
            super::super::payload::PhaseCellOutcome::Refused {
                cause: super::super::payload::PhaseRefusalCause::UnresolvedRow,
                ..
            }
        ));
        let _tile = match heap.handback_general_loan(loan, &mut account) {
            GeneralHandbackOutcome::Published(tile) => tile,
            GeneralHandbackOutcome::Repair(error, _) => return Err(error.into()),
        };
    }
    heap.release_retained_phase(law, &mut account)
        .map_err(|(error, _)| error)?;
    Ok(())
}

/// A checked negative-real cut retains three original rectangle alternatives.
/// ´test:unit:retained-phase-three-chart-source´
#[test]
fn retained_phase_three_chart_source() -> TestResult {
    three_chart_case(0)
}

/// A point axis row evaluates its frozen negative-real closure corner.
/// ´test:unit:retained-phase-point-axis-corner´
#[test]
fn retained_phase_point_axis_corner() -> TestResult {
    three_chart_case(1)
}

/// A point upper-left row retains its own frozen phase away from the live box.
/// ´test:unit:retained-phase-point-upper-corner´
#[test]
fn retained_phase_point_upper_corner() -> TestResult {
    three_chart_case(2)
}
