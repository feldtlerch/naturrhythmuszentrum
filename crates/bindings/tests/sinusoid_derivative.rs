// SPDX-License-Identifier: AGPL-3.0-only
//! Physical sinusoid derivative correspondence across frozen declarations and graph stores.

use nrz_cas::syntax::{AtomicSort, Declaration as Symbol, Environment, Field, Sort};
use std::rc::Rc;

use fixture::{Fixture, matrix, real};
use nrz_bindings::readings::{CoordinateFamily, EntryMeaning};
use nrz_cas::readings::{AffineMap, EntryIndex, SelectionSpec};

use nrz_bindings::*;
use nrz_bindings::{
    CheckedSinusoidDerivative as Proof, LcWaveformRole as Tag, NumericalInputNode as Node,
    SinusoidOrder as Order,
};
use nrz_cas::limits::Limits;

#[path = "../src/testing/readings.rs"]
#[expect(
    dead_code,
    clippy::redundant_pub_crate,
    reason = "only the physical input subset is needed"
)]
mod fixture;
type TestResult<T = ()> = Result<T, Box<dyn std::error::Error>>;

/// Select a checked physical input coordinate.
fn selected_reading_symbols(
    descriptor: &Descriptor,
    budget: &mut Budget,
) -> Result<BindingSymbols, Box<dyn std::error::Error>> {
    let mut source = Fixture::new(&[("z", matrix(1, 1)), ("v", real())])?;
    let entry = EntryMeaning::new(
        descriptor.clone(),
        ReferenceDefinition::unit("selected", descriptor)?,
        None,
        budget,
    )?;
    let family = CoordinateFamily::new(
        &source.cas,
        &source.context,
        &source.symbol("z")?,
        vec![entry.clone()],
        budget,
    )?;
    let reading = source.define(
        &family,
        "v",
        SelectionSpec::Entry(EntryIndex { row: 0, column: 0 }),
        AffineMap::identity(1, budget)?,
        vec![entry],
    )?;
    let graph = Rc::new(source.cas);
    if descriptor == &descriptor.coherent() {
        Ok(BindingSymbols::from_reading(graph, &reading, budget)?)
    } else {
        Ok(BindingSymbols::from_numerical_point_reading(
            graph, &reading, budget,
        )?)
    }
}

/// Independent original request with portable input order.
struct Physical {
    /// Frozen original graph.
    owner: Rc<CheckedDeclarations>,
    /// Physical positions.
    declaration: LcWaveformDeclaration,
    /// Original identity.
    token: LcWaveformDeclarationToken,
    /// Input coordinates.
    bindings: Vec<LcWaveformBinding>,
    /// Proposed schedules.
    nodes: Vec<Vec<Node>>,
}

/// Construct a circuit with independently checked product coordinates.
#[expect(
    clippy::too_many_lines,
    reason = "one physical declaration binds its symbols and endpoint inventory together"
)]
fn circuit(order: Order, wrong: bool, stale: bool) -> TestResult<Physical> {
    let mut budget = Budget::new(Limits::default())?;
    let mut registry = Registry::with_waveform(ExponentPolicy::Rational)?;
    let voltage = LcQuantity::VoltageAmplitude.descriptor()?;
    let current = LcQuantity::CurrentAmplitude.descriptor()?;
    let ratio = LcQuantity::AmplitudeRatio.descriptor()?;
    let angular = LcQuantity::AngularFrequency.descriptor()?;
    let time = LcQuantity::Time(0).descriptor()?;
    let first = Kind::voltage_per_time()?;
    let second = Kind::voltage_per_time_squared()?;
    for (left, right, result) in [
        (ratio.kind(), current.kind(), voltage.kind()),
        (angular.kind(), voltage.kind(), &first),
        (angular.kind(), &first, &second),
    ] {
        registry.register_binary(
            BinaryOp::Multiply,
            left.clone(),
            right.clone(),
            result.clone(),
        )?;
    }
    let names = ["t", "t0", "v0", "h", "a", "r", "i0"];

    let environment = Environment {
        declarations: names
            .iter()
            .map(|name| Symbol {
                key: (*name).into(),
                display_name: (*name).into(),
                sort: Sort::Value(AtomicSort::Scalar(Field::Real)),
            })
            .collect(),
        ..Environment::default()
    };
    let mut context = Context::with_cas_limits(
        registry,
        Limits::default(),
        environment,
        Limits {
            work: 1_000_000_000,
            replay_work: 1_000_000_000,
            ..Limits::default()
        },
    )?;
    let mut positions = Vec::new();
    let mut occurrences = Vec::new();
    let mut embeddings = Vec::new();
    let mut inputs = Vec::new();
    for (tag, quantity) in [
        (Tag::Inductance, LcQuantity::Inductance),
        (Tag::Capacitance, LcQuantity::Capacitance),
    ] {
        embeddings.push(LcWaveformEmbedding {
            position: positions.len(),
            quantity,
            root_input: None,
        });
        positions.push(LcWaveformPosition::new(
            tag,
            0,
            None,
            None,
            None,
            quantity.descriptor()?,
        )?);
    }
    let rows = [
        (Tag::Time, &time),
        (Tag::Time, &time),
        (Tag::InitialVoltage, &voltage),
        (Tag::VoltageLevel, &voltage),
        (Tag::AngularFrequency, &angular),
        (Tag::ElementRatio, &ratio),
        (Tag::InitialCurrent, &current),
    ];
    for (index, (name, (tag, d))) in names.into_iter().zip(rows).enumerate() {
        context.declare(
            name.into(),
            Declaration::Input {
                descriptor: d.clone(),
                nonzero: false,
                evidence: Evidence::default(),
            },
        )?;
        if stale && index == 5 {
            inputs.push(Rc::new(context.check(&context.parse("old", "t")?)?));
        }
        let sample = match index {
            0 => Some(0),
            1 => Some(1),
            _ => None,
        };
        let position = positions.len();
        positions.push(LcWaveformPosition::new(
            tag,
            0,
            sample,
            None,
            Some(index),
            d.clone(),
        )?);
        occurrences.push(LcWaveformOccurrence {
            position,
            source: index,
            support: LcInterval::unbounded(),
        });
        if index == 4 {
            embeddings.push(LcWaveformEmbedding {
                position,
                quantity: LcQuantity::AngularFrequency,
                root_input: None,
            });
        }
    }
    let mut texts = vec!["t", "t0", "v0", "h", "a", "v0", "-(r*i0)"];
    let mut nodes = vec![
        vec![Node::Leaf(0)],
        vec![Node::Leaf(1)],
        vec![Node::Leaf(2)],
        vec![Node::Leaf(3)],
        vec![Node::Leaf(4)],
        vec![Node::Leaf(2)],
        vec![Node::Leaf(5), Node::Leaf(6), Node::Mul(0, 1), Node::Neg(2)],
    ];
    let mut c = vec![
        Node::Leaf(4),
        Node::Leaf(5),
        Node::Leaf(6),
        Node::Mul(1, 2),
        Node::Neg(3),
        Node::Mul(0, 4),
    ];
    let mut s = vec![Node::Leaf(4), Node::Leaf(2), Node::Mul(0, 1)];
    if !wrong {
        s.push(Node::Neg(2));
    }
    let result = if order == Order::First {
        texts.extend(["a*(-(r*i0))", if wrong { "a*v0" } else { "-(a*v0)" }]);
        nodes.extend([c, s]);
        (Tag::VoltageDerivative, Kind::voltage_per_time()?)
    } else {
        texts.extend([
            if wrong { "a*(a*v0)" } else { "a*(-(a*v0))" },
            "-(a*(a*(-(r*i0))))",
        ]);
        let last = s.len();
        s.push(Node::Mul(0, last - 1));
        c.extend([Node::Mul(0, 5), Node::Neg(6)]);
        nodes.extend([s, c]);
        (
            Tag::VoltageSecondDerivative,
            Kind::voltage_per_time_squared()?,
        )
    };
    for (index, text) in texts.into_iter().enumerate().skip(inputs.len()) {
        inputs.push(Rc::new(
            context.check(&context.parse(&format!("coefficient{index}"), text)?)?,
        ));
    }
    let owner = Rc::new(context.freeze()?);
    let mut bindings = Vec::new();
    for (index, (name, (_, d))) in names.into_iter().zip(rows).enumerate() {
        bindings.push(LcWaveformBinding {
            occurrence: index,
            selection: 0,
            symbols: selected_reading_symbols(d, &mut budget)?,
            snapshot: Some(owner.id().clone()),
            original_key: Some(name.into()),
            conversion: d.conversion_to(d)?,
        });
    }
    positions.push(LcWaveformPosition::new(
        Tag::VoltageSample,
        0,
        Some(0),
        None,
        None,
        voltage,
    )?);
    positions.push(LcWaveformPosition::new(
        result.0,
        0,
        Some(0),
        None,
        None,
        Descriptor::new(result.1, Measure::coherent(), Role::Difference)?,
    )?);
    let root = LcRelation::new("epoch".into(), 2, vec![], &mut budget)?;
    let declaration = LcWaveformDeclaration::new_with_requested(
        &root,
        &positions,
        &occurrences,
        &embeddings,
        &bindings,
        &inputs,
        &mut budget,
    )?;
    let token = LcWaveformDeclarationToken::admit(&declaration, &bindings, &mut budget)?;
    Ok(Physical {
        owner,
        declaration,
        token,
        bindings,
        nodes,
    })
}

use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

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
        if event.metadata().name() == "nrz.layout" {
            self.0.fetch_add(1, Ordering::Relaxed);
        }
    }
    fn enter(&self, _: &tracing::span::Id) {}
    fn exit(&self, _: &tracing::span::Id) {}
}
/// Preserve owner and coefficients while challenging the epoch and output role.
fn altered_endpoints(request: &SinusoidRequest<'_>, evidence: &nrz_cas::Handle) -> TestResult {
    let original = request.declaration;
    let mut inputs = original.requested().to_vec();
    inputs[1] = Rc::clone(&inputs[0]);
    let mut schedules = request.schedules.to_vec();
    schedules[1] = schedules[0];
    let mut positions = original.positions().to_vec();
    let mut budget = ledger(1_000_000_000)?;
    let challenge = |positions: &[LcWaveformPosition],
                     inputs: &[Rc<CheckedExpression>],
                     schedules: &[&[Node]],
                     budget: &mut Budget|
     -> TestResult<AdmissionError> {
        let declaration = LcWaveformDeclaration::new_with_requested(
            original.root(),
            positions,
            original.occurrences(),
            original.embeddings(),
            request.bindings,
            inputs,
            budget,
        )?;
        let token = LcWaveformDeclarationToken::admit(&declaration, request.bindings, budget)?;
        let changed = SinusoidRequest {
            declaration: &declaration,
            token: &token,
            schedules,
            ..*request
        };
        Proof::attach(&changed, evidence, budget)
            .err()
            .ok_or_else(|| "accepted changed physical request".into())
    };
    assert!(matches!(
        challenge(&positions, &inputs, &schedules, &mut budget)?,
        AdmissionError::Algebra(_)
    ));
    if request.order == Order::First {
        let kind = Kind::magnetic_flux_linkage_per_time_squared()?;
        let last = positions.last_mut().ok_or("missing output")?;
        assert_eq!(last.descriptor().dimension(), &kind.dimension()?);
        *last = LcWaveformPosition::new(
            Tag::FluxSecondDerivative,
            0,
            Some(0),
            None,
            None,
            Descriptor::new(kind, Measure::coherent(), Role::Difference)?,
        )?;
        assert!(matches!(
            challenge(
                &positions,
                original.requested(),
                request.schedules,
                &mut budget
            )?,
            AdmissionError::ValueMismatch
        ));
    }
    let mut reversed = request.schedules.to_vec();
    reversed.swap(0, 1);
    let changed = SinusoidRequest {
        schedules: &reversed,
        ..*request
    };
    assert!(matches!(
        Proof::attach(&changed, evidence, &mut budget),
        Err(AdmissionError::ValueMismatch)
    ));
    let changed_order = SinusoidRequest {
        order: if request.order == Order::First {
            Order::Second
        } else {
            Order::First
        },
        ..*request
    };
    assert!(Proof::attach(&changed_order, evidence, &mut budget).is_err());
    reversed[0] = &[Node::Leaf(0), Node::Leaf(0)];
    let disconnected = SinusoidRequest {
        schedules: &reversed,
        ..*request
    };
    assert!(Proof::generate(&disconnected, &mut budget).is_err());
    Ok(())
}

/// ´test:integration:sinusoid-physical-derivatives´
#[test]
fn sinusoid_physical_derivatives() -> TestResult {
    for order in [Order::First, Order::Second] {
        let pins = match order {
            Order::First => [14_284_641, 508_949, 184_949],
            Order::Second => [29_905_309, 584_980, 190_287],
        };
        let run = || -> TestResult<Vec<u8>> {
            let producer = circuit(order, false, false)?;
            let bytes = producer.with_request(order, |request| {
                let mut b = ledger(pins[0])?;
                let bytes = Proof::generate(request, &mut b)?;
                assert_eq!(b.usage().work, pins[0]);
                Ok(bytes)
            })?;
            circuit(order, false, false)?.with_request(order, |request| {
                let mut b = ledger(pins[1])?;
                let proof = Proof::replay(request, &bytes, &mut b)?;
                assert_eq!(b.usage().work, pins[1]);
                let mut b = ledger(pins[2])?;
                let attached = Proof::attach(request, proof.evidence(), &mut b)?;
                assert_eq!(b.usage().work, pins[2]);
                assert_eq!(
                    attached.derivative_expression(),
                    proof.derivative_expression()
                );
                assert_eq!(attached.source_expression(), proof.source_expression());
                assert!(
                    Proof::attach(request, proof.source_expression(), &mut ledger(pins[2])?)
                        .is_err()
                );
                assert!(matches!(
                    Proof::attach(request, proof.evidence(), &mut ledger(pins[2] - 1)?),
                    Err(AdmissionError::Algebra(nrz_cas::Fault {
                        kind: nrz_cas::FaultKind::Exhausted {
                            budget: nrz_cas::limits::BudgetKind::Work,
                            ..
                        },
                        ..
                    }))
                ));
                producer.with_request(order, |foreign| {
                    assert!(
                        Proof::attach(foreign, proof.evidence(), &mut ledger(pins[2])?).is_err()
                    );
                    let mixed = SinusoidRequest {
                        owner: foreign.owner,
                        ..*request
                    };
                    assert!(Proof::generate(&mixed, &mut ledger(pins[0])?).is_err());
                    Ok(())
                })?;
                altered_endpoints(request, proof.evidence())?;
                for (sign, stale) in [(true, false), (false, true)] {
                    circuit(order, sign, stale)?.with_request(order, |bad| {
                        assert!(Proof::generate(bad, &mut ledger(pins[0] + 1_000_000)?).is_err());
                        assert!(
                            Proof::replay(bad, &bytes, &mut ledger(pins[1] + 1_000_000)?).is_err()
                        );
                        assert!(
                            Proof::attach(bad, proof.evidence(), &mut ledger(pins[2] + 1_000_000)?)
                                .is_err()
                        );
                        Ok(())
                    })?;
                }
                Ok(())
            })?;
            circuit(order, false, false)?.with_request(order, |request| {
                assert!(Proof::generate(request, &mut ledger(pins[0] - 1)?).is_err());
                Ok(())
            })?;
            circuit(order, false, false)?.with_request(order, |request| {
                assert!(Proof::replay(request, &bytes, &mut ledger(pins[1] - 1)?).is_err());
                Ok(())
            })?;
            Ok(bytes)
        };

        let events = Arc::new(AtomicUsize::new(0));
        let observed = observer_dispatch::with_observer(Enabled(Arc::clone(&events)), run)?;
        let quiet =
            observer_dispatch::with_observer(tracing::subscriber::NoSubscriber::new(), run)?;
        assert_eq!(observed, quiet);
        assert!(events.load(Ordering::Relaxed) > 0);
    }
    Ok(())
}

#[path = "../src/testing/observer_dispatch.rs"]
mod observer_dispatch;

impl Physical {
    /// Keep schedule views alive through one public operation sequence.
    fn with_request<T>(
        &self,
        order: Order,
        action: impl FnOnce(&SinusoidRequest<'_>) -> TestResult<T>,
    ) -> TestResult<T> {
        let schedules = self.nodes.iter().map(Vec::as_slice).collect::<Vec<_>>();
        action(&SinusoidRequest {
            owner: &self.owner,
            declaration: &self.declaration,
            token: &self.token,
            bindings: &self.bindings,
            schedules: &schedules,
            order,
        })
    }
}

/// Carry unrelated cumulative spend into every boundary.
fn ledger(work: u64) -> TestResult<Budget> {
    let mut budget = Budget::new(Limits {
        work,
        replay_work: 1_000_000_000,
        ..Limits::default()
    })?;
    budget.work(17, nrz_cas::Location::new("physical test"))?;
    Ok(budget)
}
