// SPDX-License-Identifier: AGPL-3.0-only
//! Independent brackets and original syntax in disjoint stores.
use super::{
    AT, Budget, Cas, Cell, Certificate, Derivative, Disposition, Face, FiniteSumRecipe, Interval,
    Leaf, Node, Operator, Order, PiBoundCertificate, Predicate, Quantifier, Question, Rational,
    Reduction, SincosTaylorClaim, Status, ValueEvidence, Window,
};
use crate::enclosure::sinusoid_derivative::Mode;
use crate::testing::common::{TestResult, default_budget};
use crate::testing::half_pi::{prepared, term};

/// Independent graph endpoints and erased inputs for mutations.
struct Example {
    /// Scalar zero.
    zero: crate::Handle,
    /// Free declaration.
    time: crate::Handle,
    /// Original occurrences.
    modes: Vec<Mode>,
    /// Original fold.
    source: crate::Handle,
    /// Analytic fold.
    target: crate::Handle,
}

/// Construct coefficients independently of the proposal code.
fn endpoints(cas: &mut Cas, header: &crate::Handle, order: Order) -> TestResult<Example> {
    let mut node = |op, args: &[crate::Handle]| term(cas, header, op, args);
    let time = node(Operator::Free("x".into()), &[])?;
    let mut number = |n: &str| {
        node(
            Operator::Rational(crate::Rational::parse(n, &mut default_budget()?)?),
            &[],
        )
    };
    let zero = number("0")?;
    let one = number("1")?;
    let two = number("2")?;
    let rates = [one.clone(), two];
    let modes = rates
        .into_iter()
        .map(|rate| Mode {
            rate,
            cosine: one.clone(),
            sine: zero.clone(),
        })
        .collect::<Vec<_>>();
    let delta = node(Operator::Sub, &[time.clone(), zero.clone()])?;
    let mut source = zero.clone();
    let mut target = zero.clone();
    for mode in &modes {
        let a = &mode.rate;
        let phase = node(Operator::Mul, &[a.clone(), delta.clone()])?;
        let cos = node(Operator::Cosine, std::slice::from_ref(&phase))?;
        let sin = node(Operator::Sine, &[phase])?;
        let ac = node(Operator::Mul, &[a.clone(), one.clone()])?;
        let az = node(Operator::Mul, &[a.clone(), zero.clone()])?;
        let minus = node(Operator::Neg, &[ac])?;
        let (c, s) = if order == Order::First {
            (az, minus)
        } else {
            let c = node(Operator::Mul, &[a.clone(), minus])?;
            let product = node(Operator::Mul, &[a.clone(), az])?;
            (c, node(Operator::Neg, &[product])?)
        };
        for (sum, left, right) in [
            (&mut source, one.clone(), zero.clone()),
            (&mut target, c, s),
        ] {
            let first = node(Operator::Mul, &[left, cos.clone()])?;
            let second = node(Operator::Mul, &[right, sin.clone()])?;
            let prefix = node(Operator::Add, &[sum.clone(), first])?;
            *sum = node(Operator::Add, &[prefix, second])?;
        }
    }
    Ok(Example {
        zero,
        time,
        modes,
        source,
        target,
    })
}

fn value(text: &str) -> TestResult<Rational> {
    Ok(Rational::parse(text, &mut default_budget()?)?)
}

fn pi() -> TestResult<PiBoundCertificate> {
    Ok(PiBoundCertificate {
        version: 1,
        terms: [2, 1],
        sums: [value("74/375")?, value("1/239")?],
        lower: value("157/50")?,
        upper: value("1571/500")?,
    })
}

fn face(x: &str) -> TestResult<Face> {
    Ok(Face {
        a: value(x)?,
        b: Rational::zero(),
    })
}

fn recipe(indices: [i64; 2], low: &str, high: &str) -> TestResult<FiniteSumRecipe> {
    let claim = SincosTaylorClaim {
        degree: 4,
        radius: value("9/10")?,
        sine_tail: value("1/1000000")?,
        cosine_tail: value("1/1000000")?,
    };
    Ok(FiniteSumRecipe {
        reductions: indices
            .into_iter()
            .map(|k| Reduction::Taylor(k, Box::new(claim.clone())))
            .collect(),
        claimed: Interval::new(value(low)?, value(high)?, &mut default_budget()?)?,
    })
}

/// The two independent brackets contain opposite directions.
fn crossing(right: bool) -> TestResult<Window> {
    let (a, z) = if right {
        ("26/5", "53/10")
    } else {
        ("1", "11/10")
    };
    Ok(Window {
        lower: face(a)?,
        upper: face(z)?,
        owned: [true, false],
    })
}

fn bracket(right: bool) -> TestResult<Leaf> {
    let shifts = if right { [3, 7] } else { [1, 1] };
    let positive = recipe(shifts, "1/1000", "3")?;
    let negative = recipe(shifts, "-3", "-1/1000")?;
    let premises = if right {
        [negative, positive, recipe(shifts, "1", "4")?]
    } else {
        [positive, negative, recipe(shifts, "-4", "-1")?]
    };
    Ok(Leaf::Isolated(premises, Disposition::Emit))
}

/// ´test:unit:sinusoid-isolation-replay´
#[test]
fn sinusoid_isolation_replay() -> TestResult {
    use crate::test_api::Reference;
    use crate::test_api::domain::ContextDraft;
    use crate::test_api::syntax::Draft;
    let mut portable = None;
    for fresh in [false, true] {
        let fixture = prepared("0", "0", true, fresh)?;
        let mut cas = fixture.cas;
        cas.limits.work = 1_000_000_000;
        cas.limits.arithmetic_steps = 20_000_000;
        cas.limits.condition_steps = 10_000_000;
        let first = endpoints(&mut cas, &fixture.header, Order::First)?;
        let second = endpoints(&mut cas, &fixture.header, Order::Second)?;
        let cells = [Cell {
            bounds: Vec::new(),
            point: None,
        }];
        let context = cas
            .admit(
                &[Draft::Context(ContextDraft::Root {
                    header: Reference::Existing(fixture.header.clone()),
                    admissible: Reference::Existing(fixture.domain.clone()),
                    assumptions: Vec::new(),
                })],
                &mut default_budget()?,
            )?
            .pop()
            .ok_or("missing root")?;
        let mut q = Question {
            first: Derivative {
                context: &context,
                time: &first.time,
                epoch: &first.zero,
                offset: &first.zero,
                level: &first.zero,
                modes: &first.modes,
                source: &first.source,
                target: &first.target,
                order: Order::First,
            },
            second: &second.target,
            cells: &cells,
            window: crossing(false)?,
            predicate: Predicate::Falling,
            quantifier: Quantifier::PerFibre,
            tau: value("1/8")?,
            epsilon: value("1/1000")?,
            versions: &[1, 1],
        };
        let mut budget = Budget::new(cas.limits.clone())?;
        let mut forest = Certificate {
            pi: pi()?,
            derivatives: [
                cas.prove_sinusoid_derivative(&q.first, &mut budget)?,
                cas.prove_sinusoid_derivative(
                    &Derivative {
                        order: Order::Second,
                        target: q.second,
                        ..q.first
                    },
                    &mut budget,
                )?,
            ],
            parameters: vec![(0..9).map(|_| ValueEvidence::Literal).collect()],
            nodes: vec![Node {
                parent: None,
                depth: 0,
                window: q.window.clone(),
                status: Status::Terminal(Box::new(bracket(false)?)),
            }],
            complete: true,
        };
        let bytes = cas.encode_sinusoid_isolation(&q, &forest, &mut budget)?;
        if let Some(original) = &portable {
            assert_eq!(original, &bytes);
        }
        portable = Some(bytes.clone());
        let root = q.first.context;
        q.first.context = &fixture.context;
        mismatch(super::checker::membership(&cas, &q, &cells[0], &mut budget));
        q.first.context = root;
        controls(&mut cas, &mut q, &mut forest, &bytes, fresh)?;
        refused_coordinates(&mut cas, &q)?;
        if !fresh {
            forest.complete = true;
            forest.nodes[0].status = Status::Terminal(Box::new(bracket(false)?));
            cases(&mut cas, &mut q, &mut forest)?;
        }
        forest.complete = true;
        q.window = crossing(true)?;
        q.predicate = Predicate::Rising;
        forest.nodes[0].window = q.window.clone();
        forest.nodes[0].status = Status::Terminal(Box::new(bracket(true)?));
        let rising = cas.encode_sinusoid_isolation(&q, &forest, &mut budget)?;
        cas.replay_sinusoid_isolation(&q, &rising, &mut budget)?;
        ownership(&mut cas, &mut q, &mut forest)?;
    }
    Ok(())
}

/// Check exact hit admission after prior spend and late rollback.
fn controls(
    cas: &mut Cas,
    q: &mut Question<'_>,
    forest: &mut Certificate,
    bytes: &[u8],
    reordered: bool,
) -> TestResult {
    use super::BudgetKind::{OutputBytes, WitnessBytes, Work};
    let limits = cas.limits.clone();
    let ledger = || Budget::new(limits.clone());
    let before = snapshot(cas);
    stage_limit(cas, q, bytes, if reordered { 1_360_826 } else { 1_360_380 })?;
    for (work, witness, output, ceiling) in [
        (10_951_020, 83_432, 160_866, Work),
        (10_951_021, 83_431, 160_866, WitnessBytes),
        (10_951_021, 83_432, 160_865, OutputBytes),
    ] {
        let mut short = limits.clone();
        short.work = work;
        short.witness_bytes = witness;
        short.output_bytes = output;
        let mut refusal = Budget::new(short)?;
        refusal.work(17, AT)?;
        limited(
            cas.replay_sinusoid_isolation(q, bytes, &mut refusal),
            ceiling,
        );
        assert_eq!(snapshot(cas), before);
    }
    assert_eq!(before.1, 0);
    let mut exact = limits.clone();
    exact.work = 10_951_021;
    exact.witness_bytes = 83_432;
    exact.output_bytes = 160_866;
    let mut budget = Budget::new(exact)?;
    budget.work(17, AT)?;
    let handle = cas.replay_sinusoid_isolation(q, bytes, &mut budget)?;
    assert_eq!(cas.retained_judgment_bytes(), 160_866);
    let mut baseline = ledger()?;
    baseline.work(17, AT)?;
    crate::testing::work_trace::without_observation(|| {
        cas.replay_sinusoid_isolation(q, bytes, &mut baseline)
    })?;
    let spent = baseline.usage().work;
    stage_limit(cas, q, bytes, if reordered { 1_630_092 } else { 1_629_646 })?;
    let length = u64::try_from(bytes.len())?;
    assert_eq!(
        (budget.usage().work, spent, length),
        (10_951_021, 10_951_015, 83_432)
    );
    let receipt = cas.sinusoid_isolation_claim(&handle, q, forest, &mut ledger()?)?;
    assert!(std::ptr::eq(receipt.question(), q));
    assert!(std::ptr::eq(receipt.forest(), forest));
    boundaries(cas, q, forest, bytes, &handle)?;
    for (work, witness, accepted) in [
        (spent, length, true),
        (spent - 1, length, false),
        (spent, length - 1, false),
    ] {
        let mut policy = limits.clone();
        policy.work = work;
        policy.witness_bytes = witness;
        policy.output_bytes = 160_866;
        let mut receiver = Budget::new(policy)?;
        receiver.work(17, AT)?;
        let (result, report) = crate::testing::work_trace::observed(4096, || {
            cas.replay_sinusoid_isolation(q, bytes, &mut receiver)
        });
        if !accepted {
            let category = if work < spent { Work } else { WitnessBytes };
            limited(result, category);
            continue;
        }
        assert!(receiver.usage().work >= 17);
        assert_eq!(result?, handle);
        assert_eq!(receiver.usage().work, spent);
        assert!(report.complete);
    }
    cas.sinusoid_isolation_claim(&handle, q, forest, &mut ledger()?)?;
    let mut short = limits.clone();
    short.output_bytes = 160_865;
    let mut refused = Budget::new(short)?;
    refused.work(17, AT)?;
    let settled = snapshot(cas);
    limited(
        cas.replay_sinusoid_isolation(q, bytes, &mut refused),
        OutputBytes,
    );
    assert_eq!(snapshot(cas), settled);
    mutations(cas, q, forest, bytes, &handle)
}

/// Mutations operate on the expected request and the original terminal evidence.
fn mutations(
    cas: &mut Cas,
    q: &mut Question<'_>,
    forest: &mut Certificate,
    bytes: &[u8],
    handle: &crate::Handle,
) -> TestResult {
    let limits = cas.limits.clone();
    let ledger = || Budget::new(limits.clone());
    let mut window = q.window.clone();
    window.owned[0] = false;
    let foreign = Question {
        first: Derivative {
            context: q.first.context,
            ..q.first
        },
        window,
        tau: q.tau.clone(),
        epsilon: q.epsilon.clone(),
        ..*q
    };
    mismatch(cas.decode_sinusoid_isolation(&foreign, bytes, &mut ledger()?));
    for end in [0, 7] {
        let mut changed = bytes.to_vec();
        changed[end] ^= 1;
        mismatch(cas.replay_sinusoid_isolation(q, &changed, &mut ledger()?));
    }
    q.versions = &[1, 2];
    mismatch(cas.sinusoid_isolation_claim(handle, q, forest, &mut ledger()?));
    q.versions = &[1, 1];
    q.quantifier = Quantifier::Existential;
    let missing = cas.encode_sinusoid_isolation(q, forest, &mut ledger()?)?;
    mismatch(cas.replay_sinusoid_isolation(q, &missing, &mut ledger()?));
    q.quantifier = Quantifier::PerFibre;
    forest.nodes[0].status = Status::Terminal(Box::new(Leaf::Unresolved(0, None)));
    let forged = cas.encode_sinusoid_isolation(q, forest, &mut ledger()?)?;
    mismatch(cas.replay_sinusoid_isolation(q, &forged, &mut ledger()?));
    forest.complete = false;
    let partial = cas.encode_sinusoid_isolation(q, forest, &mut ledger()?)?;
    let mut stale = None;
    let result: Result<(), _> = cas.transaction(&mut ledger()?, |cas, b| {
        stale = Some(cas.replay_sinusoid_isolation(q, &partial, b)?);
        Err(super::invalid())
    });
    mismatch(result);
    stale_refusal(cas.sinusoid_isolation_claim(
        &stale.ok_or("missing citation")?,
        q,
        forest,
        &mut ledger()?,
    ));
    Ok(())
}

/// Check the two closed hulls independently of face ownership.
fn ownership(cas: &mut Cas, q: &mut Question<'_>, forest: &mut Certificate) -> TestResult {
    let pi = Face {
        a: Rational::zero(),
        b: Rational::one(),
    };
    let mut policy = cas.limits.clone();
    policy.arithmetic_steps = 10_000_000;
    let mut budget = Budget::new(policy)?;
    let at = |a| -> TestResult<Face> {
        Ok(Face {
            a: value(a)?,
            b: Rational::one(),
        })
    };
    q.window = Window {
        lower: at("-1/8")?,
        upper: at("1/8")?,
        owned: [true, false],
    };
    q.predicate = Predicate::Touch;
    let pending = || Status::Terminal(Box::new(Leaf::Unresolved(0, None)));
    forest.complete = false;
    forest.nodes = vec![
        Node {
            parent: None,
            depth: 0,
            window: q.window.clone(),
            status: Status::Split(pi.clone(), [1, 2]),
        },
        Node {
            parent: Some(0),
            depth: 1,
            window: Window {
                lower: q.window.lower.clone(),
                upper: pi.clone(),
                owned: [true, false],
            },
            status: pending(),
        },
        Node {
            parent: Some(0),
            depth: 1,
            window: Window {
                lower: pi.clone(),
                upper: q.window.upper.clone(),
                owned: [true, false],
            },
            status: pending(),
        },
    ];
    let verify = |store: &mut Cas, c: &Certificate, b: &mut Budget| {
        let wire = store.encode_sinusoid_isolation(q, c, b)?;
        store.replay_sinusoid_isolation(q, &wire, b)
    };
    verify(cas, forest, &mut budget)?;
    touches(cas, q, forest, &pi, &mut budget)?;
    crossing_anchor(cas, q, &mut budget)?;
    forest.nodes[1].window.owned[1] = true;
    mismatch(verify(cas, forest, &mut budget));
    forest.nodes[1].window.owned[1] = false;
    forest.nodes[2].parent = Some(2);
    mismatch(verify(cas, forest, &mut budget));
    forest.nodes[2].parent = Some(0);
    forest.nodes[0].status = Status::Split(pi, [1, 1]);
    mismatch(verify(cas, forest, &mut budget));
    curvature(&mut budget)?;
    Ok(())
}

/// Strict negative curvature alone cannot discharge an omitted equality.
fn curvature(b: &mut Budget) -> TestResult {
    let bounds = pi()?;
    bounds.check(b)?;
    let circle = Interval::new(bounds.lower, bounds.upper, b)?;
    let constants = [0, 0, 0, 1, 1, 0, 2, 1, 0]
        .into_iter()
        .map(|n| Interval::singleton(&Rational::from_ratio(n, 1, b)?, b))
        .collect::<Result<Vec<_>, _>>()?;
    let scope = super::range::Scope {
        pi: &circle,
        values: &constants,
    };
    let neighborhood = Interval::new(value("3")?, value("33/10")?, b)?;
    assert_eq!(
        scope.sign(&neighborhood, 2, &recipe([2, 4], "-6", "-1")?, b)?,
        -1
    );
    assert_eq!(scope.sign(&circle, 0, &recipe([2, 4], "-1", "1")?, b)?, 0);
    assert_eq!(scope.sign(&circle, 1, &recipe([2, 4], "-1", "1")?, b)?, 0);
    mismatch(scope.sign(&circle, 2, &recipe([2, 4], "1", "6")?, b));
    Ok(())
}

/// Graph shape, publication and canonical map before a refusal.
fn snapshot(cas: &Cas) -> (crate::syntax::GraphCounts, u64, usize, usize, String) {
    (
        cas.counts(),
        cas.retained_judgment_bytes(),
        cas.retained_judgment_count(),
        cas.state.indices.len(),
        format!("{:?}", cas.state.intern),
    )
}

/// Probe independently typed public operations on the same ledger prefix.
fn boundaries(
    cas: &Cas,
    q: &Question<'_>,
    forest: &Certificate,
    bytes: &[u8],
    handle: &crate::Handle,
) -> TestResult {
    let n = u64::try_from(bytes.len())?;
    for action in 0..3 {
        let run = |budget: &mut Budget| {
            budget.work(17, AT)?;
            match action {
                0 => cas.encode_sinusoid_isolation(q, forest, budget).map(drop),
                1 => cas.decode_sinusoid_isolation(q, bytes, budget).map(drop),
                _ => cas
                    .sinusoid_isolation_claim(handle, q, forest, budget)
                    .map(|_| ()),
            }
        };
        let mut baseline = Budget::new(cas.limits.clone())?;
        run(&mut baseline)?;
        let cost = baseline.usage().work;
        let (expected, high) = [(251_468, 83_432), (761_952, 217_392), (334_906, 217_392)][action];
        assert_eq!(cost, expected);
        adjacent(cas, run, cost, n, high, n)?;
    }
    let mut wrong_version = bytes.to_vec();
    wrong_version[7] = b'9';
    mismatch(cas.decode_sinusoid_isolation(q, &wrong_version, &mut default_budget()?));
    let mut excessive = bytes.to_vec();
    let n = excessive.len();
    excessive[n - 4..].fill(u8::MAX);
    limited(
        cas.decode_sinusoid_isolation(q, &excessive, &mut default_budget()?),
        super::BudgetKind::WitnessBytes,
    );
    let mut extended = bytes.to_vec();
    extended.push(0);
    for malformed in [&bytes[..bytes.len() - 1], &extended] {
        framing(cas.decode_sinusoid_isolation(q, malformed, &mut default_budget()?));
    }
    Ok(())
}

/// Independently vary predicate, cell and numerical event shape.
fn cases(cas: &mut Cas, q: &mut Question<'_>, c: &mut Certificate) -> TestResult {
    let mut generous = cas.limits.clone();
    generous.arithmetic_steps = 10_000_000;
    let mut budget = Budget::new(generous)?;
    let admit = |store: &mut Cas, request: &Question<'_>, proof: &Certificate, b: &mut Budget| {
        let wire = store.encode_sinusoid_isolation(request, proof, b)?;
        store.replay_sinusoid_isolation(request, &wire, b)
    };
    q.predicate = Predicate::Rising;
    mismatch(admit(cas, q, c, &mut budget));
    q.predicate = Predicate::Falling;
    q.tau = value("1/100")?;
    mismatch(admit(cas, q, c, &mut budget));
    q.tau = value("1/8")?;
    let Status::Terminal(leaf) = &mut c.nodes[0].status else {
        return Err("missing crossing".into());
    };
    let Leaf::Isolated(_, disposition) = leaf.as_mut() else {
        return Err("missing bracket".into());
    };
    *disposition = Disposition::Opposite;
    mismatch(admit(cas, q, c, &mut budget));
    same_faces(cas, q, c, &mut budget)?;
    q.predicate = Predicate::Maximum;
    q.tau = value("1/2")?;
    q.window.lower = face("3")?;
    q.window.upper = face("33/10")?;
    q.window.owned = [true, true];
    c.nodes[0].window = q.window.clone();
    c.nodes[0].status = Status::Terminal(Box::new(Leaf::Isolated(
        [
            recipe([2, 4], "1/100", "2")?,
            recipe([2, 4], "-2", "-1/100")?,
            recipe([2, 4], "-6", "-1")?,
        ],
        Disposition::Emit,
    )));
    admit(cas, q, c, &mut budget)?;
    q.predicate = Predicate::Level;
    q.window.lower = face("0")?;
    q.window.upper = face("1/8")?;
    c.nodes[0].window = q.window.clone();
    c.nodes[0].status = Status::Terminal(Box::new(Leaf::RootFree(recipe([0, 0], "1", "3")?)));
    let point = [Cell {
        bounds: Vec::new(),
        point: Some(Vec::new()),
    }];
    let request = Question {
        first: Derivative {
            context: q.first.context,
            ..q.first
        },
        window: q.window.clone(),
        tau: q.tau.clone(),
        epsilon: q.epsilon.clone(),
        cells: &point,
        quantifier: Quantifier::Existential,
        ..*q
    };
    admit(cas, &request, c, &mut budget)?;
    parameter(cas, &request, c, &mut budget)?;
    q.tau = value("1/8")?;
    Ok(())
}

/// Bind a nonliteral evidence route to the exact original zero coefficient.
fn parameter(cas: &mut Cas, q: &Question<'_>, c: &mut Certificate, b: &mut Budget) -> TestResult {
    use crate::enclosure::{EnclosureGoal, EnclosureRequest, RefinementPolicy};
    let request = EnclosureRequest {
        target: q.first.offset.clone(),
        context: q.first.context.clone(),
        coordinates: Vec::new(),
        goal: EnclosureGoal::Width,
    };
    let policy = RefinementPolicy {
        version: 1,
        precision: 4,
        grid_ceiling: 64,
        rounds: 2,
        reduction_ceiling: 16,
        term_ceiling: 64,
        checking_work: 50_000,
    };
    let report = cas.enclose(&request, policy, b, &mut |_| false)?;
    let checked = report.checked.ok_or("missing offset closure")?;
    c.parameters[0][1] =
        ValueEvidence::OriginalEnclosure(policy, Box::new(checked.certificate().clone()));
    let bytes = cas.encode_sinusoid_isolation(q, c, b)?;
    cas.replay_sinusoid_isolation(q, &bytes, b)?;
    c.parameters[0][1] = ValueEvidence::Literal;
    Ok(())
}

/// Opposite ambient kinds and integer declarations cannot witness the original question.
fn refused_coordinates(cas: &mut Cas, q: &Question<'_>) -> TestResult {
    use crate::test_api::Reference;
    use crate::test_api::domain::{
        AmbientDomain, ContextDraft, HeaderDraft, RegionDraft, RegionExpr,
    };
    use crate::test_api::syntax::{Declaration, Draft, Environment};
    let mut budget = default_budget()?;
    let header = cas.handle(
        cas.state
            .context(cas.checked(q.first.context, &mut budget)?, &mut budget)?
            .header_id,
    );
    let base = cas
        .state
        .context(cas.checked(q.first.context, &mut budget)?, &mut budget)?;
    let mut projected = cas.state.region(base.admissible, &mut budget)?.clone();
    assert!(super::checker::root_region(&projected));
    projected.lies_over = Some(crate::solving::LiesOver {
        family: base.header_id,
        stratum: base.admissible,
    });
    assert!(!super::checker::root_region(&projected));
    let mut objects = cas.admit(
        &[
            Draft::Region(RegionDraft {
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Opaque("x".into()),
                expression: RegionExpr::Ambient,
            }),
            Draft::Context(ContextDraft::Root {
                header: Reference::Existing(header),
                admissible: Reference::Local(0),
                assumptions: Vec::new(),
            }),
        ],
        &mut budget,
    )?;
    let parent = objects.pop().ok_or("missing opaque context")?;
    let alien = cas
        .admit(
            &[Draft::Header(HeaderDraft::Core(Environment {
                declarations: vec![Declaration {
                    key: "h".into(),
                    display_name: "h".into(),
                    sort: crate::testing::common::real(),
                }],
                ..Environment::default()
            }))],
            &mut budget,
        )?
        .pop()
        .ok_or("missing foreign header")?;
    let h = term(cas, &alien, Operator::Free("h".into()), &[])?;
    let opaque = Question {
        first: Derivative {
            context: &parent,
            ..q.first
        },
        window: q.window.clone(),
        tau: q.tau.clone(),
        epsilon: q.epsilon.clone(),
        ..*q
    };
    let cell = Cell {
        bounds: vec![super::CoordinateBound {
            coordinate: h,
            interval: Interval::new(value("1/4")?, value("3/4")?, &mut budget)?,
        }],
        point: None,
    };
    let check = super::checker::membership;
    mismatch(check(cas, &opaque, &q.cells[0], &mut budget));
    mismatch(check(cas, q, &cell, &mut budget));

    Ok(())
}

/// Two native proofs are mandatory on each side of the owned stationary face.
fn touches(
    cas: &mut Cas,
    q: &Question<'_>,
    forest: &mut Certificate,
    pi: &Face,
    b: &mut Budget,
) -> TestResult {
    use super::{Anchor, anchors};
    let zero = anchors::prove(cas, q, pi, 0, 2, b)?;
    let stationary = anchors::prove(cas, q, pi, 1, 2, b)?;
    let anchor = || Anchor::Quadratic(q.window.clone(), stationary.clone());
    let contact = |right, sign| -> TestResult<Status> {
        Ok(Status::Terminal(Box::new(Leaf::Endpoint(
            right,
            zero.clone(),
            anchor(),
            recipe([2, 4], "-6", "-1")?,
            sign,
        ))))
    };
    forest.nodes[1].status = contact(true, Disposition::Excluded)?;
    forest.nodes[2].status = contact(false, Disposition::Emit)?;
    forest.complete = true;
    let bytes = cas.encode_sinusoid_isolation(q, forest, b)?;
    cas.replay_sinusoid_isolation(q, &bytes, b)?;
    forest.nodes[1].status = contact(true, Disposition::Emit)?;
    let duplicate = cas.encode_sinusoid_isolation(q, forest, b)?;
    mismatch(cas.replay_sinusoid_isolation(q, &duplicate, b));
    forest.nodes[1].status = contact(true, Disposition::Excluded)?;
    for wrong in [stationary.clone(), zero.clone()] {
        forest.nodes[2].status = Status::Terminal(Box::new(Leaf::Endpoint(
            false,
            wrong.clone(),
            Anchor::Quadratic(q.window.clone(), wrong),
            recipe([2, 4], "-6", "-1")?,
            Disposition::Emit,
        )));
        let forged = cas.encode_sinusoid_isolation(q, forest, b)?;
        equality_refusal(cas.replay_sinusoid_isolation(q, &forged, b));
    }
    forest.nodes[2].status = Status::Terminal(Box::new(Leaf::Unresolved(1, None)));
    forest.complete = false;
    let pending = cas.encode_sinusoid_isolation(q, forest, b)?;
    cas.replay_sinusoid_isolation(q, &pending, b)?;
    Ok(())
}

/// Prove the simple owned descending event at the exact half-pi face.
fn crossing_anchor(cas: &mut Cas, base: &Question<'_>, b: &mut Budget) -> TestResult {
    use super::{Anchor, anchors};
    let header = cas.handle(
        cas.state
            .context(cas.checked(base.first.context, b)?, b)?
            .header_id,
    );
    let level = term(cas, &header, Operator::Rational(value("-1")?), &[])?;
    let cut = |a| -> TestResult<Face> {
        Ok(Face {
            a: value(a)?,
            b: value("1/2")?,
        })
    };
    let q = Question {
        predicate: Predicate::Falling,
        first: Derivative {
            level: &level,
            ..base.first
        },
        window: Window {
            lower: cut("0")?,
            upper: cut("1/16")?,
            owned: [true, false],
        },
        tau: base.tau.clone(),
        epsilon: base.epsilon.clone(),
        ..*base
    };
    let second = Derivative {
        order: Order::Second,
        target: q.second,
        ..q.first
    };
    let proof = anchors::prove(cas, &q, &q.window.lower, 0, 1, b)?;
    let mut c = Certificate {
        pi: pi()?,
        derivatives: [
            cas.prove_sinusoid_derivative(&q.first, b)?,
            cas.prove_sinusoid_derivative(&second, b)?,
        ],
        parameters: vec![(0..9).map(|_| ValueEvidence::Literal).collect()],
        nodes: vec![Node {
            parent: None,
            depth: 0,
            window: q.window.clone(),
            status: Status::Terminal(Box::new(Leaf::Unresolved(0, None))),
        }],
        complete: true,
    };
    let terminal = |extra| -> TestResult<Status> {
        Ok(Status::Terminal(Box::new(Leaf::Endpoint(
            false,
            proof.clone(),
            Anchor::Simple(extra),
            recipe([1, 2], "-2", "-1/4")?,
            Disposition::Emit,
        ))))
    };
    c.nodes[0].status = terminal(None)?;
    let short = cas.encode_sinusoid_isolation(&q, &c, b)?;
    mismatch(cas.replay_sinusoid_isolation(&q, &short, b));
    c.nodes[0].status = terminal(Some(Window {
        lower: cut("-1/16")?,
        upper: cut("1/16")?,
        owned: [true, true],
    }))?;
    let bytes = cas.encode_sinusoid_isolation(&q, &c, b)?;
    cas.replay_sinusoid_isolation(&q, &bytes, b)?;
    Ok(())
}

/// Check both original insertion orders at adjacent staged ceilings with rollback.
fn stage_limit(cas: &mut Cas, q: &Question<'_>, bytes: &[u8], high: u64) -> TestResult {
    let before = snapshot(cas);
    for limit in [high - 1, high] {
        let mut policy = cas.limits.clone();
        policy.staged_payload_bytes = limit;
        let mut budget = Budget::new(policy)?;
        budget.work(17, AT)?;
        let mut attempt = None;
        let result: Result<(), super::Fault> = cas.transaction(&mut budget, |store, ledger| {
            attempt = Some(store.replay_sinusoid_isolation(q, bytes, ledger));
            Err(super::invalid())
        });
        mismatch(result);
        let outcome = attempt.ok_or("transaction failed before replay")?;
        if limit == high {
            outcome?;
        } else {
            limited(outcome, super::BudgetKind::StagedPayloadBytes);
        }
        assert_eq!(snapshot(cas), before);
    }
    Ok(())
}

/// Verify that the enclosure premises succeed before asking the event checker.
fn same_faces(
    cas: &mut Cas,
    q: &mut Question<'_>,
    c: &mut Certificate,
    b: &mut Budget,
) -> TestResult {
    let shifts = [1, 1];
    let positive = || recipe(shifts, "1/1000", "3");
    q.window.upper = face("26/25")?;
    c.nodes[0].window = q.window.clone();
    c.nodes[0].status = Status::Terminal(Box::new(Leaf::Isolated(
        [positive()?, positive()?, recipe(shifts, "-4", "-1")?],
        Disposition::Emit,
    )));
    let bytes = cas.encode_sinusoid_isolation(q, c, b)?;
    mismatch(cas.replay_sinusoid_isolation(q, &bytes, b));
    Ok(())
}

/// Reject any accidental success and show the owner's complete refusal during calibration.
#[track_caller]
fn mismatch<T>(result: Result<T, super::Fault>) {
    let fault = result.err().expect("mutation survived replay");
    assert_eq!(fault.kind, super::invalid().kind, "{fault:?}");
}

/// Unknown framing is classified separately from mathematical disagreement.
fn framing<T>(result: Result<T, super::Fault>) {
    let fault = result.err().expect("frame accepted");
    assert_eq!(fault.kind, crate::wire_read::invalid().kind, "{fault:?}");
}

/// Pin the independent original scalar statement rejected at the anchor.
fn equality_refusal<T>(result: Result<T, super::Fault>) {
    let fault = result.err().expect("forged equality accepted");
    assert_eq!(fault.kind, super::invalid().kind, "{fault:?}");
}

/// Reject a rolled back identifier before any replay.
fn stale_refusal<T>(result: Result<T, super::Fault>) {
    let fault = result.err().expect("citation survived rollback");
    assert_eq!(
        fault.kind,
        crate::FaultKind::Invalid(crate::InvalidCode::Reference)
    );
}

/// Admission failure retains the name of the refused ceiling.
fn limited<T>(result: Result<T, super::Fault>, target: super::BudgetKind) {
    let fault = result.err().expect("unfunded call accepted");
    assert!(
        matches!(fault.kind, crate::FaultKind::Exhausted { budget, .. } if budget == target),
        "{fault:?} {target:?}"
    );
}

/// Change a single typed resource with all other measured ceilings fixed.
fn adjacent(
    cas: &Cas,
    run: impl Fn(&mut Budget) -> Result<(), super::Fault>,
    cost: u64,
    n: u64,
    high: u64,
    output: u64,
) -> TestResult {
    use super::BudgetKind::{OutputBytes, StagedPayloadBytes, WitnessBytes, Work};
    for (work, witness, stage, published, refusal) in [
        (cost, n, high, output, None),
        (cost - 1, n, high, output, Some(Work)),
        (cost, n - 1, high, output, Some(WitnessBytes)),
        (cost, n, high - 1, output, Some(StagedPayloadBytes)),
        (cost, n, high, output - 1, Some(OutputBytes)),
    ] {
        let mut policy = cas.limits.clone();
        policy.work = work;
        policy.witness_bytes = witness;
        policy.staged_payload_bytes = stage;
        policy.output_bytes = published;
        let mut budget = Budget::new(policy)?;
        let result = run(&mut budget);
        if let Some(kind) = refusal {
            limited(result, kind);
        } else {
            result?;
        }
    }
    Ok(())
}

/// Build the parameter and integer controls under a common declaration list.
fn cell_header(
    cas: &mut Cas,
    budget: &mut Budget,
) -> TestResult<(crate::Handle, crate::Handle, crate::Handle)> {
    use crate::test_api::Reference;
    use crate::test_api::domain::{
        AmbientDomain, ContextDraft, HeaderDraft, RegionDraft, RegionExpr,
    };
    use crate::test_api::syntax::{AtomicSort, Declaration, Draft, Environment, Sort};

    let real = |key: &str| Declaration {
        key: key.into(),
        display_name: key.into(),
        sort: crate::testing::common::real(),
    };
    let header = cas
        .admit(
            &[Draft::Header(HeaderDraft::Core(Environment {
                declarations: vec![
                    real("x"),
                    real("h"),
                    Declaration {
                        key: "n".into(),
                        display_name: "n".into(),
                        sort: Sort::Value(AtomicSort::Integer),
                    },
                ],
                ..Environment::default()
            }))],
            budget,
        )?
        .pop()
        .ok_or("missing integer header")?;
    let mut objects = cas.admit(
        &[
            Draft::Region(RegionDraft {
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::Ambient,
            }),
            Draft::Context(ContextDraft::Root {
                header: Reference::Existing(header.clone()),
                admissible: Reference::Local(0),
                assumptions: Vec::new(),
            }),
        ],
        budget,
    )?;
    let context = objects.pop().ok_or("missing assignments context")?;
    let n = cas
        .admit(
            &[Draft::Expression(
                crate::test_api::syntax::ExpressionDraft {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    space: None,
                    operator: Operator::Free("n".into()),
                    sort: Sort::Value(AtomicSort::Integer),
                    binding: None,
                    operands: Vec::new(),
                },
            )],
            budget,
        )?
        .pop()
        .ok_or("missing integer coordinate")?;
    Ok((header, context, n))
}

/// A box level changes only the original level and its ordered witness slots.
#[test]
fn sinusoid_isolation_level_cell() -> TestResult {
    let mut limits = default_budget()?.limits().clone();
    limits.work = 1_000_000_000;
    limits.arithmetic_steps = 10_000_000;
    limits.condition_steps = 10_000_000;
    let mut cas = Cas::new(limits.clone())?;
    let mut budget = Budget::new(limits)?;
    let (header, context, n) = cell_header(&mut cas, &mut budget)?;
    let level = term(&mut cas, &header, Operator::Free("h".into()), &[])?;
    let first = endpoints(&mut cas, &header, Order::First)?;
    let second = endpoints(&mut cas, &header, Order::Second)?;
    let cell = Cell {
        bounds: vec![super::CoordinateBound {
            coordinate: level.clone(),
            interval: Interval::new(value("-1/20")?, value("1/20")?, &mut budget)?,
        }],
        point: None,
    };
    let cells = [cell];
    let q = Question {
        first: Derivative {
            context: &context,
            time: &first.time,
            epoch: &first.zero,
            offset: &first.zero,
            level: &level,
            modes: &first.modes,
            source: &first.source,
            target: &first.target,
            order: Order::First,
        },
        second: &second.target,
        cells: &cells,
        window: crossing(false)?,
        predicate: Predicate::Falling,
        quantifier: Quantifier::PerFibre,
        tau: value("1/8")?,
        epsilon: value("1/1000")?,
        versions: &[1, 1],
    };

    let mut forest = Certificate {
        pi: pi()?,
        derivatives: [
            cas.prove_sinusoid_derivative(&q.first, &mut budget)?,
            cas.prove_sinusoid_derivative(
                &Derivative {
                    order: Order::Second,
                    target: q.second,
                    ..q.first
                },
                &mut budget,
            )?,
        ],
        parameters: vec![(0..9).map(|_| ValueEvidence::Literal).collect()],
        nodes: vec![Node {
            parent: None,
            depth: 0,
            window: q.window.clone(),
            status: Status::Terminal(Box::new(bracket(false)?)),
        }],
        complete: true,
    };
    level_proof(&mut cas, &q, &mut forest, &mut budget)?;
    cell_controls(&mut cas, &q, &forest, n, &mut budget)?;
    Ok(())
}

/// Reuse the same box and original coefficient evidence across independent requests.
fn cell_controls(
    cas: &mut Cas,
    q: &Question<'_>,
    forest: &Certificate,
    integer: crate::Handle,
    b: &mut Budget,
) -> TestResult {
    let bound = q.cells[0].bounds[0].clone();
    let cells = [Cell {
        bounds: vec![bound.clone()],
        point: Some(vec![Rational::zero()]),
    }];
    let request = Question {
        first: Derivative {
            context: q.first.context,
            ..q.first
        },
        window: q.window.clone(),
        tau: q.tau.clone(),
        epsilon: q.epsilon.clone(),
        cells: &cells,
        quantifier: Quantifier::Existential,
        ..*q
    };
    let bytes = cas.encode_sinusoid_isolation(&request, forest, b)?;
    cas.replay_sinusoid_isolation(&request, &bytes, b)?;
    let admit = |mutated: &Cell, budget: &mut Budget| {
        super::checker::membership(cas, &request, mutated, budget)
    };
    let mut bad = Cell {
        bounds: vec![bound.clone()],
        point: Some(vec![value("1/10")?]),
    };
    mismatch(admit(&bad, b));
    bad.bounds.push(bound);
    bad.point = Some(vec![Rational::zero(), Rational::zero()]);
    mismatch(admit(&bad, b));
    let original = cas.state.context(cas.checked(q.first.context, b)?, b)?;
    let sort_only = cas.state.expression(cas.checked(&integer, b)?, b)?;
    assert_eq!(sort_only.header, original.header_id);
    bad.bounds = vec![super::CoordinateBound {
        coordinate: integer,
        interval: Interval::new(value("1/4")?, value("3/4")?, b)?,
    }];
    bad.point = Some(vec![value("1/2")?]);
    mismatch(admit(&bad, b));
    bad.point = None;
    mismatch(super::checker::membership(cas, q, &bad, b));
    Ok(())
}

fn level_proof(cas: &mut Cas, q: &Question<'_>, c: &mut Certificate, b: &mut Budget) -> TestResult {
    use crate::enclosure::{EnclosureGoal, EnclosureRequest, RefinementPolicy};
    let request = EnclosureRequest {
        target: q.first.level.clone(),
        context: q.first.context.clone(),
        coordinates: q.cells[0].bounds.clone(),
        goal: EnclosureGoal::Width,
    };
    let policy = RefinementPolicy {
        version: 1,
        precision: 3,
        grid_ceiling: 64,
        rounds: 2,
        reduction_ceiling: 16,
        term_ceiling: 64,
        checking_work: 50_000,
    };
    let report = cas.enclose(&request, policy, b, &mut |_| false)?;
    let checked = report.checked.ok_or("missing level enclosure")?;
    c.parameters[0][2] =
        ValueEvidence::OriginalEnclosure(policy, Box::new(checked.certificate().clone()));
    let bytes = cas.encode_sinusoid_isolation(q, c, b)?;
    cas.replay_sinusoid_isolation(q, &bytes, b)?;

    Ok(())
}
