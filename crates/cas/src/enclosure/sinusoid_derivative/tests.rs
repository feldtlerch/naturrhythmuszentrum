// SPDX-License-Identifier: AGPL-3.0-only
//! Independent endpoints, including reconstruction in another graph.
use super::BudgetKind;
use super::{Mode, Order, Question};
use crate::model::Operator;
use crate::testing::common::{TestResult, default_budget};
use crate::testing::half_pi::{prepared, term};

/// ´test:unit:sinusoid-derivative-replay´
#[test]
fn sinusoid_derivative_replay() -> TestResult {
    for order in [Order::First, Order::Second] {
        replay_order(order)?;
    }
    Ok(())
}

/// The two-mode endpoints are constructed without the correspondence producer.
fn replay_order(order: Order) -> TestResult {
    let mut certificate: Option<Vec<u8>> = None;
    let mut cost = 0;
    for trial in 0..5 {
        let fixture = prepared("0", "0", true, trial != 0)?;
        let mut cas = fixture.cas;
        cas.limits.work = 1_000_000_000;
        let limits = cas.limits.clone();
        let ledger = || super::Budget::new(limits.clone());
        let Example {
            zero,
            one,
            time,
            modes,
            source,
            target,
        } = endpoints(&mut cas, &fixture.header, order, false)?;
        let mut q = Question {
            context: &fixture.context,
            time: &time,
            epoch: &zero,
            offset: &zero,
            level: &zero,
            modes: &modes,
            source: &source,
            target: &target,
            order,
        };
        if let Some(bytes) = certificate.as_ref() {
            cost = replay_controls(&mut cas, &q, bytes, trial, cost)?;
            let mut changed = bytes.clone();
            changed[7] ^= 1;
            assert!(
                cas.replay_sinusoid_derivative(&q, &changed, &mut ledger()?)
                    .is_err()
            );
            let reversed = [modes[1].clone(), modes[0].clone()];
            for other in [
                Question {
                    modes: &reversed,
                    ..q
                },
                Question {
                    target: &source,
                    ..q
                },
                Question { epoch: &one, ..q },
                Question { level: &one, ..q },
                Question {
                    context: &fixture.domain,
                    ..q
                },
                Question { time: &one, ..q },
            ] {
                assert!(
                    cas.replay_sinusoid_derivative(&other, bytes, &mut ledger()?)
                        .is_err()
                );
            }
        } else {
            let mut budget = ledger()?;
            let data = cas.prove_sinusoid_derivative(&q, &mut budget)?;
            let expected = match order {
                Order::First => (41_810_435, 28_040),
                Order::Second => (90_237_005, 50_130),
            };
            assert_eq!((budget.usage().work, data.len()), expected);
            certificate = Some(data);
            q.level = &time;
            assert!(cas.prove_sinusoid_derivative(&q, &mut ledger()?).is_err());
        }
    }
    Ok(())
}

/// Compare fresh ledgers and verify rollback on a late refusal.
fn replay_controls(
    cas: &mut super::Cas,
    q: &Question<'_>,
    bytes: &[u8],
    trial: usize,
    mut cost: u64,
) -> TestResult<u64> {
    let limits = cas.limits.clone();
    let ledger = || super::Budget::new(limits.clone());
    let order = q.order;
    let replay = |work, witness_bytes, cas: &mut super::Cas| -> TestResult<u64> {
        let mut policy = limits.clone();
        policy.work = work;
        policy.witness_bytes = witness_bytes;
        let mut budget = super::Budget::new(policy)?;
        let retained = cas.replay_sinusoid_derivative(q, bytes, &mut budget)?;
        let spent = budget.usage().work;
        let mut reader = ledger()?;
        let view = cas.sinusoid_derivative_claim(&retained, q, &mut reader)?;
        assert_eq!(view.question().target, q.target);
        let (work, witness, staged) = match order {
            Order::First => (125_683, 28_040, 37_856),
            Order::Second => (136_344, 50_130, 46_816),
        };
        let mut exact = limits.clone();
        exact.work = work;
        exact.witness_bytes = witness;
        exact.staged_payload_bytes = staged;
        for kind in [BudgetKind::WitnessBytes, BudgetKind::StagedPayloadBytes] {
            let mut below = exact.clone();
            if kind == BudgetKind::WitnessBytes {
                below.witness_bytes -= 1;
            } else {
                below.staged_payload_bytes -= 1;
            }
            let mut short = super::Budget::new(below)?;
            short.work(17, super::AT)?;
            assert!(
                cas.sinusoid_derivative_claim(&retained, q, &mut short)
                    .is_err()
            );
        }
        let mut funded = super::Budget::new(exact.clone())?;
        funded.work(17, super::AT)?;
        cas.sinusoid_derivative_claim(&retained, q, &mut funded)?;
        exact.work -= 1;
        let mut short = super::Budget::new(exact)?;
        short.work(17, super::AT)?;
        assert!(
            cas.sinusoid_derivative_claim(&retained, q, &mut short)
                .is_err()
        );
        let changed = Question {
            level: q.time,
            ..*q
        };
        assert!(
            cas.sinusoid_derivative_claim(&retained, &changed, &mut ledger()?)
                .is_err()
        );
        assert!(
            cas.sinusoid_derivative_claim(q.context, q, &mut ledger()?)
                .is_err()
        );
        Ok(spent)
    };
    let n = u64::try_from(bytes.len())?;
    match trial {
        1 => {
            cost = crate::testing::work_trace::without_observation(|| replay(limits.work, n, cas))?;
            assert_eq!(
                cost,
                match order {
                    Order::First => 550_009,
                    Order::Second => 681_062,
                }
            );
        }
        2 | 3 => {
            let (result, report) =
                crate::testing::work_trace::observed(if trial == 2 { 4096 } else { 0 }, || {
                    replay(cost, n, cas)
                });
            assert_eq!(result?, cost);
            assert_eq!(report.complete, trial == 2);
        }
        _ => {
            let before = snapshot(cas);
            assert!(replay(cost - 1, n, cas).is_err());
            assert_eq!(snapshot(cas), before);
            assert!(replay(cost, n - 1, cas).is_err());
            assert_eq!(snapshot(cas), before);
            assert!(
                cas.replay_sinusoid_derivative(q, &bytes[..bytes.len() - 1], &mut ledger()?)
                    .is_err()
            );
            assert_eq!(snapshot(cas), before);
        }
    }
    Ok(cost)
}

/// Independent graph endpoints and erased inputs for mutations.
struct Example {
    /// Scalar zero.
    zero: crate::Handle,
    /// Real unit.
    one: crate::Handle,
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
fn endpoints(
    cas: &mut super::Cas,
    header: &crate::Handle,
    order: Order,
    repeated: bool,
) -> TestResult<Example> {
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
    let rates = if repeated {
        [zero.clone(), one.clone(), one.clone()].to_vec()
    } else {
        vec![one.clone(), two]
    };
    let modes = rates
        .into_iter()
        .map(|rate| Mode {
            rate,
            cosine: one.clone(),
            sine: zero.clone(),
        })
        .collect::<Vec<_>>();
    let delta = node(Operator::Sub, &[time.clone(), zero.clone()])?;
    let mut source = if repeated { one.clone() } else { zero.clone() };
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
        one,
        time,
        modes,
        source,
        target,
    })
}

/// ´test:unit:sinusoid-derivative-multiplicity´
#[test]
fn sinusoid_derivative_multiplicity() -> TestResult {
    let fixture = prepared("0", "0", true, false)?;
    let mut cas = fixture.cas;
    cas.limits.work = 1_000_000_000;
    let mut budget = super::Budget::new(cas.limits.clone())?;
    let order = Order::Second;
    let Example {
        zero,
        one,
        time,
        modes,
        source,
        target,
    } = endpoints(&mut cas, &fixture.header, order, true)?;
    let mut q = Question {
        context: &fixture.context,
        time: &time,
        epoch: &zero,
        offset: &one,
        level: &one,
        modes: &modes,
        source: &source,
        target: &target,
        order,
    };
    let bytes = cas.prove_sinusoid_derivative(&q, &mut budget)?;
    cas.replay_sinusoid_derivative(&q, &bytes, &mut budget)?;
    q.modes = &modes[1..];
    assert!(
        cas.replay_sinusoid_derivative(&q, &bytes, &mut budget)
            .is_err()
    );
    Ok(())
}

/// Original free parameters and both endpoint signs in one independent store.
struct Circuit {
    /// Original real-time assumptions.
    context: crate::Handle,
    /// Time, epoch, offset and level.
    inputs: [crate::Handle; 4],
    /// Original, analytic and reversed-sign folds.
    sums: [crate::Handle; 3],
    /// One ordered physical mode.
    modes: [Mode; 1],
}

impl Circuit {
    /// Independent local question, including a level absent from the conclusion.
    fn request(&self, order: Order) -> Question<'_> {
        Question {
            context: &self.context,
            time: &self.inputs[0],
            epoch: &self.inputs[1],
            offset: &self.inputs[2],
            level: &self.inputs[3],
            modes: &self.modes,
            source: &self.sums[0],
            target: &self.sums[1],
            order,
        }
    }
}

/// Admit parameters in the original declaration frame before producing any proof.
fn symbolic(order: Order) -> TestResult<(super::Cas, Circuit)> {
    use crate::test_api::Reference;
    use crate::test_api::domain::{
        AmbientDomain, ContextDraft, HeaderDraft, RegionDraft, RegionExpr,
    };
    use crate::test_api::syntax::{Declaration, Draft, Environment};
    let mut cas = super::Cas::new(default_budget()?.limits().clone())?;
    cas.limits.work = 1_000_000_000;
    let declarations = ["t", "t0", "c0", "h", "a", "v0", "R", "i0"]
        .into_iter()
        .map(|key| Declaration {
            key: key.into(),
            display_name: key.into(),
            sort: crate::testing::common::real(),
        })
        .collect();
    let mut objects = cas.admit(
        &[
            Draft::Header(HeaderDraft::Core(Environment {
                declarations,
                ..Environment::default()
            })),
            Draft::Region(RegionDraft {
                header: Reference::Local(0),
                scope: Vec::new(),
                ambient: AmbientDomain::Real("t".into()),
                expression: RegionExpr::Ambient,
            }),
            Draft::Context(ContextDraft::Root {
                header: Reference::Local(0),
                admissible: Reference::Local(1),
                assumptions: Vec::new(),
            }),
        ],
        &mut default_budget()?,
    )?;
    let context = objects.pop().ok_or("missing context")?;
    let header = objects.first().ok_or("missing header")?;
    let mut node = |op, args: &[crate::Handle]| term(&mut cas, header, op, args);
    let mut symbol = |key: &str| node(Operator::Free(key.into()), &[]);
    let inputs = [symbol("t")?, symbol("t0")?, symbol("c0")?, symbol("h")?];
    let rate = symbol("a")?;
    let cosine = symbol("v0")?;
    let pair = [symbol("R")?, symbol("i0")?];
    let sine = node(Operator::Mul, &pair)?;
    let modes = [Mode { rate, cosine, sine }];
    let zero = node(
        Operator::Rational(crate::Rational::parse("0", &mut default_budget()?)?),
        &[],
    )?;
    let delta = node(Operator::Sub, &inputs[..2])?;
    let [mode] = &modes;
    let phase = node(Operator::Mul, &[mode.rate.clone(), delta])?;
    let cos = node(Operator::Cosine, std::slice::from_ref(&phase))?;
    let sin = node(Operator::Sine, &[phase])?;
    let mut times_rate =
        |value: &crate::Handle| node(Operator::Mul, &[mode.rate.clone(), value.clone()]);
    let ac = times_rate(&mode.cosine)?;
    let az = times_rate(&mode.sine)?;
    let neg = node(Operator::Neg, std::slice::from_ref(&ac))?;
    let (left, right, bad_left, bad_right) = if order == Order::First {
        (az.clone(), neg, az, ac)
    } else {
        let c = node(Operator::Mul, &[mode.rate.clone(), neg])?;
        let wrong = node(Operator::Mul, &[mode.rate.clone(), ac])?;
        let product = node(Operator::Mul, &[mode.rate.clone(), az])?;
        let s = node(Operator::Neg, &[product])?;
        (c, s.clone(), wrong, s)
    };
    let mut fold = |offset, c, s| {
        let first = node(Operator::Mul, &[c, cos.clone()])?;
        let second = node(Operator::Mul, &[s, sin.clone()])?;
        let prefix = node(Operator::Add, &[offset, first])?;
        node(Operator::Add, &[prefix, second])
    };
    let sums = [
        fold(inputs[2].clone(), mode.cosine.clone(), mode.sine.clone())?,
        fold(zero.clone(), left, right)?,
        fold(zero, bad_left, bad_right)?,
    ];
    Ok((
        cas,
        Circuit {
            context,
            inputs,
            sums,
            modes,
        },
    ))
}

/// ´test:unit:sinusoid-derivative-symbolic´
#[test]
fn sinusoid_derivative_symbolic() -> TestResult {
    for order in [Order::First, Order::Second] {
        let (mut sender_store, sender) = symbolic(order)?;
        let mut ledger = super::Budget::new(sender_store.limits.clone())?;
        let q = sender.request(order);
        let bytes = sender_store.prove_sinusoid_derivative(&q, &mut ledger)?;
        let (mut store, receiver) = symbolic(order)?;
        let expected = receiver.request(order);
        let mut stale = None;
        let aborted: Result<(), _> = store.transaction(&mut ledger, |cas, budget| {
            stale = Some(cas.replay_sinusoid_derivative(&expected, &bytes, budget)?);
            Err(super::invalid())
        });
        assert!(aborted.is_err());
        let stale = stale.ok_or_else(super::invalid)?;
        let retained = store.replay_sinusoid_derivative(&expected, &bytes, &mut ledger)?;
        assert!(
            store
                .sinusoid_derivative_claim(&stale, &expected, &mut ledger)
                .is_err()
        );
        let foreign = sender_store.replay_sinusoid_derivative(&q, &bytes, &mut ledger)?;
        assert!(
            store
                .sinusoid_derivative_claim(&foreign, &expected, &mut ledger)
                .is_err()
        );
        let changed = Question {
            context: expected.time,
            ..expected
        };
        assert!(
            store
                .sinusoid_derivative_claim(&retained, &changed, &mut ledger)
                .is_err()
        );
        forged(&mut store, &expected, &receiver.sums[2], &bytes)?;
        let edge = store
            .state
            .graph
            .edge_indices()
            .next_back()
            .ok_or_else(super::invalid)?;
        let (source, target) = store
            .state
            .graph
            .edge_endpoints(edge)
            .ok_or_else(super::invalid)?;
        store.state.graph[edge] = crate::graph::Edge::InContext;
        assert!(
            store
                .sinusoid_derivative_claim(&retained, &expected, &mut ledger)
                .is_err()
        );
        assert!(
            store
                .replay_sinusoid_derivative(&expected, &bytes, &mut ledger)
                .is_err()
        );
        store.state.graph.remove_edge(edge);
        store
            .state
            .graph
            .add_edge(target, source, crate::graph::Edge::CheckedEvidence);
        assert!(
            store
                .sinusoid_derivative_claim(&retained, &expected, &mut ledger)
                .is_err()
        );
    }
    Ok(())
}

/// A substituted prefix must reach native theorem replay.
fn forged(
    cas: &mut super::Cas,
    q: &Question<'_>,
    wrong_sign: &crate::Handle,
    bytes: &[u8],
) -> TestResult {
    let limits = cas.limits.clone();
    let ledger = || super::Budget::new(limits.clone());
    let own = super::wire::question(cas, q, &mut ledger()?)?;
    let frames = &bytes[own.len()..];
    let wrong = Question {
        target: wrong_sign,
        ..*q
    };
    let error = cas
        .prove_sinusoid_derivative(&wrong, &mut ledger()?)
        .err()
        .ok_or("wrong sign accepted")?;
    assert_eq!(error.kind, super::invalid().kind);
    for other in [
        wrong,
        Question {
            level: q.offset,
            ..*q
        },
    ] {
        let mut proposal = super::wire::question(cas, &other, &mut ledger()?)?;
        assert_ne!(proposal, own);
        proposal.extend_from_slice(frames);
        let error = cas
            .replay_sinusoid_derivative(&other, &proposal, &mut ledger()?)
            .err()
            .ok_or("forged endpoint")?;
        assert_eq!(error.kind, super::invalid().kind);
    }
    let mut budget = ledger()?;
    let mut reader = crate::wire_read::Reader::new(frames, &mut budget)?;
    let first = crate::wire_decode::closure_frame(&mut reader)?;
    let second = crate::wire_decode::closure_frame(&mut reader)?;
    assert_ne!(first, second);
    let mut swapped = own;
    for child in [second, first] {
        swapped.extend_from_slice(&u32::try_from(child.len())?.to_le_bytes());
        swapped.extend_from_slice(child);
    }
    swapped.extend_from_slice(&frames[8 + first.len() + second.len()..]);
    assert!(
        cas.replay_sinusoid_derivative(q, &swapped, &mut ledger()?)
            .is_err()
    );
    Ok(())
}

/// Include the logical payload and both authoritative index populations.
fn snapshot(cas: &super::Cas) -> (crate::syntax::GraphCounts, u64, usize, usize, String) {
    (
        cas.counts(),
        cas.retained_judgment_bytes(),
        cas.retained_judgment_count(),
        cas.state.indices.len(),
        format!("{:?}", cas.state.intern),
    )
}

/// Fresh policy probes always start before receipt admission.
#[derive(Clone, Copy, Debug)]
enum Action<'a> {
    /// Build a complete portable proof.
    Generate,
    /// Reconstruct and publish in an independent store.
    Replay(&'a [u8]),
    /// Cite the same retained conclusion under a new ledger.
    Hit(&'a [u8]),
}

/// Independently narrowed resource ceiling for one call.
#[derive(Clone, Copy, Debug)]
enum Cap {
    /// Cumulative elementary effort including the prior debit.
    Work(u64),
    /// Returned or retained judgment bytes.
    Output(u64),
    /// Simultaneous scratch.
    Stage(u64),
    /// Original graph plus retained payload.
    Payload(u64),
}

/// Run one measurement in an independent graph, validating every refusal.
fn probe(
    order: Order,
    action: Action<'_>,
    cap: Cap,
    prior: u64,
) -> TestResult<Result<u64, super::Fault>> {
    let fixture = prepared("0", "0", true, !matches!(action, Action::Generate))?;
    let mut cas = fixture.cas;
    cas.limits.work = 1_000_000_000;
    let e = endpoints(&mut cas, &fixture.header, order, false)?;
    let q = Question {
        context: &fixture.context,
        time: &e.time,
        epoch: &e.zero,
        offset: &e.zero,
        level: &e.zero,
        modes: &e.modes,
        source: &e.source,
        target: &e.target,
        order,
    };
    let mut policy = cas.limits.clone();
    let retained = if let Action::Hit(bytes) = action {
        let mut budget = super::Budget::new(policy.clone())?;
        Some(cas.replay_sinusoid_derivative(&q, bytes, &mut budget)?)
    } else {
        None
    };
    match cap {
        Cap::Work(n) => policy.work = n,
        Cap::Output(n) => policy.output_bytes = n,
        Cap::Stage(n) => policy.staged_payload_bytes = n,
        Cap::Payload(n) => policy.payload_bytes = n,
    }
    let before = snapshot(&cas);
    let mut ledger = super::Budget::new(policy)?;
    ledger.work(prior, super::AT)?;
    let result = match action {
        Action::Generate => cas.prove_sinusoid_derivative(&q, &mut ledger).map(|_| ()),
        Action::Replay(bytes) | Action::Hit(bytes) => cas
            .replay_sinusoid_derivative(&q, bytes, &mut ledger)
            .map(|handle| {
                if let Some(first) = &retained {
                    assert_eq!(&handle, first);
                }
            }),
    };
    if result.is_err() || retained.is_some() {
        assert_eq!(snapshot(&cas), before);
    }
    let spent = ledger.usage().work;
    assert!(spent >= prior);
    Ok(result.map(|()| spent))
}

/// Check both sides of each measured admission boundary in independent stores.
fn boundaries(order: Order, action: Action<'_>, pins: [u64; 4]) -> TestResult {
    let [work, output, staged, retained] = pins;
    for prior in [0, 17] {
        let total = prior + work;
        assert_eq!(probe(order, action, Cap::Work(total), prior)??, total);
        refusal(order, action, Cap::Work(total - 1), prior, BudgetKind::Work)?;
    }
    for (exact, below, resource) in [
        (
            Cap::Output(output),
            Cap::Output(output - 1),
            BudgetKind::OutputBytes,
        ),
        (
            Cap::Stage(staged),
            Cap::Stage(staged - 1),
            BudgetKind::StagedPayloadBytes,
        ),
        (
            Cap::Payload(retained),
            Cap::Payload(retained - 1),
            BudgetKind::PayloadBytes,
        ),
    ] {
        assert_eq!(probe(order, action, exact, 0)??, work);
        refusal(order, action, below, 0, resource)?;
    }
    Ok(())
}

/// Distinguish the requested budget refusal from unrelated checker errors.
fn refusal(
    order: Order,
    action: Action<'_>,
    cap: Cap,
    prior: u64,
    expected: crate::budget::BudgetKind,
) -> TestResult {
    let fault = probe(order, action, cap, prior)?
        .err()
        .ok_or("short allowance accepted")?;
    assert!(
        matches!(fault.kind, crate::FaultKind::Exhausted { budget, .. } if budget == expected),
        "{order:?} {cap:?} {fault:?}"
    );
    Ok(())
}

/// ´test:unit:sinusoid-derivative-boundaries´
#[test]
fn sinusoid_derivative_boundaries() -> TestResult {
    for order in [Order::First, Order::Second] {
        let f = prepared("0", "0", true, false)?;
        let mut cas = f.cas;
        cas.limits.work = 1_000_000_000;
        let e = endpoints(&mut cas, &f.header, order, false)?;
        let q = Question {
            context: &f.context,
            time: &e.time,
            epoch: &e.zero,
            offset: &e.zero,
            level: &e.zero,
            modes: &e.modes,
            source: &e.source,
            target: &e.target,
            order,
        };
        let mut budget = super::Budget::new(cas.limits.clone())?;
        let bytes = cas.prove_sinusoid_derivative(&q, &mut budget)?;
        let [generation, replay, hit] = match order {
            Order::First => [
                [41_810_435, 28_040, 669_777, 343_094],
                [550_009, 28_226, 697_817, 382_749],
                [549_851, 28_226, 698_073, 375],
            ],
            Order::Second => [
                [90_237_005, 50_130, 884_508, 572_802],
                [681_062, 50_316, 788_147, 702_509],
                [679_904, 50_316, 788_403, 375],
            ],
        };
        boundaries(order, Action::Generate, generation)?;
        boundaries(order, Action::Replay(&bytes), replay)?;
        boundaries(order, Action::Hit(&bytes), hit)?;
    }
    Ok(())
}
