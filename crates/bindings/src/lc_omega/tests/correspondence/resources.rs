// SPDX-License-Identifier: AGPL-3.0-only
//! Exact source-derived boundaries with a caller-owned original baseline and nonzero prefixes.
use super::*;
mod authentication;
mod inspection;

/// A caller-supplied original-union allowance, not a bindings measurement of mixed owners.
const ORIGINAL: u64 = 1_000_424;
/// Independent unrelated caller residence remains reserved across every attempt.
const CALLER: u64 = 37;
/// Earlier consumed work is never replaced by a fresh nested ledger.
const PRIOR: u64 = 7;

/// The caller hands off only the captured owner increment, keeping its own scope intact.
fn run(
    token: &LcOmegaDeclarationToken,
    certificate: Option<&nrz_cas::enclosure::lc_root::Certificate>,
    budget: &mut Budget,
) -> Result<LcOmegaCorrespondence, AdmissionError> {
    budget.with_retained_payload(CALLER, AT, |budget| {
        budget.with_retained_payload(ORIGINAL - 424, AT, |budget| {
            if let Some(certificate) = certificate {
                LcOmegaCorrespondence::replay(token, certificate, budget)
            } else {
                LcOmegaCorrespondence::construct(token, budget)
            }
        })
    })
}

/// Source-derived tariffs and byte unions admit exactly and refuse one below on both routes.
/// ´test:unit:lc-omega-correspondence-resource-boundaries´
#[test]
fn lc_omega_correspondence_resource_boundaries() -> TestResult {
    let mut preparation = Budget::new(Limits {
        staged_payload_bytes: 32 * 1024 * 1024,
        ..Limits::default()
    })?;
    let f = fixture(&mut preparation)?;
    let token = owning::admit(f.request(), &mut preparation)?;
    crate::lc_omega::correspondence::controls::source_tariffs(
        &token,
        &mut Budget::new(Limits::default())?,
    )?;
    let mut correspondence_budget = Budget::new(Limits::default())?;
    let certificate =
        run(&token, None, &mut correspondence_budget)?.certificate(&mut correspondence_budget)?;
    for proposed in [None, Some(&certificate)] {
        inspection::boundaries(&token, proposed)?;
        authentication::boundaries(&token, proposed)?;
        work(&token, proposed)?;
        bytes(&token, proposed, BudgetKind::OutputBytes)?;
        bytes(&token, proposed, BudgetKind::StagedPayloadBytes)?;
    }
    Ok(())
}

/// Declaration sharing refuses after the private CAS has published its law.
fn work(
    token: &LcOmegaDeclarationToken,
    certificate: Option<&nrz_cas::enclosure::lc_root::Certificate>,
) -> TestResult {
    let exact = PRIOR + oracle::work(certificate.is_some());
    for ceiling in [exact, exact - 1] {
        let mut budget = Budget::new(Limits {
            work: ceiling,
            ..Limits::default()
        })?;
        budget.work(PRIOR, AT)?;
        let staged = budget.limits().staged_payload_bytes;
        let result = run(token, certificate, &mut budget);
        if ceiling == exact {
            let value = result?;
            assert_eq!(
                value.retained_bytes(),
                oracle::retained(certificate.is_some())
            );
            assert_eq!(budget.usage().work, exact);
        } else {
            let Err(AdmissionError::Algebra(ref fault)) = result else {
                return Err("expected post-CAS exhaustion".into());
            };
            assert_eq!(fault.location.operation, "LC omega originals");
            exhausted(result, BudgetKind::Work, exact - 1, exact)?;
            assert_eq!(budget.usage().work, exact - 2);
        }
        assert_eq!(budget.limits().staged_payload_bytes, staged);
    }
    Ok(())
}

/// Output counts only new retained ownership; staged includes caller P, original U and all overlap.
fn bytes(
    token: &LcOmegaDeclarationToken,
    certificate: Option<&nrz_cas::enclosure::lc_root::Certificate>,
    kind: BudgetKind,
) -> TestResult {
    let replay = certificate.is_some();
    let exact = if kind == BudgetKind::OutputBytes {
        oracle::retained(replay)
    } else {
        CALLER + ORIGINAL + oracle::staged(replay) + 128
    };
    if kind == BudgetKind::StagedPayloadBytes {
        let mut lower = 1_000_000_u64;
        let mut upper = 1_200_000_u64;
        while lower < upper {
            let middle = lower + (upper - lower) / 2;
            let mut budget = Budget::new(Limits {
                staged_payload_bytes: middle,
                ..Limits::default()
            })?;
            match run(token, certificate, &mut budget) {
                Ok(_) => upper = middle,
                Err(AdmissionError::Algebra(fault))
                    if matches!(
                        fault.kind,
                        nrz_cas::FaultKind::Exhausted {
                            budget: BudgetKind::StagedPayloadBytes,
                            ..
                        }
                    ) =>
                {
                    lower = middle + 1;
                }
                Err(error) => return Err(Box::new(error)),
            }
        }
        assert_eq!(lower, exact);
        assert_eq!(exact, if replay { 1_074_816 } else { 1_064_697 });
        assert_eq!(exact - 1, if replay { 1_074_815 } else { 1_064_696 });
    }
    for ceiling in [exact, exact - 1] {
        let mut limits = Limits::default();
        if kind == BudgetKind::OutputBytes {
            limits.output_bytes = ceiling;
        } else {
            limits.staged_payload_bytes = ceiling;
        }
        let mut budget = Budget::new(limits)?;
        budget.work(PRIOR, AT)?;
        let staged = budget.limits().staged_payload_bytes;
        let result = run(token, certificate, &mut budget);
        if ceiling == exact {
            assert_eq!(result?.retained_bytes(), oracle::retained(replay));
        } else {
            let Err(AdmissionError::Algebra(fault)) = result else {
                return Err("expected byte exhaustion".into());
            };
            let nrz_cas::FaultKind::Exhausted {
                budget: actual,
                limit,
                needed,
                ..
            } = fault.kind
            else {
                return Err("expected exhausted kind".into());
            };
            assert_eq!(actual, kind);
            assert_eq!(needed, limit + 1);
        }
        assert_eq!(budget.limits().staged_payload_bytes, staged);
    }
    Ok(())
}

/// Early and post-publication refusal preserves the original owner and allows a complete retry.
/// ´test:unit:lc-omega-correspondence-failure-ownership´
#[test]
fn lc_omega_correspondence_failure_ownership() -> TestResult {
    let mut preparation = Budget::new(Limits {
        staged_payload_bytes: 32 * 1024 * 1024,
        ..Limits::default()
    })?;
    let f = fixture(&mut preparation)?;
    let token = owning::admit(f.request(), &mut preparation)?;
    let shared = token.share(&mut preparation)?;
    let question = f.question.clone();
    let output = f.output.clone();
    for ceiling in [PRIOR, PRIOR + oracle::work(false) - 1] {
        let mut budget = Budget::new(Limits {
            work: ceiling,
            ..Limits::default()
        })?;
        budget.work(PRIOR, AT)?;
        let staged = budget.limits().staged_payload_bytes;
        let result = run(&token, None, &mut budget);
        if ceiling == PRIOR {
            exhausted(result, BudgetKind::Work, PRIOR, PRIOR + 1)?;
            assert_eq!(budget.usage().work, PRIOR);
        } else {
            exhausted(result, BudgetKind::Work, ceiling, ceiling + 1)?;
            assert_eq!(budget.usage().work, ceiling - 1);
        }
        assert_eq!(budget.limits().staged_payload_bytes, staged);
        token.check_same(&shared, &mut preparation)?;
        assert!(f.question.shares_allocation(&question));
        assert_eq!(f.output.value(), output.value());
        assert_eq!(f.output.bound(), output.bound());
        assert_eq!(f.output.error(), output.error());
    }
    let mut late = Budget::new(Limits {
        work: PRIOR + 278_338 - 1,
        ..Limits::default()
    })?;
    late.work(PRIOR, AT)?;
    let result = late.with_retained_payload(CALLER + ORIGINAL - 424, AT, |budget| {
        crate::lc_omega::correspondence::controls::published_failure(&token, budget)
    });
    exhausted(
        result,
        BudgetKind::Work,
        PRIOR + 278_338 - 1,
        PRIOR + 278_338,
    )?;
    let retried = run(&token, None, &mut preparation)?;
    retried.check_declaration(&token, &mut preparation)?;
    // Independent authentication cases do not consume the construction-failure setup ledger.
    authentication::failures(&token, &mut Budget::new(Limits::default())?)?;
    Ok(())
}

#[derive(Clone, Default)]
struct LayoutObserver(
    std::sync::Arc<std::sync::atomic::AtomicBool>,
    std::sync::Arc<std::sync::atomic::AtomicBool>,
);

#[derive(Default)]
struct LayoutFields {
    flags: u8,
}

impl tracing::field::Visit for LayoutFields {
    fn record_debug(&mut self, _field: &tracing::field::Field, _value: &dyn std::fmt::Debug) {}

    fn record_str(&mut self, field: &tracing::field::Field, value: &str) {
        if field.name() == "phase" && value == "run" {
            self.flags |= 1;
        } else if field.name() == "outcome" && value == "refused" {
            self.flags |= 2;
        }
    }

    fn record_bool(&mut self, field: &tracing::field::Field, value: bool) {
        if field.name() == "complete" && value {
            self.flags |= 4;
        } else if field.name() == "loss" && !value {
            self.flags |= 8;
        }
    }
}

impl tracing::Subscriber for LayoutObserver {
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
            self.0.store(true, std::sync::atomic::Ordering::Relaxed);
            let mut fields = LayoutFields::default();
            event.record(&mut fields);
            if fields.flags == 15 {
                self.1.store(true, std::sync::atomic::Ordering::Relaxed);
            }
        }
    }
    fn enter(&self, _: &tracing::span::Id) {}
    fn exit(&self, _: &tracing::span::Id) {}
}

/// Layout observation leaves the complete ledger and retained result unchanged.
/// ´test:unit:lc-omega-correspondence-observation-equivalence´
#[test]
fn lc_omega_correspondence_observation_equivalence() -> TestResult {
    let mut preparation = Budget::new(Limits {
        staged_payload_bytes: 32 * 1024 * 1024,
        ..Limits::default()
    })?;
    let f = fixture(&mut preparation)?;
    let token = owning::admit(f.request(), &mut preparation)?;
    let execute = || -> TestResult<_> {
        let mut budget = Budget::new(Limits::default())?;
        let value = run(&token, None, &mut budget)?;
        Ok((budget.usage(), value.retained_bytes()))
    };
    let observer = LayoutObserver::default();
    let enabled = tracing::subscriber::with_default(observer.clone(), || {
        tracing::callsite::rebuild_interest_cache();
        execute()
    })?;
    let disabled =
        tracing::subscriber::with_default(tracing::subscriber::NoSubscriber::new(), execute)?;
    assert_eq!(enabled, disabled);
    assert!(observer.0.load(std::sync::atomic::Ordering::Relaxed));
    tracing::subscriber::with_default(observer.clone(), || -> TestResult {
        let mut bounded = Budget::new(Limits {
            work: 0,
            ..Limits::default()
        })?;
        assert!(run(&token, None, &mut bounded).is_err());
        Ok(())
    })?;
    assert!(observer.1.load(std::sync::atomic::Ordering::Relaxed));
    Ok(())
}
