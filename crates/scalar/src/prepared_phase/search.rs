// SPDX-License-Identifier: AGPL-3.0-only
//! Finite, metered candidate order for guarded phase preparation.
//!
//! A candidate is numerical material, not a checked phase statement. Its
//! consumer must independently check the whole row bound and original source
//! before admitting it. This module never chooses a chart from float signs.

use crate::{ArithmeticContext, Finite, KernelBudget, PiBudget, PiEnclosure, PiLimits, Scalar};

use super::{PhaseCoefficients, PhaseFailure};

/// One prepared Pi goal and inclusive polynomial degree, without phase authority.
#[derive(Debug)]
pub struct PhaseCandidate<P: Scalar> {
    /// Index of the goal that produced this material.
    goal_index: usize,
    /// Inclusive polynomial degree.
    degree: usize,
    /// Rational Pi theorem and native import.
    pi: PiEnclosure<P>,
    /// Outward imports of the exact rational coefficients.
    coefficients: PhaseCoefficients<P>,
}

impl<P: Scalar> PhaseCandidate<P> {
    /// Index into the caller's frozen, strictly decreasing Pi goals.
    #[must_use]
    pub const fn goal_index(&self) -> usize {
        self.goal_index
    }

    /// Inclusive polynomial degree, starting at zero for each Pi goal.
    #[must_use]
    pub const fn degree(&self) -> usize {
        self.degree
    }

    /// Certified rational Pi source and its outward import.
    #[must_use]
    pub const fn pi(&self) -> PiEnclosure<P> {
        self.pi
    }

    /// Frozen outward coefficient imports for this degree.
    #[must_use]
    pub const fn coefficients(&self) -> &PhaseCoefficients<P> {
        &self.coefficients
    }
}

/// Request-bounded enumeration in Pi-goal order, then ascending degree.
///
/// The caller owns the ledger and checks every candidate against all rows.
/// Inspection costs 1+p+G+R for precision p, G goals and R rows. Each
/// candidate prepays its coefficient dimension and row incidences separately.
/// The ledger also receives actual Pi spend on success or refusal. The proof
/// owner funds exact row checks independently on its cumulative ledger.
#[derive(Debug)]
pub struct PhaseSearch<'a, P: Scalar> {
    /// Borrowed strictly decreasing goals.
    goals: &'a [P],
    /// Last inclusive degree for each goal.
    max_degree: usize,
    /// Explicit row count used in the candidate tariff.
    rows: u64,
    /// Per-goal provider resource policy.
    pi_limits: PiLimits,
    /// Next goal index.
    goal_index: usize,
    /// Next degree within the goal.
    degree: usize,
    /// Pi evidence shared across degrees of one goal.
    pi: Option<PiEnclosure<P>>,
    /// A refused attempt ends this finite search.
    done: bool,
}

impl<'a, P: Scalar> PhaseSearch<'a, P> {
    /// Freeze a finite ordered inventory and reserve one candidate payload.
    ///
    /// The caller retains its row and checkpoint arrays separately. The byte
    /// limit here covers the one scalar candidate payload, not those arrays.
    /// # Errors
    /// Refuses empty or unordered goals, unsupported degree, zero rows,
    /// insufficient payload storage or exhausted inspection Work.
    pub fn new(
        goals: &'a [P],
        max_degree: usize,
        rows: usize,
        pi_limits: PiLimits,
        candidate_bytes: usize,
        budget: &mut KernelBudget,
    ) -> Result<Self, PhaseFailure> {
        let inspection = tracing::trace_span!(target: "nrz::work", "phase inspection",
            format = ?P::PRECISION, ledger_start = budget.usage().work, tariff_revision = 1_u64);
        let _entered = inspection.enter();
        let mut visited = 0;
        let result = Self::inspect(
            goals,
            max_degree,
            rows,
            pi_limits,
            candidate_bytes,
            budget,
            &mut visited,
        );
        crate::observe(
            "phase search",
            "inspection",
            "goals",
            visited,
            result.is_ok(),
        );
        result
    }

    /// Check fixed fields before admitting the variable scan.
    fn inspect(
        goals: &'a [P],
        max_degree: usize,
        rows: usize,
        pi_limits: PiLimits,
        candidate_bytes: usize,
        budget: &mut KernelBudget,
        visited: &mut u64,
    ) -> Result<Self, PhaseFailure> {
        budget.charge(1).map_err(|_| PhaseFailure::Work)?;
        if goals.is_empty() || max_degree >= 32 || rows == 0 {
            return Err(PhaseFailure::ScheduleLimit);
        }
        let rows = u64::try_from(rows).map_err(|_| PhaseFailure::ScheduleLimit)?;
        let inspected = u64::try_from(goals.len())
            .ok()
            .and_then(|count| count.checked_add(crate::precision_digits::<P>()))
            .and_then(|count| count.checked_add(rows))
            .ok_or(PhaseFailure::ScheduleLimit)?;
        budget.charge(inspected).map_err(|_| PhaseFailure::Work)?;
        if candidate_bytes < size_of::<PhaseCandidate<P>>() {
            return Err(PhaseFailure::Storage);
        }
        let mut previous = None;
        for &goal in goals {
            *visited += 1;
            if !goal.is_finite() || goal <= P::ZERO || previous.is_some_and(|last| goal >= last) {
                return Err(PhaseFailure::ScheduleLimit);
            }
            previous = Some(goal);
        }
        Ok(Self {
            goals,
            max_degree,
            rows,
            pi_limits,
            goal_index: 0,
            degree: 0,
            pi: None,
            done: false,
        })
    }

    /// Materialize the next candidate for 1+p+(d+1)*(R+1) Work.
    ///
    /// Each degree d includes its constant coefficient. The search attempts at
    /// most `goals.len() * (max_degree+1)` candidates and one Pi child per reached
    /// goal. Short rows and rejections retain the complete candidate payment.
    /// # Errors
    /// Refuses depleted cumulative Work, Pi resources, coefficient import or
    /// an unsupported environment. A refusal terminates this search.
    pub fn next(
        &mut self,
        context: &ArithmeticContext,
        budget: &mut KernelBudget,
    ) -> Result<Option<PhaseCandidate<P>>, PhaseFailure> {
        if self.done || self.goal_index == self.goals.len() {
            tracing::trace!(target: "nrz::work", operation = "phase search", phase = "terminal",
                goal = self.goal_index, degree = self.degree, format = ?P::PRECISION,
                outcome = if self.done { "refused" } else { "exhausted" },
                unit = "searches", count = 1_u64, loss = false, complete = true,
                tariff_revision = 1_u64, "nrz.layout");
            return Ok(None);
        }
        let attempt = tracing::trace_span!(target: "nrz::work", "phase candidate",
            format = ?P::PRECISION, goal = self.goal_index, degree = self.degree,
            ledger_start = budget.usage().work, tariff_revision = 1_u64);
        let result = attempt.in_scope(|| self.materialize(context, budget));
        attempt.in_scope(|| {
            crate::observe("phase search", "candidate", "attempts", 1, result.is_ok());
        });
        if result.is_err() {
            self.done = true;
        }
        result.map(Some)
    }

    /// Return the first candidate accepted by every explicitly indexed row.
    ///
    /// The callback is a separate proof owner and must check the complete
    /// bound for the named row on its own cumulative ledger. `false` rejects
    /// this candidate without concluding that the target is impossible. A
    /// callback error terminates the search and retains all attempted Work.
    /// The returned candidate is still conditional numerical material.
    /// # Errors
    /// Refuses a resource, environment, callback or construction failure.
    pub fn first_accepted<F>(
        &mut self,
        context: &ArithmeticContext,
        budget: &mut KernelBudget,
        mut check_row: F,
    ) -> Result<Option<PhaseCandidate<P>>, PhaseFailure>
    where
        F: FnMut(&PhaseCandidate<P>, usize) -> Result<bool, PhaseFailure>,
    {
        while let Some(candidate) = self.next(context, budget)? {
            let mut accepted = true;
            for index in 0..self.rows {
                let row = usize::try_from(index).map_err(|_| PhaseFailure::ScheduleLimit)?;
                let callback = tracing::trace_span!(target: "nrz::work", "phase row",
                    goal = candidate.goal_index, degree = candidate.degree, row, format = ?P::PRECISION);
                let _entered = callback.enter();
                let result = check_row(&candidate, row);
                tracing::trace!(target: "nrz::work", operation = "phase search", phase = "callback",
                    goal = candidate.goal_index, degree = candidate.degree, row, format = ?P::PRECISION,
                    outcome = ?result, unit = "callbacks", count = 1_u64, loss = false, complete = true,
                    tariff_revision = 1_u64, "nrz.layout");
                let passed = match result {
                    Ok(passed) => passed,
                    Err(error) => {
                        self.done = true;
                        return Err(error);
                    }
                };
                if !passed {
                    accepted = false;
                    break;
                }
            }
            if accepted {
                return Ok(Some(candidate));
            }
        }
        Ok(None)
    }

    /// Prepay and materialize the one currently indexed candidate.
    fn materialize(
        &mut self,
        context: &ArithmeticContext,
        budget: &mut KernelBudget,
    ) -> Result<PhaseCandidate<P>, PhaseFailure> {
        budget.charge(1).map_err(|_| PhaseFailure::Work)?;
        let degree = self.degree;
        let count = u64::try_from(degree + 1).map_err(|_| PhaseFailure::ScheduleLimit)?;
        let work = self
            .rows
            .checked_add(1)
            .and_then(|width| width.checked_mul(count))
            .and_then(|terms| terms.checked_add(crate::precision_digits::<P>()))
            .ok_or(PhaseFailure::ScheduleLimit)?;
        budget.charge(work).map_err(|_| PhaseFailure::Work)?;
        let pi = if let Some(pi) = self.pi {
            pi
        } else {
            let remaining = budget.limit() - budget.usage().work;
            let mut limits = self.pi_limits;
            let parent_capped = remaining < limits.work;
            limits.work = limits.work.min(remaining);
            let mut child = PiBudget::new(limits);
            let transfer = tracing::trace_span!(target: "nrz::work", "phase pi transfer",
                goal = self.goal_index, degree, parent_capped, allowance = limits.work);
            let _entered = transfer.enter();
            crate::observe("phase search", "pi entry", "transfers", 1, true);
            let attempted = Finite::new(self.goals[self.goal_index])
                .map_err(|_| PhaseFailure::ScheduleLimit)
                .and_then(|goal| PiEnclosure::new(goal, context, &mut child).map_err(Into::into));
            budget
                .charge(child.usage().work)
                .map_err(|_| PhaseFailure::Work)?;
            crate::observe("phase search", "pi exit", "transfers", 1, attempted.is_ok());
            let pi = match attempted {
                Err(PhaseFailure::Pi(crate::PiError::WorkLimit)) if parent_capped => {
                    return Err(PhaseFailure::Work);
                }
                value => value?,
            };
            self.pi = Some(pi);
            pi
        };
        let coefficients = PhaseCoefficients::new(degree, context);
        crate::observe(
            "phase search",
            "import",
            "coefficients",
            if coefficients.is_ok() { count } else { 0 },
            coefficients.is_ok(),
        );
        let coefficients = coefficients?;
        let candidate = PhaseCandidate {
            goal_index: self.goal_index,
            degree,
            pi,
            coefficients,
        };
        if degree == self.max_degree {
            self.goal_index += 1;
            self.degree = 0;
            self.pi = None;
        } else {
            self.degree += 1;
        }
        Ok(candidate)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::PiError;

    fn limits() -> PiLimits {
        PiLimits {
            work: 100_000,
            steps: 100,
            staged_bytes: 1024,
            output_bytes: 4096,
        }
    }

    fn check_format<P: Scalar>(p: u64) -> Result<(), Box<dyn std::error::Error>> {
        let context = ArithmeticContext::new()?;
        let goals = [
            P::parse_nearest("0.001").ok_or("first goal")?,
            P::parse_nearest("0.0001").ok_or("second goal")?,
        ];
        let bytes = size_of::<PhaseCandidate<P>>();
        let mut budget = KernelBudget::new(100_000);
        let mut search = PhaseSearch::new(&goals, 2, 2, limits(), bytes, &mut budget)?;
        let inspection = 1 + p + 2 + 2;
        assert_eq!(budget.usage().work, inspection);
        let start = 1 + p + 3;
        let first = search
            .next(&context, &mut budget)?
            .ok_or("first candidate")?;
        assert_eq!((first.goal_index(), first.degree()), (0, 0));
        assert_eq!(first.coefficients().as_slice().len(), 1);
        assert_eq!(
            budget.usage().work,
            inspection + start + first.pi().work_used()
        );
        let work_after_first = budget.usage().work;
        let mut short_provider = KernelBudget::new(work_after_first - 1);
        let mut short_search =
            PhaseSearch::new(&goals, 2, 2, limits(), bytes, &mut short_provider)?;
        assert!(matches!(
            short_search.next(&context, &mut short_provider),
            Err(PhaseFailure::Work)
        ));
        let second = search
            .next(&context, &mut budget)?
            .ok_or("second candidate")?;
        assert_eq!((second.goal_index(), second.degree()), (0, 1));
        assert_eq!(budget.usage().work - work_after_first, 1 + p + 6);
        let third = search
            .next(&context, &mut budget)?
            .ok_or("third candidate")?;
        assert_eq!((third.goal_index(), third.degree()), (0, 2));
        let fourth = search
            .next(&context, &mut budget)?
            .ok_or("fourth candidate")?;
        assert_eq!((fourth.goal_index(), fourth.degree()), (1, 0));
        search
            .next(&context, &mut budget)?
            .ok_or("fifth candidate")?;
        search
            .next(&context, &mut budget)?
            .ok_or("sixth candidate")?;
        assert!(search.next(&context, &mut budget)?.is_none());

        let mut precise = KernelBudget::new(work_after_first + 7);
        precise.charge(7)?;
        let mut replay = PhaseSearch::new(&goals, 2, 2, limits(), bytes, &mut precise)?;
        let repeated = replay
            .next(&context, &mut precise)?
            .ok_or("repeated first")?;
        assert_eq!(precise.usage().work, work_after_first + 7);
        assert_eq!(
            repeated.coefficients().as_slice(),
            first.coefficients().as_slice()
        );

        let mut short_storage = KernelBudget::new(100_000);
        assert!(matches!(
            PhaseSearch::new(&goals, 2, 2, limits(), bytes - 1, &mut short_storage),
            Err(PhaseFailure::Storage)
        ));
        assert_eq!(short_storage.usage().work, inspection);
        let mut short_inspection = KernelBudget::new(inspection - 1);
        assert!(matches!(
            PhaseSearch::new(&goals, 2, 2, limits(), bytes, &mut short_inspection),
            Err(PhaseFailure::Work)
        ));
        assert_eq!(short_inspection.usage().work, 1);
        let mut short_start = KernelBudget::new(inspection + start - 1);
        let mut refused = PhaseSearch::new(&goals, 2, 2, limits(), bytes, &mut short_start)?;
        assert!(matches!(
            refused.next(&context, &mut short_start),
            Err(PhaseFailure::Work)
        ));
        assert_eq!(short_start.usage().work, inspection + 1);
        assert!(refused.next(&context, &mut short_start)?.is_none());

        let mut failing_pi = limits();
        failing_pi.work = 6;
        let mut failed_budget = KernelBudget::new(100_000);
        let mut failed = PhaseSearch::new(&goals, 2, 2, failing_pi, bytes, &mut failed_budget)?;
        let before = failed_budget.usage().work;
        assert!(matches!(
            failed.next(&context, &mut failed_budget),
            Err(PhaseFailure::Pi(PiError::WorkLimit))
        ));
        assert_eq!(failed_budget.usage().work, before + start + 1);
        assert!(failed.next(&context, &mut failed_budget)?.is_none());

        check_selection(&context, &goals, p, work_after_first)?;
        check_boundaries(&context, &goals, p)?;
        check_children(&context, &goals, p)?;
        check_observer(&context, &goals)?;
        Ok(())
    }

    fn check_selection<P: Scalar>(
        context: &ArithmeticContext,
        goals: &[P; 2],
        p: u64,
        work_after_first: u64,
    ) -> Result<(), Box<dyn std::error::Error>> {
        let bytes = size_of::<PhaseCandidate<P>>();
        let mut selected_budget = KernelBudget::new(100_000);
        let mut selected_search =
            PhaseSearch::new(goals, 2, 2, limits(), bytes, &mut selected_budget)?;
        let mut checked_rows = Vec::new();
        let selected = selected_search
            .first_accepted(context, &mut selected_budget, |candidate, row| {
                checked_rows.push((candidate.goal_index(), candidate.degree(), row));
                Ok(candidate.degree() == 1)
            })?
            .ok_or("accepted candidate")?;
        assert_eq!((selected.goal_index(), selected.degree()), (0, 1));
        assert_eq!(checked_rows, [(0, 0, 0), (0, 1, 0), (0, 1, 1)]);
        assert_eq!(selected_budget.usage().work, work_after_first + 1 + p + 6);
        let continuation = selected_search
            .next(context, &mut selected_budget)?
            .ok_or("continuation")?;
        assert_eq!((continuation.goal_index(), continuation.degree()), (0, 2));
        Ok(())
    }

    /// One flag per available receipt kind, independent of event volume.
    #[derive(Debug, Clone, Default)]
    struct Capture {
        flags: std::sync::Arc<std::sync::atomic::AtomicU8>,
        entered: std::sync::Arc<std::sync::Mutex<Vec<u64>>>,
    }

    impl tracing::Subscriber for Capture {
        fn enabled(&self, meta: &tracing::Metadata<'_>) -> bool {
            meta.target() == "nrz::work"
        }
        fn new_span(&self, attrs: &tracing::span::Attributes<'_>) -> tracing::span::Id {
            let fields = attrs.metadata().fields();
            let id = if fields.field("parent_capped").is_some() {
                self.flags
                    .fetch_or(16, std::sync::atomic::Ordering::Relaxed);
                2
            } else if fields.field("row").is_some() {
                self.flags
                    .fetch_or(32, std::sync::atomic::Ordering::Relaxed);
                3
            } else {
                1
            };
            tracing::span::Id::from_u64(id)
        }
        fn record(&self, _: &tracing::span::Id, _: &tracing::span::Record<'_>) {}
        fn record_follows_from(&self, _: &tracing::span::Id, _: &tracing::span::Id) {}
        fn enter(&self, id: &tracing::span::Id) {
            self.entered.lock().expect("span stack").push(id.into_u64());
        }
        fn exit(&self, id: &tracing::span::Id) {
            assert_eq!(
                self.entered.lock().expect("span stack").pop(),
                Some(id.into_u64())
            );
        }
        fn event(&self, event: &tracing::Event<'_>) {
            let fields = event.metadata().fields();
            if [
                "operation",
                "unit",
                "loss",
                "complete",
                "tariff_revision",
                "outcome",
            ]
            .iter()
            .all(|field| fields.field(field).is_some())
            {
                event.record(&mut self.clone());
            }
        }
    }

    impl tracing::field::Visit for Capture {
        fn record_debug(&mut self, _: &tracing::field::Field, _: &dyn core::fmt::Debug) {}
        fn record_str(&mut self, field: &tracing::field::Field, value: &str) {
            if field.name() == "unit" {
                let (flag, owner) = match value {
                    "goals" => (1, 1),
                    "coefficients" => (2, 1),
                    "callbacks" => (4, 3),
                    "transfers" => (8, 2),
                    _ => return,
                };
                if self.entered.lock().expect("span stack").last() == Some(&owner) {
                    self.flags
                        .fetch_or(flag, std::sync::atomic::Ordering::Relaxed);
                }
            }
        }
    }

    fn check_observer<P: Scalar>(
        context: &ArithmeticContext,
        goals: &[P; 2],
    ) -> Result<(), Box<dyn std::error::Error>> {
        // Keep shared callsites live across parallel scoped subscriber changes.
        static FALLBACK: std::sync::LazyLock<tracing::Dispatch> = std::sync::LazyLock::new(|| {
            tracing::Dispatch::new(tracing::subscriber::NoSubscriber::default())
        });
        let run = || -> Result<_, Box<dyn std::error::Error>> {
            let mut budget = KernelBudget::new(100_000);
            let mut search = PhaseSearch::new(
                goals,
                1,
                2,
                limits(),
                size_of::<PhaseCandidate<P>>(),
                &mut budget,
            )?;
            let chosen = search
                .first_accepted(context, &mut budget, |candidate, _| {
                    Ok(candidate.degree() == 1)
                })?
                .ok_or("selection")?;
            let mut half = PiBudget::new(limits());
            let import = chosen.pi().half_enclosure(&mut half)?;
            assert_eq!(half.usage().work, 1 + crate::precision_digits::<P>());
            let mut refused = KernelBudget::new(1);
            assert!(matches!(
                search.next(context, &mut refused),
                Err(PhaseFailure::Work)
            ));
            Ok((
                chosen.goal_index(),
                chosen.degree(),
                chosen.coefficients().as_slice().to_vec(),
                import,
                budget.usage(),
                half.usage(),
                refused.usage(),
            ))
        };
        std::sync::LazyLock::force(&FALLBACK);
        let capture = Capture::default();
        let enabled = tracing::subscriber::with_default(capture.clone(), run)?;
        assert_eq!(
            enabled,
            tracing::subscriber::with_default(tracing::subscriber::NoSubscriber::default(), run)?
        );
        assert_eq!(
            capture.flags.load(std::sync::atomic::Ordering::Relaxed) & 63,
            63
        );
        Ok(())
    }

    fn check_children<P: Scalar>(
        context: &ArithmeticContext,
        goals: &[P; 2],
        p: u64,
    ) -> Result<(), Box<dyn std::error::Error>> {
        let bytes = size_of::<PhaseCandidate<P>>();
        let mut policy = limits();
        let base = 7 + (1 + p + 2 + 2) + (1 + p + 3);
        for (resource, expected) in [
            (0, PiError::WorkLimit),
            (1, PiError::StepLimit),
            (2, PiError::StagedBytesLimit),
            (3, PiError::OutputBytesLimit),
        ] {
            match resource {
                0 => policy.work = 6,
                1 => policy.steps = 0,
                2 => policy.staged_bytes = 0,
                _ => policy.output_bytes = 0,
            }
            let mut child = PiBudget::new(policy);
            assert!(
                matches!(PiEnclosure::new(Finite::new(goals[0])?, context, &mut child), Err(reason) if reason == expected)
            );
            for cap in [policy.work, policy.work + 1] {
                let mut budget = KernelBudget::new(base + cap);
                budget.charge(7)?;
                let mut search = PhaseSearch::new(goals, 0, 2, policy, bytes, &mut budget)?;
                assert!(
                    matches!(search.next(context, &mut budget), Err(PhaseFailure::Pi(reason)) if reason == expected)
                );
                assert_eq!(budget.usage().work, base + child.usage().work);
                assert!(search.next(context, &mut budget)?.is_none());
            }
            policy = limits();
        }
        let mut provider = PiBudget::new(policy);
        let circle = PiEnclosure::new(Finite::new(goals[0])?, context, &mut provider)?;
        let exact = base + circle.work_used();
        for ceiling in [base - 1, base, exact - 1, exact] {
            let mut budget = KernelBudget::new(ceiling);
            budget.charge(7)?;
            let mut search = PhaseSearch::new(goals, 0, 2, policy, bytes, &mut budget)?;
            let attempt = search.next(context, &mut budget);
            if ceiling == exact {
                assert!(attempt?.is_some());
                assert_eq!(budget.usage().work, exact);
            } else {
                assert!(matches!(attempt, Err(PhaseFailure::Work)));
                let prefix = match ceiling.cmp(&base) {
                    core::cmp::Ordering::Less => base - p - 3,
                    core::cmp::Ordering::Equal => base,
                    core::cmp::Ordering::Greater => base + 1,
                };
                assert_eq!(budget.usage().work, prefix);
                assert!(search.next(context, &mut budget)?.is_none());
            }
        }
        Ok(())
    }

    fn check_boundaries<P: Scalar>(
        context: &ArithmeticContext,
        goals: &[P; 2],
        p: u64,
    ) -> Result<(), Box<dyn std::error::Error>> {
        let bytes = size_of::<PhaseCandidate<P>>();
        let q = 1 + p + 2 + 2;
        for (input, degree, rows, spent) in [
            (&goals[..0], 0, 2, 1),
            (&goals[..], 32, 2, 1),
            (&goals[..], 0, 0, 1),
            (&[goals[1], goals[0]][..], 0, 2, q),
            (&[goals[0], goals[0]][..], 0, 2, q),
            (&[goals[0], P::ZERO][..], 0, 2, q),
        ] {
            let mut budget = KernelBudget::new(q + 7);
            budget.charge(7)?;
            assert!(matches!(
                PhaseSearch::new(input, degree, rows, limits(), bytes, &mut budget),
                Err(PhaseFailure::ScheduleLimit)
            ));
            assert_eq!(budget.usage().work, 7 + spent);
        }
        let mut budget = KernelBudget::new(u64::MAX);
        if usize::BITS == 64 {
            assert!(matches!(
                PhaseSearch::new(goals, 0, usize::MAX, limits(), 0, &mut budget),
                Err(PhaseFailure::ScheduleLimit)
            ));
            assert_eq!(budget.usage().work, 1);
            let mut wide =
                PhaseSearch::new(goals, 1, usize::MAX / 2, limits(), bytes, &mut budget)?;
            let mut budget = KernelBudget::new(u64::MAX);
            wide.next(context, &mut budget)?.ok_or("wide entry")?;
            let prior = budget.usage().work;
            assert!(matches!(
                wide.next(context, &mut budget),
                Err(PhaseFailure::ScheduleLimit)
            ));
            assert_eq!(budget.usage().work, prior + 1);
        }
        let mut exact = KernelBudget::new(7 + q);
        exact.charge(7)?;
        let mut search = PhaseSearch::new(goals, 31, 2, limits(), bytes, &mut exact)?;
        assert_eq!(exact.usage().work, 7 + q);
        let mut ledger = KernelBudget::new(100_000);
        for degree in 0..=31 {
            let before = ledger.usage().work;
            let candidate = search.next(context, &mut ledger)?.ok_or("degree")?;
            let child = if degree == 0 {
                candidate.pi().work_used()
            } else {
                0
            };
            assert_eq!(
                ledger.usage().work - before,
                1 + p + (degree + 1) * 3 + child
            );
            assert_eq!(
                candidate.coefficients().as_slice().len(),
                usize::try_from(degree)? + 1
            );
        }
        let mut callback = KernelBudget::new(1);
        let result = search.first_accepted(context, &mut ledger, |_, _| {
            callback.charge(1).map_err(|_| PhaseFailure::Work)?;
            Ok(true)
        });
        assert!(matches!(result, Err(PhaseFailure::Work)));
        assert_eq!(callback.usage().work, 1);
        let spent = ledger.usage().work;
        assert!(search.next(context, &mut ledger)?.is_none());
        assert_eq!(ledger.usage().work, spent);
        Ok(())
    }

    /// Ordered finite candidates and cumulative failed-child Work in binary32.
    /// # Panics
    /// Panics if degree order, one-below limits or transferred Pi spend changes.
    /// ´claim:scalar:phase-search-binary32´
    /// ´test:unit:phase-search-binary32´
    #[test]
    fn phase_search_binary32() -> Result<(), Box<dyn std::error::Error>> {
        check_format::<f32>(24)
    }

    /// Ordered finite candidates and cumulative failed-child Work in binary64.
    /// # Panics
    /// Panics if degree order, one-below limits or transferred Pi spend changes.
    /// ´claim:scalar:phase-search-binary64´
    /// ´test:unit:phase-search-binary64´
    #[test]
    fn phase_search_binary64() -> Result<(), Box<dyn std::error::Error>> {
        check_format::<f64>(53)
    }
}
