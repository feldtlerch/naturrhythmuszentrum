// SPDX-License-Identifier: AGPL-3.0-only
//! Conditional amplitude-band terms under the checked positive-root premise.
#![cfg_attr(
    not(test),
    expect(
        clippy::missing_docs_in_private_items,
        reason = "private band records are described by their enclosing checked judgment"
    )
)]
use super::{invalid, original};
use crate::budget::{Budget, BudgetKind};
use crate::enclosure::lc_root;
use crate::model::{Operator, PredicateKind};
use crate::{Cas, Fault, Handle, Location, Rational};
use std::cmp::Ordering;

mod interval;
#[cfg(test)]
mod tests;
pub(crate) use interval::{IntervalRequest, check_interval, interval_premise};

const AT: Location = Location::new("LC scale band transport");

/// Convert one supplied count without depending on machine layout.
fn count(value: usize) -> Result<u64, Fault> {
    u64::try_from(value).map_err(|_| Fault::capacity(BudgetKind::Work, AT))
}

/// Add symbolic quantities without wrapping the Work tariff.
fn sum(left: u64, right: u64) -> Result<u64, Fault> {
    left.checked_add(right)
        .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))
}

/// Multiply symbolic quantities without wrapping the Work tariff.
fn product(left: u64, right: u64) -> Result<u64, Fault> {
    left.checked_mul(right)
        .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))
}

/// Count the supplied original question's ordered handle occurrences.
fn question_slots(question: &original::Question) -> Result<u64, Fault> {
    let mut total = 1_u64;
    for len in [
        question.variables.len(),
        question.constraints.len(),
        question.predicates.len(),
        question.denominators.len(),
        question.queries.len(),
    ] {
        total = sum(total, count(len)?)?;
    }
    total = sum(total, u64::from(question.solve_problem.is_some()))?;
    sum(total, u64::from(question.solve_domain.is_some()))
}

/// Debit one checked local remainder, leaving charged children independent.
fn debit(budget: &mut Budget, amount: Result<u64, Fault>) -> Result<(), Fault> {
    budget.work(amount?, AT)
}

/// Report the records reached by one local owner, including a refused prefix.
fn layout<T>(operation: &'static str, visits: u64, result: &Result<T, Fault>) {
    tracing::event!(name: "nrz.layout", target: "nrz::work", tracing::Level::TRACE,
        family = "cas.lc-scale", operation, tariff_revision = 1_u64,
        phase = "local", action = "record-visit", count = visits, unit = "records",
        outcome = if result.is_ok() { "completed" } else { "refused" },
        complete = true, loss = false);
}

/// The physical amplitude whose positive-branch energy law supplies a band.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Kind {
    Voltage,
    Current,
}

/// Original predicate positions, never a producer-supplied energy interval.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Band {
    pub(crate) kind: Kind,
    pub(crate) amplitude: u32,
    pub(crate) positive_amplitude: u32,
    pub(crate) energy_law: u32,
    pub(crate) lower: Option<u32>,
    pub(crate) upper: Option<u32>,
}

/// The complete positive-scale band request in original positions.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Request {
    pub(crate) energy: u32,
    pub(crate) voltage: u32,
    pub(crate) current: u32,
    pub(crate) positive_l: u32,
    pub(crate) positive_c: u32,
    pub(crate) positive_e: u32,
    pub(crate) positive_v: u32,
    pub(crate) positive_i: u32,
    pub(crate) voltage_law: u32,
    pub(crate) current_law: u32,
    pub(crate) bands: Vec<Band>,
}

/// A formal conditional expression; its factors stay symbolic and shared.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum EnergyBound {
    /// Strict positive energy, including a clipped nonpositive amplitude lower end.
    Zero,
    /// The endpoint sign is not checked; retain its original band predicate.
    Unresolved(Handle),
    /// c times the endpoint square divided by two.
    Voltage { c: Handle, endpoint: Handle },
    /// Endpoint square divided by twice a square times c.
    Current {
        a: Handle,
        c: Handle,
        endpoint: Handle,
    },
    /// An endpoint of an original energy restriction.
    Energy(Handle),
}

/// One original endpoint and the ownership transported to its energy bound.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Bound {
    pub(crate) expression: EnergyBound,
    pub(crate) owned: bool,
}

/// An exact original band, with unresolved comparisons retained.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CheckedBand {
    pub(crate) kind: Kind,
    pub(crate) amplitude: u32,
    pub(crate) energy_law: u32,
    pub(crate) lower_predicate: Option<u32>,
    pub(crate) upper_predicate: Option<u32>,
    pub(crate) lower: Bound,
    pub(crate) upper: Option<Bound>,
    pub(crate) excluded: bool,
    pub(crate) unknown_order: bool,
}

/// Order of the complete conditional energy intersection.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum IntervalOrder {
    /// Every retained lower/upper comparison is proved, including ownership.
    Nonempty,
    /// One proved comparison or original amplitude band excludes the fibre.
    Empty,
    /// At least one required comparison remains symbolic.
    Unresolved,
}

/// Closed positive-branch inverse and amplitude reconstruction over one root.
///
/// `inverse` means `(a=1/√(L·C), c=C, e=E)`. The checked amplitude laws and
/// positive faces recover `voltage=√(2e/c)` and `current=a√(2ec)` uniquely;
/// their ratio is `1/(a·c)`. These are formal identities at the original
/// point, not a claim that the conditional interval has a physical witness.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct PositiveConverse {
    pub(crate) inverse: [Handle; 3],
    pub(crate) voltage: Handle,
    pub(crate) current: Handle,
}

/// Every conditional bound remains present even when one is active.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ConditionalInterval {
    pub(crate) lowers: Vec<Bound>,
    pub(crate) uppers: Vec<Bound>,
    pub(crate) order: IntervalOrder,
    /// Checked inverse and both positive amplitude recoveries.
    pub(crate) converse: PositiveConverse,
}

impl ConditionalInterval {
    const fn retained_bytes(&self) -> u64 {
        (size_of::<Self>() as u64)
            .saturating_add(
                (self.lowers.capacity() as u64).saturating_mul(size_of::<Bound>() as u64),
            )
            .saturating_add(
                (self.uppers.capacity() as u64).saturating_mul(size_of::<Bound>() as u64),
            )
    }

    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "independent interval copy has direct controls")
    )]
    fn copy(&self, budget: &mut Budget) -> Result<Self, Fault> {
        let mut visits = 0_u64;
        let result = budget.with_work_phase("lc-scale", "interval-copy", |budget| {
            self.copy_owned(budget, false, &mut visits)
        });
        layout("interval-copy", visits, &result);
        result
    }

    /// Copy within a paid evidence owner or under an independent local tariff.
    fn copy_owned(
        &self,
        budget: &mut Budget,
        owned: bool,
        visits: &mut u64,
    ) -> Result<Self, Fault> {
        if !owned {
            budget.work(1, AT)?;
        }
        let lower = count(self.lowers.len())?;
        let upper = count(self.uppers.len())?;
        let total = sum(lower, upper)?;
        budget.check(BudgetKind::MatrixEntries, total, AT)?;
        budget.check(BudgetKind::StagedPayloadBytes, self.retained_bytes(), AT)?;
        if !owned {
            debit(budget, sum(lower, upper))?;
        }
        let mut lowers = Vec::new();
        lowers
            .try_reserve_exact(self.lowers.len())
            .map_err(|_| Fault::allocation(AT))?;
        lowers.extend_from_slice(&self.lowers);
        *visits = visits.saturating_add(lower);
        let mut uppers = Vec::new();
        uppers
            .try_reserve_exact(self.uppers.len())
            .map_err(|_| Fault::allocation(AT))?;
        uppers.extend_from_slice(&self.uppers);
        *visits = visits.saturating_add(upper);
        Ok(Self {
            lowers,
            uppers,
            order: self.order,
            converse: self.converse.clone(),
        })
    }
}

/// Scoped conjunction of all original bands; no existence follows from it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Evidence {
    pub(crate) root: Handle,
    pub(crate) a: Handle,
    pub(crate) c: Handle,
    pub(crate) e: Handle,
    pub(crate) voltage: Handle,
    pub(crate) current: Handle,
    pub(crate) laws: [u32; 2],
    /// Original positions of the five checked positive predicates.
    pub(crate) positives: [u32; 5],
    /// Ordered original positions of the checked root premises.
    pub(crate) root_premises: Vec<u32>,
    pub(crate) bands: Vec<CheckedBand>,
    pub(crate) interval: Option<Box<ConditionalInterval>>,
}

impl Evidence {
    pub(crate) fn retained_bytes(&self) -> u64 {
        (size_of::<Self>() as u64)
            .saturating_add(
                (self.root_premises.capacity() as u64).saturating_mul(size_of::<u32>() as u64),
            )
            .saturating_add(
                (self.bands.capacity() as u64).saturating_mul(size_of::<CheckedBand>() as u64),
            )
            .saturating_add(
                self.interval
                    .as_ref()
                    .map_or(0, |value| value.retained_bytes()),
            )
    }

    pub(crate) fn copy(&self, budget: &mut Budget) -> Result<Self, Fault> {
        let mut visits = 0_u64;
        let result = budget.with_work_phase("lc-scale", "evidence-copy", |budget| {
            self.copy_owned(budget, false, &mut visits)
        });
        layout("evidence-copy", visits, &result);
        result
    }

    /// Copy as an interval-check leaf or under an independent local tariff.
    fn copy_owned(
        &self,
        budget: &mut Budget,
        owned: bool,
        visits: &mut u64,
    ) -> Result<Self, Fault> {
        if !owned {
            budget.work(1, AT)?;
        }
        let bands = count(self.bands.len())?;
        budget.check(BudgetKind::MatrixEntries, bands, AT)?;
        budget.check(BudgetKind::StagedPayloadBytes, self.retained_bytes(), AT)?;
        if !owned {
            let mut remainder = sum(count(self.root_premises.len())?, bands)?;
            if let Some(interval) = &self.interval {
                let bounds = sum(count(interval.lowers.len())?, count(interval.uppers.len())?)?;
                budget.check(BudgetKind::MatrixEntries, bounds, AT)?;
                remainder = sum(remainder, bounds)?;
            }
            debit(budget, Ok(remainder))?;
        }
        let mut root_premises = Vec::new();
        root_premises
            .try_reserve_exact(self.root_premises.len())
            .map_err(|_| Fault::allocation(AT))?;
        root_premises.extend_from_slice(&self.root_premises);
        *visits = visits.saturating_add(count(self.root_premises.len())?);
        let mut bands = Vec::new();
        bands
            .try_reserve_exact(self.bands.len())
            .map_err(|_| Fault::allocation(AT))?;
        bands.extend_from_slice(&self.bands);
        *visits = visits.saturating_add(bands.len() as u64);
        Ok(Self {
            root: self.root.clone(),
            a: self.a.clone(),
            c: self.c.clone(),
            e: self.e.clone(),
            voltage: self.voltage.clone(),
            current: self.current.clone(),
            laws: self.laws,
            positives: self.positives,
            root_premises,
            bands,
            interval: self
                .interval
                .as_ref()
                .map(|value| value.copy_owned(budget, true, visits).map(Box::new))
                .transpose()?,
        })
    }
}

fn node<'a>(
    cas: &'a Cas,
    handle: &Handle,
    budget: &mut Budget,
) -> Result<&'a crate::graph::Expression, Fault> {
    cas.state.expression(cas.checked(handle, budget)?, budget)
}

fn child(cas: &Cas, id: crate::LogicalId, budget: &mut Budget) -> Result<Handle, Fault> {
    cas.checked(&cas.handle(id), budget)?;
    Ok(cas.handle(id))
}

/// Return an original amplitude endpoint and its strict or owned face.
fn endpoint(
    cas: &Cas,
    question: &original::Question,
    index: u32,
    amplitude: &Handle,
    lower: bool,
    budget: &mut Budget,
) -> Result<(Handle, bool), Fault> {
    original::predicate_support(cas, question, index, budget)?;
    let predicate = question
        .constraints
        .get(index as usize)
        .ok_or_else(invalid)?;
    let expression = node(cas, predicate, budget)?;
    let owned = match expression.operator {
        Operator::Predicate(PredicateKind::Positive) => false,
        Operator::Predicate(PredicateKind::NonNegative) => true,
        _ => return Err(invalid()),
    };
    let [difference] = expression.operands.as_slice() else {
        return Err(invalid());
    };
    let difference = child(cas, *difference, budget)?;
    let expression = node(cas, &difference, budget)?;
    let [left, right] = expression.operands.as_slice() else {
        return Err(invalid());
    };
    if expression.operator != Operator::Sub {
        return Err(invalid());
    }
    let (observed, endpoint) = if lower { (left, right) } else { (right, left) };
    if *observed != amplitude.logical_id() {
        return Err(invalid());
    }
    child(cas, *endpoint, budget).map(|endpoint| (endpoint, owned))
}

fn rational(cas: &Cas, value: &Handle, budget: &mut Budget) -> Result<Option<Rational>, Fault> {
    // Neg(Rational) is symbolic here; refusing to infer its sign is conservative.
    Ok(match &node(cas, value, budget)?.operator {
        Operator::Rational(value) => Some(value.clone()),
        _ => None,
    })
}

fn positive(
    cas: &Cas,
    question: &original::Question,
    index: u32,
    value: &Handle,
    budget: &mut Budget,
) -> Result<(), Fault> {
    original::predicate_support(cas, question, index, budget)?;
    let predicate = question
        .constraints
        .get(index as usize)
        .ok_or_else(invalid)?;
    let expression = node(cas, predicate, budget)?;
    if expression.operator != Operator::Predicate(PredicateKind::Positive)
        || expression.operands != [value.logical_id()]
    {
        return Err(invalid());
    }
    Ok(())
}

fn square(
    cas: &Cas,
    value: crate::LogicalId,
    amplitude: crate::LogicalId,
    budget: &mut Budget,
) -> Result<bool, Fault> {
    let expression = node(cas, &cas.handle(value), budget)?;
    Ok(
        expression.operator == Operator::Mul && expression.operands == [amplitude, amplitude]
            || matches!(expression.operator, Operator::IntegerPower(2))
                && expression.operands == [amplitude],
    )
}

/// Authenticate the original quadratic energy law used by this one band.
fn energy_law(
    cas: &Cas,
    question: &original::Question,
    band: &Band,
    factor: &Handle,
    energy: &Handle,
    budget: &mut Budget,
) -> Result<(), Fault> {
    original::predicate_support(cas, question, band.energy_law, budget)?;
    let predicate = question
        .constraints
        .get(band.energy_law as usize)
        .ok_or_else(invalid)?;
    let value = node(cas, predicate, budget)?;
    if value.operator != Operator::Predicate(PredicateKind::Equal) {
        return Err(invalid());
    }
    let [left, right] = value.operands.as_slice() else {
        return Err(invalid());
    };
    let lhs = node(cas, &cas.handle(*left), budget)?;
    let rhs = node(cas, &cas.handle(*right), budget)?;
    let [factor_id, square_id] = lhs.operands.as_slice() else {
        return Err(invalid());
    };
    let [two_id, energy_id] = rhs.operands.as_slice() else {
        return Err(invalid());
    };
    if lhs.operator != Operator::Mul
        || rhs.operator != Operator::Mul
        || *factor_id != factor.logical_id()
        || *energy_id != energy.logical_id()
    {
        return Err(invalid());
    }
    let two = Rational::from_ratio(2, 1, budget)?;
    if !matches!(&node(cas, &cas.handle(*two_id), budget)?.operator, Operator::Rational(value) if value == &two)
    {
        return Err(invalid());
    }
    let amplitude = question
        .variables
        .get(band.amplitude as usize)
        .ok_or_else(invalid)?;
    if !square(cas, *square_id, amplitude.logical_id(), budget)? {
        return Err(invalid());
    }
    Ok(())
}

fn expression(kind: Kind, a: &Handle, c: &Handle, endpoint: Handle) -> EnergyBound {
    match kind {
        Kind::Voltage => EnergyBound::Voltage {
            c: c.clone(),
            endpoint,
        },
        Kind::Current => EnergyBound::Current {
            a: a.clone(),
            c: c.clone(),
            endpoint,
        },
    }
}

/// Rebuild a conditional band claim from the independent original question.
///
/// The checked root names the reciprocal a and original C names c. This
/// judgment checks both positive amplitude laws. The reciprocal chart,
/// converse positive recoveries and V/I=1/(ac) are later checked relations.
/// Monotonicity
/// of squaring on nonnegative amplitudes and positive c and a²c sends a
/// voltage endpoint to c·endpoint²/2 and a current endpoint to
/// endpoint²/(2a²c). Strictness comes from its original face. An endpoint
/// whose sign is not established remains unresolved, so no interval
/// nonemptiness or physical witness follows from this statement.
#[expect(
    clippy::too_many_lines,
    clippy::many_single_char_names,
    reason = "bounded band replay and settled tariff symbols share one scope"
)]
pub(crate) fn check(
    cas: &Cas,
    question: &original::Question,
    root: &lc_root::Receipt,
    request: &Request,
    budget: &mut Budget,
) -> Result<Evidence, Fault> {
    let mut visits = 0_u64;
    let result = budget.with_work_phase("lc-scale", "band-check", |budget| {
        budget.work(1, AT)?;
        budget.check(BudgetKind::MatrixEntries, request.bands.len() as u64, AT)?;
        budget.check(
            BudgetKind::StagedPayloadBytes,
            (request.bands.len() as u64).saturating_mul(size_of::<CheckedBand>() as u64),
            AT,
        )?;
        let root_request = root.request(cas, budget)?;
        let [l, c] = root_request
            .positions
            .map(|index| root_request.inputs.get(index));
        let [Some(l), Some(c)] = [l, c] else {
            return Err(invalid());
        };
        let mut next_constraint = 0;
        budget.check(
            BudgetKind::StagedPayloadBytes,
            (root_request.constraints.len() as u64).saturating_mul(size_of::<u32>() as u64),
            AT,
        )?;
        let q = question_slots(question)?;
        let p = count(root_request.constraints.len())?;
        let bands = count(request.bands.len())?;
        let mut j = product(3, bands)?;
        for band in &request.bands {
            j = sum(j, u64::from(band.lower.is_some()))?;
            j = sum(j, u64::from(band.upper.is_some()))?;
        }
        debit(budget, sum(sum(q, p)?, sum(bands, j)?))?;
        let mut root_premises = Vec::new();
        root_premises
            .try_reserve_exact(root_request.constraints.len())
            .map_err(|_| Fault::allocation(AT))?;
        for premise in &root_request.constraints {
            visits = visits.saturating_add(1);
            let Some(offset) = question.constraints[next_constraint..]
                .iter()
                .position(|candidate| candidate == premise)
            else {
                return Err(invalid());
            };
            next_constraint += offset + 1;
            root_premises.push(u32::try_from(next_constraint - 1).map_err(|_| invalid())?);
        }
        let e = question
            .variables
            .get(request.energy as usize)
            .ok_or_else(invalid)?;
        let voltage = question
            .variables
            .get(request.voltage as usize)
            .ok_or_else(invalid)?;
        let current = question
            .variables
            .get(request.current as usize)
            .ok_or_else(invalid)?;
        // Names the cause early; the positive L/C premises' support walk would also
        // refuse a root input outside the original inventory.
        if root_request.context != question.context
            || !question.variables.contains(l)
            || !question.variables.contains(c)
        {
            return Err(invalid());
        }
        positive(cas, question, request.positive_l, l, budget)?;
        positive(cas, question, request.positive_c, c, budget)?;
        positive(cas, question, request.positive_e, e, budget)?;
        positive(cas, question, request.positive_v, voltage, budget)?;
        positive(cas, question, request.positive_i, current, budget)?;
        energy_law(
            cas,
            question,
            &Band {
                kind: Kind::Voltage,
                amplitude: request.voltage,
                positive_amplitude: request.positive_v,
                energy_law: request.voltage_law,
                lower: None,
                upper: None,
            },
            c,
            e,
            budget,
        )?;
        energy_law(
            cas,
            question,
            &Band {
                kind: Kind::Current,
                amplitude: request.current,
                positive_amplitude: request.positive_i,
                energy_law: request.current_law,
                lower: None,
                upper: None,
            },
            l,
            e,
            budget,
        )?;
        let a = &root_request.targets[2];
        let mut bands = Vec::new();
        bands
            .try_reserve_exact(request.bands.len())
            .map_err(|_| Fault::allocation(AT))?;
        for band in &request.bands {
            visits = visits.saturating_add(1);
            let expected = match band.kind {
                Kind::Voltage => (request.voltage, request.positive_v, request.voltage_law),
                Kind::Current => (request.current, request.positive_i, request.current_law),
            };
            if (band.amplitude, band.positive_amplitude, band.energy_law) != expected {
                return Err(invalid());
            }
            let amplitude = question
                .variables
                .get(band.amplitude as usize)
                .ok_or_else(invalid)?;
            positive(cas, question, band.positive_amplitude, amplitude, budget)?;
            let factor = match band.kind {
                Kind::Voltage => c,
                Kind::Current => l,
            };
            energy_law(cas, question, band, factor, e, budget)?;
            let lower = band
                .lower
                .map(|index| endpoint(cas, question, index, amplitude, true, budget))
                .transpose()?;
            let upper = band
                .upper
                .map(|index| endpoint(cas, question, index, amplitude, false, budget))
                .transpose()?;
            let lower_number = lower
                .as_ref()
                .map(|(value, _)| rational(cas, value, budget))
                .transpose()?
                .flatten();
            let upper_number = upper
                .as_ref()
                .map(|(value, _)| rational(cas, value, budget))
                .transpose()?
                .flatten();
            let endpoint_order = match (&lower_number, &upper_number) {
                (Some(low), Some(high)) => Some(low.compare(high, budget)?),
                _ => None,
            };
            let open_touch = endpoint_order == Some(Ordering::Equal)
                && (lower.as_ref().is_some_and(|(_, owned)| !owned)
                    || upper.as_ref().is_some_and(|(_, owned)| !owned));
            let excluded = upper_number
                .as_ref()
                .is_some_and(|value| value.is_negative() || value.is_zero())
                || endpoint_order == Some(Ordering::Greater)
                || open_touch;
            let unknown_order = !excluded
                && lower.is_some()
                && upper.is_some()
                && (lower_number.is_none() || upper_number.is_none());
            let lower = match lower {
                Some((value, owned))
                    if lower_number
                        .as_ref()
                        .is_some_and(|number| !number.is_negative() && !number.is_zero()) =>
                {
                    Bound {
                        expression: expression(band.kind, a, c, value),
                        owned,
                    }
                }
                Some((value, owned)) if lower_number.is_none() => Bound {
                    expression: EnergyBound::Unresolved(value),
                    owned,
                },
                _ => Bound {
                    expression: EnergyBound::Zero,
                    owned: false,
                },
            };
            let upper = upper.map(|(value, owned)| Bound {
                expression: if upper_number
                    .as_ref()
                    .is_none_or(|number| number.is_negative() || number.is_zero())
                {
                    EnergyBound::Unresolved(value)
                } else {
                    expression(band.kind, a, c, value)
                },
                owned,
            });
            bands.push(CheckedBand {
                kind: band.kind,
                amplitude: band.amplitude,
                energy_law: band.energy_law,
                lower_predicate: band.lower,
                upper_predicate: band.upper,
                lower,
                upper,
                excluded,
                unknown_order,
            });
        }
        Ok(Evidence {
            root: root.judgment.clone(),
            a: a.clone(),
            c: c.clone(),
            e: e.clone(),
            voltage: voltage.clone(),
            current: current.clone(),
            laws: [request.voltage_law, request.current_law],
            positives: [
                request.positive_l,
                request.positive_c,
                request.positive_e,
                request.positive_v,
                request.positive_i,
            ],
            root_premises,
            bands,
            interval: None,
        })
    });
    layout("band-check", visits, &result);
    result
}

/// Bind the checked root transcript and every original position in one leaf closure.
pub(crate) fn premise(
    cas: &Cas,
    root: &lc_root::Receipt,
    request: &Request,
    budget: &mut Budget,
) -> Result<Vec<u8>, Fault> {
    let mut visits = 0_u64;
    let result = budget.with_work_phase("lc-scale", "band-premise", |budget| {
        budget.work(1, AT)?;
        let source = root.certificate(cas, budget)?.to_bytes(budget)?;
        let additional = sum(40, product(21, count(request.bands.len())?)?)?;
        let total = sum(count(source.len())?, additional)?;
        budget.check(BudgetKind::WitnessBytes, total, AT)?;
        budget.check(
            BudgetKind::StagedPayloadBytes,
            total.saturating_add(source.capacity() as u64),
            AT,
        )?;
        debit(budget, Ok(total))?;
        let mut result = Vec::new();
        result
            .try_reserve_exact(usize::try_from(total).map_err(|_| Fault::allocation(AT))?)
            .map_err(|_| Fault::allocation(AT))?;
        result.extend_from_slice(&source);
        result.extend_from_slice(&request.energy.to_le_bytes());
        result.extend_from_slice(&request.voltage.to_le_bytes());
        result.extend_from_slice(&request.current.to_le_bytes());
        result.extend_from_slice(&request.positive_l.to_le_bytes());
        result.extend_from_slice(&request.positive_c.to_le_bytes());
        result.extend_from_slice(&request.positive_e.to_le_bytes());
        result.extend_from_slice(&request.positive_v.to_le_bytes());
        result.extend_from_slice(&request.positive_i.to_le_bytes());
        result.extend_from_slice(&request.voltage_law.to_le_bytes());
        result.extend_from_slice(&request.current_law.to_le_bytes());
        for band in &request.bands {
            visits = visits.saturating_add(1);
            result.push(match band.kind {
                Kind::Voltage => 0,
                Kind::Current => 1,
            });
            result.extend_from_slice(&band.amplitude.to_le_bytes());
            result.extend_from_slice(&band.positive_amplitude.to_le_bytes());
            result.extend_from_slice(&band.energy_law.to_le_bytes());
            result.extend_from_slice(&band.lower.unwrap_or(u32::MAX).to_le_bytes());
            result.extend_from_slice(&band.upper.unwrap_or(u32::MAX).to_le_bytes());
        }
        Ok(result)
    });
    layout("band-premise", visits, &result);
    result
}
