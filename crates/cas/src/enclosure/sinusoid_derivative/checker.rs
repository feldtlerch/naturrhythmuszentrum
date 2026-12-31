// SPDX-License-Identifier: AGPL-3.0-only
//! Reconstruct every endpoint before accepting a supplied proof.
use super::{
    AT, Budget, BudgetKind, Cas, Fault, LogicalId as Id, Operator, Order, Question, size,
    wire::{self, Evidence},
};
use crate::calculus::Deriver;
use crate::domain_model::Layer;
use crate::producer::{integer, term};
use crate::proof_model::{GuardedObligation, Judgment, Statement};

/// Original coordinate and domain, shared even for the second transformation.
pub(super) struct Frame<'a> {
    /// Frame of every derivative witness.
    pub(super) context: Id,
    /// Original real coordinate key.
    pub(super) variable: &'a str,
    /// Time relative to the original epoch.
    pub(super) delta: Id,
    /// Scalar zero in the same header.
    pub(super) zero: Id,
}

/// Source and requested derivative endpoints for one scalar application.
#[derive(Clone, Copy)]
pub(super) struct Link {
    /// Original function at this pass.
    pub(super) source: Id,
    /// Required ordered derivative sum.
    pub(super) target: Id,
}

impl Frame<'_> {
    /// Verify a native proof against independently reconstructed endpoints.
    fn verify(
        &self,
        cas: &mut Cas,
        link: Link,
        guards: &[GuardedObligation],
        wire: &mut Evidence<'_, '_>,
        plan: impl FnOnce(&mut Cas, &mut Budget) -> Result<(Deriver, u32), Fault>,
    ) -> Result<(), Fault> {
        wire.budget().work(2, AT)?;
        let expected = Judgment {
            context: cas.handle(self.context),
            layer: Layer::Pointwise,
            space: None,
            statement: Statement::DerivativeOn {
                function: cas.handle(link.source),
                derivative: cas.handle(link.target),
                coordinate: self.variable.to_owned(),
                domain: cas.handle(cas.state.context(self.context, wire.budget())?.admissible),
            },
            residuals: crate::statement::union(cas, guards, wire.budget())?,
        };
        if let Some(bytes) = wire.frame()? {
            cas.replay(bytes, &expected, wire.budget())?;
        } else {
            let (deriver, root) = plan(cas, wire.budget())?;
            let selected = deriver.plan.selected(root, wire.budget())?;
            let witness = selected.verify_derivative(cas, self.context, wire.budget())?;
            if witness.judgment() != &expected {
                return Err(super::invalid());
            }
            let bytes = cas.export_witness(&witness, wire.budget())?;
            wire.append(&bytes)?;
        }
        Ok(())
    }

    /// Refuse a coefficient whose checked derivative differs from literal zero.
    fn constant(&self, cas: &mut Cas, value: Id, wire: &mut Evidence<'_, '_>) -> Result<(), Fault> {
        self.verify(
            cas,
            Link {
                source: value,
                target: self.zero,
            },
            &[],
            wire,
            |cas, budget| {
                let mut deriver = Deriver::default();
                let (_, proof) = deriver.derive(cas, self.context, value, self.variable, budget)?;
                Ok((deriver, proof))
            },
        )
    }
}

/// Independently compute the ordered coefficient syntax, preserving both factors.
pub(super) fn coefficients(
    cas: &mut Cas,
    mode: &super::Mode,
    order: u8,
    budget: &mut Budget,
) -> Result<(Id, Id), Fault> {
    let a = mode.rate.logical_id();
    let mut c = mode.cosine.logical_id();
    let mut s = mode.sine.logical_id();
    for _ in 0..order {
        let next = term(cas, a, Operator::Mul, &[a, s], budget)?;
        let product = term(cas, a, Operator::Mul, &[a, c], budget)?;
        s = term(cas, a, Operator::Neg, &[product], budget)?;
        c = next;
    }
    Ok((c, s))
}

/// Fold cosine then sine, including the zero offset of transformed sums.
fn reconstruct(
    cas: &mut Cas,
    question: &Question<'_>,
    frame: &Frame<'_>,
    order: u8,
    budget: &mut Budget,
) -> Result<Id, Fault> {
    let mut sum = if order == 0 {
        question.offset.logical_id()
    } else {
        frame.zero
    };
    for mode in question.modes {
        budget.work(4, AT)?;
        let a = mode.rate.logical_id();
        let phase = term(cas, a, Operator::Mul, &[a, frame.delta], budget)?;
        let (c, s) = coefficients(cas, mode, order, budget)?;
        for (coefficient, op) in [(c, Operator::Cosine), (s, Operator::Sine)] {
            let value = term(cas, a, op, &[phase], budget)?;
            let product = term(cas, a, Operator::Mul, &[coefficient, value], budget)?;
            sum = term(cas, a, Operator::Add, &[sum, product], budget)?;
        }
    }
    Ok(sum)
}

/// All witness slots are determined from the caller's question, including erased inputs.
pub(super) fn run(
    cas: &mut Cas,
    question: &Question<'_>,
    input: Option<&[u8]>,
    budget: &mut Budget,
) -> Result<Vec<u8>, Fault> {
    budget.work(1, AT)?;
    let count = size(question.modes.len(), AT)?;
    budget.check(BudgetKind::ProofNodes, count, AT)?;
    budget.work(7, AT)?;
    let context = cas.checked(question.context, budget)?;
    let time = cas.checked(question.time, budget)?;
    let expression = cas.state.expression(time, budget)?;
    let Operator::Free(name) = &expression.operator else {
        return Err(super::invalid());
    };
    budget.work(size(name.len(), AT)?, AT)?;
    let variable = name.clone();
    let prefix = wire::question(cas, question, budget)?;
    let scratch = count
        .saturating_mul(2)
        .saturating_mul(size_of::<GuardedObligation>() as u64)
        .saturating_add(size(prefix.capacity(), AT)?)
        .saturating_add(size(variable.capacity(), AT)?)
        .saturating_add(size_of::<Frame<'_>>() as u64);
    budget.with_retained_payload(scratch, AT, |budget| {
        let delta = term(
            cas,
            time,
            Operator::Sub,
            &[time, question.epoch.logical_id()],
            budget,
        )?;
        let zero = integer(cas, time, 0, budget)?;
        let frame = Frame {
            context,
            variable: &variable,
            delta,
            zero,
        };
        let mut source = reconstruct(cas, question, &frame, 0, budget)?;
        if source != question.source.logical_id() {
            return Err(super::invalid());
        }
        let mut wire = Evidence::new(&prefix, input, budget)?;
        for item in [question.offset, question.level, question.epoch]
            .into_iter()
            .chain(
                question
                    .modes
                    .iter()
                    .flat_map(|m| [&m.rate, &m.cosine, &m.sine]),
            )
        {
            let proof = cas.defined_total(item, question.context, wire.budget())?;
            if !proof.is_discharged() {
                return Err(super::invalid());
            }
            frame.constant(cas, item.logical_id(), &mut wire)?;
        }
        let guards = phase_guards(cas, question, &frame, wire.budget())?;
        let order = match question.order {
            Order::First => 1,
            Order::Second => 2,
        };
        for pass in 0..order {
            let target = reconstruct(cas, question, &frame, pass + 1, wire.budget())?;
            let link = Link { source, target };
            frame.verify(cas, link, &guards, &mut wire, |cas, budget| {
                frame.transport(cas, question, link, pass, budget)
            })?;
            source = target;
        }
        if source != question.target.logical_id() {
            return Err(super::invalid());
        }
        wire.finish(prefix)
    })
}

/// Equality transport exposes definedness obligations that the raw chain
/// derivative discharges internally. Match each one to a checked totality claim.
fn phase_guards(
    cas: &mut Cas,
    question: &Question<'_>,
    frame: &Frame<'_>,
    budget: &mut Budget,
) -> Result<Vec<GuardedObligation>, Fault> {
    let mut guards = Vec::new();
    let count = question
        .modes
        .len()
        .checked_mul(2)
        .ok_or_else(super::invalid)?;
    budget.check(BudgetKind::ConditionAtoms, size(count, AT)?, AT)?;
    guards
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    for mode in question.modes {
        budget.work(5, AT)?;
        let a = mode.rate.logical_id();
        let phase = term(cas, a, Operator::Mul, &[a, frame.delta], budget)?;
        let domain = cas.defined_total(&cas.handle(phase), question.context, budget)?;
        for op in [Operator::Cosine, Operator::Sine] {
            let trig = term(cas, a, op, &[phase], budget)?;
            let fact = cas.trig_defined(&cas.handle(trig), domain.proof(), budget)?;
            let Statement::PredicateFact { region, predicate } = &fact.judgment().statement else {
                return Err(super::invalid());
            };
            if !fact.is_discharged() {
                return Err(super::invalid());
            }
            guards.push(GuardedObligation {
                home: question.context.clone(),
                scope: Vec::new(),
                layer: Layer::Pointwise,
                space: None,
                region: region.clone(),
                predicate: predicate.clone(),
            });
        }
    }
    Ok(guards)
}
