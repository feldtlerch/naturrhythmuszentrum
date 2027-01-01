// SPDX-License-Identifier: AGPL-3.0-only
//! Physical correspondence for ordered real modes in coherent coordinates.
use crate::{
    AdmissionError, LcWaveformBinding, LcWaveformDeclaration, LcWaveformDeclarationToken,
    LcWaveformRole as Tag,
};
use nrz_cas::enclosure::sinusoid_derivative::{Order, Question};
use nrz_cas::limits::{Budget, BudgetKind};
use nrz_cas::{Cas, Handle, Location, syntax::Operator};

use crate::{CheckedDeclarations, NumericalInputNode as Node, Role};
use nrz_cas::{
    Rational, Reference,
    enclosure::sinusoid_derivative::Mode,
    syntax::{AtomicSort, Draft, ExpressionDraft, Field, Sort},
};
use std::rc::Rc;

#[cfg(test)]
mod tests;

/// Caller ledger location for original-coordinate comparisons.
const AT: Location = Location::new("physical sinusoid derivative");

/// Original expressions in time, epoch, offset and level order.
///
/// Each subsequent block holds angular frequency, cosine, sine and
/// independently proposed cosine and sine coefficients of the derivative.
#[derive(Debug)]
pub struct SinusoidRequest<'a> {
    /// Frozen declaration owner.
    pub owner: &'a Rc<CheckedDeclarations>,
    /// Original waveform.
    pub declaration: &'a LcWaveformDeclaration,
    /// Independent declaration authority.
    pub token: &'a LcWaveformDeclarationToken,
    /// Complete original inventory.
    pub bindings: &'a [LcWaveformBinding],
    /// Closed postorder recipes for the requested originals.
    pub schedules: &'a [&'a [Node]],
    /// Number of differentiations.
    pub order: Order,
}

/// Authenticated physical endpoints and their local proof.
#[derive(Debug)]
pub struct CheckedSinusoidDerivative<'a> {
    /// Physical authority.
    request: &'a SinusoidRequest<'a>,
    /// Ordered sum.
    source: Handle,
    /// Independent derivative sum.
    target: Handle,
    /// Local checked judgment.
    evidence: Handle,
}

impl<'a> CheckedSinusoidDerivative<'a> {
    /// Produce portable evidence.
    /// # Errors
    /// Refuses unbound originals, false endpoints or exhausted resources.
    pub fn generate(
        request: &SinusoidRequest<'_>,
        budget: &mut Budget,
    ) -> Result<Vec<u8>, AdmissionError> {
        budget.with_work_phase("bindings.sinusoid", "generate", |budget| {
            request.run(budget, |cas, q, b| Ok(cas.prove_sinusoid_derivative(q, b)?))
        })
    }

    /// Check portable evidence against local originals.
    /// # Errors
    /// Refuses changed originals, invalid evidence or insufficient resources.
    pub fn replay(
        request: &'a SinusoidRequest<'a>,
        bytes: &[u8],
        budget: &mut Budget,
    ) -> Result<Self, AdmissionError> {
        budget.with_work_phase("bindings.sinusoid", "replay", |budget| {
            request.run(budget, |cas, q, b| {
                b.check(BudgetKind::OutputBytes, size_of::<Self>() as u64, AT)?;
                let evidence = cas.replay_sinusoid_derivative(q, bytes, b)?;
                Ok(Self {
                    request,
                    source: q.source.clone(),
                    target: q.target.clone(),
                    evidence,
                })
            })
        })
    }

    /// Authenticate retained evidence against independently constructed sums.
    /// # Errors
    /// Refuses changed origins, stale citations or exhausted resources.
    pub fn attach(
        request: &'a SinusoidRequest<'a>,
        evidence: &Handle,
        budget: &mut Budget,
    ) -> Result<Self, AdmissionError> {
        budget.with_work_phase("bindings.sinusoid", "attach", |budget| {
            request.run(budget, |cas, q, b| {
                b.check(BudgetKind::OutputBytes, size_of::<Self>() as u64, AT)?;
                b.work(2, AT)?;
                cas.sinusoid_derivative_claim(evidence, q, b)?;
                Ok(Self {
                    request,
                    source: q.source.clone(),
                    target: q.target.clone(),
                    evidence: evidence.clone(),
                })
            })
        })
    }

    /// Original request.
    #[must_use]
    pub const fn request(&self) -> &SinusoidRequest<'a> {
        self.request
    }

    /// Authenticated physical sum in coherent coordinates.
    #[must_use]
    pub const fn source_expression(&self) -> &Handle {
        &self.source
    }

    /// Authenticated derivative in coherent coordinates.
    #[must_use]
    pub const fn derivative_expression(&self) -> &Handle {
        &self.target
    }

    /// Local checked judgment.
    #[must_use]
    pub const fn evidence(&self) -> &Handle {
        &self.evidence
    }
}

/// Keep physical meanings distinct even where dimensions coincide.
const fn derivative(sample: Tag, order: Order) -> Result<(Tag, Tag), AdmissionError> {
    let (level, first, second) = match sample {
        Tag::VoltageSample => (
            Tag::VoltageLevel,
            Tag::VoltageDerivative,
            Tag::VoltageSecondDerivative,
        ),
        Tag::CurrentSample => (
            Tag::CurrentLevel,
            Tag::CurrentDerivative,
            Tag::CurrentSecondDerivative,
        ),
        Tag::ChargeSample => (
            Tag::ChargeLevel,
            Tag::ChargeDerivative,
            Tag::ChargeSecondDerivative,
        ),
        Tag::FluxSample => (
            Tag::FluxLevel,
            Tag::FluxDerivative,
            Tag::FluxSecondDerivative,
        ),
        _ => return Err(AdmissionError::ValueMismatch),
    };
    Ok((
        level,
        match order {
            Order::First => first,
            Order::Second => second,
        },
    ))
}

/// Closed coordinate sort.
const REAL: Sort = Sort::Value(AtomicSort::Scalar(Field::Real));
/// Reject mismatched originals before any evidence publication.
const BAD: AdmissionError = AdmissionError::ValueMismatch;

impl SinusoidRequest<'_> {
    /// Reconstruct local endpoints under the frozen owner's exclusive borrow.
    fn run<T>(
        &self,
        budget: &mut Budget,
        action: impl FnOnce(&mut Cas, &Question<'_>, &mut Budget) -> Result<T, AdmissionError>,
    ) -> Result<T, AdmissionError> {
        self.check(budget)?;
        let domain = self.owner.context();
        let mut cas = domain.engine()?;
        self.endpoints(&mut cas, budget, action)
    }

    /// Build ordered sums after the caller validates both physical origins.
    pub(crate) fn endpoints<T>(
        &self,
        cas: &mut Cas,
        budget: &mut Budget,
        action: impl FnOnce(&mut Cas, &Question<'_>, &mut Budget) -> Result<T, AdmissionError>,
    ) -> Result<T, AdmissionError> {
        let domain = self.owner.context();
        let expressions = self.declaration.requested();
        let count = (expressions.len() - 4) / 5;
        budget.with_retained_payload(
            (count as u64).saturating_mul(size_of::<Mode>() as u64),
            AT,
            |budget| {
                let mut modes = Vec::new();
                modes
                    .try_reserve_exact(count)
                    .map_err(|_| AdmissionError::ResourceLimit)?;
                let header = cas.expression_header(&expressions[0].coordinates, budget)?;
                let mut term = |operator, args: &[&Handle]| {
                    let draft = Draft::Expression(ExpressionDraft {
                        header: Reference::Existing(header.clone()),
                        space: None,
                        operator,
                        sort: REAL,
                        scope: Vec::new(),
                        binding: None,
                        operands: args
                            .iter()
                            .map(|h| Reference::Existing((*h).clone()))
                            .collect(),
                    });
                    cas.admit(&[draft], budget)?.pop().ok_or(BAD)
                };
                let time = &expressions[0].coordinates;
                let epoch = &expressions[1].coordinates;
                let offset = &expressions[2].coordinates;
                let delta = term(Operator::Sub, &[time, epoch])?;
                let mut source = offset.clone();
                let mut target = term(Operator::Rational(Rational::zero()), &[])?;
                for block in expressions[4..].as_chunks::<5>().0 {
                    let rate = &block[0].coordinates;
                    let phase = term(Operator::Mul, &[rate, &delta])?;
                    let cosine = term(Operator::Cosine, &[&phase])?;
                    let sine = term(Operator::Sine, &[&phase])?;
                    for (sum, start) in [(&mut source, 1), (&mut target, 3)] {
                        for (index, trig) in [(start, &cosine), (start + 1, &sine)] {
                            let product = term(Operator::Mul, &[&block[index].coordinates, trig])?;
                            *sum = term(Operator::Add, &[sum, &product])?;
                        }
                    }
                    modes.push(Mode {
                        rate: rate.clone(),
                        cosine: block[1].coordinates.clone(),
                        sine: block[2].coordinates.clone(),
                    });
                }
                let q = Question {
                    context: &domain.semantic,
                    time,
                    epoch,
                    offset,
                    level: &expressions[3].coordinates,
                    modes: &modes,
                    source: &source,
                    target: &target,
                    order: self.order,
                };
                action(cas, &q, budget)
            },
        )
    }

    /// Require independent physical authority even for a zero coefficient.
    pub(crate) fn check(&self, budget: &mut Budget) -> Result<(), AdmissionError> {
        budget.work(1, AT)?;
        let requested = self.declaration.requested();
        for count in [requested.len(), self.bindings.len()] {
            budget.check(BudgetKind::MatrixEntries, count as u64, AT)?;
        }
        if requested.len() < 4
            || !(requested.len() - 4).is_multiple_of(5)
            || self.schedules.len() != requested.len()
        {
            return Err(BAD);
        }
        self.token
            .check_originals(self.declaration, self.bindings, budget)?;
        budget.work(3, AT)?;
        let [.., source, target] = self.declaration.positions() else {
            return Err(BAD);
        };
        let (level, result) = derivative(source.role(), self.order)?;
        if source.instance != target.instance
            || source.sample != target.sample
            || source.query != target.query
            || source.descriptor() != &source.role().descriptor()?
            || target.role() != result
            || target.descriptor() != &result.descriptor()?
        {
            return Err(BAD);
        }
        let cas = self.owner.cas()?;
        for (i, (checked, nodes)) in requested.iter().zip(self.schedules).enumerate() {
            budget.work(4, AT)?;
            budget.check(BudgetKind::MatrixEntries, nodes.len() as u64, AT)?;
            if nodes.is_empty()
                || self.owner.validate_checked(checked).is_err()
                || checked.descriptor().role() != Role::Difference
                || checked.output_conversion().is_some()
                || checked.coordinates != checked.original().syntax
            {
                return Err(BAD);
            }
            let leaf = match i {
                0 | 1 => Some(Tag::Time),
                3 => Some(level),
                n if n >= 4 && (n - 4) % 5 == 0 => Some(Tag::AngularFrequency),
                _ => None,
            };
            if let Some(role) = leaf {
                let [Node::Leaf(index)] = nodes else {
                    return Err(BAD);
                };
                let position = self.position(*index)?;
                if position.role() != role
                    || (i == 0
                        && (position.sample != source.sample || position.query != source.query))
                {
                    return Err(BAD);
                }
            } else {
                let expected = if i >= 4 && (i - 4) % 5 >= 3 {
                    target
                } else {
                    source
                };
                if checked.descriptor() != expected.descriptor() {
                    return Err(BAD);
                }
            }
            budget.with_retained_payload(nodes.len() as u64, AT, |budget| {
                let mut seen = Vec::new();
                seen.try_reserve_exact(nodes.len())
                    .map_err(|_| AdmissionError::ResourceLimit)?;
                seen.resize(nodes.len(), false);
                let mut replay = Traversal {
                    request: self,
                    cas: &cas,
                    budget,
                    nodes,
                    seen,
                    instance: source.instance,
                };
                replay.visit(&checked.original().syntax, nodes.len() - 1, 1)?;
                if replay.seen.contains(&false) {
                    return Err(BAD);
                }
                Ok::<(), AdmissionError>(())
            })?;
        }
        Ok(())
    }

    /// Resolve a checked binding occurrence to its actual physical position.
    pub(crate) fn position(
        &self,
        index: usize,
    ) -> Result<&crate::LcWaveformPosition, AdmissionError> {
        let row = self.bindings.get(index).ok_or(BAD)?;
        let occurrence = self
            .declaration
            .occurrences()
            .get(row.occurrence)
            .ok_or(BAD)?;
        let pos = self
            .declaration
            .positions()
            .get(occurrence.position)
            .ok_or(BAD)?;
        if pos.source() != Some(occurrence.source) {
            return Err(BAD);
        }
        Ok(pos)
    }
}

/// One closed schedule, discarding scratch between expressions.
struct Traversal<'a> {
    /// Local physical authority.
    request: &'a SinusoidRequest<'a>,
    /// Original graph.
    cas: &'a Cas,
    /// Charged visits.
    budget: &'a mut Budget,
    /// Ordered children.
    nodes: &'a [Node],
    /// Reachability.
    seen: Vec<bool>,
    /// Physical instance.
    instance: usize,
}

impl Traversal<'_> {
    /// Check original operator order and every coherent coordinate.
    fn visit(&mut self, source: &Handle, index: usize, depth: u64) -> Result<(), AdmissionError> {
        self.budget.check(BudgetKind::Depth, depth, AT)?;
        self.budget.work(4, AT)?;
        let node = self.nodes.get(index).ok_or(AdmissionError::ValueMismatch)?;
        if self.seen[index] && !matches!(node, Node::Leaf(_)) {
            return Err(AdmissionError::ValueMismatch);
        }
        self.seen[index] = true;
        let (operator, sort) = self.cas.expression(source, self.budget)?;
        if *sort != Sort::Value(AtomicSort::Scalar(Field::Real)) {
            return Err(AdmissionError::UnsupportedRecipe);
        }
        match (operator, node) {
            (Operator::Free(name), Node::Leaf(leaf_index)) => {
                let row = self.request.bindings.get(*leaf_index).ok_or(BAD)?;
                let position = self.request.position(*leaf_index)?;
                let owner = self.request.owner;
                self.budget.work(name.len() as u64, AT)?;
                let declaration = owner.declarations().get(name).ok_or(BAD)?;
                let expected = position.role().descriptor()?;
                if !matches!(declaration, crate::Declaration::Input { .. })
                    || declaration.descriptor() != Some(&expected)
                    || position.instance != self.instance
                    || position.descriptor() != &expected
                    || row.original_key.as_deref() != Some(name.as_str())
                    || row.snapshot.as_ref() != Some(owner.id())
                    || row.conversion != expected.conversion_to(&expected)?
                {
                    return Err(BAD);
                }
            }
            (Operator::Rational(value), Node::Rational(expected)) => {
                self.budget.work(
                    crate::numerical_input::component_bytes(value)
                        .ok_or(AdmissionError::ResourceLimit)?,
                    AT,
                )?;
                if value != expected {
                    return Err(BAD);
                }
            }
            (Operator::Neg, Node::Neg(child)) => {
                let operands = self.cas.operands(source, self.budget)?;
                let operand = operands.first().ok_or(AdmissionError::ValueMismatch)?;
                if operands.len() != 1 || *child >= index {
                    return Err(AdmissionError::ValueMismatch);
                }
                self.visit(operand, *child, depth + 1)?;
            }
            (Operator::Add, Node::Add(left, right)) | (Operator::Mul, Node::Mul(left, right)) => {
                let operands = self.cas.operands(source, self.budget)?;
                if operands.len() != 2 || *left >= index || *right >= index {
                    return Err(AdmissionError::ValueMismatch);
                }
                self.visit(&operands[0], *left, depth + 1)?;
                self.visit(&operands[1], *right, depth + 1)?;
            }
            _ => return Err(AdmissionError::UnsupportedRecipe),
        }
        Ok(())
    }
}
