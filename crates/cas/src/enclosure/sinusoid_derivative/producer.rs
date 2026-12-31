// SPDX-License-Identifier: AGPL-3.0-only
//! Structural equality plans for products with non-polynomial factors.
use super::checker::{Frame, Link, coefficients};
use super::{AT, Budget, Cas, Fault, Operator, Question};
use crate::calculus::Deriver;
use crate::graph::LogicalId as Id;
use crate::producer::{Plan, step, term};
use crate::rule::Primitive;
use crate::scalar_model::Relation;

/// Both endpoints of an untrusted equality and its position in the plan.
#[derive(Clone, Copy)]
pub(super) struct Equality(pub(super) Id, pub(super) Id, pub(super) u32);

/// Build proposals only. The kernel checks all endpoints, paths and guards.
pub(super) struct Builder<'a> {
    /// Store owning the expression endpoints.
    pub(super) cas: &'a mut Cas,
    /// Cumulative construction allowance.
    pub(super) budget: &'a mut Budget,
    /// Unverified proposals shared with the derivative traversal.
    pub(super) plan: &'a mut Plan,
    /// Literal zero in the original scalar context.
    pub(super) zero: Id,
}

impl Builder<'_> {
    /// Construct an ordered binary term.
    fn binary(&mut self, op: Operator, a: Id, b: Id) -> Result<Id, Fault> {
        term(self.cas, a, op, &[a, b], self.budget)
    }

    /// Cite the supplied premises for a field identity.
    pub(super) fn eq(
        &mut self,
        rule: Primitive,
        left: Id,
        rhs: Id,
        premises: Vec<u32>,
    ) -> Result<Equality, Fault> {
        let draft = step(self.cas, rule, Relation::EqualOnDomain, left, rhs, premises);
        Ok(Equality(left, rhs, self.plan.push(draft, self.budget)?))
    }

    /// Reverse one checked direction.
    fn reverse(&mut self, Equality(left, rhs, p): Equality) -> Result<Equality, Fault> {
        self.eq(Primitive::Symmetry, rhs, left, vec![p])
    }

    /// Compose proposals at the same intermediate term.
    fn join(
        &mut self,
        Equality(start, middle, first): Equality,
        Equality(next, end, second): Equality,
    ) -> Result<Equality, Fault> {
        if middle != next {
            return Err(super::invalid());
        }
        self.eq(Primitive::Transitivity, start, end, vec![first, second])
    }

    /// Change one operand while retaining its sibling.
    fn lift(
        &mut self,
        op: Operator,
        sibling: Id,
        right: bool,
        Equality(left, rhs, p): Equality,
    ) -> Result<Equality, Fault> {
        let args = |v| if right { [sibling, v] } else { [v, sibling] };
        let a = term(self.cas, left, op.clone(), &args(left), self.budget)?;
        let b = term(self.cas, left, op, &args(rhs), self.budget)?;
        let mut draft = step(
            self.cas,
            Primitive::Congruence,
            Relation::EqualOnDomain,
            a,
            b,
            vec![p],
        );
        draft.path.push(u32::from(right));
        Ok(Equality(a, b, self.plan.push(draft, self.budget)?))
    }

    /// Combine two replacements in source order.
    pub(super) fn sum(&mut self, first: Equality, second: Equality) -> Result<Equality, Fault> {
        let left = self.lift(Operator::Add, second.0, false, first)?;
        let right = self.lift(Operator::Add, first.1, true, second)?;
        self.join(left, right)
    }

    /// Swap an ordered pair.
    fn swap(&mut self, a: Id, b: Id, product: bool) -> Result<Equality, Fault> {
        let (op, rule) = if product {
            (Operator::Mul, Primitive::MulCommute)
        } else {
            (Operator::Add, Primitive::AddCommute)
        };
        let left = self.binary(op.clone(), a, b)?;
        let rhs = self.binary(op, b, a)?;
        self.eq(rule, left, rhs, vec![])
    }

    /// Reassociate three terms to the right.
    fn associate(&mut self, a: Id, b: Id, c: Id, product: bool) -> Result<Equality, Fault> {
        let (op, rule) = if product {
            (Operator::Mul, Primitive::MulAssociate)
        } else {
            (Operator::Add, Primitive::AddAssociate)
        };
        let ab = self.binary(op.clone(), a, b)?;
        let bc = self.binary(op.clone(), b, c)?;
        let left = self.binary(op.clone(), ab, c)?;
        let rhs = self.binary(op, a, bc)?;
        self.eq(rule, left, rhs, vec![])
    }

    /// Uniqueness of the additive inverse by reassociation and cancellation.
    fn unique_inverse(
        &mut self,
        common: Id,
        left: Equality,
        right: Equality,
    ) -> Result<Equality, Fault> {
        let [_, rhs] = self.pair(left.0)?;
        let [_, z] = self.pair(right.0)?;
        let yz = self.binary(Operator::Add, rhs, self.zero)?;
        let start = self.eq(Primitive::AddZero, yz, rhs, vec![])?;
        let start = self.reverse(start)?;
        let expand = self.reverse(right)?;
        let expand = self.lift(Operator::Add, rhs, true, expand)?;
        let mut chain = self.join(start, expand)?;
        let assoc = self.associate(rhs, common, z, false)?;
        let assoc = self.reverse(assoc)?;
        chain = self.join(chain, assoc)?;
        let swap = self.swap(rhs, common, false)?;
        let swap = self.lift(Operator::Add, z, false, swap)?;
        chain = self.join(chain, swap)?;
        let collapse = self.lift(Operator::Add, z, false, left)?;
        chain = self.join(chain, collapse)?;
        let swap = self.swap(self.zero, z, false)?;
        chain = self.join(chain, swap)?;
        let end = self.eq(Primitive::AddZero, chain.1, z, vec![])?;
        self.join(chain, end)
    }

    /// Read a binary endpoint without recursive expansion.
    fn pair(&mut self, id: Id) -> Result<[Id; 2], Fault> {
        self.cas
            .state
            .expression(id, self.budget)?
            .operands
            .as_slice()
            .try_into()
            .map_err(|_| super::invalid())
    }

    /// Distribute over an inverse pair and annihilate the resulting zero.
    fn inverse(&mut self, left: Id, rhs: Id) -> Result<Equality, Fault> {
        let neg = term(self.cas, rhs, Operator::Neg, &[rhs], self.budget)?;
        let sum = self.binary(Operator::Add, rhs, neg)?;
        let cancel = self.eq(Primitive::AddInverse, sum, self.zero, vec![])?;
        let collapse = self.lift(Operator::Mul, left, true, cancel)?;
        let xy = self.binary(Operator::Mul, left, rhs)?;
        let xn = self.binary(Operator::Mul, left, neg)?;
        let expanded = self.binary(Operator::Add, xy, xn)?;
        let distribute = self.eq(Primitive::Distribute, collapse.0, expanded, vec![])?;
        let start = self.reverse(distribute)?;
        let product = self.join(start, collapse)?;
        let end = self.eq(Primitive::MulZero, product.1, self.zero, vec![])?;
        self.join(product, end)
    }

    /// Move the cosine derivative sign from the sine factor to its coefficient.
    fn sign(&mut self, left: Id, rhs: Id) -> Result<Equality, Fault> {
        let first = self.inverse(left, rhs)?;
        let right = self.inverse(rhs, left)?;
        let [_, yn] = self.pair(right.0)?;
        let [_, nx] = self.pair(yn)?;
        let swap = self.swap(left, rhs, true)?;
        let xy = swap.0;
        let swap = self.lift(Operator::Add, yn, false, swap)?;
        let swap_back = self.swap(nx, rhs, true)?;
        let swap_back = self.lift(Operator::Add, xy, true, swap_back)?;
        let reverse = self.join(swap_back, swap)?;
        let right = self.join(reverse, right)?;
        self.unique_inverse(xy, first, right)
    }

    /// Reduce the raw derivative of k*T by certified zero and phase derivatives.
    pub(super) fn product(
        &mut self,
        raw: Id,
        k: Id,
        a: Id,
        negative: bool,
    ) -> Result<Equality, Fault> {
        let [first, second] = self.pair(raw)?;
        let [_, trig] = self.pair(first)?;
        let [_, chain] = self.pair(second)?;
        let [factor, rate] = self.pair(chain)?;
        let swap = self.swap(self.zero, trig, true)?;
        let vanish = self.eq(Primitive::MulZero, swap.1, self.zero, vec![])?;
        let vanish = self.join(swap, vanish)?;
        let mut proof = self.lift(Operator::Add, second, false, vanish)?;
        let swap = self.swap(self.zero, second, false)?;
        proof = self.join(proof, swap)?;
        let reduce = self.eq(Primitive::AddZero, proof.1, second, vec![])?;
        proof = self.join(proof, reduce)?;
        if rate != a {
            let identity = self.eq(Primitive::RationalIdentity, rate, a, vec![])?;
            let inner = self.lift(Operator::Mul, factor, true, identity)?;
            let outer = self.lift(Operator::Mul, k, true, inner)?;
            proof = self.join(proof, outer)?;
        }
        let swap = self.swap(factor, a, true)?;
        let inner = self.lift(Operator::Mul, k, true, swap)?;
        proof = self.join(proof, inner)?;
        let assoc = self.associate(k, a, factor, true)?;
        let assoc = self.reverse(assoc)?;
        proof = self.join(proof, assoc)?;
        let swap = self.swap(k, a, true)?;
        let coefficient = swap.1;
        let outer = self.lift(Operator::Mul, factor, false, swap)?;
        proof = self.join(proof, outer)?;
        if negative {
            let [sine] = self.cas.state.expression(factor, self.budget)?.operands[..] else {
                return Err(super::invalid());
            };
            let sign = self.sign(coefficient, sine)?;
            proof = self.join(proof, sign)?;
        }
        Ok(proof)
    }

    /// Exchange the final two summands while preserving the ordered prefix.
    pub(super) fn reorder(
        &mut self,
        prefix: Equality,
        cosine: Equality,
        sine: Equality,
    ) -> Result<Equality, Fault> {
        let prefix = self.sum(prefix, cosine)?;
        let proof = self.sum(prefix, sine)?;
        let [base, _] = self.pair(prefix.1)?;
        let assoc = self.associate(base, cosine.1, sine.1, false)?;
        let proof = self.join(proof, assoc)?;
        let swap = self.swap(cosine.1, sine.1, false)?;
        let swap = self.lift(Operator::Add, base, true, swap)?;
        let proof = self.join(proof, swap)?;
        let assoc = self.associate(base, sine.1, cosine.1, false)?;
        let assoc = self.reverse(assoc)?;
        self.join(proof, assoc)
    }
}

impl Frame<'_> {
    /// Extend the chain proof with a structural equality of the ordered sums.
    pub(super) fn transport(
        &self,
        cas: &mut Cas,
        question: &Question<'_>,
        link: Link,
        pass: u8,
        budget: &mut Budget,
    ) -> Result<(Deriver, u32), Fault> {
        let mut deriver = Deriver::default();
        let (raw, proof) = deriver.derive(cas, self.context, link.source, self.variable, budget)?;
        let mut sum = {
            let mut builder = Builder {
                cas,
                budget,
                plan: &mut deriver.plan,
                zero: self.zero,
            };
            builder.eq(Primitive::Reflexivity, self.zero, self.zero, vec![])?
        };
        for mode in question.modes {
            budget.work(4, AT)?;
            let a = mode.rate.logical_id();
            let (c, s) = coefficients(cas, mode, pass, budget)?;
            let phase = term(cas, a, Operator::Mul, &[a, self.delta], budget)?;
            let cos = term(cas, a, Operator::Cosine, &[phase], budget)?;
            let sin = term(cas, a, Operator::Sine, &[phase], budget)?;
            let mut product = |k, t, negative| {
                let input = term(cas, k, Operator::Mul, &[k, t], budget)?;
                let (raw, _) = deriver.derive(cas, self.context, input, self.variable, budget)?;
                let mut local = Builder {
                    cas,
                    budget,
                    plan: &mut deriver.plan,
                    zero: self.zero,
                };
                local.product(raw, k, a, negative)
            };
            let first = product(c, cos, true)?;
            let second = product(s, sin, false)?;
            let mut builder = Builder {
                cas,
                budget,
                plan: &mut deriver.plan,
                zero: self.zero,
            };
            sum = builder.reorder(sum, first, second)?;
        }
        if sum.0 != raw || sum.1 != link.target {
            return Err(super::invalid());
        }
        let draft = step(
            cas,
            Primitive::DerivativeTransport,
            Relation::Derivative {
                variable: self.variable.to_owned(),
            },
            link.source,
            link.target,
            vec![proof, sum.2],
        );
        let root = deriver.plan.push(draft, budget)?;
        Ok((deriver, root))
    }
}
