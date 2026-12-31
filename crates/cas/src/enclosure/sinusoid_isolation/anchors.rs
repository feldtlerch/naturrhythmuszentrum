// SPDX-License-Identifier: AGPL-3.0-only
//! Native point proofs for the two fixed unit cosine modes.
use super::{Budget, Cas, Face, Fault, Handle, Operator, Question, Rational, checker, invalid};
use crate::domain_model::ContextDraft;
use crate::graph::{AssumptionDraft, Draft, Reference};
use crate::proof_model::{
    ApplicationDraft, Certificate, ConstructorLaw, DomainContract, Statement,
};
use crate::rule::Primitive;

/// Original store and independent ordinary proof frame.
struct Steps<'a> {
    /// Checked syntax.
    cas: &'a mut Cas,
    /// Parent root without assumptions.
    root: Handle,
    /// Original real domain.
    region: Handle,
    /// Fixture ledger.
    budget: &'a mut Budget,
}

impl Steps<'_> {
    /// Check every proposed inference with the same kernel as witness import.
    fn apply(
        &mut self,
        context: &Handle,
        rule: Primitive,
        conclusion: Statement,
        premises: &[Handle],
        certificate: Certificate,
    ) -> Result<Handle, Fault> {
        let mut earlier = Vec::new();
        for proof in premises {
            earlier.push(crate::proof_view::application(
                self.cas,
                self.cas.checked(proof, self.budget)?,
                self.budget,
            )?);
        }
        let mut draft = ApplicationDraft {
            context: context.clone(),
            rule,
            conclusion,
            premises: (0..premises.len())
                .map(|n| u32::try_from(n).map_err(|_| invalid()))
                .collect::<Result<Vec<_>, _>>()?,
            substitutions: Vec::new(),
            certificate,
        };
        if rule == Primitive::RegionDecide {
            draft.certificate = Certificate::Region(crate::region_check::evidence(
                self.cas,
                &draft.conclusion,
                self.budget,
            )?);
        }
        let mut checked =
            crate::scoped_check::check_application(self.cas, &draft, &earlier, self.budget)?;
        checked.premises = premises.iter().map(Handle::logical_id).collect();
        self.cas.publish_scoped(checked, self.budget)
    }

    /// Retain the definedness contract at each step.
    fn equal(
        &mut self,
        context: &Handle,
        rule: Primitive,
        pair: [&Handle; 2],
        premises: &[Handle],
        certificate: Certificate,
    ) -> Result<Handle, Fault> {
        let region = self.cas.admissible_region(context, self.budget)?;
        self.apply(
            context,
            rule,
            Statement::Equality {
                left: pair[0].clone(),
                right: pair[1].clone(),
                domain: region,
                domain_contract: DomainContract::DefinedAndEqual,
            },
            premises,
            certificate,
        )
    }

    /// Rebuild the half-pi witness for the actual substituted phase.
    fn circular(
        &mut self,
        context: &Handle,
        function: &Handle,
        k: i64,
    ) -> Result<(Handle, Handle), Fault> {
        let u = crate::trig::defined::operand(self.cas, function, self.budget)?;
        let frame = context.clone();
        let domain = self.cas.admissible_region(&frame, self.budget)?;
        let guard = self.cas.defined_total(&u, context, self.budget)?;
        let scalar = Rational::from_ratio(k, 2, self.budget)?;
        let pi = self.node(&u, Operator::Constant(super::Constant::Pi), &[])?;
        let multiplier = self.node(&u, Operator::Rational(scalar), &[])?;
        let right = self.node(&u, Operator::Mul, &[pi, multiplier])?;
        let proof = self.equal(
            context,
            Primitive::RationalIdentity,
            [&u, &right],
            &[],
            Certificate::None,
        )?;
        let k = Box::new(Rational::from_ratio(k, 1, self.budget)?);
        let half = self.apply(
            context,
            Primitive::HalfPiWitness,
            Statement::HalfPiWitness {
                u: u.clone(),
                k: k.clone(),
                context: context.clone(),
                domain: domain.clone(),
            },
            &[guard.proof, proof],
            Certificate::HalfPiWitness {
                u,
                k,
                context: frame,
                domain,
                defined: 0,
                equality: 1,
            },
        )?;
        let checked = self
            .cas
            .trig_special_value(function, &[half], self.budget)?
            .ok_or_else(invalid)?;
        let Statement::Equality { right, .. } = &checked.judgment().statement else {
            return Err(invalid());
        };
        Ok((right.clone(), checked.proof))
    }

    /// Construct a closed scalar using the original syntax owner.
    fn node(&mut self, model: &Handle, op: Operator, args: &[Handle]) -> Result<Handle, Fault> {
        let ids = args.iter().map(Handle::logical_id).collect::<Vec<_>>();
        let term = crate::producer::term(self.cas, model.logical_id(), op, &ids, self.budget)?;
        Ok(self.cas.handle(term))
    }

    /// Gather circular occurrences left to right with exact operand paths.
    fn sites(&mut self, source: &Handle) -> Result<Vec<(Handle, Vec<u32>)>, Fault> {
        let mut stack = vec![(source.clone(), Vec::new())];
        let mut functions = Vec::new();
        while let Some((head, path)) = stack.pop() {
            let item = self
                .cas
                .state
                .expression(self.cas.checked(&head, self.budget)?, self.budget)?;
            if matches!(item.operator, Operator::Sine | Operator::Cosine) {
                functions.push((head, path));
            } else {
                for (i, operand) in item.operands.iter().enumerate().rev() {
                    let mut next = path.clone();
                    next.push(u32::try_from(i).map_err(|_| invalid())?);
                    stack.push((self.cas.handle(*operand), next));
                }
            }
        }
        Ok(functions)
    }

    /// Rebuild one path, leaving every sibling structurally intact.
    fn replace(&mut self, input: &Handle, path: &[u32], next: Handle) -> Result<Handle, Fault> {
        let mut parents = Vec::new();
        let mut cursor = input.clone();
        for part in path {
            let item = self
                .cas
                .state
                .expression(self.cas.checked(&cursor, self.budget)?, self.budget)?;
            let args = item
                .operands
                .iter()
                .map(|id| self.cas.handle(*id))
                .collect::<Vec<_>>();
            let index = usize::try_from(*part).map_err(|_| invalid())?;
            cursor = args.get(index).ok_or_else(invalid)?.clone();
            parents.push((item.operator.clone(), args, index));
        }
        let mut current = next;
        for (op, mut args, index) in parents.into_iter().rev() {
            args[index] = current;
            current = self.node(input, op, &args)?;
        }
        Ok(current)
    }

    /// Transfer the four signed special values into the exact folded source.
    fn evaluate(
        &mut self,
        frame: &Handle,
        endpoints: [&Handle; 2],
        multiplier: i64,
    ) -> Result<Handle, Fault> {
        let [left, zero] = endpoints;
        let mut current = left.clone();
        let mut prefix = None;
        let sites = self.sites(left)?;
        if sites.len() != 4 {
            return Err(invalid());
        }
        for ((fun, path), rate) in sites.into_iter().zip([1, 1, 2, 2]) {
            let (literal, proof) = self.circular(frame, &fun, rate * multiplier)?;
            let next = self.replace(&current, &path, literal)?;
            let step = self.equal(
                frame,
                Primitive::Congruence,
                [&current, &next],
                &[proof],
                Certificate::Congruence(path),
            )?;
            prefix = Some(if let Some(prev) = prefix {
                self.equal(
                    frame,
                    Primitive::Transitivity,
                    [left, &next],
                    &[prev, step],
                    Certificate::None,
                )?
            } else {
                step
            });
            current = next;
        }
        let ring = self.equal(
            frame,
            Primitive::RationalIdentity,
            [&current, zero],
            &[],
            Certificate::None,
        )?;
        self.equal(
            frame,
            Primitive::Transitivity,
            [left, zero],
            &[prefix.ok_or_else(invalid)?, ring],
            Certificate::None,
        )
    }

    /// Open a proof frame, retaining the original region.
    fn frame(&mut self, hypotheses: Vec<AssumptionDraft>) -> Result<Handle, Fault> {
        self.cas
            .admit(
                &[Draft::Context(ContextDraft::Local {
                    parent: Reference::Existing(self.root.clone()),
                    region: Reference::Existing(self.region.clone()),
                    hypotheses,
                })],
                self.budget,
            )?
            .pop()
            .ok_or_else(invalid)
    }

    /// Each condition used in the equality has a separate checked native guard.
    fn guards(&mut self, left: &Handle) -> Result<(Handle, Vec<(Handle, Handle)>), Fault> {
        let mut facts = Vec::new();
        let mut hypotheses = Vec::new();
        for (n, (function, _)) in self.sites(left)?.into_iter().enumerate() {
            let arg = crate::trig::defined::operand(self.cas, &function, self.budget)?;
            let guard = self.cas.defined_total(&arg, &self.root, self.budget)?;
            let fact = self
                .cas
                .trig_defined(&function, &guard.proof, self.budget)?;
            let predicate = crate::trig::defined::predicate(self.cas, &function, self.budget)?;
            hypotheses.push(AssumptionDraft {
                key: format!("anchor-{n}"),
                condition: Reference::Existing(predicate.clone()),
            });
            facts.push((predicate, fact.proof));
        }
        Ok((self.frame(hypotheses)?, facts))
    }

    /// Close all original guards and recover the original domain before export.
    fn finish(&mut self, statement: Statement, multiplier: i64) -> Result<Vec<u8>, Fault> {
        let Statement::Equality { left, right, .. } = &statement else {
            return Err(invalid());
        };
        let parent = self.root.clone();
        let (local, facts) = self.guards(left)?;
        let proof = self.evaluate(&local, [left, right], multiplier)?;
        let region = self.cas.admissible_region(&local, self.budget)?;
        let empty = self.frame(Vec::new())?;
        let constructor = self.apply(
            &parent,
            Primitive::RegionConstruct,
            Statement::Constructor {
                region: region.clone(),
                law: ConstructorLaw::Membership,
            },
            &[],
            Certificate::None,
        )?;
        let restriction = self.apply(
            &parent,
            Primitive::RegionConstruct,
            Statement::Subset {
                subset: region.clone(),
                superset: self.region.clone(),
            },
            &[],
            Certificate::None,
        )?;
        let mut premises = vec![proof, constructor.clone()];
        for (predicate, evidence) in facts {
            let fact = Statement::PredicateFact {
                region: region.clone(),
                predicate,
            };
            let restricted = self.apply(
                &empty,
                Primitive::ContextWeaken,
                fact.clone(),
                &[evidence, restriction.clone()],
                Certificate::None,
            )?;
            premises.push(self.apply(
                &parent,
                Primitive::ContextClose,
                fact,
                &[restricted, constructor.clone()],
                Certificate::Close {
                    frame: empty.clone(),
                },
            )?);
        }
        let closed = self.apply(
            &parent,
            Primitive::ContextClose,
            Statement::Equality {
                left: left.clone(),
                right: right.clone(),
                domain: region.clone(),
                domain_contract: DomainContract::DefinedAndEqual,
            },
            &premises,
            Certificate::Close { frame: local },
        )?;
        let back = self.apply(
            &parent,
            Primitive::RegionDecide,
            Statement::Subset {
                subset: self.region.clone(),
                superset: region,
            },
            &[],
            Certificate::None,
        )?;
        let done = self.apply(
            &parent,
            Primitive::ContextWeaken,
            statement,
            &[closed, back],
            Certificate::None,
        )?;
        let witness = self.cas.seal_scoped(&done, self.budget)?;
        self.cas.export_witness(&witness, self.budget)
    }
}

/// Generate a portable equality proof only for a named exact fixture anchor.
pub(super) fn prove(
    cas: &mut Cas,
    q: &Question<'_>,
    face: &Face,
    order: u8,
    multiplier: i64,
    b: &mut Budget,
) -> Result<Vec<u8>, Fault> {
    let claim = checker::anchor_statement(cas, q, face, order, b)?;
    let region = cas.admissible_region(q.first.context, b)?;
    let mut steps = Steps {
        cas,
        root: q.first.context.clone(),
        region,
        budget: b,
    };
    steps.finish(claim.statement, multiplier)
}
