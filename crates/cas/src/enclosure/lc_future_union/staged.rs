// SPDX-License-Identifier: AGPL-3.0-only
//! Transaction-local Cartesian selector cover construction.

use super::{AT, cover, service::ExpectedUnionRequest};
use crate::budget::{Budget, BudgetKind};
use crate::domain_model::{AmbientDomain, RegionDraft, RegionExpr};
use crate::graph::{Draft, Reference};
use crate::proof_model::{ApplicationDraft, Certificate, Statement, VerifiedWitness};
use crate::region_check::SelectorPartition;
use crate::rule::Primitive;
use crate::{Cas, Fault, Handle, InvalidCode, Rational};

/// One ordered Integer selector and its already admitted predicates.
#[derive(Clone, Debug)]
pub struct StagedSelectorLevel {
    /// Original Integer coordinate.
    pub selector: Handle,
    /// Inclusive lower turn.
    pub lower: Rational,
    /// Inclusive upper turn.
    pub upper: Rational,
    /// `IntegerRange` predicate guarding the complete root.
    pub range: Handle,
    /// Consecutive equality predicates from lower through upper.
    pub equalities: Vec<Handle>,
}

/// A Cartesian cover whose regions and witnesses are admitted atomically.
#[derive(Clone, Debug)]
pub struct StagedSelectorTree {
    /// Common original header for region drafts.
    pub header: Handle,
    /// Ambient ancestor of every root selector range.
    pub base: Handle,
    /// Ordered selector levels, outermost first.
    pub levels: Vec<StagedSelectorLevel>,
}

/// Retained scratch required until the union construction finishes.
pub(super) struct GeneratedCover {
    /// Parent-before-child cover nodes.
    pub(super) nodes: Vec<cover::Node>,
    /// Range, cover, and subset authorities in edge order.
    pub(super) authorities: Vec<VerifiedWitness>,
    /// Leaf-major selector facts.
    pub(super) facts: Vec<VerifiedWitness>,
    /// Portable and inline bytes retained by generated witnesses.
    pub(super) held: u64,
}

/// Number of complete parent and leaf nodes in this product.
pub(super) fn node_count(tree: &StagedSelectorTree) -> u64 {
    let mut width = 1_u64;
    let mut nodes = 1_u64;
    for level in &tree.levels {
        width = width.saturating_mul(level.equalities.len() as u64);
        nodes = nodes.saturating_add(width);
    }
    nodes
}

/// Concrete scratch ceiling for all simultaneously retained tree records.
pub(super) fn storage_bound(tree: &StagedSelectorTree, expected: &ExpectedUnionRequest) -> u64 {
    let nodes = node_count(tree);
    let copied_handles = (expected.question.variables.len() as u64)
        .saturating_add(expected.question.constraints.len() as u64)
        .saturating_mul(std::mem::size_of::<Handle>() as u64)
        .saturating_mul(nodes);
    nodes.saturating_mul(4096).saturating_add(copied_handles)
}

/// Inline and portable bytes held by one generated witness.
pub(super) fn held_bytes(witness: &VerifiedWitness) -> Result<u64, Fault> {
    (witness.exported_byte_len() as u64)
        .checked_add(std::mem::size_of::<VerifiedWitness>() as u64)
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))
}

/// Return the staged cover refusal.
const fn invalid() -> Fault {
    Fault::invalid(InvalidCode::UnsupportedCertificate, AT)
}

/// Check one local range, cover, subset, or leaf fact.
fn prove(
    cas: &mut Cas,
    context: &Handle,
    statement: Statement,
    certificate: Certificate,
    held: &mut u64,
    budget: &mut Budget,
) -> Result<VerifiedWitness, Fault> {
    let witness = budget.with_retained_payload(*held, AT, |budget| {
        cas.check_proof(
            context,
            &[ApplicationDraft {
                rule: if matches!(&statement, Statement::Subset { .. }) {
                    Primitive::RegionConstruct
                } else {
                    Primitive::RegionDecide
                },
                context: context.clone(),
                conclusion: statement,
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate,
            }],
            budget,
        )
    })?;
    *held = held
        .checked_add(held_bytes(&witness)?)
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
    budget.check(BudgetKind::StagedPayloadBytes, *held, AT)?;
    Ok(witness)
}

/// Admit one equality-guarded region.
fn region(
    cas: &mut Cas,
    header: &Handle,
    base: &Handle,
    guard: &Handle,
    budget: &mut Budget,
) -> Result<Handle, Fault> {
    Ok(cas
        .admit(
            &[Draft::Region(RegionDraft {
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::GuardTrue {
                    base: Reference::Existing(base.clone()),
                    predicate: Reference::Existing(guard.clone()),
                },
            })],
            budget,
        )?
        .remove(0))
}

/// Close one reached future leaf with every ancestor selector fact.
#[expect(
    clippy::too_many_arguments,
    reason = "leaf state and caller ledger are distinct"
)]
fn visit_leaf(
    cas: &mut Cas,
    expected: &ExpectedUnionRequest,
    tree: &StagedSelectorTree,
    domain: &Handle,
    path: &[(SelectorPartition, Handle)],
    generated: &mut GeneratedCover,
    index: u32,
    budget: &mut Budget,
) -> Result<(), Fault> {
    let leaf = generated.facts.len() / tree.levels.len();
    if leaf >= expected.children.len() {
        return Err(invalid());
    }
    generated.nodes[index as usize].form = cover::Form::Future {
        child: u32::try_from(leaf).map_err(|_| invalid())?,
    };
    for (partition, equality) in path {
        generated.facts.push(prove(
            cas,
            &expected.question.context,
            Statement::PredicateFact {
                region: domain.clone(),
                predicate: equality.clone(),
            },
            Certificate::SelectorPartition(Box::new(partition.clone())),
            &mut generated.held,
            budget,
        )?);
    }
    Ok(())
}

/// Add one parent-before-child selector node and its authorities.
#[expect(
    clippy::too_many_arguments,
    reason = "recursive selector state and caller ledger are distinct"
)]
fn visit(
    cas: &mut Cas,
    expected: &ExpectedUnionRequest,
    tree: &StagedSelectorTree,
    domain: &Handle,
    level: usize,
    path: &mut Vec<(SelectorPartition, Handle)>,
    generated: &mut GeneratedCover,
    visited: &mut u64,
    budget: &mut Budget,
) -> Result<u32, Fault> {
    let index = u32::try_from(generated.nodes.len()).map_err(|_| invalid())?;
    generated.nodes.push(cover::Node {
        domain: domain.clone(),
        binders: expected.question.variables.clone(),
        constraints: expected.question.constraints.clone(),
        form: cover::Form::Future { child: 0 },
    });
    *visited += 1;
    if level == tree.levels.len() {
        visit_leaf(cas, expected, tree, domain, path, generated, index, budget)?;
        return Ok(index);
    }
    let item = &tree.levels[level];
    let mut cells = Vec::new();
    cells
        .try_reserve_exact(item.equalities.len())
        .map_err(|_| Fault::allocation(AT))?;
    for equality in &item.equalities {
        cells.push(region(cas, &tree.header, domain, equality, budget)?);
    }
    let partition = SelectorPartition {
        context: expected.question.context.clone(),
        base: tree.base.clone(),
        domain: domain.clone(),
        selector: item.selector.clone(),
        lower: item.lower.clone(),
        upper: item.upper.clone(),
        cells: cells.clone(),
    };
    let bounds = u32::try_from(generated.authorities.len()).map_err(|_| invalid())?;
    generated.authorities.push(prove(
        cas,
        &expected.question.context,
        Statement::PredicateFact {
            region: domain.clone(),
            predicate: item.range.clone(),
        },
        Certificate::SelectorPartition(Box::new(partition.clone())),
        &mut generated.held,
        budget,
    )?);
    let cover = u32::try_from(generated.authorities.len()).map_err(|_| invalid())?;
    generated.authorities.push(prove(
        cas,
        &expected.question.context,
        Statement::Cover {
            domain: domain.clone(),
            members: cells.clone(),
        },
        Certificate::SelectorPartition(Box::new(partition.clone())),
        &mut generated.held,
        budget,
    )?);
    let mut edges = Vec::new();
    edges
        .try_reserve_exact(cells.len())
        .map_err(|_| Fault::allocation(AT))?;
    for (offset, cell) in cells.into_iter().enumerate() {
        let within_parent = u32::try_from(generated.authorities.len()).map_err(|_| invalid())?;
        generated.authorities.push(prove(
            cas,
            &expected.question.context,
            Statement::Subset {
                subset: cell.clone(),
                superset: domain.clone(),
            },
            Certificate::None,
            &mut generated.held,
            budget,
        )?);
        path.push((partition.clone(), item.equalities[offset].clone()));
        let target = visit(
            cas,
            expected,
            tree,
            &cell,
            level + 1,
            path,
            generated,
            visited,
            budget,
        )?;
        path.pop();
        edges.push(cover::Edge {
            cell,
            target,
            within_parent: Some(within_parent),
            into_target: None,
        });
    }
    generated.nodes[index as usize].form = cover::Form::IntegerCells {
        binder: item.selector.clone(),
        lower: item.lower.clone(),
        upper: item.upper.clone(),
        bounds,
        cover,
        edges,
    };
    Ok(index)
}

/// Prepare a bounded full selector tree with leaf-major facts.
pub(super) fn build(
    cas: &mut Cas,
    expected: &ExpectedUnionRequest,
    tree: &StagedSelectorTree,
    visited: &mut u64,
    budget: &mut Budget,
) -> Result<GeneratedCover, Fault> {
    if tree.levels.is_empty()
        || tree.levels.len() != expected.selectors.len()
        || tree
            .levels
            .iter()
            .zip(&expected.selectors)
            .any(|(level, selector)| &level.selector != selector)
    {
        return Err(invalid());
    }
    let count = tree.levels.iter().try_fold(1_u64, |count, level| {
        let width = u64::try_from(level.equalities.len()).map_err(|_| invalid())?;
        if width == 0 {
            return Err(invalid());
        }
        count.checked_mul(width).ok_or_else(invalid)
    })?;
    budget.check(BudgetKind::MatrixEntries, count, AT)?;
    if count != expected.children.len() as u64 {
        return Err(invalid());
    }
    budget.work(
        count
            .saturating_mul(tree.levels.len() as u64)
            .saturating_add(1),
        AT,
    )?;
    let mut generated = GeneratedCover {
        nodes: Vec::new(),
        authorities: Vec::new(),
        facts: Vec::new(),
        held: 0,
    };
    visit(
        cas,
        expected,
        tree,
        &expected.domain,
        0,
        &mut Vec::new(),
        &mut generated,
        visited,
        budget,
    )?;
    if generated.facts.len() != expected.values.len()
        || generated.facts.len()
            != usize::try_from(count)
                .map_err(|_| invalid())?
                .saturating_mul(tree.levels.len())
    {
        return Err(invalid());
    }
    Ok(generated)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::budget::Limits;
    use crate::enclosure::lc_future_ray::future_ray_test_request;
    use crate::enclosure::lc_future_union::fixture::{Fixture, source_frame_fixture};
    use crate::enclosure::lc_joint::Question;
    use crate::graph::{ExpressionDraft, Reference};
    use crate::model::{AtomicSort, Operator, PredicateKind, Sort};
    use crate::testing::common::TestResult;

    fn budget() -> TestResult<Budget> {
        Ok(Budget::new(Limits::blind_cubic())?)
    }

    fn integer(
        cas: &mut Cas,
        header: &Handle,
        operator: Operator,
        operands: &[Handle],
    ) -> TestResult<Handle> {
        Ok(cas
            .admit(
                &[Draft::Expression(ExpressionDraft {
                    space: None,
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    sort: Sort::Value(AtomicSort::Integer),
                    operator,
                    binding: None,
                    operands: operands.iter().cloned().map(Reference::Existing).collect(),
                })],
                &mut budget()?,
            )?
            .remove(0))
    }

    fn predicate(
        cas: &mut Cas,
        header: &Handle,
        kind: PredicateKind,
        operands: &[Handle],
    ) -> TestResult<Handle> {
        Ok(cas
            .admit(
                &[Draft::Expression(ExpressionDraft {
                    space: None,
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    sort: Sort::Value(AtomicSort::Boolean),
                    operator: Operator::Predicate(kind),
                    binding: None,
                    operands: operands.iter().cloned().map(Reference::Existing).collect(),
                })],
                &mut budget()?,
            )?
            .remove(0))
    }

    /// Admit the second selector and its complete signed cell predicates.
    fn z_predicates(frame: &mut Fixture) -> TestResult<(Handle, Handle, Handle)> {
        let z = integer(
            &mut frame.cas,
            &frame.header,
            Operator::Free("z".into()),
            &[],
        )?;
        let zero = integer(
            &mut frame.cas,
            &frame.header,
            Operator::Rational(Rational::zero()),
            &[],
        )?;
        let one = integer(
            &mut frame.cas,
            &frame.header,
            Operator::Rational(Rational::one()),
            &[],
        )?;
        let two = integer(
            &mut frame.cas,
            &frame.header,
            Operator::Rational(Rational::from_ratio(2, 1, &mut budget()?)?),
            &[],
        )?;
        let z_range = predicate(
            &mut frame.cas,
            &frame.header,
            PredicateKind::IntegerRange,
            &[z.clone(), zero, two],
        )?;
        let z_one = predicate(
            &mut frame.cas,
            &frame.header,
            PredicateKind::Equal,
            &[z.clone(), one],
        )?;
        Ok((z, z_range, z_one))
    }

    /// Build two independent Integer selectors over a range-guarded root.
    fn two_selector_fixture()
    -> TestResult<(Fixture, ExpectedUnionRequest, StagedSelectorTree, Handle)> {
        let mut frame = source_frame_fixture()?;
        let (z, z_range, z_one) = z_predicates(&mut frame)?;
        let z_zero = frame.foreign_expression.clone();
        let root = region(
            &mut frame.cas,
            &frame.header,
            &frame.domain,
            &z_range,
            &mut budget()?,
        )?;
        let source = future_ray_test_request(&frame.cas)?;
        let expected = ExpectedUnionRequest {
            question: Question {
                context: frame.context.clone(),
                variables: vec![frame.k.clone(), z.clone()],
                constraints: Vec::new(),
                predicates: Vec::new(),
                denominators: Vec::new(),
                queries: vec![frame.k.clone()],
                solve_problem: None,
                solve_domain: None,
            },
            sources: source.clone(),
            domain: root.clone(),
            rest: None,
            selectors: vec![frame.k.clone(), z.clone()],
            children: vec![source.clone(); 4],
            bridges: Vec::new(),
            values: vec![
                frame.minus_one.clone(),
                Rational::zero(),
                frame.minus_one.clone(),
                Rational::one(),
                Rational::zero(),
                Rational::zero(),
                Rational::zero(),
                Rational::one(),
            ],
            branches: vec![[0, 0], [1, 0], [2, 0], [3, 0]],
            start: source.safe_reference,
        };
        let tree = StagedSelectorTree {
            header: frame.header.clone(),
            base: frame
                .selector_certificate
                .as_ref()
                .ok_or("selector certificate")?
                .base
                .clone(),
            levels: vec![
                StagedSelectorLevel {
                    selector: frame.k.clone(),
                    lower: frame.minus_one.clone(),
                    upper: Rational::zero(),
                    range: frame.range.clone(),
                    equalities: vec![frame.negative_equality.clone(), frame.zero_equality.clone()],
                },
                StagedSelectorLevel {
                    selector: z,
                    lower: Rational::zero(),
                    upper: Rational::one(),
                    range: z_range,
                    equalities: vec![z_zero, z_one],
                },
            ],
        };
        Ok((frame, expected, tree, root))
    }

    /// The two-selector tree retains the exact range-then-equality leaf handles.
    /// ´test:unit:lc-future-union-two-selector-staged-tree´
    #[test]
    fn two_selector_tree_matches_complete_leaf_chain() -> TestResult {
        let (mut frame, expected, tree, root) = two_selector_fixture()?;
        let mut visited = 0_u64;
        let generated = build(
            &mut frame.cas,
            &expected,
            &tree,
            &mut visited,
            &mut budget()?,
        )?;
        let leaves: Vec<_> = generated
            .nodes
            .iter()
            .filter_map(|node| {
                matches!(node.form, cover::Form::Future { .. }).then_some(node.domain.clone())
            })
            .collect();
        let mut manual = Vec::new();
        for first in &tree.levels[0].equalities {
            let outer = region(&mut frame.cas, &tree.header, &root, first, &mut budget()?)?;
            for second in &tree.levels[1].equalities {
                manual.push(region(
                    &mut frame.cas,
                    &tree.header,
                    &outer,
                    second,
                    &mut budget()?,
                )?);
            }
        }
        assert_eq!(leaves, manual);
        assert_eq!(generated.nodes.len(), 7);
        assert_eq!(generated.facts.len(), 8);
        Ok(())
    }
    /// A false ancestor and a sibling base cannot authorize selector facts.
    /// ´test:unit:lc-future-union-selector-ancestor-refusals´
    #[test]
    fn selector_ancestor_refusals() -> TestResult {
        let (mut frame, mut expected, tree, _) = two_selector_fixture()?;
        let false_domain = frame
            .cas
            .admit(
                &[Draft::Region(crate::domain_model::RegionDraft {
                    header: Reference::Existing(frame.header.clone()),
                    scope: Vec::new(),
                    ambient: crate::domain_model::AmbientDomain::Assignments,
                    expression: crate::domain_model::RegionExpr::GuardFalse {
                        base: Reference::Existing(frame.domain.clone()),
                        predicate: Reference::Existing(tree.levels[1].range.clone()),
                    },
                })],
                &mut budget()?,
            )?
            .remove(0);
        expected.domain = false_domain;
        assert!(build(&mut frame.cas, &expected, &tree, &mut 0_u64, &mut budget()?).is_err());
        let (mut frame, expected, mut tree, _) = two_selector_fixture()?;
        tree.base = region(
            &mut frame.cas,
            &frame.header,
            &frame.domain,
            &tree.levels[1].range,
            &mut budget()?,
        )?;
        assert!(build(&mut frame.cas, &expected, &tree, &mut 0_u64, &mut budget()?).is_err());
        Ok(())
    }
}
