// SPDX-License-Identifier: AGPL-3.0-only
//! Native original admission and coefficient identities; this is not another algebra.

use std::collections::{BTreeMap, BTreeSet};

use nrz_cas::limits::LimitsOverride;
use nrz_cas::source::OriginalForm;
use nrz_cas::syntax::Operator;
use nrz_cas::{Handle, Rational};

use super::graph::Graph;
use super::{
    CheckedSensitivity, JacobianEntry, JacobianEvidence, SensitivityEntry, SensitivityError,
    SensitivityKernel, SensitivityObligation, SensitivityOperand, SensitivityRecipe,
};
use crate::{CheckedDeclarations, CheckedExpression, Context, Declaration, PairingWitness};

impl Context {
    /// Check native square or reciprocal originals and consume their semantic owner.
    ///
    /// Rows follow `originals`; columns follow distinct `coordinates`. Every original
    /// must be a square, negative first power or literal-one quotient of one listed
    /// input. All declarations are checked first, including unused bodies. Input
    /// measures are retained; coherent output derivatives include their exact scales.
    /// Reciprocal premises remain unresolved numerical obligations even if an input
    /// declaration already claims to be nonzero.
    ///
    /// # Errors
    /// Refuses invalid originals, missing/duplicate/discrete coordinates, other recipes,
    /// conditional or unfinished CAS outcomes, mismatched witnesses and finite limits.
    pub fn check_sensitivity(
        self,
        recipe: SensitivityRecipe,
        originals: &[OriginalForm],
        coordinates: &[String],
        limits: &LimitsOverride,
    ) -> Result<CheckedSensitivity, SensitivityError> {
        let checks = self.check_all()?;
        if !matches!(
            recipe,
            SensitivityRecipe::Square | SensitivityRecipe::Reciprocal
        ) {
            return Err(SensitivityError::UnsupportedRecipe);
        }
        let inputs = coordinate_checks(&self, &checks, coordinates)?;
        let checked = originals
            .iter()
            .map(|original| self.check(original))
            .collect::<Result<Vec<_>, _>>()?;
        let lowered = lower(&self, recipe, checked, coordinates, &inputs, limits, false)?;
        Ok(assemble(
            self,
            checks,
            recipe,
            coordinates,
            &inputs,
            lowered,
        ))
    }

    /// Check one Square of the differentiated coordinate or of an independent fixed input.
    /// # Errors
    /// Refuses other original operators, invalid coordinate declarations and unfinished proof.
    pub fn check_square_pair(
        self,
        original: &OriginalForm,
        coordinate: &str,
        limits: &LimitsOverride,
    ) -> Result<CheckedSensitivity, SensitivityError> {
        self.check_unary_pair(SensitivityRecipe::Square, original, coordinate, limits)
    }

    /// Check one paired unary original with an identity or independent fixed seed.
    /// # Errors
    /// Refuses other original operators, invalid coordinates or an unfinished proof.
    pub fn check_unary_pair(
        self,
        recipe: SensitivityRecipe,
        original: &OriginalForm,
        coordinate: &str,
        limits: &LimitsOverride,
    ) -> Result<CheckedSensitivity, SensitivityError> {
        if !matches!(
            recipe,
            SensitivityRecipe::Square
                | SensitivityRecipe::Reciprocal
                | SensitivityRecipe::PositiveRoot
        ) {
            return Err(SensitivityError::UnsupportedRecipe);
        }
        let checks = self.check_all()?;
        let coordinates = [coordinate.to_owned()];
        let inputs = coordinate_checks(&self, &checks, &coordinates)?;
        let checked = vec![self.check(original)?];
        let lowered = lower(&self, recipe, checked, &coordinates, &inputs, limits, true)?;
        Ok(assemble(
            self,
            checks,
            recipe,
            &coordinates,
            &inputs,
            lowered,
        ))
    }
}

/// Keep the native Square and general sensitivity result assembly in one place.
fn assemble(
    context: Context,
    checks: BTreeMap<String, CheckedExpression>,
    recipe: SensitivityRecipe,
    coordinates: &[String],
    inputs: &[CheckedExpression],
    (jacobian, entries, obligations): (
        JacobianEvidence,
        Vec<SensitivityEntry>,
        Vec<SensitivityObligation>,
    ),
) -> CheckedSensitivity {
    let outputs = jacobian
        .originals
        .iter()
        .map(|original| original.descriptor().coherent())
        .collect();
    CheckedSensitivity {
        declarations: CheckedDeclarations::new(context, checks),
        recipe,
        coordinates: coordinates.to_vec(),
        originals: jacobian.originals.clone(),
        auxiliary: Vec::new(),
        inputs: inputs
            .iter()
            .map(|input| input.descriptor().clone())
            .collect(),
        outputs,
        jacobian,
        entries,
        obligations,
    }
}

/// Only independent continuous inputs can name differential coordinates.
pub(crate) fn coordinate_checks(
    builder: &Context,
    checks: &BTreeMap<String, CheckedExpression>,
    coordinates: &[String],
) -> Result<Vec<CheckedExpression>, SensitivityError> {
    let mut seen = BTreeSet::new();
    let mut result = Vec::new();
    for name in coordinates {
        if !seen.insert(name)
            || !matches!(
                builder.declarations.get(name),
                Some(Declaration::Input { .. })
            )
        {
            return Err(SensitivityError::Coordinates);
        }
        let checked = checks.get(name).ok_or(SensitivityError::Coordinates)?;
        PairingWitness::sensitivity(checked.descriptor(), checked.descriptor())?;
        result.push(checked.clone());
    }
    if result.is_empty() {
        return Err(SensitivityError::Coordinates);
    }
    Ok(result)
}

/// Construct and inspect the symbolic Jacobian before selecting any final kernel cells.
fn lower(
    builder: &Context,
    recipe: SensitivityRecipe,
    originals: Vec<CheckedExpression>,
    coordinates: &[String],
    inputs: &[CheckedExpression],
    limits: &LimitsOverride,
    allow_fixed: bool,
) -> Result<
    (
        JacobianEvidence,
        Vec<SensitivityEntry>,
        Vec<SensitivityObligation>,
    ),
    SensitivityError,
> {
    let mut graph = Graph::new(builder, limits)?;
    graph.extent(originals.len(), coordinates.len())?;
    let selected = originals
        .iter()
        .map(|original| {
            select(
                &mut graph,
                builder,
                recipe,
                original,
                coordinates,
                allow_fixed,
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
    let obligations = premises(
        &mut graph,
        recipe,
        &selected,
        inputs,
        &originals,
        allow_fixed,
    )?;
    let witness = graph.jacobian(&originals, coordinates)?;
    let cells = super::replay::jacobian_cells(&mut graph, &witness, &originals, coordinates)?;
    let (derivatives, entries) = lower_entries(
        &mut graph,
        recipe,
        &originals,
        inputs,
        &selected,
        &cells,
        allow_fixed,
    )?;
    Ok((
        JacobianEvidence {
            originals,
            coordinates: coordinates.to_vec(),
            witnesses: vec![witness],
            work: graph.work,
            entries: derivatives,
        },
        entries,
        obligations,
    ))
}

/// Bind every coefficient identity and formal descriptor to its exact row and column.
fn lower_entries(
    graph: &mut Graph<'_>,
    recipe: SensitivityRecipe,
    originals: &[CheckedExpression],
    inputs: &[CheckedExpression],
    selected: &[Option<usize>],
    cells: &[Handle],
    paired: bool,
) -> Result<(Vec<JacobianEntry>, Vec<SensitivityEntry>), SensitivityError> {
    let mut entries = Vec::new();
    let mut derivatives = Vec::new();
    for (column, input) in inputs.iter().enumerate() {
        for (row, original) in originals.iter().enumerate() {
            let active = selected.get(row).copied().flatten() == Some(column);
            let expected = if recipe == SensitivityRecipe::PositiveRoot && paired {
                paired_root_coefficient(graph, original, input, active)?
            } else {
                coefficient(graph, recipe, input, active, paired)?
            };
            let cell = cells
                .get(derivatives.len())
                .ok_or(SensitivityError::WitnessMismatch)?;
            let identity = graph.equal(cell, &expected)?;
            let pairing =
                PairingWitness::sensitivity(&original.descriptor().coherent(), input.descriptor())?;
            derivatives.push(JacobianEntry {
                expression: cell.clone(),
                witness_index: 0,
                pairing: pairing.clone(),
                identity,
            });
            entries.push(SensitivityEntry {
                pairing,
                kernel: kernel(recipe, column, active, paired)?,
            });
        }
    }
    Ok((derivatives, entries))
}

/// Inspect exactly the original native syntax, never a cancellation or normalized substitute.
fn select(
    graph: &mut Graph<'_>,
    builder: &Context,
    recipe: SensitivityRecipe,
    original: &CheckedExpression,
    coordinates: &[String],
    allow_fixed: bool,
) -> Result<Option<usize>, SensitivityError> {
    let syntax = &original.original().syntax;
    let operands = graph.cas.operands(syntax, &mut graph.budget)?;
    let (operator, _) = graph.cas.expression(syntax, &mut graph.budget)?;
    let operand = match (recipe, operator, operands.as_slice()) {
        (SensitivityRecipe::Square, Operator::IntegerPower(2), [input])
        | (SensitivityRecipe::Reciprocal, Operator::IntegerPower(-1), [input]) => input,
        (SensitivityRecipe::Reciprocal, Operator::Div, [numerator, input])
            if graph.cas.expression(numerator, &mut graph.budget)?.0
                == &Operator::Rational(Rational::one()) =>
        {
            input
        }
        (SensitivityRecipe::PositiveRoot, Operator::Call(name), [input]) if name == "sqrt" => input,
        _ => return Err(SensitivityError::UnsupportedRecipe),
    };
    let (Operator::Free(key), _) = graph.cas.expression(operand, &mut graph.budget)? else {
        return Err(SensitivityError::UnsupportedRecipe);
    };
    match coordinates.iter().position(|coordinate| coordinate == key) {
        Some(index) => Ok(Some(index)),
        None if allow_fixed
            && matches!(
                recipe,
                SensitivityRecipe::Square
                    | SensitivityRecipe::Reciprocal
                    | SensitivityRecipe::PositiveRoot
            )
            && matches!(
                builder.declarations.get(key),
                Some(Declaration::Input { .. })
            ) =>
        {
            Ok(None)
        }
        None => Err(SensitivityError::Coordinates),
    }
}

/// Symbolic nonzero hypotheses are independent of caller-supplied physical input claims.
fn premises(
    graph: &mut Graph<'_>,
    recipe: SensitivityRecipe,
    selected: &[Option<usize>],
    inputs: &[CheckedExpression],
    originals: &[CheckedExpression],
    allow_fixed: bool,
) -> Result<Vec<SensitivityObligation>, SensitivityError> {
    if recipe == SensitivityRecipe::Square {
        return Ok(Vec::new());
    }
    if recipe == SensitivityRecipe::PositiveRoot {
        let mut terms = Vec::new();
        let mut obligations = Vec::new();
        for (original, selected) in originals.iter().zip(selected) {
            let operand = if let Some(coordinate) = selected {
                SensitivityOperand::Coordinate(*coordinate)
            } else if allow_fixed {
                let operands = graph
                    .cas
                    .operands(&original.original().syntax, &mut graph.budget)?;
                let input = operands
                    .first()
                    .ok_or(SensitivityError::UnsupportedRecipe)?;
                let (Operator::Free(key), _) = graph.cas.expression(input, &mut graph.budget)?
                else {
                    return Err(SensitivityError::UnsupportedRecipe);
                };
                SensitivityOperand::FixedInput(key.clone())
            } else {
                return Err(SensitivityError::Coordinates);
            };
            let key = positive_operand_key(&operand);
            terms.push((key, original.coordinates.clone()));
            obligations.push(SensitivityObligation::PositiveOperand { operand });
        }
        graph.positive_root_context_named(&terms)?;
        return Ok(obligations);
    }
    let unique = selected.iter().copied().flatten().collect::<BTreeSet<_>>();
    let mut terms = Vec::new();
    let mut obligations = Vec::new();
    for coordinate in unique {
        let input = inputs
            .get(coordinate)
            .ok_or(SensitivityError::Coordinates)?;
        terms.push((coordinate, input.original().syntax.clone()));
        obligations.push(SensitivityObligation::Nonzero {
            operand: SensitivityOperand::Coordinate(coordinate),
        });
    }
    graph.nonzero_context(&terms)?;
    if allow_fixed && recipe == SensitivityRecipe::Reciprocal {
        for (original, selected) in originals.iter().zip(selected) {
            if selected.is_some() {
                continue;
            }
            let operands = graph
                .cas
                .operands(&original.original().syntax, &mut graph.budget)?;
            let operand = operands.last().ok_or(SensitivityError::UnsupportedRecipe)?;
            let (Operator::Free(key), _) = graph.cas.expression(operand, &mut graph.budget)? else {
                return Err(SensitivityError::UnsupportedRecipe);
            };
            let key = key.clone();
            graph.nonzero_context_named(&[(
                format!("bindings:sensitivity:nonzero:fixed:{key}"),
                operand.clone(),
            )])?;
            obligations.push(SensitivityObligation::Nonzero {
                operand: SensitivityOperand::FixedInput(key),
            });
        }
    }
    Ok(obligations)
}

/// Stable assumption key shared by paired-root proof production and chain import.
pub(super) fn positive_operand_key(operand: &SensitivityOperand) -> String {
    match operand {
        SensitivityOperand::Coordinate(index) => {
            format!("bindings:sensitivity:positive:coordinate:{index}")
        }
        SensitivityOperand::FixedInput(name) => {
            format!("bindings:sensitivity:positive:fixed:{name}")
        }
    }
}

/// Keep the root's value node shared between its checked formula and native law.
fn paired_root_coefficient(
    graph: &mut Graph<'_>,
    original: &CheckedExpression,
    input: &CheckedExpression,
    active: bool,
) -> Result<Handle, SensitivityError> {
    let one = graph.constant(Rational::one())?;
    let two = graph.constant(crate::exact::ratio(2, 1)?)?;
    let doubled_root = graph.term(Operator::Mul, &[two, original.coordinates.clone()])?;
    let partial = graph.term(Operator::Div, &[one, doubled_root])?;
    let seed = if active {
        graph.constant(input.descriptor().measure().rational_scale()?.clone())?
    } else {
        graph.constant(Rational::zero())?
    };
    graph.term(Operator::Mul, &[partial, seed])
}

/// The fixed derivative formula includes the input measure's exact chain-rule factor.
pub(crate) fn coefficient(
    graph: &mut Graph<'_>,
    recipe: SensitivityRecipe,
    input: &CheckedExpression,
    active: bool,
    paired: bool,
) -> Result<Handle, SensitivityError> {
    if !active {
        return graph.constant(Rational::zero());
    }
    let scale = graph.constant(input.descriptor().measure().rational_scale()?.clone())?;
    let coherent = input.coordinates.clone();
    match recipe {
        SensitivityRecipe::Square => {
            let two = graph.constant(crate::exact::ratio(2, 1)?)?;
            let doubled = graph.term(Operator::Mul, &[two, coherent])?;
            graph.term(Operator::Mul, &[doubled, scale])
        }
        SensitivityRecipe::PositiveRoot
        | SensitivityRecipe::QuantityProduct
        | SensitivityRecipe::QuantityQuotient
        | SensitivityRecipe::QuantityIntegerPower { .. }
        | SensitivityRecipe::QuantityPositiveRoot
        | SensitivityRecipe::Solve { .. } => Err(SensitivityError::UnsupportedRecipe),
        SensitivityRecipe::Reciprocal if paired => {
            let one = graph.constant(Rational::one())?;
            let quotient = graph.term(Operator::Div, &[one, coherent])?;
            let square = graph.term(Operator::Mul, &[quotient.clone(), quotient])?;
            let negative = graph.term(Operator::Neg, &[square])?;
            graph.term(Operator::Mul, &[negative, scale])
        }
        SensitivityRecipe::Reciprocal => {
            let square = graph.term(Operator::Mul, &[coherent.clone(), coherent])?;
            let negative = graph.term(Operator::Neg, &[scale])?;
            graph.term(Operator::Div, &[negative, square])
        }
    }
}

/// Associate the tested formula with its closed numerical instruction.
const fn kernel(
    recipe: SensitivityRecipe,
    coordinate: usize,
    active: bool,
    paired: bool,
) -> Result<SensitivityKernel, SensitivityError> {
    if !active {
        return Ok(SensitivityKernel::Zero);
    }
    match recipe {
        SensitivityRecipe::Square => Ok(SensitivityKernel::Square { coordinate }),
        SensitivityRecipe::Reciprocal if paired => {
            Ok(SensitivityKernel::PairedReciprocal { coordinate })
        }
        SensitivityRecipe::PositiveRoot if paired => {
            Ok(SensitivityKernel::PairedPositiveRoot { coordinate })
        }
        SensitivityRecipe::Reciprocal => Ok(SensitivityKernel::Reciprocal { coordinate }),
        SensitivityRecipe::PositiveRoot
        | SensitivityRecipe::QuantityProduct
        | SensitivityRecipe::QuantityQuotient
        | SensitivityRecipe::QuantityIntegerPower { .. }
        | SensitivityRecipe::QuantityPositiveRoot
        | SensitivityRecipe::Solve { .. } => Err(SensitivityError::UnsupportedRecipe),
    }
}
