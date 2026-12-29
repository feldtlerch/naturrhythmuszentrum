// SPDX-License-Identifier: AGPL-3.0-only
//! Native phase rows use only frozen programs and historical direct sources.

use nrz_scalar::{
    ArithmeticContext, Enclosure, Finite, PhaseChartProgram, PhaseFailure, PiBudget, PiLimits,
    Scalar,
};

use super::{
    FrozenLaw, FrozenPhase, OriginalSource, RetainedPhase,
    application::{PhasePublishedDependency, PhaseRowRequest},
    payload::{PhaseRefusalCause, PhaseScratch},
};
use crate::{
    NumericalInputFailure,
    loan::{LoanError, registry::GeneralExternalUse},
};

/// A malformed retained identity differs from a refused numerical row.
#[derive(Debug)]
pub(in crate::loan) enum RowError {
    /// The published use or frozen row identity changed.
    Loan(LoanError),
    /// The source or scalar row cannot certify this parent.
    Refused(PhaseRefusalCause),
}

impl From<LoanError> for RowError {
    fn from(error: LoanError) -> Self {
        Self::Loan(error)
    }
}

/// Resolve each original coordinate's frozen direct source entry.
fn selected_entries<P: Scalar + 'static>(frozen: &FrozenPhase<P>) -> Result<[usize; 2], LoanError> {
    match &frozen.original {
        OriginalSource::RealPair { .. } => {
            let maps = frozen.maps.as_ref().ok_or(LoanError::TargetMismatch)?;
            Ok([
                maps[0]
                    .leaves()
                    .first()
                    .map(|leaf| leaf.selection)
                    .ok_or(LoanError::TargetMismatch)?,
                maps[1]
                    .leaves()
                    .first()
                    .map(|leaf| leaf.selection)
                    .ok_or(LoanError::TargetMismatch)?,
            ])
        }
        OriginalSource::ComplexComponents { components, .. } => Ok([
            components.selection(0).ok_or(LoanError::TargetMismatch)?,
            components.selection(1).ok_or(LoanError::TargetMismatch)?,
        ]),
        OriginalSource::ComplexReading(_) => Err(LoanError::UnsupportedContract),
    }
}

/// Read one pair from its retained historical publication.
fn read_pair<P: Scalar + 'static>(
    dependency: &PhasePublishedDependency,
    external: &[GeneralExternalUse],
    entry: usize,
) -> Result<(P, P), RowError> {
    let read = |selected: crate::loan::ExternalPinSelection| {
        external
            .get(selected.use_ordinal())
            .ok_or(LoanError::TargetMismatch)?
            .read_named_point::<P>(selected.channel(), entry)
    };
    Ok((read(dependency.value)?, read(dependency.error)?))
}

/// Retain the source map's numerical refusal as a row cause.
const fn source_cause(error: &NumericalInputFailure) -> PhaseRefusalCause {
    match error {
        NumericalInputFailure::Arithmetic(_) => PhaseRefusalCause::Arithmetic,
        NumericalInputFailure::Original
        | NumericalInputFailure::Live(_)
        | NumericalInputFailure::Exact(_) => PhaseRefusalCause::UnsupportedInput,
    }
}

/// A direct Complex component has the same value/error envelope contract.
fn complex_point<P: Scalar>(
    value: P,
    error: P,
    envelope: crate::NumericalInputEnvelope<P>,
    context: &ArithmeticContext,
) -> Result<Enclosure<P>, PhaseRefusalCause> {
    if !value.is_finite() || !error.is_finite() || error < P::ZERO {
        return Err(PhaseRefusalCause::UnsupportedInput);
    }
    let represented =
        Enclosure::singleton(Finite::new(value).map_err(|_| PhaseRefusalCause::Arithmetic)?);
    let imported = represented
        .add(
            Enclosure::new(-error, error).map_err(|_| PhaseRefusalCause::Arithmetic)?,
            context,
        )
        .map_err(|_| PhaseRefusalCause::Arithmetic)?;
    let width = Enclosure::singleton(imported.upper())
        .sub(Enclosure::singleton(imported.lower()), context)
        .map_err(|_| PhaseRefusalCause::Arithmetic)?
        .upper()
        .get();
    if imported.lower() < envelope.domain.lower()
        || imported.upper() > envelope.domain.upper()
        || width > envelope.diameter
    {
        return Err(PhaseRefusalCause::UnsupportedInput);
    }
    Ok(imported)
}

/// Reconstruct both ordered inputs under their preparation-time maps.
fn source_pair<P: Scalar + 'static>(
    frozen: &FrozenPhase<P>,
    dependencies: &[PhasePublishedDependency; 2],
    external: &[GeneralExternalUse],
    scratch: &mut PhaseScratch<P>,
    context: &ArithmeticContext,
) -> Result<[Enclosure<P>; 2], RowError> {
    let entries = selected_entries(frozen)?;
    // A RealPair leaf selection indexes the original family. Its published
    // scalar reading has one entry at zero; a Complex component retains the
    // selected entry of its component reading.
    let live_entries = match &frozen.original {
        OriginalSource::RealPair { .. } => [0, 0],
        OriginalSource::ComplexComponents { .. } => entries,
        OriginalSource::ComplexReading(_) => {
            return Err(RowError::Loan(LoanError::UnsupportedContract));
        }
    };
    let values = [
        read_pair(&dependencies[0], external, live_entries[0])?,
        read_pair(&dependencies[1], external, live_entries[1])?,
    ];
    match &frozen.original {
        OriginalSource::RealPair { .. } => {
            let maps = frozen.maps.as_ref().ok_or(LoanError::WrongLoan)?;
            let first = maps[0]
                .evaluate_point(context, &mut scratch.values, |leaf, entry| {
                    if leaf == 0 && entry == entries[0] {
                        Ok(values[0])
                    } else {
                        Err(NumericalInputFailure::Original)
                    }
                })
                .map_err(|error| RowError::Refused(source_cause(&error)))?;
            let second = maps[1]
                .evaluate_point(context, &mut scratch.values, |leaf, entry| {
                    if leaf == 0 && entry == entries[1] {
                        Ok(values[1])
                    } else {
                        Err(NumericalInputFailure::Original)
                    }
                })
                .map_err(|error| RowError::Refused(source_cause(&error)))?;
            Ok([first, second])
        }
        OriginalSource::ComplexComponents { envelopes, .. } => {
            let first = complex_point(values[0].0, values[0].1, envelopes[0], context)
                .map_err(RowError::Refused)?;
            let second = complex_point(values[1].0, values[1].1, envelopes[1], context)
                .map_err(RowError::Refused)?;
            Ok([first, second])
        }
        OriginalSource::ComplexReading(_) => Err(RowError::Loan(LoanError::UnsupportedContract)),
    }
}

/// Convert the frozen scalar stage's finite refusal to a cell cause.
const fn phase_cause(error: &PhaseFailure) -> PhaseRefusalCause {
    match error {
        PhaseFailure::OutsideRow | PhaseFailure::UnresolvedGuard => {
            PhaseRefusalCause::UnresolvedRow
        }
        PhaseFailure::Environment => PhaseRefusalCause::Environment,
        PhaseFailure::Arithmetic(_) => PhaseRefusalCause::Arithmetic,
        PhaseFailure::Target => PhaseRefusalCause::Target,
        PhaseFailure::Pi(_) | PhaseFailure::Work | PhaseFailure::Storage => {
            PhaseRefusalCause::Resource
        }
        PhaseFailure::ScheduleLimit => PhaseRefusalCause::Numerical,
    }
}

/// A row's guaranteed representable inner rectangle.
type Inner<P> = [[Finite<P>; 2]; 2];

/// Choose the smaller finite endpoint.
fn least<P: Scalar>(a: Finite<P>, b: Finite<P>) -> Finite<P> {
    if a <= b { a } else { b }
}

/// Choose the larger finite endpoint.
fn greatest<P: Scalar>(a: Finite<P>, b: Finite<P>) -> Finite<P> {
    if a >= b { a } else { b }
}

/// Recover only the rectangle guaranteed by all frozen corner imports.
fn inner_row<P: Scalar>(
    corners: &[nrz_bindings::CheckedPhaseEndpointPair<P>],
    only_row: bool,
) -> Option<Inner<P>> {
    match corners {
        [corner] if only_row => {
            let native = corner.native();
            Some([
                [native[0].lower(), native[0].upper()],
                [native[1].lower(), native[1].upper()],
            ])
        }
        [corner] => {
            let native = corner.native();
            let inner = [
                [native[0].upper(), native[0].lower()],
                [native[1].upper(), native[1].lower()],
            ];
            valid_inner(inner)
        }
        [first, second, third, fourth] => {
            let a = first.native();
            let b = second.native();
            let c = third.native();
            let d = fourth.native();
            let inner = [
                [
                    least(a[0].upper(), b[0].upper()),
                    greatest(c[0].lower(), d[0].lower()),
                ],
                [
                    least(a[1].upper(), c[1].upper()),
                    greatest(b[1].lower(), d[1].lower()),
                ],
            ];
            valid_inner(inner)
        }
        _ => None,
    }
}

/// Reject inverted inner bounds without widening the checked cover.
fn valid_inner<P: Scalar>(inner: Inner<P>) -> Option<Inner<P>> {
    if inner[0][0] <= inner[0][1] && inner[1][0] <= inner[1][1] {
        Some(inner)
    } else {
        None
    }
}

/// Stack-owned scalar programs and representable cover, built once per call.
pub(in crate::loan) struct PreparedEvaluator<'a, P: Scalar> {
    /// Original immutable checked owner.
    frozen: &'a FrozenPhase<P>,
    /// One prebuilt program or fixed refusal for each original row.
    programs: [Option<Result<PhaseChartProgram<'a, P>, PhaseRefusalCause>>; 6],
    /// Guaranteed inner rectangles for all original rows.
    inner: [Option<Inner<P>>; 6],
    /// A changed arithmetic revision refuses ready parents before source loads.
    environment_matches: bool,
}

impl<'a, P: Scalar + 'static> PreparedEvaluator<'a, P> {
    /// Build every program once, before traversing any parent cell.
    fn new(frozen: &'a FrozenPhase<P>, context: &ArithmeticContext) -> Result<Self, LoanError> {
        let rows = frozen.preparation.rows();
        if rows.len() > 6 {
            return Err(LoanError::TargetMismatch);
        }
        let environment_matches = context.revision() == frozen.preparation.arithmetic_revision();
        let programs = std::array::from_fn(|ordinal| {
            let row = rows.get(ordinal)?;
            if !environment_matches {
                return None;
            }
            let limits = PiLimits {
                work: 576,
                steps: 0,
                staged_bytes: 256,
                output_bytes: 256,
            };
            let mut pi_budget = PiBudget::new(limits);
            Some(
                PhaseChartProgram::new(
                    &row.schedule,
                    frozen.preparation.candidate().coefficients(),
                    frozen.preparation.candidate().pi(),
                    context,
                    &mut pi_budget,
                )
                .map_err(|error| phase_cause(&error)),
            )
        });
        let inner = std::array::from_fn(|ordinal| {
            rows.get(ordinal)
                .and_then(|row| inner_row(&row.corners, rows.len() == 1))
        });
        Ok(Self {
            frozen,
            programs,
            inner,
            environment_matches,
        })
    }

    /// Reconstruct one historical pair once for the parent.
    pub(in crate::loan) fn source(
        &self,
        dependencies: &[PhasePublishedDependency; 2],
        external: &[GeneralExternalUse],
        scratch: &mut PhaseScratch<P>,
        context: &ArithmeticContext,
    ) -> Result<[Enclosure<P>; 2], RowError> {
        if !self.environment_matches {
            return Err(RowError::Refused(PhaseRefusalCause::Environment));
        }
        source_pair(self.frozen, dependencies, external, scratch, context)
    }

    /// Refuse a possible origin before inspecting the row cover.
    pub(in crate::loan) fn possible_origin(source: [Enclosure<P>; 2]) -> bool {
        source
            .iter()
            .all(|coordinate| coordinate.contains(Finite::ZERO))
    }

    /// Require every elementary cell of the source box to have a checked row.
    pub(in crate::loan) fn covered(
        &self,
        source: [Enclosure<P>; 2],
        rows: &[Option<PhaseRowRequest<P>>],
    ) -> bool {
        let mut active = [false; 6];
        for row in rows.iter().filter_map(Option::as_ref) {
            let Some(selected) = active.get_mut(row.ordinal) else {
                return false;
            };
            *selected = true;
        }
        cover_cells(source, &self.inner, active)
    }

    /// Evaluate the frozen closure corners of one required original chart.
    pub(in crate::loan) fn row(
        &self,
        ordinal: usize,
        context: &ArithmeticContext,
    ) -> Result<[P; 4], RowError> {
        let checked = self
            .frozen
            .preparation
            .rows()
            .get(ordinal)
            .ok_or(LoanError::TargetMismatch)?;
        let program = self
            .programs
            .get(ordinal)
            .and_then(Option::as_ref)
            .ok_or(LoanError::TargetMismatch)?
            .as_ref()
            .map_err(|cause| RowError::Refused(*cause))?;
        let result = match checked.corners.as_slice() {
            [first, second, third, fourth] => {
                let a = first.native();
                let b = second.native();
                let c = third.native();
                let d = fourth.native();
                if a[0] == b[0] && c[0] == d[0] && a[1] == c[1] && b[1] == d[1] {
                    program
                        .evaluate_rectangle([a[0], c[0]], [a[1], b[1]], context)
                        .map_err(|error| RowError::Refused(phase_cause(&error)))?
                } else {
                    let mut lower = Finite::ZERO;
                    let mut upper = Finite::ZERO;
                    for (index, corner) in [a, b, c, d].into_iter().enumerate() {
                        let value = program
                            .evaluate_closure_traced(corner[0], corner[1], context)
                            .map_err(|error| RowError::Refused(phase_cause(&error)))?
                            .value();
                        if index == 0 {
                            lower = value.lower();
                            upper = value.upper();
                        } else {
                            lower = least(lower, value.lower());
                            upper = greatest(upper, value.upper());
                        }
                    }
                    Enclosure::new(lower.get(), upper.get())
                        .map_err(|_| RowError::Refused(PhaseRefusalCause::Arithmetic))?
                }
            }
            [corner] => program
                .evaluate_traced(corner.native()[0], corner.native()[1], context)
                .map(|value| value.value())
                .map_err(|error| RowError::Refused(phase_cause(&error)))?,
            _ => return Err(RowError::Refused(PhaseRefusalCause::UnresolvedRow)),
        };
        Ok([
            result.lower().get(),
            result.upper().get(),
            checked.schedule.endpoint_error,
            checked.schedule.endpoint_error,
        ])
    }
}

/// Borrow one binary32 checked owner for this traversal.
pub(in crate::loan) fn binary32<'a>(
    law: &'a RetainedPhase,
    context: &ArithmeticContext,
) -> Result<PreparedEvaluator<'a, f32>, LoanError> {
    let FrozenLaw::Binary32(frozen) = law.frozen()? else {
        return Err(LoanError::WrongLoan);
    };
    PreparedEvaluator::new(frozen, context)
}

/// Borrow one binary64 checked owner for this traversal.
pub(in crate::loan) fn binary64<'a>(
    law: &'a RetainedPhase,
    context: &ArithmeticContext,
) -> Result<PreparedEvaluator<'a, f64>, LoanError> {
    let FrozenLaw::Binary64(frozen) = law.frozen()? else {
        return Err(LoanError::WrongLoan);
    };
    PreparedEvaluator::new(frozen, context)
}

/// Require every closed elementary source cell to belong to an active row.
fn cover_cells<P: Scalar>(
    source: [Enclosure<P>; 2],
    inner: &[Option<Inner<P>>; 6],
    active: [bool; 6],
) -> bool {
    let xs = split_coordinates(source[0], inner, 0);
    let ys = split_coordinates(source[1], inner, 1);
    for xi in 0..xs.1.saturating_sub(1).max(1) {
        for yi in 0..ys.1.saturating_sub(1).max(1) {
            let x0 = xs.0[xi];
            let x1 = xs.0[(xi + 1).min(xs.1 - 1)];
            let y0 = ys.0[yi];
            let y1 = ys.0[(yi + 1).min(ys.1 - 1)];
            let contained = inner.iter().zip(&active).any(|(rectangle, selected)| {
                *selected
                    && rectangle.is_some_and(|rectangle| {
                        rectangle[0][0] <= x0
                            && x1 <= rectangle[0][1]
                            && rectangle[1][0] <= y0
                            && y1 <= rectangle[1][1]
                    })
            });
            if !contained {
                return false;
            }
        }
    }
    true
}

/// Sort unique split points using only the fixed six-row stack capacity.
fn split_coordinates<P: Scalar>(
    source: Enclosure<P>,
    inner: &[Option<Inner<P>>; 6],
    axis: usize,
) -> ([Finite<P>; 14], usize) {
    let mut points = [Finite::ZERO; 14];
    points[0] = source.lower();
    points[1] = source.upper();
    let mut len = 2;
    for rectangle in inner.iter().flatten() {
        for bound in rectangle[axis] {
            if source.lower() < bound && bound < source.upper() {
                points[len] = bound;
                len += 1;
            }
        }
    }
    points[..len].sort_unstable_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
    let mut unique = 0;
    for index in 0..len {
        if unique == 0 || points[index] != points[unique - 1] {
            points[unique] = points[index];
            unique += 1;
        }
    }
    (points, unique)
}

#[cfg(test)]
mod tests {
    use super::{Inner, PhaseRefusalCause, complex_point, cover_cells};
    use nrz_scalar::{ArithmeticContext, Enclosure, Finite};

    /// Adjacent negative-real half-plane charts retain the axis alternative.
    /// ´test:unit:phase-inner-cut-cover´
    #[test]
    fn phase_inner_cut_cover() -> Result<(), nrz_scalar::ArithmeticFailure> {
        let f = Finite::new;
        let lower: Inner<f64> = [[f(-4.0)?, f(-3.0)?], [f(-1.0)?, f(0.0)?]];
        let upper: Inner<f64> = [[f(-4.0)?, f(-3.0)?], [f(0.0)?, f(1.0)?]];
        let axis: Inner<f64> = [[f(-4.0)?, f(-3.0)?], [f(0.0)?, f(0.0)?]];
        let inner = [Some(lower), Some(upper), Some(axis), None, None, None];
        let active = [true, true, true, false, false, false];
        let inside = [Enclosure::new(-3.5, -3.5)?, Enclosure::new(-0.5, 0.5)?];
        assert!(cover_cells(inside, &inner, active));
        let outside = [Enclosure::new(-3.5, -3.5)?, Enclosure::new(-0.5, 1.1)?];
        assert!(!cover_cells(outside, &inner, active));
        assert!(!cover_cells(
            inside,
            &inner,
            [true, false, true, false, false, false]
        ));
        Ok(())
    }
    /// Complex input imports refuse escaped domains, excess width and negative error.
    /// ´test:unit:phase-complex-envelope-refusal´
    #[test]
    fn phase_complex_envelope_refusal() -> Result<(), Box<dyn std::error::Error>> {
        let context = ArithmeticContext::new()?;
        let envelope = |domain, diameter| crate::NumericalInputEnvelope { domain, diameter };
        let within = envelope(Enclosure::new(0.0_f64, 5.0)?, 2.0);
        assert!(complex_point(3.0_f64, 0.1, within, &context).is_ok());
        let escaped = envelope(Enclosure::new(0.0_f64, 2.0)?, 2.0);
        assert_eq!(
            complex_point(3.0_f64, 0.1, escaped, &context).err(),
            Some(PhaseRefusalCause::UnsupportedInput)
        );
        let narrow = envelope(Enclosure::new(0.0_f64, 5.0)?, 0.1);
        assert_eq!(
            complex_point(3.0_f64, 0.1, narrow, &context).err(),
            Some(PhaseRefusalCause::UnsupportedInput)
        );
        assert_eq!(
            complex_point(3.0_f64, -0.1, within, &context).err(),
            Some(PhaseRefusalCause::UnsupportedInput)
        );
        Ok(())
    }
}
