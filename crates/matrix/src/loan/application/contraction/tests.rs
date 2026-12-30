// SPDX-License-Identifier: AGPL-3.0-only
//! Independent binary fractions exercise both native row profiles.

use super::traversal::{Position, Schedule, Term};
use super::{Coefficient, Entry, Row, affine, product, singleton};
use nrz_accuracy::Nonnegative;
use nrz_scalar::{ArithmeticContext, Scalar};

/// Center, physical radius and independent numerical radius.
fn input<P: Scalar>(center: P, total: P, error: P) -> Entry<P> {
    Entry {
        center,
        total,
        error,
    }
}

/// The two centers cancel and the right, left and mixed terms add without cancellation.
fn images<P: Scalar + 'static>() -> Result<(), Box<dyn std::error::Error>> {
    let context = ArithmeticContext::new()?;
    let one = P::ONE;
    let two = one + one;
    let half = one / two;
    let quarter = half * half;
    let zero = P::ZERO;
    let left = input(two, half, quarter);
    let right = input(one, quarter, half);
    let opposite = input(-one, quarter, half);
    let (result, terms) = product([(left, right), (left, opposite)].into_iter(), &context)?;
    // Outward steps can widen even representable images. Keep the tolerance
    // below any individual contribution while allowing binary32 rounding.
    let slack = (0..16).fold(one, |value, _| value * half);
    for (bound, exact) in terms.into_iter().zip([one, one, quarter]) {
        assert!(bound >= exact && bound <= exact + slack);
    }
    assert_eq!(result.center, zero);
    let numerical = two + half + quarter;
    assert!(result.error >= numerical && result.error <= numerical + slack);
    assert_eq!(result.total, result.error);
    let offset = Coefficient {
        center: one,
        enclosure: singleton(one)?,
    };
    let factor = Coefficient {
        center: -two,
        enclosure: singleton(-two)?,
    };
    let magnitude = Nonnegative::new(two)?;
    let mapped = affine(offset, [(factor, magnitude, right)].into_iter(), &context)?;
    assert_eq!(mapped.center, -one);
    assert!(mapped.error >= one && mapped.error <= one + slack);
    assert_eq!(mapped.total, mapped.error);
    assert_eq!(affine(offset, std::iter::empty(), &context)?.center, one);
    assert_eq!(product::<P>(std::iter::empty(), &context)?.0.center, zero);
    assert!(matches!(Row::FixedAffine(offset).work(2), Ok(39)));
    assert!(matches!(Row::<P>::OrderedContraction.work(2), Ok(81)));
    assert!(Row::<P>::OrderedContraction.work(usize::MAX).is_err());
    coverage(offset, &context)?;
    Ok(())
}

/// Empty contraction retains the full result dimension and does not dereference a parent.
fn coverage<P: Scalar + 'static>(
    offset: Coefficient<P>,
    context: &ArithmeticContext,
) -> Result<(), crate::LoanError> {
    let offsets = [offset; 6];
    let linear = Schedule::FixedAffine(&offsets, &[]);
    let ordered = Schedule::<P>::OrderedContraction(&[]);
    for (schedule, cost, expected) in [(linear, 90, P::ONE), (ordered, 174, P::ZERO)] {
        assert!(schedule.preflight(&[], 6, 0)?);
        assert_eq!(schedule.work(6, 0)?, cost);
        assert_eq!(schedule.work(0, usize::MAX)?, 0);
        for component in 0..6 {
            let Some(values) = schedule.evaluate(&[], component, 0, context)? else {
                return Err(crate::LoanError::UnsupportedContract);
            };
            assert_eq!(values[0], expected);
        }
    }
    let position = Position {
        parent: 0,
        channels: [0, 1, 2],
        cell: 1,
        component: 0,
    };
    let zero = Coefficient {
        center: P::ZERO,
        enclosure: singleton(P::ZERO).map_err(|_| crate::LoanError::UnsupportedContract)?,
    };
    let terms = [Term {
        position,
        coefficient: zero,
        magnitude: Nonnegative::ZERO,
    }];
    let missing = Schedule::FixedAffine(&offsets[..1], &terms);
    assert!(matches!(
        missing.preflight(&[], 1, 1),
        Err(crate::LoanError::TargetMismatch)
    ));
    Ok(())
}

/// The interaction alone is positive with zero centers. It cannot certify the total.
fn extremes<P: Scalar + 'static>(
    tiny: P,
    large: P,
    max: P,
    infinity: P,
) -> Result<(), Box<dyn std::error::Error>> {
    let context = ArithmeticContext::new()?;
    let exact = |value| input(value, P::ZERO, P::ZERO);
    let unit = exact(P::ONE);
    for value in [-P::ZERO, tiny, -tiny, large] {
        let (entry, _) = product([(exact(value), unit)].into_iter(), &context)?;
        assert_eq!(entry.center, value);
        assert!(entry.total >= entry.error);
    }
    let uncertain = input(P::ZERO, P::ONE, P::ZERO);
    let (entry, parts) = product([(uncertain, uncertain)].into_iter(), &context)?;
    assert!(parts[0] < entry.total && parts[1] < entry.total);
    assert!(parts[2] >= P::ONE && entry.total >= parts[2]);
    let two = exact(P::ONE + P::ONE);
    for invalid in [
        exact(infinity),
        exact(max),
        input(P::ZERO, max, P::ZERO),
        input(P::ZERO, -P::ONE, P::ZERO),
    ] {
        assert!(product([(invalid, two)].into_iter(), &context).is_err());
    }
    let offset = Coefficient {
        center: P::ZERO,
        enclosure: singleton(P::ZERO)?,
    };
    let doubled = Coefficient {
        center: two.center,
        enclosure: singleton(two.center)?,
    };
    let magnitude = Nonnegative::new(two.center)?;
    assert!(
        affine(
            offset,
            [(doubled, magnitude, exact(max))].into_iter(),
            &context
        )
        .is_err()
    );
    Ok(())
}

/// Both precision schedules retain even terms whose candidate multiplier vanishes.
/// ´test:unit:loan-contraction-centered-row-images´
#[test]
fn loan_contraction_centered_row_images() -> Result<(), Box<dyn std::error::Error>> {
    extremes(f32::from_bits(1), f32::MAX / 4.0, f32::MAX, f32::INFINITY)?;
    extremes(f64::from_bits(1), f64::MAX / 4.0, f64::MAX, f64::INFINITY)?;
    images::<f32>()?;
    images::<f64>()
}
