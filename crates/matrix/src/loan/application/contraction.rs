// SPDX-License-Identifier: AGPL-3.0-only
//! Centered row arithmetic for prepared general applications.

use crate::kernels::{
    arithmetic::{Entry, singleton},
    lowering::Coefficient,
};
use crate::{KernelError, LoanError};
use nrz_accuracy::Nonnegative;
use nrz_scalar::{ArithmeticContext, Enclosure, Finite, Scalar};

pub(in crate::loan) mod correspondence;
pub(in crate::loan) mod traversal;

/// Ordered terms are resolved from the checked incidence by the selected traversal.
#[derive(Clone, Copy)]
enum Row<P: Scalar> {
    /// Offset lowered once alongside the coefficient array.
    FixedAffine(Coefficient<P>),
    /// Both triples are numerical inputs.
    OrderedContraction,
}

impl<P: Scalar + 'static> Row<P> {
    /// Complete deterministic row prepayment, including selected loads and stores.
    fn work(self, terms: usize) -> Result<usize, LoanError> {
        let (initial, term, finalization, loads, stores): (usize, usize, usize, usize, usize) =
            match self {
                Self::FixedAffine(_) => (5, 9, 7, 3, 3),
                Self::OrderedContraction => (9, 20, 14, 6, 6),
            };
        terms
            .checked_mul(term + loads)
            .and_then(|expanded| expanded.checked_add(initial + finalization + stores))
            .ok_or(LoanError::CountOverflow)
    }
}

/// Candidate and independently rounded interval for the exact center image.
struct Image<P: Scalar> {
    /// Ordered native multiply followed by add.
    center: P,
    /// Never narrowed to the rounded candidate during reduction.
    exact: Enclosure<P>,
}

impl<P: Scalar + 'static> Image<P> {
    /// Consume one term, including numerical zeros.
    fn accumulate(
        &mut self,
        left: &Coefficient<P>,
        right: P,
        context: &ArithmeticContext,
    ) -> Result<(), KernelError> {
        self.center = self.center + left.center * right;
        self.exact = self
            .exact
            .add(left.enclosure.mul(singleton(right)?, context)?, context)?;
        Ok(())
    }

    /// The physical and nominal boxes each inherit the same local displacement once.
    fn finish(
        self,
        physical: Nonnegative<P>,
        numerical: Nonnegative<P>,
        context: &ArithmeticContext,
    ) -> Result<Entry<P>, KernelError> {
        let displacement = Nonnegative::new(
            self.exact
                .displacement_from(Finite::new(self.center)?, context)?
                .get(),
        )?;
        let total = physical.add(displacement, context)?.get();
        let error = numerical.add(displacement, context)?.get();
        Ok(Entry {
            center: self.center,
            total: if total < error { error } else { total },
            error,
        })
    }
}

/// Read the prepared magnitude separately from the candidate even on cancellation.
pub(in crate::loan) fn affine<P: Scalar + 'static>(
    offset: Coefficient<P>,
    terms: impl Iterator<Item = (Coefficient<P>, Nonnegative<P>, Entry<P>)>,
    context: &ArithmeticContext,
) -> Result<Entry<P>, KernelError> {
    let mut image = Image {
        center: offset.center,
        exact: offset.enclosure,
    };
    let mut total = Nonnegative::ZERO;
    let mut error = Nonnegative::ZERO;
    for (coefficient, magnitude, input) in terms {
        image.accumulate(&coefficient, input.center, context)?;
        total = total.add(
            magnitude.scale(Nonnegative::new(input.total)?, context)?,
            context,
        )?;
        error = error.add(
            magnitude.scale(Nonnegative::new(input.error)?, context)?,
            context,
        )?;
    }
    image.finish(total, error, context)
}

/// Right, left and interaction contributions remain distinct through the last term.
struct Contributions<P: Scalar>([Nonnegative<P>; 3]);

impl<P: Scalar + 'static> Contributions<P> {
    /// Independent reductions preserve the three separately targeted channels.
    fn accumulate(
        &mut self,
        magnitudes: [Nonnegative<P>; 2],
        radii: [P; 2],
        context: &ArithmeticContext,
    ) -> Result<(), KernelError> {
        let [left, right] = radii.map(Nonnegative::new);
        let (left, right) = (left?, right?);
        let products = [
            magnitudes[0].scale(right, context)?,
            left.scale(magnitudes[1], context)?,
            left.scale(right, context)?,
        ];
        for (sum, term) in self.0.iter_mut().zip(products) {
            *sum = sum.add(term, context)?;
        }
        Ok(())
    }

    /// Assemble in declaration order before adding center discrepancy.
    fn sum(&self, context: &ArithmeticContext) -> Result<Nonnegative<P>, KernelError> {
        let [right, left, interaction] = self.0;
        Ok(right.add(left, context)?.add(interaction, context)?)
    }
}

/// Evaluate the ordered center and the two three-way radius expansions in one pass.
fn product<P: Scalar + 'static>(
    terms: impl Iterator<Item = (Entry<P>, Entry<P>)>,
    context: &ArithmeticContext,
) -> Result<(Entry<P>, [P; 3]), KernelError> {
    let mut image = Image {
        center: P::ZERO,
        exact: singleton(P::ZERO)?,
    };
    let mut total = Contributions([Nonnegative::ZERO; 3]);
    let mut error = Contributions([Nonnegative::ZERO; 3]);
    for (left, right) in terms {
        let coefficient = Coefficient {
            center: left.center,
            enclosure: singleton(left.center)?,
        };
        image.accumulate(&coefficient, right.center, context)?;
        let magnitudes = [
            Nonnegative::new(left.center.abs())?,
            Nonnegative::new(right.center.abs())?,
        ];
        total.accumulate(magnitudes, [left.total, right.total], context)?;
        error.accumulate(magnitudes, [left.error, right.error], context)?;
    }
    let entry = image.finish(total.sum(context)?, error.sum(context)?, context)?;
    Ok((entry, total.0.map(Nonnegative::get)))
}

#[cfg(test)]
mod tests;
