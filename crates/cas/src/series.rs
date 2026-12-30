// SPDX-License-Identifier: AGPL-3.0-only
//! Exact finite objects modulo a positive power of the declared increment.

mod calculus;
#[expect(
    clippy::redundant_pub_crate,
    reason = "finite checking remains kernel-private"
)]
pub(crate) mod check;
#[expect(
    clippy::redundant_pub_crate,
    reason = "finite codecs remain kernel-private"
)]
pub(crate) mod codec;
mod compose;
mod model;
mod produce;
mod reciprocal;
mod residual;
#[expect(
    clippy::redundant_pub_crate,
    reason = "the typed solving gate is kernel-private"
)]
pub(crate) mod residual_adapter;
pub use residual_adapter::{ResidualReference, ResidualSolve};
pub(crate) mod source;
pub use produce::SeriesOperation;
pub use source::{SourceCertificate, SourceClause, SourceRequest, SourceStatement, SourceUnitRow};
#[expect(
    clippy::redundant_pub_crate,
    reason = "portable checking remains kernel-private"
)]
pub(crate) mod portable;
pub use model::{
    ResidualRow, ResidualSubject, SeriesBinaryRow, SeriesCertificate, SeriesDerivativeRow,
    SeriesIntegralRow, SeriesPowerRow, SeriesProductRow, SeriesStatement,
};

use crate::budget::{Budget, BudgetKind};
use crate::encoding::Encoder;
use crate::error::{Fault, InvalidCode, Location};
use crate::graph::{Cas, Edge, Handle, LogicalId, Reference, State, Vertex, size};
use crate::model::{AtomicSort, Field, Operator, Scope, Sort};
use crate::solving::{CoefficientDomainData, SolveDraft};

/// A complete immutable formal object; admission supplies syntax, never an arithmetic theorem.
#[derive(Clone, Debug)]
pub struct SeriesObject<R = Reference> {
    /// Checked coefficient interpretation; the executable interpretation is Q.
    pub field: R,
    /// Exact rational centre of the increment.
    pub centre: R,
    /// Declared Real coordinate, retaining declaration identity.
    pub variable: R,
    /// Explicit outer-to-inner binder frames.
    pub scope: Scope,
    /// Original complete assumption frame.
    pub context: R,
    /// Positive coefficient count, defining congruence modulo this power.
    pub order: u32,
    /// Exactly `order` ascending coefficients, including trailing zeros.
    pub coefficients: Vec<R>,
}

/// Object admission and identity accounting location.
const AT: Location = Location::new("formal series object");

impl<R> SeriesObject<R> {
    /// Every retained dependency, in canonical payload order.
    pub(crate) fn references(&self) -> impl Iterator<Item = &R> {
        [&self.field, &self.centre, &self.variable, &self.context]
            .into_iter()
            .chain(self.coefficients.iter())
    }

    /// Complete object encoding shared by keys and the typed portable record.
    pub(crate) fn encode(
        &self,
        out: &mut Encoder<'_>,
        write: &mut impl FnMut(&R, &mut Encoder<'_>) -> Result<(), Fault>,
    ) -> Result<(), Fault> {
        write(&self.field, out)?;
        write(&self.centre, out)?;
        write(&self.variable, out)?;
        crate::encoding::scope(&self.scope, out)?;
        write(&self.context, out)?;
        out.byte(0)?;
        crate::wire::index(self.order, out)?;
        out.count(self.coefficients.len())?;
        for coefficient in &self.coefficients {
            write(coefficient, out)?;
        }
        Ok(())
    }

    /// Resolve only after the caller has prepaid the complete payload and reference array.
    pub(crate) fn resolve<T>(
        &self,
        write: &mut impl FnMut(&R) -> Result<T, Fault>,
    ) -> Result<SeriesObject<T>, Fault> {
        let mut coefficients = Vec::new();
        coefficients
            .try_reserve_exact(self.coefficients.len())
            .map_err(|_| Fault::allocation(AT))?;
        for coefficient in &self.coefficients {
            coefficients.push(write(coefficient)?);
        }
        Ok(SeriesObject {
            field: write(&self.field)?,
            centre: write(&self.centre)?,
            variable: write(&self.variable)?,
            scope: self.scope.clone(),
            context: write(&self.context)?,
            order: self.order,
            coefficients,
        })
    }

    /// Bound the coefficient count through the existing jet dimensions before copying.
    pub(crate) fn preflight(&self, budget: &mut Budget) -> Result<(), Fault> {
        let degree = self.order.checked_sub(1).ok_or_else(invalid)?;
        if size(self.coefficients.len(), AT)? != u64::from(self.order) {
            return Err(invalid());
        }
        budget.check(BudgetKind::JetOrder, u64::from(degree), AT)?;
        budget.check(BudgetKind::JetEntries, u64::from(self.order), AT)?;
        crate::validation::scope_limit(&self.scope, budget)
    }
}

impl Cas {
    /// Borrow a complete immutable series object without copying its coefficient vector.
    ///
    /// # Errors
    /// Refuses a foreign handle or a handle of another vertex kind.
    pub fn series_object(
        &self,
        handle: &Handle,
        budget: &mut Budget,
    ) -> Result<&SeriesObject<Handle>, Fault> {
        match self.state.node(self.checked(handle, budget)?, budget)? {
            Vertex::SeriesObject(value) => Ok(value),
            _ => Err(Fault::invalid(InvalidCode::Reference, AT)),
        }
    }

    /// Admit syntax within the ordinary graph journal and complete key index.
    pub(crate) fn admit_series(
        &self,
        state: &mut State,
        draft: &SeriesObject,
        locals: &[LogicalId],
        pending: u64,
        budget: &mut Budget,
    ) -> Result<LogicalId, Fault> {
        let standalone = !budget.series_owned();
        if standalone {
            budget.work(1, AT)?;
        }
        draft.preflight(budget)?;
        let value = draft.resolve(&mut |reference| {
            Ok(self.handle(self.resolve(state, reference, locals, budget)?))
        })?;
        if standalone {
            let mut measure = Measure::new(4)?;
            measure.slots(value.coefficients.len())?;
            measure.scope(&value.scope, budget)?;
            for reference in std::iter::once(&value.centre).chain(&value.coefficients) {
                if let Operator::Rational(number) =
                    &state.expression(reference.logical_id(), budget)?.operator
                {
                    measure.rational(number)?;
                }
            }
            measure.pay(budget)?;
        }
        validate(state, &value, budget)?;
        let count = value.references().count();
        budget.check(BudgetKind::Edges, size(count, AT)?, AT)?;
        let mut edges = Vec::new();
        edges
            .try_reserve_exact(count)
            .map_err(|_| Fault::allocation(AT))?;
        for (index, dependency) in value.references().enumerate() {
            edges.push((
                dependency.logical_id(),
                Edge::Input(crate::graph::position_u32(index)?),
            ));
        }
        self.insert(
            state,
            Vertex::SeriesObject(Box::new(value)),
            &edges,
            pending,
            budget,
        )
    }
}

/// Validate full metadata without treating equal coefficient vectors as equal objects.
fn validate(state: &State, value: &SeriesObject<Handle>, budget: &mut Budget) -> Result<(), Fault> {
    budget.specialized(BudgetKind::JetOrder, u64::from(value.order - 1), false, AT)?;
    budget.specialized(BudgetKind::JetEntries, u64::from(value.order), true, AT)?;
    let Vertex::Solve(field) = state.node(value.field.logical_id(), budget)? else {
        return Err(Fault::invalid(InvalidCode::Reference, AT));
    };
    let SolveDraft::CoefficientDomain(field) = field.as_ref() else {
        return Err(Fault::invalid(InvalidCode::Reference, AT));
    };
    let mut supported = matches!(field, CoefficientDomainData::Rational);
    let context = state.context(value.context.logical_id(), budget)?;
    let header = context.header_id;
    let region = state.region(context.admissible, budget)?;
    if region.scope != value.scope {
        return Err(Fault::invalid(InvalidCode::Scope, AT));
    }
    let variable = state.expression(value.variable.logical_id(), budget)?;
    if variable.header != header || variable.scope != value.scope {
        return Err(Fault::invalid(InvalidCode::Scope, AT));
    }
    if variable.sort != Sort::Value(AtomicSort::Scalar(Field::Real))
        || !matches!(variable.operator, Operator::Free(_))
    {
        return Err(Fault::invalid(InvalidCode::SeriesUnsupported, AT));
    }
    for reference in std::iter::once(&value.centre).chain(value.coefficients.iter()) {
        let expression = state.expression(reference.logical_id(), budget)?;
        if expression.header != header || expression.scope != value.scope {
            return Err(Fault::invalid(InvalidCode::Scope, AT));
        }
        independent(
            state,
            reference.logical_id(),
            value.variable.logical_id(),
            budget,
        )?;
        let Operator::Rational(number) = &expression.operator else {
            supported = false;
            continue;
        };
        if expression.sort != Sort::Value(AtomicSort::Scalar(Field::Real)) {
            supported = false;
            continue;
        }
        let (numerator, denominator) = number.component_bits();
        budget.check(BudgetKind::ComponentBits, numerator.max(denominator), AT)?;
    }
    if !supported {
        return Err(Fault::invalid(InvalidCode::SeriesUnsupported, AT));
    }
    Ok(())
}

/// Independence is a scope condition, checked before coefficient capability.
fn independent(
    state: &State,
    root: LogicalId,
    variable: LogicalId,
    budget: &mut Budget,
) -> Result<(), Fault> {
    if root == variable {
        return Err(Fault::invalid(InvalidCode::Scope, AT));
    }
    // Admitted rational literals have no semantic children. Preserve their
    // existing admission schedule without constructing a traversal workspace.
    if matches!(
        state.expression(root, budget)?.operator,
        Operator::Rational(_)
    ) {
        return Ok(());
    }
    let previous = budget.reserve_temporary(64, AT)?;
    let result = independent_walk(state, root, variable, budget);
    budget.restore_limits(previous);
    result
}

/// Visit complete syntax dependencies, including attached values and original domains.
fn independent_walk(
    state: &State,
    root: LogicalId,
    variable: LogicalId,
    budget: &mut Budget,
) -> Result<(), Fault> {
    let coordinate = state.expression(variable, budget)?;
    let Operator::Free(key) = &coordinate.operator else {
        return Err(Fault::invalid(InvalidCode::Scope, AT));
    };
    let mut pending = Vec::new();
    pending
        .try_reserve_exact(1)
        .map_err(|_| Fault::allocation(AT))?;
    pending.push((root, 1_u64));
    while let Some((id, depth)) = pending.pop() {
        budget.check(BudgetKind::Depth, depth, AT)?;
        let node = state.node(id, budget)?;
        if let Vertex::Expression(expression) = node {
            if let Operator::Free(name) = &expression.operator
                && name == key
                && crate::header::embeds(state, expression.header, coordinate.header, budget)?
            {
                return Err(Fault::invalid(InvalidCode::Scope, AT));
            }
            if matches!(expression.operator, Operator::Rational(_)) {
                continue;
            }
        }
        // Canonical references occupy at least one byte; sixty-four times the
        // encoded extent covers both descriptor vectors and their dependencies.
        // Reservations accumulate conservatively until the walk returns.
        let (_, encoded) = crate::graph::vertex_key(node, state, budget)?;
        let bytes = size(encoded.len(), AT)?
            .checked_mul(64)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
        budget.reserve_temporary(bytes, AT)?;
        let children = crate::descriptor::children(state, id, budget)?;
        let frames = size(children.len(), AT)?
            .checked_mul(64)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
        budget.reserve_temporary(frames, AT)?;
        pending
            .try_reserve(children.len())
            .map_err(|_| Fault::allocation(AT))?;
        let next = depth
            .checked_add(1)
            .ok_or_else(|| Fault::capacity(BudgetKind::Depth, AT))?;
        pending.extend(children.into_iter().map(|(_, child)| (child, next)));
    }
    Ok(())
}

/// A malformed extent has no interpretation as a finite congruence.
const fn invalid() -> Fault {
    Fault::invalid(InvalidCode::Sort, AT)
}

/// Checked, occurrence-sensitive symbolic intake shared by formal series boundaries.
#[derive(Default)]
struct Measure(u64);

impl Measure {
    /// Initialize H with the fixed reference and ordered proof slots.
    fn new(handles: usize) -> Result<Self, Fault> {
        Ok(Self(size(handles, AT)?))
    }

    /// Reject an unrepresentable total before attempting the single remainder.
    fn add(&mut self, amount: u64) -> Result<(), Fault> {
        self.0 = self
            .0
            .checked_add(amount)
            .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?;
        Ok(())
    }

    /// Add the checked length of an occurrence inventory.
    fn slots(&mut self, count: usize) -> Result<(), Fault> {
        self.add(size(count, AT)?)
    }

    /// Count each binder frame and its members within the validated depth.
    fn scope(&mut self, scope: &Scope, budget: &mut Budget) -> Result<(), Fault> {
        crate::validation::scope_limit(scope, budget)?;
        self.slots(scope.len())?;
        for frame in scope {
            self.slots(frame.len())?;
        }
        Ok(())
    }

    /// Round the two mathematical components separately, including zero.
    fn rational(&mut self, value: &crate::number::Rational) -> Result<(), Fault> {
        for bits in <[u64; 2]>::from(value.component_bits()) {
            self.add(bits / 8 + u64::from(!bits.is_multiple_of(8)))?;
        }
        Ok(())
    }

    /// Authenticate one admitted object and inspect its exact coefficient payload.
    fn selected(&mut self, cas: &Cas, handle: &Handle, budget: &mut Budget) -> Result<(), Fault> {
        let value = cas.series_object(handle, budget)?;
        value.preflight(budget)?;
        self.slots(value.coefficients.len())?;
        for coefficient in &value.coefficients {
            self.rational(check::number(cas, coefficient, budget)?)?;
        }
        Ok(())
    }

    /// Include the supplied handle separately from its selected coefficient inventory.
    fn input(&mut self, cas: &Cas, handle: &Handle, budget: &mut Budget) -> Result<(), Fault> {
        self.add(1)?;
        self.selected(cas, handle, budget)
    }

    /// Bound outer rows even if every inner vector is empty.
    fn rows(&mut self, len: usize, budget: &Budget) -> Result<(), Fault> {
        budget.check(BudgetKind::JetEntries, size(len, AT)?, AT)?;
        self.slots(len)
    }

    /// Each supplied coefficient has a slot and independent rational content.
    fn vector(&mut self, items: &[crate::number::Rational], budget: &Budget) -> Result<(), Fault> {
        self.rows(items.len(), budget)?;
        for value in items {
            self.rational(value)?;
        }
        Ok(())
    }

    /// Count the complete seed and companion even at low output order.
    fn source(&mut self, value: &SourceCertificate, budget: &Budget) -> Result<(), Fault> {
        self.vector(&value.coefficients, budget)?;
        self.vector(&value.companion, budget)?;
        self.rows(value.units.len(), budget)?;
        for row in &value.units {
            self.rational(&row.integer)?;
            self.rational(&row.inverse)?;
        }
        Ok(())
    }

    /// Validate the total width before reading any coefficient.
    fn residual(&mut self, rows: &[ResidualRow], budget: &Budget) -> Result<(), Fault> {
        self.rows(rows.len(), budget)?;
        budget.check(
            BudgetKind::StagedPayloadBytes,
            size(rows.len(), AT)?.checked_mul(32).ok_or_else(invalid)?,
            AT,
        )?;
        let mut entries = 0_u64;
        for row in rows {
            entries = entries
                .checked_add(size(row.coefficients.len(), AT)?)
                .ok_or_else(invalid)?;
            budget.check(BudgetKind::JetEntries, entries, AT)?;
        }
        budget.check(
            BudgetKind::StagedPayloadBytes,
            entries.checked_mul(64).ok_or_else(invalid)?,
            AT,
        )?;
        for row in rows {
            self.vector(&row.coefficients, budget)?;
        }
        Ok(())
    }

    /// A convolution pair has four fixed rationals and no coefficient slots.
    fn product(&mut self, row: &SeriesProductRow) -> Result<(), Fault> {
        for number in [&row.left, &row.right, &row.product, &row.sum] {
            self.rational(number)?;
        }
        Ok(())
    }

    /// Use borrowed, typed certificate fields before the owned checking pass.
    fn certificate(&mut self, c: &SeriesCertificate, budget: &Budget) -> Result<(), Fault> {
        use SeriesCertificate as C;
        match c {
            C::Source(value) => self.source(value, budget)?,
            C::EvaluatedResidual { rows, .. } => self.residual(rows, budget)?,
            C::Coefficient { value, .. } => self.rational(value)?,
            C::Truncate { coefficients, .. } => self.vector(coefficients, budget)?,
            C::Add { rows, .. } | C::Scale { rows, .. } => {
                self.rows(rows.len(), budget)?;
                for row in rows {
                    for v in [&row.left, &row.right, &row.result] {
                        self.rational(v)?;
                    }
                }
            }
            C::Derive { rows, .. } => {
                self.rows(rows.len(), budget)?;
                for row in rows {
                    for v in [&row.input, &row.multiplier, &row.result] {
                        self.rational(v)?;
                    }
                }
            }
            C::Integrate { rows, .. } => {
                self.rows(rows.len(), budget)?;
                for row in rows {
                    for v in [&row.integer, &row.inverse, &row.input, &row.result] {
                        self.rational(v)?;
                    }
                }
            }
            C::Mul { rows, .. } | C::Reciprocal { rows, .. } => {
                if let C::Reciprocal {
                    constant, inverse, ..
                } = c
                {
                    self.rational(constant)?;
                    self.rational(inverse)?;
                }
                self.rows(rows.len(), budget)?;
                for row in rows {
                    self.product(row)?;
                }
            }
            C::Compose {
                zero,
                seed,
                powers,
                sums,
                ..
            } => {
                self.rational(zero)?;
                self.vector(seed, budget)?;
                self.rows(powers.len(), budget)?;
                self.rows(sums.len(), budget)?;
                for power in powers {
                    self.product(&power.row)?;
                }
                for row in sums {
                    self.product(row)?;
                }
            }
        }
        Ok(())
    }

    /// Select the order and operand occurrences authenticated by the claim.
    fn statement(
        &mut self,
        cas: &Cas,
        value: &SeriesStatement,
        budget: &mut Budget,
    ) -> Result<(), Fault> {
        use SeriesStatement as S;
        self.slots(value.objects().len())?;
        let n = match value {
            S::Add {
                left, right, order, ..
            }
            | S::Mul {
                left, right, order, ..
            }
            | S::Compose {
                left, right, order, ..
            } => {
                self.selected(cas, left, budget)?;
                self.selected(cas, right, budget)?;
                *order
            }
            S::Source(s) => {
                self.selected(cas, &s.output, budget)?;
                cas.series_object(&s.output, budget)?.order
            }
            S::EvaluatedResidual { subject, order, .. } => {
                self.selected(cas, subject.output(), budget)?;
                *order
            }
            _ => {
                let input = value.input();
                self.selected(cas, input, budget)?;
                let available = cas.series_object(input, budget)?.order;
                match value {
                    S::Scale { scalar, .. }
                    | S::Integrate {
                        constant: scalar, ..
                    } => {
                        if let Operator::Rational(r) = &cas
                            .state
                            .expression(cas.checked(scalar, budget)?, budget)?
                            .operator
                        {
                            self.rational(r)?;
                        }
                    }
                    _ => {}
                }
                match value {
                    S::Truncate { output, .. } => cas.series_object(output, budget)?.order,
                    S::Derive { .. } => available.checked_sub(1).ok_or_else(invalid)?,
                    S::Integrate { .. } => available.checked_add(1).ok_or_else(invalid)?,
                    _ => available,
                }
            }
        };
        if n > 0 {
            budget.check(BudgetKind::JetOrder, u64::from(n - 1), AT)?;
        }
        self.add(u64::from(n))
    }

    /// Atomically collect the non-entry part while retaining prior child spend.
    fn pay(self, budget: &mut Budget) -> Result<(), Fault> {
        let _phase = crate::work_observation::Scope::phase("series intake");
        crate::work_observation::observe!(budget, AT, { budget.work(self.0, AT) })
    }
}

/// Aggregate local realization at the owner boundary, including the refused prefix.
fn mirror(action: &'static str, unit: &'static str, count: u64, completed: bool) {
    tracing::event!(name:"nrz.layout",target:"nrz::work",tracing::Level::TRACE,
        family="cas.series",operation="formal series",tariff_revision=1_u64,
        phase="intake",action=action,count=count,unit=unit,
        outcome=if completed {"completed"} else {"refused"},complete=true,loss=false);
}

#[cfg(test)]
mod symbolic_controls {
    use super::*;
    use crate::budget::Limits;
    use crate::number::Rational;
    use crate::testing::common::TestResult;

    /// A repeated unit has one slot and two separately rounded components each time.
    #[test]
    fn supplied_inventory() -> TestResult {
        let budget = Budget::new(Limits::default())?;
        let mut measure = Measure::new(2)?;
        measure.residual(
            &[
                ResidualRow {
                    ordinal: 0,
                    coefficients: Vec::new(),
                },
                ResidualRow {
                    ordinal: 1,
                    coefficients: vec![Rational::one(), Rational::one()],
                },
            ],
            &budget,
        )?;
        assert_eq!(measure.0, 10);
        assert!(Measure(u64::MAX).add(1).is_err());
        Ok(())
    }

    /// Prior spend survives entry refusal, atomic remainder refusal and a nested leaf.
    #[test]
    fn series_entry_neighbors() -> TestResult {
        use crate::testing::work_trace::{observed, without_observation};
        for (limit, spent) in [(3, 3), (4, 4), (13, 4), (14, 14)] {
            let run = || -> TestResult<(bool, u64)> {
                let mut b = Budget::new(Limits {
                    work: limit,
                    ..Limits::default()
                })?;
                b.work(3, AT)?;
                let result = b.work(1, AT).and_then(|()| Measure(10).pay(&mut b));
                if result.is_ok() {
                    b.with_series_owner(|b| {
                        assert!(b.series_owned());
                        Ok(())
                    })?;
                    assert!(!b.series_owned());
                }
                Ok((result.is_ok(), b.usage().work))
            };
            let plain = without_observation(run)?;
            let (traced, report) = observed(128, run);
            assert_eq!(plain, traced?);
            assert_eq!(plain, (limit == 14, spent));
            assert!(report.complete);
            let (limited, loss) = observed(0, run);
            assert_eq!(plain, limited?);
            assert!(!loss.complete);
        }
        Ok(())
    }
}

#[cfg(test)]
mod frame_inventory {
    use super::*;
    use crate::testing::common::TestResult;

    /// One frame with two real positions adds three units after entry.
    #[test]
    fn series_binder_inventory() -> TestResult {
        use crate::budget::Limits;
        let scope = vec![vec![AtomicSort::Scalar(Field::Real); 2]];
        // Ordinary validation spends four before the frame and two slots are collected.
        let exact = 8;
        for work in [exact - 1, exact] {
            let mut budget = Budget::new(Limits {
                work,
                ..Limits::default()
            })?;
            budget.work(1, AT)?;
            let mut intake = Measure::new(0)?;
            intake.scope(&scope, &mut budget)?;
            assert_eq!(intake.pay(&mut budget).is_ok(), work == exact);
            assert_eq!(
                budget.usage().work,
                if work == exact { exact } else { exact - 3 }
            );
        }
        Ok(())
    }
}
