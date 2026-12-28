// SPDX-License-Identifier: AGPL-3.0-only
//! A closed masked application retains one funded phase use and ordered row map.

use std::{marker::PhantomData, mem::size_of};

use nrz_bindings::{
    Budget, ManagedInventory, ManagedRole, ManagedSymbol, readings::algebra::Location,
};
use nrz_scalar::Scalar;

use super::{
    FrozenPhase, OriginalSource, PreparedPhaseOperation, RetainedPhase,
    payload::{PhaseCellOutcome, PhaseRetained, PhaseRowStatus, PhaseScratch},
};
use crate::{
    ExecutionLimits, Heap,
    loan::{
        ExternalPinSelection, LoanError,
        retained_sincos::payload::{Detached, MemberInventory, RetainedPayload},
    },
    prepared_numerical_input::SourceUse,
    storage::Format,
};

/// Exact wrapper charge for the sealed member application.
const AT: Location = Location::new("masked phase native admission");

/// One direct published value/error dependency for an original coordinate.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PhasePublishedDependency {
    /// Historical value use and channel.
    pub value: ExternalPinSelection,
    /// Historical numerical-error use and channel.
    pub error: ExternalPinSelection,
}

/// One original row of a phase cover mapped to an alternative cell.
#[derive(Debug)]
pub(in crate::loan) struct PhaseRowRequest<P: Scalar> {
    /// Ordinal in the retained original chart cover.
    pub(in crate::loan) ordinal: usize,
    /// The scalar format remains part of the closed request.
    pub(in crate::loan) format: PhantomData<P>,
}

/// Counted application shape before any native allocation.
#[derive(Clone, Copy, Debug)]
pub(in crate::loan) struct PhasePlan {
    /// Parent cell capacity.
    pub(in crate::loan) capacity: usize,
    /// Reserved alternative cells.
    pub(in crate::loan) alternatives: usize,
    /// Parent mask words.
    pub(in crate::loan) parent_words: usize,
    /// Maximum parent cells permitted to have qualified source coverage.
    pub(in crate::loan) declared_ready: usize,
}

/// One format-specific, application-owned request before native reservation.
#[derive(Debug)]
pub(in crate::loan) struct MemberRequest<P: Scalar> {
    /// Original funded consumer operation.
    pub(in crate::loan) operation: PreparedPhaseOperation,
    /// Sole noncloneable retained use.
    pub(in crate::loan) law: RetainedPhase,
    /// Parent-cell capacity.
    pub(in crate::loan) capacity: usize,
    /// Declared upper bound on ready parent cells.
    pub(in crate::loan) declared_ready: usize,
    /// Positive component extent.
    pub(in crate::loan) components: usize,
    /// Maximum original chart rows per component.
    pub(in crate::loan) max_rows: usize,
    /// Original row ordinal or inactive hole in parent/component/row order.
    pub(in crate::loan) rows: Vec<Option<PhaseRowRequest<P>>>,
    /// Two ordered application-owned value/error source selections.
    pub(in crate::loan) dependencies: [PhasePublishedDependency; 2],
    /// Requested maximum row error.
    pub(in crate::loan) epsilon: P,
    /// Explicit finite per-parent and complete-output execution bound.
    pub(in crate::loan) limits: ExecutionLimits,
}

/// Closed binary format of one masked phase application.
#[derive(Debug)]
pub struct PhaseApplicationRequest {
    /// Only the two supported scalar formats can enter native admission.
    pub(in crate::loan) inner: Application,
}

/// Private format selection keeps the request's owned uses sealed.
#[derive(Debug)]
pub(in crate::loan) enum Application {
    /// Binary32 source and output rows.
    Binary32(Box<MemberRequest<f32>>),
    /// Binary64 source and output rows.
    Binary64(Box<MemberRequest<f64>>),
}

impl PhaseApplicationRequest {
    /// Store the original binary32 request; admission checks it before allocation.
    #[must_use]
    #[expect(
        clippy::too_many_arguments,
        reason = "the original row map and source pair remain distinct"
    )]
    pub fn binary32(
        operation: PreparedPhaseOperation,
        law: RetainedPhase,
        capacity: usize,
        declared_ready: usize,
        components: usize,
        max_rows: usize,
        rows: Vec<Option<usize>>,
        dependencies: [PhasePublishedDependency; 2],
        epsilon: f32,
        limits: ExecutionLimits,
    ) -> Self {
        Self {
            inner: Application::Binary32(Box::new(MemberRequest::new(
                operation,
                law,
                capacity,
                declared_ready,
                components,
                max_rows,
                rows,
                dependencies,
                epsilon,
                limits,
            ))),
        }
    }

    /// Store the original binary64 request; admission checks it before allocation.
    #[must_use]
    #[expect(
        clippy::too_many_arguments,
        reason = "the original row map and source pair remain distinct"
    )]
    pub fn binary64(
        operation: PreparedPhaseOperation,
        law: RetainedPhase,
        capacity: usize,
        declared_ready: usize,
        components: usize,
        max_rows: usize,
        rows: Vec<Option<usize>>,
        dependencies: [PhasePublishedDependency; 2],
        epsilon: f64,
        limits: ExecutionLimits,
    ) -> Self {
        Self {
            inner: Application::Binary64(Box::new(MemberRequest::new(
                operation,
                law,
                capacity,
                declared_ready,
                components,
                max_rows,
                rows,
                dependencies,
                epsilon,
                limits,
            ))),
        }
    }

    /// Scalar format of the retained source and four fresh destinations.
    pub(in crate::loan) const fn format(&self) -> Format {
        match self.inner {
            Application::Binary32(_) => Format::Binary32,
            Application::Binary64(_) => Format::Binary64,
        }
    }

    /// Recompute the checked parent and alternative capacity.
    pub(in crate::loan) fn plan(&self) -> Result<PhasePlan, LoanError> {
        match &self.inner {
            Application::Binary32(member) => member.plan(),
            Application::Binary64(member) => member.plan(),
        }
    }

    /// Whether one mapped alternative names an original checked row.
    pub(in crate::loan) fn active_at(&self, index: usize) -> bool {
        match &self.inner {
            Application::Binary32(member) => member.rows.get(index).is_some_and(Option::is_some),
            Application::Binary64(member) => member.rows.get(index).is_some_and(Option::is_some),
        }
    }

    /// Request-owned row backing moves into the retained member.
    pub(in crate::loan) const fn row_capacity(&self) -> usize {
        match &self.inner {
            Application::Binary32(member) => member.rows.capacity(),
            Application::Binary64(member) => member.rows.capacity(),
        }
    }

    /// Exact common-permit addition for the one member payload.
    pub(in crate::loan) fn inventory(&self) -> Result<MemberInventory, LoanError> {
        match &self.inner {
            Application::Binary32(member) => member.inventory(),
            Application::Binary64(member) => member.inventory(),
        }
    }

    /// Authenticate the exact account and funded law use before live sources.
    pub(in crate::loan) fn authenticate_ownership(
        &self,
        heap: &Heap,
        account: u64,
        budget: &mut Budget,
    ) -> Result<PhasePlan, LoanError> {
        match &self.inner {
            Application::Binary32(member) => member.authenticate_ownership(heap, account, budget),
            Application::Binary64(member) => member.authenticate_ownership(heap, account, budget),
        }
    }

    /// Check row demand and the declared ready bound before native reservation.
    pub(in crate::loan) fn validate_roots(
        &self,
        roots: &[bool],
        sources_ready: bool,
    ) -> Result<(), LoanError> {
        match &self.inner {
            Application::Binary32(member) => member.validate_roots(roots, sources_ready),
            Application::Binary64(member) => member.validate_roots(roots, sources_ready),
        }
    }

    /// Reject a source or destination alias before any native reservation.
    pub(in crate::loan) fn check_fresh(
        &self,
        selected: &[ManagedSymbol],
        inventory: &ManagedInventory,
    ) -> Result<(), LoanError> {
        match &self.inner {
            Application::Binary32(member) => member.check_fresh(selected, inventory),
            Application::Binary64(member) => member.check_fresh(selected, inventory),
        }
    }

    /// Authenticate direct historical uses without output-channel target edges.
    pub(in crate::loan) fn authenticate_sources<U: SourceUse>(
        &self,
        uses: &[U],
        account: u64,
        budget: &mut Budget,
        inspected: &mut u64,
    ) -> Result<bool, LoanError> {
        match &self.inner {
            Application::Binary32(member) => {
                member.authenticate_sources(uses, account, budget, inspected)
            }
            Application::Binary64(member) => {
                member.authenticate_sources(uses, account, budget, inspected)
            }
        }
    }
}

impl<P: Scalar + 'static> MemberRequest<P> {
    #[expect(
        clippy::too_many_arguments,
        reason = "the closed source and map are distinct"
    )]
    fn new(
        operation: PreparedPhaseOperation,
        law: RetainedPhase,
        capacity: usize,
        declared_ready: usize,
        components: usize,
        max_rows: usize,
        rows: Vec<Option<usize>>,
        dependencies: [PhasePublishedDependency; 2],
        epsilon: P,
        limits: ExecutionLimits,
    ) -> Self {
        Self {
            operation,
            law,
            capacity,
            declared_ready,
            components,
            max_rows,
            rows: rows
                .into_iter()
                .map(|row| {
                    row.map(|ordinal| PhaseRowRequest {
                        ordinal,
                        format: PhantomData,
                    })
                })
                .collect(),
            dependencies,
            epsilon,
            limits,
        }
    }

    fn plan(&self) -> Result<PhasePlan, LoanError> {
        if self.components == 0 || self.max_rows == 0 || self.declared_ready > self.capacity {
            return Err(LoanError::LayoutMismatch);
        }
        let alternatives = self
            .capacity
            .checked_mul(self.components)
            .and_then(|n| n.checked_mul(self.max_rows))
            .ok_or(LoanError::CountOverflow)?;
        if self.rows.len() != alternatives || !self.epsilon.is_finite() || self.epsilon < P::ZERO {
            return Err(LoanError::LayoutMismatch);
        }
        let degree = match self.law.frozen()? {
            super::FrozenLaw::Binary32(law) => law.preparation.candidate().degree(),
            super::FrozenLaw::Binary64(law) => law.preparation.candidate().degree(),
        };
        let row_work = degree
            .checked_mul(4)
            .and_then(|n| n.checked_add(576))
            .ok_or(LoanError::CountOverflow)?;
        let invocation = self
            .components
            .checked_mul(self.max_rows)
            .and_then(|n| n.checked_mul(row_work))
            .ok_or(LoanError::CountOverflow)?;
        let output = alternatives
            .checked_mul(4)
            .ok_or(LoanError::CountOverflow)?;
        self.limits
            .check(1, invocation.max(output))
            .map_err(|_| LoanError::UnsupportedContract)?;
        Ok(PhasePlan {
            capacity: self.capacity,
            alternatives,
            parent_words: self.capacity.div_ceil(64),
            declared_ready: self.declared_ready,
        })
    }

    fn validate_roots(&self, roots: &[bool], sources_ready: bool) -> Result<(), LoanError> {
        let plan = self.plan()?;
        if roots.len()
            != plan
                .alternatives
                .checked_mul(4)
                .ok_or(LoanError::CountOverflow)?
        {
            return Err(LoanError::LayoutMismatch);
        }
        let per_parent = self
            .components
            .checked_mul(self.max_rows)
            .ok_or(LoanError::CountOverflow)?;
        let mut actual_ready = 0_usize;
        for cell in 0..plan.capacity {
            let start = cell
                .checked_mul(per_parent)
                .ok_or(LoanError::CountOverflow)?;
            let end = start
                .checked_add(per_parent)
                .ok_or(LoanError::CountOverflow)?;
            let mut demanded = false;
            for index in start..end {
                let root = roots[index];
                let same_root =
                    (1..4).all(|channel| roots[channel * plan.alternatives + index] == root);
                if !same_root || (root && self.rows[index].is_none()) {
                    return Err(LoanError::LayoutMismatch);
                }
                demanded |= root;
            }
            actual_ready += usize::from(demanded && sources_ready);
        }
        if actual_ready > plan.declared_ready {
            return Err(LoanError::LayoutMismatch);
        }
        Ok(())
    }

    fn inventory(&self) -> Result<MemberInventory, LoanError> {
        let plan = self.plan()?;
        let format = Format::of::<P>();
        let core_bytes = Detached::bytes(self.capacity, 6, format)?
            .checked_add(size_of::<PhaseScratch<P>>())
            .ok_or(LoanError::ByteOverflow)?;
        let bundle_bytes = size_of::<RetainedPayload>()
            .checked_add(size_of::<crate::loan::retained_law::RetainedLawAttachment>())
            .and_then(|n| n.checked_add(size_of::<PhaseRetained<P>>()))
            .and_then(|n| {
                n.checked_add(
                    self.rows
                        .capacity()
                        .checked_mul(size_of::<Option<PhaseRowRequest<P>>>())?,
                )
            })
            .and_then(|n| n.checked_add(self.capacity.checked_mul(size_of::<PhaseCellOutcome>())?))
            .and_then(|n| {
                n.checked_add(plan.alternatives.checked_mul(size_of::<PhaseRowStatus>())?)
            })
            .ok_or(LoanError::ByteOverflow)?;
        let allocations = 5_usize
            .checked_add(2 * usize::from(plan.parent_words != 0))
            .and_then(|n| n.checked_add(usize::from(self.capacity != 0)))
            .and_then(|n| n.checked_add(usize::from(plan.alternatives != 0)))
            .and_then(|n| n.checked_add(usize::from(self.rows.capacity() != 0)))
            .ok_or(LoanError::CountOverflow)?;
        let initialization = plan
            .parent_words
            .checked_mul(2)
            .and_then(|n| n.checked_add(self.capacity))
            .and_then(|n| n.checked_add(plan.alternatives))
            .ok_or(LoanError::CountOverflow)?;
        Ok(MemberInventory {
            core_bytes,
            bundle_bytes,
            elements: 0,
            allocations,
            initialization,
            edges: 1,
        })
    }

    fn authenticate_ownership(
        &self,
        heap: &Heap,
        account: u64,
        budget: &mut Budget,
    ) -> Result<PhasePlan, LoanError> {
        let local = self
            .rows
            .len()
            .checked_add(3)
            .ok_or(LoanError::CountOverflow)?;
        budget.work(
            u64::try_from(local).map_err(|_| LoanError::CountOverflow)?,
            AT,
        )?;
        self.law.authenticate_account_id(account)?;
        let law_format = self.law.format()?;
        let expected_format = match Format::of::<P>() {
            Format::Binary32 => 32,
            Format::Binary64 => 64,
        };
        if law_format != expected_format {
            return Err(LoanError::TargetMismatch);
        }
        self.law.authenticate_current(heap)?;
        let frozen = self.law.frozen()?;
        let authority = frozen.authority();
        self.operation
            .authenticate(&self.law, authority.input().meaning().angle(), budget)
            .map_err(|error| match error {
                super::RetainedPhaseError::Loan(error) => error,
                _ => LoanError::TargetMismatch,
            })?;
        let plan = self.plan()?;
        let row_count = frozen.seal().rows;
        if self
            .rows
            .iter()
            .flatten()
            .any(|row| row.ordinal >= row_count)
        {
            return Err(LoanError::TargetMismatch);
        }
        Ok(plan)
    }

    fn check_fresh(
        &self,
        selected: &[ManagedSymbol],
        inventory: &ManagedInventory,
    ) -> Result<(), LoanError> {
        let destinations = selected
            .iter()
            .map(|symbol| match symbol {
                ManagedSymbol::Quantity(quantity) => Ok(quantity),
                ManagedSymbol::Parameter(_) => Err(LoanError::TargetMismatch),
            })
            .collect::<Result<Vec<_>, _>>()?;
        if destinations.len() != 4 {
            return Err(LoanError::LayoutMismatch);
        }
        let channels = inventory.channels();
        if channels.len() != 4 {
            return Err(LoanError::LayoutMismatch);
        }
        for (index, (channel, destination)) in channels.iter().zip(&destinations).enumerate() {
            let endpoint = index < 2;
            let role = if endpoint {
                ManagedRole::Value
            } else {
                ManagedRole::NumericalError
            };
            let targeted = endpoint
                || (destinations[index - 2].shares_graph(destination)
                    && destination.target() == Some(destinations[index - 2].node()));
            let described =
                !endpoint || destination.check_descriptor(self.operation.angle()).is_ok();
            if channel.role() != role || !targeted || !described {
                return Err(LoanError::TargetMismatch);
            }
        }
        for (index, destination) in destinations.iter().enumerate() {
            if destinations[..index]
                .iter()
                .any(|prior| destination.node() == prior.node() && destination.shares_graph(prior))
            {
                return Err(LoanError::TargetMismatch);
            }
        }
        let frozen = self.law.frozen()?;
        match frozen {
            super::FrozenLaw::Binary32(law) => fresh_from_source(law, &destinations),
            super::FrozenLaw::Binary64(law) => fresh_from_source(law, &destinations),
        }
    }

    fn authenticate_sources<U: SourceUse>(
        &self,
        uses: &[U],
        account: u64,
        budget: &mut Budget,
        inspected: &mut u64,
    ) -> Result<bool, LoanError> {
        let local = uses.len().checked_add(4).ok_or(LoanError::CountOverflow)?;
        crate::loan::charge(budget, local)?;
        for use_record in uses {
            if use_record.original_account()? != account {
                return Err(LoanError::ForeignAccount);
            }
        }
        let frozen = self.law.frozen()?;
        match frozen {
            super::FrozenLaw::Binary32(law) => {
                direct_sources(law, &self.dependencies, uses, inspected)
            }
            super::FrozenLaw::Binary64(law) => {
                direct_sources(law, &self.dependencies, uses, inspected)
            }
        }
    }
}

/// Check both coordinate pairs against their frozen numerical declarations.
fn direct_sources<P: Scalar + 'static, U: SourceUse>(
    frozen: &FrozenPhase<P>,
    dependencies: &[PhasePublishedDependency; 2],
    uses: &[U],
    inspected: &mut u64,
) -> Result<bool, LoanError> {
    let mut covered = true;
    for (index, dependency) in dependencies.iter().enumerate() {
        *inspected += 1;
        let (symbols, entry) = match &frozen.original {
            OriginalSource::RealPair { .. } => {
                let map = frozen
                    .maps
                    .as_ref()
                    .ok_or(LoanError::TargetMismatch)?
                    .get(index)
                    .ok_or(LoanError::TargetMismatch)?;
                let leaf = map.leaves().first().ok_or(LoanError::TargetMismatch)?;
                if map.leaves().len() != 1 {
                    return Err(LoanError::UnsupportedContract);
                }
                (&leaf.symbols, leaf.selection)
            }
            OriginalSource::ComplexComponents { components, .. } => (
                components.symbols(index).ok_or(LoanError::TargetMismatch)?,
                components
                    .selection(index)
                    .ok_or(LoanError::TargetMismatch)?,
            ),
            OriginalSource::ComplexReading(_) => return Err(LoanError::UnsupportedContract),
        };
        let value = uses
            .get(dependency.value.use_ordinal())
            .ok_or(LoanError::TargetMismatch)?;
        let error = uses
            .get(dependency.error.use_ordinal())
            .ok_or(LoanError::TargetMismatch)?;
        let format = Format::of::<P>();
        if value.selected_format(dependency.value.channel())? != format
            || error.selected_format(dependency.error.channel())? != format
        {
            return Err(LoanError::LayoutMismatch);
        }
        if !value.same_publication(error) {
            return Err(LoanError::TargetMismatch);
        }
        if index != 0 {
            let prior_symbols = match &frozen.original {
                OriginalSource::RealPair { .. } => frozen
                    .maps
                    .as_ref()
                    .and_then(|maps| maps.first())
                    .and_then(|map| map.leaves().first())
                    .map(|leaf| &leaf.symbols)
                    .ok_or(LoanError::TargetMismatch)?,
                OriginalSource::ComplexComponents { components, .. } => {
                    components.symbols(0).ok_or(LoanError::TargetMismatch)?
                }
                OriginalSource::ComplexReading(_) => return Err(LoanError::UnsupportedContract),
            };
            let same_source = symbols.value().node() == prior_symbols.value().node()
                && symbols.value().shares_graph(prior_symbols.value());
            if same_source {
                let prior = uses
                    .get(dependencies[0].value.use_ordinal())
                    .ok_or(LoanError::TargetMismatch)?;
                if !value.same_publication(prior) {
                    return Err(LoanError::TargetMismatch);
                }
            }
        }
        let error_symbol = symbols.error().ok_or(LoanError::TargetMismatch)?;
        covered &= value.qualified_external(
            dependency.value.channel(),
            &ManagedSymbol::Quantity(symbols.value().clone()),
            entry,
        )?;
        covered &= error.qualified_external(
            dependency.error.channel(),
            &ManagedSymbol::Quantity(error_symbol.clone()),
            entry,
        )?;
    }
    Ok(covered)
}

/// Compare all four destinations to the frozen value and error symbols.
fn fresh_from_source<P: Scalar + 'static>(
    frozen: &FrozenPhase<P>,
    destinations: &[&nrz_bindings::QuantitySymbol],
) -> Result<(), LoanError> {
    let source_symbols: Vec<&nrz_bindings::QuantitySymbol> = match &frozen.original {
        OriginalSource::RealPair { .. } => frozen
            .maps
            .as_ref()
            .ok_or(LoanError::TargetMismatch)?
            .iter()
            .flat_map(|map| map.leaves().iter())
            .flat_map(|leaf| {
                [Some(leaf.symbols.value()), leaf.symbols.error()]
                    .into_iter()
                    .flatten()
            })
            .collect(),
        OriginalSource::ComplexComponents { components, .. } => (0..2)
            .filter_map(|index| components.symbols(index))
            .flat_map(|symbols| {
                [Some(symbols.value()), symbols.error()]
                    .into_iter()
                    .flatten()
            })
            .collect(),
        OriginalSource::ComplexReading(_) => return Err(LoanError::UnsupportedContract),
    };
    if destinations.iter().any(|destination| {
        source_symbols
            .iter()
            .any(|source| destination.node() == source.node() && destination.shares_graph(source))
    }) {
        return Err(LoanError::TargetMismatch);
    }
    Ok(())
}
