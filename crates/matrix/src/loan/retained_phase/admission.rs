// SPDX-License-Identifier: AGPL-3.0-only
//! Managed owner and first use are admitted together after checked preparation.

#![allow(
    clippy::missing_docs_in_private_items,
    reason = "sealed owner internals are documented by their enclosing records"
)]

use std::rc::Rc;

use nrz_bindings::{
    Budget, CheckedPhasePreparation, CheckedPhasePreparationAuthority, PhasePreparationRequest,
    readings::algebra::{Location, limits::BudgetKind},
};
use nrz_scalar::{ArithmeticContext, Scalar};

use super::{
    FrozenLaw, FrozenPhase, OriginalSource, PhasePreparationSpec, PhaseSourceSpec,
    PreparedPhaseOwner, PreparedPhaseUseRecord, RetainedPhase, RetainedPhaseError,
};
use crate::{
    Heap, PreparedPublishedNumericalInput,
    heap::resources::{ResourcePermit, ResourcePlan, ResourcePolicy, add},
    loan::{
        ExecutionAccount, LoanError, charge,
        preparation::Preparation,
        rc_bytes,
        registry::{AllocationKind, CleanupReceipt, Debit, DebitOwner, Token},
    },
};

const AT: Location = Location::new("retained phase owner admission");

/// Vacant owner/use slots and a complete resource permit.
pub(super) struct Plan {
    slots: [usize; 2],
    capacity: usize,
    revision: u64,
    permit: ResourcePermit,
    cleanup: CleanupReceipt,
}

impl Plan {
    pub(super) fn new(
        heap: &Heap,
        account: u64,
        evidence: Option<usize>,
        receipt: u64,
        budget: &mut Budget,
    ) -> Result<Self, LoanError> {
        let count = 1 + usize::from(evidence.is_some());
        let allocation_bound = count + 1;
        let edge_bound = 1;
        charge(
            budget,
            add(add(add(1, count)?, allocation_bound)?, edge_bound)?,
        )?;
        let slots = heap.loans.vacant_inventory::<2>(count)?;
        let capacity = add(slots[count - 1], 1)?.max(heap.loans.debits.capacity());
        heap.limits.check_inventory_records(capacity)?;
        let (growth, old) =
            crate::loan::lifecycle::admission::growth(&heap.loans.debits, capacity)?;
        let owner = evidence.map_or(Ok(0), |bytes| add(rc_bytes::<PreparedPhaseOwner>(), bytes))?;
        let retained = add(add(owner, rc_bytes::<PreparedPhaseUseRecord>())?, growth)?;
        let scratch = old.checked_mul(2).ok_or(LoanError::ByteOverflow)?;
        let staged = add(retained, scratch)?;
        let revision = heap.loans.next_revision()?;
        budget.check(
            BudgetKind::StagedPayloadBytes,
            u64::try_from(staged).map_err(|_| LoanError::ByteOverflow)?,
            AT,
        )?;
        let mut permit = heap.preflight_resources(
            ResourcePlan {
                retained,
                scratch,
                ..ResourcePlan::default()
            },
            ResourcePolicy::from_budget(budget),
        )?;
        permit.account = Some(account);
        let cleanup = CleanupReceipt {
            identity: receipt,
            allocations: count + usize::from(growth != 0),
            records: count,
            edges: 1,
        };
        charge(budget, count + allocation_bound + edge_bound)?;
        Ok(Self {
            slots,
            capacity,
            revision,
            permit,
            cleanup,
        })
    }

    pub(super) fn allocate(
        self,
        heap: &mut Heap,
        account: u64,
    ) -> Result<(Preparation, [usize; 2], u64), LoanError> {
        self.permit.storage(heap.storage.epoch())?;
        if self.permit.scope != heap.scope || self.permit.account != Some(account) {
            return Err(LoanError::ForeignOwner);
        }
        let mut guard = Preparation::new(self.cleanup);
        crate::loan::lifecycle::admission::grow_tracked(
            &mut heap.loans.debits,
            self.capacity,
            &mut guard,
        )?;
        Ok((guard, self.slots, self.revision))
    }
}

/// Check and freeze one ordered two-coordinate source before owner allocation.
#[expect(
    clippy::too_many_lines,
    reason = "the source variants retain one shared admission envelope"
)]
fn prepared<P: Scalar + 'static>(
    authority: Rc<CheckedPhasePreparationAuthority>,
    request: PhasePreparationRequest<'_, P>,
    source: &PhaseSourceSpec<'_, P>,
    context: &ArithmeticContext,
    budget: &mut Budget,
) -> Result<FrozenPhase<P>, RetainedPhaseError> {
    let rows = request.rows.len();
    let corners = request
        .rows
        .iter()
        .try_fold(0_usize, |n, row| n.checked_add(row.corners.len()))
        .ok_or(LoanError::CountOverflow)?;
    charge(
        budget,
        rows.checked_mul(2)
            .and_then(|n| n.checked_add(corners))
            .and_then(|n| n.checked_add(1))
            .ok_or(LoanError::CountOverflow)?,
    )?;
    let (original, maps) = match source {
        PhaseSourceSpec::RealPair {
            owner,
            coordinates,
            semantic,
            bindings,
            envelopes,
        } => {
            authority
                .input()
                .meaning()
                .correspondence()
                .check_expected_real(owner, coordinates[0], coordinates[1], budget)?;
            if bindings.iter().any(|row| row.len() != 1)
                || semantic.iter().any(|source| source.direct_leaf().is_none())
            {
                return Err(LoanError::UnsupportedContract.into());
            }
            let first = PreparedPublishedNumericalInput::new(
                Rc::clone(semantic[0]),
                semantic[0].original_owner(),
                bindings[0],
                envelopes[0],
                context,
                budget,
            )?;
            let second = PreparedPublishedNumericalInput::new(
                Rc::clone(semantic[1]),
                semantic[1].original_owner(),
                bindings[1],
                envelopes[1],
                context,
                budget,
            )?;
            let maps = [first, second];
            (
                OriginalSource::RealPair {
                    owner: Rc::clone(owner),
                    coordinates: [Rc::clone(coordinates[0]), Rc::clone(coordinates[1])],
                },
                Some(maps),
            )
        }
        PhaseSourceSpec::ComplexReading { reading } => {
            authority.check_expected_complex_reading(reading, budget)?;
            (OriginalSource::ComplexReading(Rc::clone(reading)), None)
        }
        PhaseSourceSpec::ComplexComponents {
            reading,
            components,
            envelopes,
        } => {
            if envelopes
                .iter()
                .any(|envelope| !envelope.diameter.is_finite() || envelope.diameter < P::ZERO)
            {
                return Err(LoanError::UnsupportedContract.into());
            }
            components.check_expected(&authority, reading, budget)?;
            (
                OriginalSource::ComplexComponents {
                    reading: Rc::clone(reading),
                    components: Rc::clone(components),
                    envelopes: Box::new(*envelopes),
                },
                None,
            )
        }
    };
    authority.check_expected(authority.input().meaning(), budget)?;
    let preparation = CheckedPhasePreparation::new(authority, request, context, budget)?;
    let matching = preparation.rows().iter().all(|row| match &original {
        OriginalSource::RealPair { .. } => row.support.sources().is_some_and(|sources| {
            maps.as_ref().is_some_and(|maps| {
                sources
                    .iter()
                    .zip(maps)
                    .all(|(source, map)| Rc::ptr_eq(source, map.source()))
            })
        }),
        OriginalSource::ComplexComponents { reading, .. } => row
            .support
            .complex_source()
            .is_some_and(|source| Rc::ptr_eq(source, reading)),
        OriginalSource::ComplexReading(reading) => row
            .support
            .complex_source()
            .is_some_and(|source| Rc::ptr_eq(source, reading)),
    });
    if !matching {
        return Err(nrz_bindings::PhaseCorrespondenceError::Source.into());
    }
    Ok(FrozenPhase {
        preparation,
        maps,
        original,
    })
}

impl Heap {
    /// Freeze one complete checked phase candidate and its source schedules.
    ///
    /// No sampled publication version or live incidence is selected here.
    ///
    /// # Errors
    /// Refuses substituted original evidence, unsupported source schedules or
    /// any exhausted child or managed owner resource.
    pub fn prepare_retained_phase(
        &mut self,
        authority: &Rc<CheckedPhasePreparationAuthority>,
        spec: PhasePreparationSpec<'_>,
        context: &ArithmeticContext,
        account: &mut ExecutionAccount,
    ) -> Result<RetainedPhase, RetainedPhaseError> {
        let (frozen, shells) = account.ledger.with_work_phase(
            crate::loan::FAMILY,
            "phase law admission",
            |budget| {
                let frozen = match spec {
                    PhasePreparationSpec::Binary32 { request, source } => FrozenLaw::Binary32(
                        prepared(Rc::clone(authority), request, &source, context, budget)?,
                    ),
                    PhasePreparationSpec::Binary64 { request, source } => FrozenLaw::Binary64(
                        prepared(Rc::clone(authority), request, &source, context, budget)?,
                    ),
                };
                let evidence = frozen.evidence_bytes()?;
                let seal = frozen.seal();
                let shells = authority.with_retained_graph(budget, |budget| {
                    shells(self, account.identity, evidence, budget, seal)
                })?;
                Ok::<_, RetainedPhaseError>((frozen, shells))
            },
        )?;
        let mut shells = shells;
        Rc::get_mut(&mut shells.owner)
            .ok_or(LoanError::WrongLoan)?
            .payload = Some(frozen);
        Rc::get_mut(&mut shells.use_record)
            .ok_or(LoanError::WrongLoan)?
            .owner = Some(Rc::clone(&shells.owner));
        install_owner(self, &shells.owner);
        super::retention::install_use(self, &shells.use_record, shells.owner.identity);
        self.loans.revision = shells.revision;
        Ok(RetainedPhase {
            record: shells.use_record,
        })
    }
}

struct Shells {
    owner: Rc<PreparedPhaseOwner>,
    use_record: Rc<PreparedPhaseUseRecord>,
    revision: u64,
}

fn shells(
    heap: &mut Heap,
    account: u64,
    evidence: usize,
    budget: &mut Budget,
    seal: super::Seal,
) -> Result<Shells, LoanError> {
    charge(budget, 1)?;
    let identity = super::super::retained_expm1::LawIdentity {
        scope: heap.scope,
        account,
        owner: super::identity()?,
    };
    let use_identity = super::identity()?;
    let receipt = super::identity()?;
    let plan = Plan::new(heap, account, Some(evidence), receipt, budget)?;
    let (mut guard, slots, revision) = plan.allocate(heap, account)?;
    #[cfg(test)]
    crate::loan::fault::before()?;
    let mut owner = Rc::new(PreparedPhaseOwner {
        payload: None,
        identity,
        evidence,
        token: Token {
            slot: slots[0],
            key: identity.owner,
            receipt,
        },
        cleanup: CleanupReceipt::empty(receipt),
    });
    guard.acquired(false)?;
    #[cfg(test)]
    crate::loan::fault::before()?;
    let mut use_record = Rc::new(PreparedPhaseUseRecord {
        owner: None,
        binding: super::Binding {
            identity,
            use_identity,
            seal,
        },
        token: Token {
            slot: slots[1],
            key: use_identity,
            receipt,
        },
        cleanup: CleanupReceipt::empty(receipt),
    });
    guard.acquired(false)?;
    let mut cleanup = guard.finish()?;
    Rc::get_mut(&mut owner).ok_or(LoanError::WrongLoan)?.cleanup = CleanupReceipt {
        identity: receipt,
        allocations: 1,
        records: 1,
        edges: 0,
    };
    cleanup.allocations -= 1;
    cleanup.records -= 1;
    Rc::get_mut(&mut use_record)
        .ok_or(LoanError::WrongLoan)?
        .cleanup = cleanup;
    Ok(Shells {
        owner,
        use_record,
        revision,
    })
}

fn install_owner(heap: &mut Heap, owner: &Rc<PreparedPhaseOwner>) {
    if owner.payload.is_some() {
        heap.loans.install(
            owner.token.slot,
            Debit {
                kind: AllocationKind::PhaseOwner {
                    witness: Rc::downgrade(owner),
                    allowance: owner.evidence,
                },
                owner: DebitOwner::Phase(owner.identity),
                key: owner.token.key,
                elements: 0,
                bytes: rc_bytes::<PreparedPhaseOwner>() + owner.evidence,
            },
        );
    }
}
