// SPDX-License-Identifier: AGPL-3.0-only
//! Durable checked verdict for one checked original future union.

use super::{AnonymousLemma, Cas, Edge, EdgeIndex, LogicalId, Undo, Vertex, VertexKind};
use crate::budget::{Budget, BudgetKind};
use crate::graph::{Handle, StoredKey};
use crate::{Fault, InvalidCode, Location};
use std::mem::size_of;
use std::sync::Arc;

/// Resource and reference fault owner for a checked union.
const AT: Location = Location::new("LC future union verdict publication");

/// Checked claim, canonical wire and direct dependency edges.
#[derive(Clone, Debug)]
pub(crate) struct LcFutureUnionVerdictLemma {
    /// Kind-qualified canonical retained receipt bytes.
    pub(super) key: Arc<[u8]>,
    /// Context authorizing the inventory.
    context: Handle,
    /// Inventory followed by the ordered lifting judgments.
    inputs: Vec<Handle>,
    /// Checked evidence edge from the original context.
    citation: EdgeIndex<u32>,
    /// Charged direct residence.
    pub(super) bytes: u64,
}

impl Cas {
    /// Authenticate all retained inputs before reading portable authority.
    pub(crate) fn verdict_wire(
        &self,
        handle: &Handle,
        budget: &mut Budget,
    ) -> Result<&[u8], Fault> {
        let id = self.checked(handle, budget)?;
        let Vertex::AnonymousLemma(node) = self.state.node(id, budget)? else {
            return Err(invalid());
        };
        let AnonymousLemma::LcFutureUnionVerdict(node) = node.as_ref() else {
            return Err(invalid());
        };
        let source = self
            .state
            .index(self.checked(&node.context, budget)?, budget)?;
        let target = self.state.index(id, budget)?;
        if self.state.graph.edge_endpoints(node.citation) != Some((source, target))
            || !matches!(
                self.state.graph.edge_weight(node.citation),
                Some(Edge::CheckedEvidence)
            )
        {
            return Err(invalid());
        }
        let edge_start = node
            .citation
            .index()
            .checked_sub(node.inputs.len())
            .ok_or_else(invalid)?;
        for (slot, dependency) in node.inputs.iter().enumerate() {
            let dependency_index = self
                .state
                .index(self.checked(dependency, budget)?, budget)?;
            let edge = EdgeIndex::new(edge_start + slot);
            let expected_slot = u32::try_from(slot + 1).map_err(|_| invalid())?;
            if self.state.graph.edge_endpoints(edge) != Some((target, dependency_index))
                || !matches!(
                    self.state.graph.edge_weight(edge),
                    Some(Edge::Input(value)) if *value == expected_slot
                )
            {
                return Err(invalid());
            }
        }
        Ok(&node.key[2..])
    }

    /// Retain the checked verdict after independent scoped replay.
    #[expect(
        clippy::too_many_lines,
        reason = "one preflight and append preserve the graph owner boundary"
    )]
    pub(crate) fn retain_lc_future_union_verdict(
        &mut self,
        context: &Handle,
        wire: &[u8],
        inventory: &Handle,
        lifts: &[Handle],
        wrapper_output_bytes: u64,
        budget: &mut Budget,
    ) -> Result<Handle, Fault> {
        let (count, slots) = publication_slots(lifts.len())?;
        let width = u64::try_from(wire.len()).map_err(|_| output_capacity())?;
        let records = u64::from(slots);
        let bytes = residence(width, records)?;
        let total = cumulative_output(self.state.judgment_bytes, bytes, wrapper_output_bytes)?;
        budget.check(BudgetKind::OutputBytes, total, AT)?;
        self.judgment_reservation(self.state.judgment_bytes, budget, AT)?;
        budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
        budget.check(BudgetKind::OutputBytes, bytes, AT)?;
        // Two wire copies, five units per dependency, two tags and three
        // allocation/release pairs. Concrete storage stays on the byte ledger.
        budget.work(publication_work(width, records)?, AT)?;
        let mut key = Vec::new();
        key.try_reserve_exact(key_length(wire.len())?)
            .map_err(|_| Fault::allocation(AT))?;
        key.push(VertexKind::AnonymousLemma.tag());
        key.push(13);
        // The canonical wire is a conservative evidence-specific key. A
        // proof-independent claim key could merge equivalent inventories, but
        // would need a separate encoder for every typed union field.
        key.extend_from_slice(wire);
        let key: Arc<[u8]> = key.into();
        let floor = lookup_floor(width)?;
        if let Some(id) = self
            .state
            .intern
            .get(key.as_ref(), floor, budget, AT)?
            .copied()
        {
            let handle = self.handle(id);
            let prior = self.verdict_wire(&handle, budget)?;
            budget.work(width, AT)?;
            if prior != wire {
                return Err(invalid());
            }
            return Ok(handle);
        }
        super::lc_joint::preflight(self, count, bytes, budget, AT)?;
        let mut targets = Vec::new();
        targets
            .try_reserve_exact(count)
            .map_err(|_| Fault::allocation(AT))?;
        let context_index = self.state.index(self.checked(context, budget)?, budget)?;
        targets.push(context_index);
        let mut inputs = Vec::new();
        inputs
            .try_reserve_exact(count - 1)
            .map_err(|_| Fault::allocation(AT))?;
        for input in std::iter::once(inventory).chain(lifts) {
            targets.push(self.state.index(self.checked(input, budget)?, budget)?);
            inputs.push(input.clone());
        }
        let stored_key: StoredKey = Arc::clone(&key).into();
        let (intern_position, _) = self.state.intern.prepare_insert_key(
            &stored_key,
            self.state.journal.is_some(),
            budget,
            AT,
        )?;
        let serial = self
            .token
            .identities
            .reserve(VertexKind::AnonymousLemma, 1, AT)?;
        let id = LogicalId {
            kind: VertexKind::AnonymousLemma,
            serial,
        };
        let index_position = self.state.prepare_index_insert(id, budget)?;
        let (count_position, next_count) = self
            .state
            .prepare_retain(VertexKind::AnonymousLemma, budget)?;
        self.state.record(Undo::Vertex {
            id,
            key: Some(Arc::clone(&key).into()),
            policy: None,
        })?;
        let citation = EdgeIndex::new(self.state.graph.edge_count() + count);
        let index = self.state.graph.add_node(Vertex::AnonymousLemma(Box::new(
            AnonymousLemma::LcFutureUnionVerdict(Box::new(LcFutureUnionVerdictLemma {
                key: Arc::clone(&key),
                context: context.clone(),
                inputs,
                citation,
                bytes,
            })),
        )));
        for (slot, target) in (0..slots).zip(targets) {
            self.state.graph.add_edge(
                index,
                target,
                if slot == 0 {
                    Edge::InContext
                } else {
                    Edge::Input(slot)
                },
            );
        }
        self.state
            .graph
            .add_edge(context_index, index, Edge::CheckedEvidence);
        self.state
            .indices
            .insert_prepared(index_position, id, index);
        self.state
            .intern
            .insert_prepared_key(intern_position, key.into(), id, &self.token);
        self.state
            .retain_prepared(VertexKind::AnonymousLemma, count_position, next_count);
        self.state.payload = self.state.payload.saturating_add(bytes);
        self.state.judgment_bytes = self.state.judgment_bytes.saturating_add(bytes);
        self.state.judgment_count += 1;
        Ok(self.handle(id))
    }
}

/// Wrong graph kind, edge or context is not a checked union.
const fn invalid() -> Fault {
    Fault::invalid(InvalidCode::Reference, AT)
}

/// Two slots precede the ordered lifts.
fn dependency_count(lifts: usize) -> Result<usize, Fault> {
    lifts.checked_add(2).ok_or_else(invalid)
}

/// Every dependency has an addressable graph edge.
fn publication_slots(lifts: usize) -> Result<(usize, u32), Fault> {
    let count = dependency_count(lifts)?;
    Ok((count, u32::try_from(count).map_err(|_| invalid())?))
}

/// Residence includes both tags and both copies of the wire.
fn residence(width: u64, count: u64) -> Result<u64, Fault> {
    let fixed = size_of::<AnonymousLemma>()
        .checked_add(size_of::<LcFutureUnionVerdictLemma>())
        .ok_or_else(output_capacity)?;
    let handles = count
        .checked_mul(size_of::<Handle>() as u64)
        .ok_or_else(output_capacity)?;
    width
        .checked_mul(2)
        .and_then(|n| n.checked_add(2))
        .and_then(|n| n.checked_add(handles))
        .and_then(|n| n.checked_add(fixed as u64))
        .ok_or_else(output_capacity)
}

/// Admit the wrapper in the same transaction as the retained judgments.
fn cumulative_output(prior: u64, bytes: u64, wrapper: u64) -> Result<u64, Fault> {
    prior
        .checked_add(bytes)
        .and_then(|n| n.checked_add(wrapper))
        .ok_or_else(output_capacity)
}

/// Price logical publication independently of target layout.
fn publication_work(width: u64, count: u64) -> Result<u64, Fault> {
    width
        .checked_mul(2)
        .and_then(|n| n.checked_add(count.checked_mul(5)?))
        .and_then(|n| n.checked_add(8))
        .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))
}

/// The two tags fit within the already admitted residence.
fn key_length(width: usize) -> Result<usize, Fault> {
    width.checked_add(2).ok_or_else(output_capacity)
}

/// The admitted two copies and fixed tariff cover the tagged probe plus one.
fn lookup_floor(width: u64) -> Result<u64, Fault> {
    width
        .checked_add(3)
        .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))
}

/// Capacity owner for the verdict and wrapper.
const fn output_capacity() -> Fault {
    Fault::capacity(BudgetKind::OutputBytes, AT)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::budget::Limits;
    use crate::domain_model::HeaderDraft;
    use crate::graph::Draft;
    use crate::model::Environment;

    /// ´test:unit:lc-future-union-verdict-capacities´
    #[test]
    fn verdict_capacities() -> Result<(), Fault> {
        let last = usize::MAX;
        assert_eq!(key_length(last - 2)?, last);
        assert!(key_length(last - 1).is_err());
        assert_eq!(dependency_count(last - 2)?, last);
        assert!(publication_slots(last - 1).is_err());
        let slots = u32::MAX as usize;
        assert_eq!(publication_slots(slots - 2)?, (slots, u32::MAX));
        assert!(publication_slots(slots - 1).is_err());

        let top = u64::MAX;
        let handles = top / size_of::<Handle>() as u64;
        assert!(handles.checked_mul(size_of::<Handle>() as u64).is_some());
        assert!(residence(0, handles + 1).is_err());
        assert!(residence(top / 2 + 1, 0).is_err());
        let base = residence(0, 2)?;
        let width = (top - base) / 2;
        assert_eq!(residence(width, 2)?, top - 1);
        assert!(residence(width + 1, 2).is_err());
        assert_eq!(cumulative_output(top - 1, 1, 0)?, top);
        assert!(cumulative_output(top - 1, 2, 0).is_err());
        assert_eq!(cumulative_output(top - 2, 1, 1)?, top);
        assert!(cumulative_output(top - 2, 1, 2).is_err());
        assert_eq!(lookup_floor(top - 3)?, top);
        assert!(lookup_floor(top - 2).is_err());
        let limit = (top - 23) / 2;
        assert_eq!(publication_work(limit, 3)?, top);
        assert!(publication_work(limit + 1, 3).is_err());
        assert!(publication_work(top / 2 + 1, 2).is_err());
        assert!(publication_work(0, top / 5 + 1).is_err());
        Ok(())
    }

    /// ´test:unit:lc-future-union-verdict-admission´
    #[test]
    fn verdict_admission() -> Result<(), Box<dyn std::error::Error>> {
        let mut cas = Cas::new(Limits::blind_cubic())?;
        let mut setup = Budget::new(Limits::blind_cubic())?;
        let header = cas
            .admit(
                &[Draft::Header(HeaderDraft::Core(Environment::default()))],
                &mut setup,
            )?
            .pop()
            .ok_or("missing header")?;
        let publish = |store: &mut Cas, budget: &mut Budget| {
            store.retain_lc_future_union_verdict(&header, b"abc", &header, &[], 1, budget)
        };
        let bytes = residence(3, 2)?;
        cas.judgment_reservation(0, &mut setup, AT)?;
        let peak = bytes + setup.registered_judgment_bytes();
        let prefix = cas.retained_judgment_count();
        for (output, staged, work, owner, spent) in [
            (bytes, peak - 1, 17, BudgetKind::OutputBytes, 17),
            (bytes + 1, peak - 1, 17, BudgetKind::Work, 17),
            (bytes + 1, peak - 1, 18, BudgetKind::StagedPayloadBytes, 18),
            (bytes + 1, peak, 41, BudgetKind::Work, 18),
            (bytes + 1, peak, 42, BudgetKind::Work, 42),
        ] {
            let mut budget = Budget::new(Limits {
                output_bytes: output,
                staged_payload_bytes: staged,
                work,
                ..Limits::blind_cubic()
            })?;
            budget.work(17, AT)?;
            let fault = publish(&mut cas, &mut budget).expect_err("publication ceiling");
            assert!(
                matches!(fault.kind, crate::FaultKind::Exhausted { budget, .. } if budget == owner),
                "{fault:?}"
            );
            assert_eq!(budget.usage().work, spent);
            assert_eq!(cas.retained_judgment_count(), prefix);
        }
        let first = publish(&mut cas, &mut setup)?;
        let mut hit = Budget::new(Limits::blind_cubic())?;
        hit.work(17, AT)?;
        assert_eq!(publish(&mut cas, &mut hit)?, first);
        let exact = hit.usage().work;
        for work in [exact - 1, exact] {
            let mut budget = Budget::new(Limits {
                work,
                ..Limits::blind_cubic()
            })?;
            budget.work(17, AT)?;
            let result = publish(&mut cas, &mut budget);
            if work == exact {
                assert_eq!(result?, first);
                assert_eq!(budget.usage().work, exact);
            } else {
                let fault = result.expect_err("wire comparison");
                assert_eq!(fault, Fault::exhausted(BudgetKind::Work, work, exact, AT));
                assert_eq!(budget.usage().work, exact - 3);
            }
            assert_eq!(cas.retained_judgment_count(), prefix + 1);
        }
        Ok(())
    }
}
