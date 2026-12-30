// SPDX-License-Identifier: AGPL-3.0-only
//! Durable checked verdict for one checked original future union.

use super::{AnonymousLemma, Cas, Edge, EdgeIndex, LogicalId, Undo, Vertex, VertexKind};
use crate::budget::{Budget, BudgetKind};
use crate::graph::{Handle, StoredKey, size};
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
        let count = lifts.len().checked_add(2).ok_or_else(invalid)?;
        let slots = u32::try_from(count).map_err(|_| invalid())?;
        let bytes = (size_of::<AnonymousLemma>() + size_of::<LcFutureUnionVerdictLemma>()) as u64
            + (count as u64).saturating_mul(size_of::<Handle>() as u64)
            + (wire.len() as u64).saturating_mul(2)
            + 2;
        budget.check(
            BudgetKind::OutputBytes,
            self.lc_future_union_output_bytes(bytes)
                .saturating_add(wrapper_output_bytes),
            AT,
        )?;
        self.judgment_reservation(self.state.judgment_bytes, budget, AT)?;
        budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
        budget.check(BudgetKind::OutputBytes, bytes, AT)?;
        // Beyond the resident byte copy, each slot pays one record,
        // two visits and a retaining edge. Three allocations cover the
        // key scratch, shared key and dependency vector.
        budget.work(bytes.saturating_add(5 * count as u64 + 6), AT)?;
        let mut key = Vec::new();
        key.try_reserve_exact(wire.len().saturating_add(2))
            .map_err(|_| Fault::allocation(AT))?;
        key.push(VertexKind::AnonymousLemma.tag());
        key.push(13);
        // The canonical wire is a conservative evidence-specific key. A
        // proof-independent claim key could merge equivalent inventories, but
        // would need a separate encoder for every typed union field.
        key.extend_from_slice(wire);
        let key: Arc<[u8]> = key.into();
        let floor = size(key.len(), AT)?.saturating_add(1);
        if let Some(id) = self
            .state
            .intern
            .get(key.as_ref(), floor, budget, AT)?
            .copied()
        {
            let handle = self.handle(id);
            let prior = self.verdict_wire(&handle, budget)?;
            budget.work(wire.len() as u64, AT)?;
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
