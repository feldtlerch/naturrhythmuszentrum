// SPDX-License-Identifier: AGPL-3.0-only
//! Retention of the canonical checked question and its portable proof closure.
use super::{AnonymousLemma, Cas, Edge, EdgeIndex, LogicalId, Undo, Vertex, VertexKind, size};
use crate::budget::{Budget, BudgetKind};
use crate::graph::{Handle, StoredKey};
use crate::{Fault, Location};
use std::sync::Arc;

/// Graph residence of a checked analytic claim.
const AT: Location = Location::new("sinusoid derivative retention");

/// All inputs and checked proof dependencies are included by value.
#[derive(Clone, Debug)]
pub(crate) struct Lemma {
    /// Kind-qualified closure shared with the graph index.
    pub(super) key: Arc<[u8]>,
    /// Original checked domain.
    context: Handle,
    /// Citation from the domain to this judgment.
    citation: EdgeIndex<u32>,
    /// Complete payload, including the shared allocation once.
    pub(super) bytes: u64,
}

impl Cas {
    /// Authenticate the local checked judgment before exposing its canonical wire.
    pub(crate) fn sinusoid_derivative_wire(
        &self,
        handle: &Handle,
        context: &Handle,
        budget: &mut Budget,
    ) -> Result<&[u8], Fault> {
        let invalid = || Fault::invalid(crate::InvalidCode::EndpointMismatch, AT);
        let id = self.checked(handle, budget)?;
        let Vertex::AnonymousLemma(node) = self.state.node(id, budget)? else {
            return Err(invalid());
        };
        let AnonymousLemma::SinusoidDerivative(node) = node.as_ref() else {
            return Err(invalid());
        };
        budget.work(5, AT)?;
        let source = self
            .state
            .index(self.checked(&node.context, budget)?, budget)?;
        let target = self.state.index(id, budget)?;
        if &node.context != context
            || self.state.graph.edge_endpoints(node.citation) != Some((source, target))
            || !matches!(
                self.state.graph.edge_weight(node.citation),
                Some(Edge::CheckedEvidence)
            )
        {
            return Err(invalid());
        }
        node.key
            .strip_prefix(&[VertexKind::AnonymousLemma.tag(), 14])
            .ok_or_else(invalid)
    }

    /// Admit only after complete expected-endpoint replay.
    pub(crate) fn retain_sinusoid_derivative(
        &mut self,
        context: &Handle,
        wire: &[u8],
        budget: &mut Budget,
    ) -> Result<Handle, Fault> {
        let source = self.state.index(self.checked(context, budget)?, budget)?;
        let length = size(wire.len(), AT)?.saturating_add(2);
        let bytes = length.saturating_add(size_of::<AnonymousLemma>() as u64 + 16);
        budget.work(length.saturating_mul(2).saturating_add(8), AT)?;
        self.judgment_reservation(self.state.judgment_bytes, budget, AT)?;
        budget.check(
            BudgetKind::StagedPayloadBytes,
            bytes.saturating_add(length),
            AT,
        )?;
        let mut key = Vec::new();
        key.try_reserve_exact(wire.len().saturating_add(2))
            .map_err(|_| Fault::allocation(AT))?;
        key.push(VertexKind::AnonymousLemma.tag());
        key.push(14);
        key.extend_from_slice(wire);
        let key: Arc<[u8]> = key.into();
        if let Some(id) = self
            .state
            .intern
            .get(key.as_ref(), length.saturating_add(1), budget, AT)?
            .copied()
        {
            super::storage_check(
                &self.limits,
                budget,
                BudgetKind::OutputBytes,
                self.state.judgment_bytes,
                AT,
            )?;
            let handle = self.handle(id);
            self.sinusoid_derivative_wire(&handle, context, budget)?;
            return Ok(handle);
        }
        super::lc_joint::preflight(self, 1, bytes, budget, AT)?;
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
        let citation = EdgeIndex::new(self.state.graph.edge_count() + 1);
        let index = self.state.graph.add_node(Vertex::AnonymousLemma(Box::new(
            AnonymousLemma::SinusoidDerivative(Lemma {
                key: Arc::clone(&key),
                context: context.clone(),
                citation,
                bytes,
            }),
        )));
        self.state.graph.add_edge(index, source, Edge::InContext);
        self.state
            .graph
            .add_edge(source, index, Edge::CheckedEvidence);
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
