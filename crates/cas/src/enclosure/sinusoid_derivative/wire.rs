// SPDX-License-Identifier: AGPL-3.0-only
//! Canonical framed question followed by ordered native proof closures.
use super::{AT, Budget, BudgetKind, Cas, Fault, Order, Question, size};
use crate::encoding::Encoder;
use crate::wire_read::Reader;

/// Each handle includes its own complete original syntax closure.
pub(super) fn question(cas: &Cas, q: &Question<'_>, budget: &mut Budget) -> Result<Vec<u8>, Fault> {
    let mut out = Encoder::witness(budget, AT);
    out.raw(b"NRZSIN01")?;
    out.byte(match q.order {
        Order::First => 1,
        Order::Second => 2,
    })?;
    out.count(q.modes.len())?;
    for handle in [
        q.context, q.time, q.epoch, q.offset, q.level, q.source, q.target,
    ]
    .into_iter()
    .chain(q.modes.iter().flat_map(|m| [&m.rate, &m.cosine, &m.sine]))
    {
        out.budget().work(1, AT)?;
        crate::wire_records::syntax_frame(cas, handle, &mut out)?;
    }
    Ok(out.finish())
}

/// Replay reads bounded borrowed frames. Generation writes the identical sequence.
pub(super) enum Evidence<'a, 'b> {
    /// Generate native witnesses into a single bounded output.
    Write(Encoder<'b>),
    /// Consume exactly the expected sequence.
    Read(Reader<'a, 'b>),
}

impl<'a, 'b> Evidence<'a, 'b> {
    /// Bind the exact version and ordered syntax before consuming any proof.
    pub(super) fn new(
        prefix: &[u8],
        input: Option<&'a [u8]>,
        budget: &'b mut Budget,
    ) -> Result<Self, Fault> {
        if let Some(bytes) = input {
            budget.check(BudgetKind::WitnessBytes, size(bytes.len(), AT)?, AT)?;
            let mut reader = Reader::new(bytes, budget)?;
            if reader.take(prefix.len())? != prefix {
                return Err(super::invalid());
            }
            Ok(Self::Read(reader))
        } else {
            let mut out = Encoder::witness(budget, AT);
            out.raw(prefix)?;
            Ok(Self::Write(out))
        }
    }

    /// Reborrow the cumulative caller ledger.
    pub(super) const fn budget(&mut self) -> &mut Budget {
        match self {
            Self::Read(r) => r.budget,
            Self::Write(w) => w.budget(),
        }
    }

    /// Read one child closure in replay mode.
    pub(super) fn frame(&mut self) -> Result<Option<&'a [u8]>, Fault> {
        let Self::Read(reader) = self else {
            return Ok(None);
        };
        Ok(Some(crate::wire_decode::closure_frame(reader)?))
    }

    /// Frame one exported proof by its exact byte length.
    pub(super) fn append(&mut self, bytes: &[u8]) -> Result<(), Fault> {
        let Self::Write(out) = self else {
            return Err(super::invalid());
        };
        let live = size(out.len(), AT)?
            .saturating_add(size(bytes.len(), AT)?)
            .saturating_add(4);
        out.budget().check(
            BudgetKind::StagedPayloadBytes,
            live.saturating_add(size(bytes.len(), AT)?.saturating_mul(2)),
            AT,
        )?;
        crate::wire_build::append_frame(out, bytes)
    }

    /// Reject trailing records or check the complete output ceiling.
    pub(super) fn finish(self, prefix: Vec<u8>) -> Result<Vec<u8>, Fault> {
        match self {
            Self::Read(reader) => {
                reader.finished()?;
                Ok(prefix)
            }
            Self::Write(mut out) => {
                let length = size(out.len(), AT)?;
                out.budget().check(BudgetKind::OutputBytes, length, AT)?;
                Ok(out.finish())
            }
        }
    }
}
