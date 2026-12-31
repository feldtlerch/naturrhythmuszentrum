// SPDX-License-Identifier: AGPL-3.0-only
//! Canonical typed framing. Replay compares the complete independently encoded forest.
use super::{
    AT, Anchor, Budget, BudgetKind, Cas, Certificate, Encoder, Face, Fault, FiniteSumRecipe,
    Interval, Leaf, Question, Reduction, Status, ValueEvidence, Window, invalid, size,
};

/// Exact length-delimited native proof.
fn blob(out: &mut Encoder<'_>, bytes: &[u8]) -> Result<(), Fault> {
    out.count(bytes.len())?;
    out.raw(bytes)
}

/// Exact cut in the ordered basis (one, pi).
fn face(out: &mut Encoder<'_>, f: &Face) -> Result<(), Fault> {
    out.number(&f.a)?;
    out.number(&f.b)
}

/// Keep face responsibility independent of numeric rounding.
fn window(out: &mut Encoder<'_>, w: &Window) -> Result<(), Fault> {
    face(out, &w.lower)?;
    face(out, &w.upper)?;
    out.byte(u8::from(w.owned[0]))?;
    out.byte(u8::from(w.owned[1]))
}

/// Closed outward rational premise.
fn interval(out: &mut Encoder<'_>, i: &Interval) -> Result<(), Fault> {
    out.number(i.lower())?;
    out.number(i.upper())
}

/// Scope is supplied by the containing theorem slot.
fn bound(out: &mut Encoder<'_>, recipe: &FiniteSumRecipe) -> Result<(), Fault> {
    interval(out, &recipe.claimed)?;
    out.count(recipe.reductions.len())?;
    for reduction in &recipe.reductions {
        out.budget().work(1, AT)?;
        match reduction {
            Reduction::Full => out.byte(0)?,
            Reduction::Taylor(k, claim) => {
                out.byte(1)?;
                out.raw(&k.to_be_bytes())?;
                out.unsigned(u64::from(claim.degree))?;
                out.number(&claim.radius)?;
                out.number(&claim.sine_tail)?;
                out.number(&claim.cosine_tail)?;
            }
        }
    }
    Ok(())
}

/// Terminal cases have disjoint tags and ordered evidence.
fn leaf(out: &mut Encoder<'_>, item: &Leaf) -> Result<(), Fault> {
    match item {
        Leaf::RootFree(recipe) => {
            out.byte(1)?;
            bound(out, recipe)
        }
        Leaf::Isolated(recipes, disposition) => {
            out.byte(2)?;
            out.byte(*disposition as u8)?;
            for recipe in recipes {
                bound(out, recipe)?;
            }
            Ok(())
        }
        Leaf::Endpoint(right, equality, anchor, recipe, disposition) => {
            out.byte(3)?;
            out.byte(u8::from(*right))?;
            out.byte(*disposition as u8)?;
            blob(out, equality)?;
            match anchor {
                Anchor::Simple(None) => out.byte(0)?,
                Anchor::Simple(Some(w)) => {
                    out.byte(1)?;
                    window(out, w)?;
                }
                Anchor::Quadratic(w, proof) => {
                    out.byte(2)?;
                    window(out, w)?;
                    blob(out, proof)?;
                }
            }
            bound(out, recipe)
        }
        Leaf::Unresolved(attempt, last) => {
            out.byte(4)?;
            out.unsigned(u64::from(*attempt))?;
            out.byte(u8::from(last.is_some()))?;
            if let Some(recipe) = last {
                bound(out, recipe)?;
            }
            Ok(())
        }
    }
}

/// Preserve both independently expected syntax and original restrictions.
pub(super) fn request(cas: &Cas, q: &Question<'_>, out: &mut Encoder<'_>) -> Result<(), Fault> {
    let d = &q.first;
    out.byte(q.predicate as u8)?;
    out.byte(q.quantifier as u8)?;
    out.byte(d.order as u8)?;
    out.number(&q.tau)?;
    out.number(&q.epsilon)?;
    window(out, &q.window)?;
    out.count(q.versions.len())?;
    for version in q.versions {
        out.unsigned(*version)?;
    }
    out.count(d.modes.len())?;
    for h in [
        d.context, d.time, d.epoch, d.offset, d.level, d.source, d.target, q.second,
    ]
    .into_iter()
    .chain(d.modes.iter().flat_map(|m| [&m.rate, &m.cosine, &m.sine]))
    {
        out.budget().work(1, AT)?;
        crate::wire_records::syntax_frame(cas, h, out)?;
    }
    out.count(q.cells.len())?;
    for cell in q.cells {
        out.budget().work(1, AT)?;
        out.count(cell.bounds.len())?;
        for entry in &cell.bounds {
            out.budget().work(1, AT)?;
            crate::wire_records::syntax_frame(cas, &entry.coordinate, out)?;
            interval(out, &entry.interval)?;
        }
        out.byte(u8::from(cell.point.is_some()))?;
        if let Some(point) = &cell.point {
            out.count(point.len())?;
            for value in point {
                out.number(value)?;
            }
        }
    }
    Ok(())
}

/// Exact coefficient closures in original order.
fn parameters(out: &mut Encoder<'_>, forest: &Certificate) -> Result<(), Fault> {
    out.count(forest.parameters.len())?;
    for row in &forest.parameters {
        out.budget().work(1, AT)?;
        out.count(row.len())?;
        for value in row {
            out.budget().work(1, AT)?;
            match value {
                ValueEvidence::Literal => out.byte(0)?,
                ValueEvidence::OriginalEnclosure(policy, proof) => {
                    out.byte(1)?;
                    for field in [
                        policy.version,
                        policy.precision,
                        policy.grid_ceiling,
                        policy.rounds,
                        policy.reduction_ceiling,
                        policy.term_ceiling,
                    ] {
                        out.unsigned(u64::from(field))?;
                    }
                    out.unsigned(policy.checking_work)?;
                    let bytes = proof.to_bytes(out.budget())?;
                    out.budget().work(size(bytes.len(), AT)?, AT)?;
                    blob(out, &bytes)?;
                }
            }
        }
    }
    Ok(())
}

/// Fail before any caller-sized traversal or output acquisition.
pub(super) fn encode(
    cas: &Cas,
    q: &Question<'_>,
    forest: &Certificate,
    b: &mut Budget,
) -> Result<Vec<u8>, Fault> {
    b.work(1, AT)?;
    let count = size(forest.nodes.len(), AT)?;
    b.check(BudgetKind::ProofNodes, count, AT)?;
    b.check(BudgetKind::ProofNodes, size(q.first.modes.len(), AT)?, AT)?;
    if q.cells.is_empty()
        || q.cells.len() > forest.nodes.len()
        || q.cells.len() != forest.parameters.len()
    {
        return Err(invalid());
    }
    b.work(2, AT)?;
    let mut out = Encoder::witness(b, AT);
    out.raw(b"NRZISO01")?;
    request(cas, q, &mut out)?;
    out.unsigned(u64::from(forest.pi.version))?;
    for terms in forest.pi.terms {
        out.unsigned(u64::from(terms))?;
    }
    for value in forest
        .pi
        .sums
        .iter()
        .chain([&forest.pi.lower, &forest.pi.upper])
    {
        out.number(value)?;
    }
    for proof in &forest.derivatives {
        blob(&mut out, proof)?;
    }
    parameters(&mut out, forest)?;
    out.byte(u8::from(forest.complete))?;
    out.count(forest.nodes.len())?;
    for node in &forest.nodes {
        out.budget().work(2, AT)?;
        out.budget()
            .check(BudgetKind::Depth, u64::from(node.depth), AT)?;
        out.byte(u8::from(node.parent.is_some()))?;
        if let Some(index) = node.parent {
            out.count(index)?;
        }
        out.unsigned(u64::from(node.depth))?;
        window(&mut out, &node.window)?;
        match &node.status {
            Status::Split(cut, children) => {
                out.byte(0)?;
                face(&mut out, cut)?;
                for child in children {
                    out.count(*child)?;
                }
            }
            Status::Terminal(item) => leaf(&mut out, item)?,
        }
    }
    let bytes = out.finish();
    b.check(BudgetKind::OutputBytes, size(bytes.len(), AT)?, AT)?;
    Ok(bytes)
}

/// Compare the complete canonical framing against an expected claim.
pub(super) fn compare(
    cas: &Cas,
    q: &Question<'_>,
    forest: &Certificate,
    bytes: &[u8],
    b: &mut Budget,
) -> Result<(), Fault> {
    let length = size(bytes.len(), AT)?;
    b.check(BudgetKind::WitnessBytes, length, AT)?;
    b.with_retained_payload(length, AT, |b| {
        let expected = encode(cas, q, forest, b)?;
        b.check(
            BudgetKind::StagedPayloadBytes,
            size(expected.capacity(), AT)?,
            AT,
        )?;
        b.work(length, AT)?;
        if expected != bytes {
            return Err(invalid());
        }
        Ok(())
    })
}
