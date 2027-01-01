// SPDX-License-Identifier: AGPL-3.0-only
//! Forward validation of each incoming edge followed by original terminal replay.
use super::range::{GRID, Scope, value};
use super::{
    AT, Anchor, Budget, BudgetKind, Cas, Cell, Certificate, Derivative, Disposition, Face, Fault,
    Handle, Interval, Leaf, Node, Operator, Order, Predicate, Quantifier, Question, Rational,
    Status, Window, invalid, size,
};
use std::cmp::Ordering;

/// Exact containment or conservative rational separation.
pub(super) fn before(x: &Face, y: &Face, pi: &Interval, b: &mut Budget) -> Result<bool, Fault> {
    let a = x.a.sub(&y.a, b)?;
    let delta = x.b.sub(&y.b, b)?;
    let endpoint = if delta.is_negative() {
        pi.lower()
    } else {
        pi.upper()
    };
    Ok(a.add(&delta.mul(endpoint, b)?, b)?.is_negative())
}

/// Enclose the exact face with its original sign.
pub(super) fn at(f: &Face, pi: &Interval, b: &mut Budget) -> Result<Interval, Fault> {
    let x = Interval::singleton(&f.a, b)?;
    let y = Interval::singleton(&f.b, b)?;
    x.add(&y.mul(pi, GRID, b)?, GRID, b)
}

/// Keep ownership out of numerical closures.
pub(super) fn hull(w: &Window, pi: &Interval, b: &mut Budget) -> Result<Interval, Fault> {
    let left = at(&w.lower, pi, b)?;
    let right = at(&w.upper, pi, b)?;
    Interval::new(left.lower().clone(), right.upper().clone(), b)
}

/// Every request and every node uses this same checked ordering.
pub(super) fn valid(w: &Window, pi: &Interval, b: &mut Budget) -> Result<(), Fault> {
    if w.lower == w.upper {
        if w.owned != [true, true] {
            return Err(invalid());
        }
    } else if !before(&w.lower, &w.upper, pi, b)? {
        return Err(invalid());
    }
    Ok(())
}

/// Divide by strict interiority; the left sibling never owns the seam.
fn split(
    nodes: &[Node],
    index: usize,
    cut: &Face,
    children: [usize; 2],
    pi: &Interval,
    b: &mut Budget,
) -> Result<(), Fault> {
    b.work(2, AT)?;
    let current = nodes.get(index).ok_or_else(invalid)?;
    let [l, r] = children;
    let left = nodes.get(l).ok_or_else(invalid)?;
    let right = nodes.get(r).ok_or_else(invalid)?;
    let w = &current.window;
    let depth = current.depth.checked_add(1).ok_or_else(invalid)?;
    if l <= index
        || r <= index
        || l == r
        || left.parent != Some(index)
        || right.parent != Some(index)
        || left.depth != depth
        || right.depth != depth
        || left.window.lower != w.lower
        || right.window.upper != w.upper
        || left.window.upper != *cut
        || right.window.lower != *cut
        || left.window.owned != [w.owned[0], false]
        || right.window.owned != [true, w.owned[1]]
        || !before(&w.lower, cut, pi, b)?
        || !before(cut, &w.upper, pi, b)?
    {
        return Err(invalid());
    }
    Ok(())
}

/// Derive emission from the established sign instead of trusting a proposed flag.
pub(super) fn disposition(
    q: &Question<'_>,
    owned: bool,
    sign: i8,
    quadratic: bool,
    proposed: Disposition,
) -> Result<(), Fault> {
    let matches = match q.predicate {
        Predicate::Level => true,
        Predicate::Rising => !quadratic && sign > 0,
        Predicate::Falling => !quadratic && sign < 0,
        Predicate::Touch => quadratic,
        Predicate::Minimum => sign > 0,
        Predicate::Maximum => sign < 0,
    };
    let expected = if !owned {
        Disposition::Excluded
    } else if matches {
        Disposition::Emit
    } else {
        Disposition::Opposite
    };
    if proposed != expected || sign == 0 {
        return Err(invalid());
    }
    Ok(())
}

/// Rebuild a canonical exact face in the original scalar header.
fn expression(cas: &mut Cas, q: &Question<'_>, f: &Face, b: &mut Budget) -> Result<Handle, Fault> {
    use crate::producer::term;
    let time = q.first.time.logical_id();
    let offset = term(cas, time, Operator::Rational(f.a.clone()), &[], b)?;
    if f.b.is_zero() {
        return Ok(cas.handle(offset));
    }
    let pi = term(cas, time, Operator::Constant(super::Constant::Pi), &[], b)?;
    let product = if f.b == Rational::one() {
        pi
    } else {
        let factor = term(cas, time, Operator::Rational(f.b.clone()), &[], b)?;
        term(cas, time, Operator::Mul, &[pi, factor], b)?
    };
    if f.a.is_zero() {
        return Ok(cas.handle(product));
    }
    let sum = term(cas, time, Operator::Add, &[offset, product], b)?;
    Ok(cas.handle(sum))
}

/// Only a closed, exactly substituted defined-and-equal proof counts.
pub(super) fn equality(
    cas: &mut Cas,
    q: &Question<'_>,
    face: &Face,
    order: u8,
    proof: &[u8],
    b: &mut Budget,
) -> Result<(), Fault> {
    let expected = anchor_statement(cas, q, face, order, b)?;
    cas.replay(proof, &expected, b)?;
    Ok(())
}

/// Instantiate the original time expression before inspecting supplied evidence.
pub(super) fn anchor_statement(
    cas: &mut Cas,
    q: &Question<'_>,
    face: &Face,
    order: u8,
    b: &mut Budget,
) -> Result<crate::proof_model::Judgment, Fault> {
    use crate::domain_model::Layer;
    use crate::producer::{integer, term};
    use crate::proof_model::Judgment;
    use crate::scalar_model::Relation;
    let d = &q.first;
    let source = if order == 0 {
        let y = d.source.logical_id();
        let difference = term(cas, y, Operator::Sub, &[y, d.level.logical_id()], b)?;
        cas.handle(difference)
    } else {
        d.target.clone()
    };
    let replacement = expression(cas, q, face, b)?;
    let time = cas.state.expression(cas.checked(d.time, b)?, b)?;
    let Operator::Free(key) = &time.operator else {
        return Err(invalid());
    };
    b.work(size(key.len(), AT)?, AT)?;
    let substitution = crate::substitution::Substitution {
        key: key.clone(),
        replacement,
    };
    let left = cas.substitute(&source, &[substitution], b)?;
    let zero = integer(cas, d.time.logical_id(), 0, b)?;
    Ok(Judgment {
        context: d.context.clone(),
        layer: Layer::Pointwise,
        space: None,
        statement: crate::proof_view::scalar_statement(
            cas,
            d.context.logical_id(),
            &Relation::EqualOnDomain,
            left,
            cas.handle(zero),
            b,
        )?,
        residuals: Vec::new(),
    })
}

/// Endpoint uniqueness needs the remainder of this leaf as well as local evidence.
fn endpoint(
    cas: &mut Cas,
    q: &Question<'_>,
    scope: &Scope<'_>,
    w: &Window,
    item: &Leaf,
    b: &mut Budget,
) -> Result<(), Fault> {
    let Leaf::Endpoint(right, proof, anchor, recipe, proposed) = item else {
        return Err(invalid());
    };
    let z = if *right { &w.upper } else { &w.lower };
    let owned = w.owned[usize::from(*right)];
    let stationary = matches!(q.predicate, Predicate::Minimum | Predicate::Maximum);
    let order = u8::from(stationary);
    equality(cas, q, z, order, proof, b)?;
    let quadratic = matches!(anchor, Anchor::Quadratic(..));
    let neighborhood = match anchor {
        Anchor::Simple(extra) => extra.as_ref(),
        Anchor::Quadratic(extra, derivative) => {
            if stationary {
                return Err(invalid());
            }
            equality(cas, q, z, 1, derivative, b)?;
            Some(extra)
        }
    };
    let needs_both = owned && (q.predicate != Predicate::Level || quadratic);
    let extended = neighborhood.unwrap_or(w);
    if (needs_both
        && (!before(&extended.lower, z, scope.pi, b)? || !before(z, &extended.upper, scope.pi, b)?))
        || (extended.lower != w.lower && !before(&extended.lower, &w.lower, scope.pi, b)?)
        || (extended.upper != w.upper && !before(&w.upper, &extended.upper, scope.pi, b)?)
    {
        return Err(invalid());
    }
    let sign = scope.sign(
        &hull(extended, scope.pi, b)?,
        order + 1 + u8::from(quadratic),
        recipe,
        b,
    )?;
    disposition(q, owned, sign, quadratic, *proposed)
}

/// Dispatch only the premises of the claimed theorem.
fn terminal(
    cas: &mut Cas,
    q: &Question<'_>,
    scope: &Scope<'_>,
    w: &Window,
    item: &Leaf,
    b: &mut Budget,
) -> Result<bool, Fault> {
    let order = u8::from(matches!(
        q.predicate,
        Predicate::Minimum | Predicate::Maximum
    ));
    let region = hull(w, scope.pi, b)?;
    match item {
        Leaf::RootFree(recipe) => {
            if scope.sign(&region, order, recipe, b)? == 0 {
                return Err(invalid());
            }
        }
        Leaf::Isolated([lower, upper, trend], proposed) => {
            let left = scope.sign(&at(&w.lower, scope.pi, b)?, order, lower, b)?;
            let right = scope.sign(&at(&w.upper, scope.pi, b)?, order, upper, b)?;
            let direction = scope.sign(&region, order + 1, trend, b)?;
            if direction == 0
                || left != -direction
                || right != direction
                || region.width(b)?.compare(&q.tau, b)? == Ordering::Greater
            {
                return Err(invalid());
            }
            disposition(q, true, direction, false, *proposed)?;
        }
        Leaf::Endpoint(..) => endpoint(cas, q, scope, w, item, b)?,
        Leaf::Unresolved(attempt, last) => {
            b.check(BudgetKind::MatchAttempts, u64::from(*attempt), AT)?;
            if let Some(range) = last {
                scope.sign(&region, order, range, b)?;
            }
            return Ok(false);
        }
    }
    Ok(true)
}

/// In increasing order each earlier verified edge can introduce only a fresh child.
fn forest(
    cas: &mut Cas,
    q: &Question<'_>,
    c: &Certificate,
    pi: &Interval,
    scopes: &[Vec<Interval>],
    b: &mut Budget,
) -> Result<(), Fault> {
    let count = size(c.nodes.len(), AT)?;
    let roots = size(q.cells.len(), AT)?;
    b.check(BudgetKind::Edges, count - roots, AT)?;
    b.work(2, AT)?;
    let mut cells = Vec::new();
    cells
        .try_reserve_exact(c.nodes.len())
        .map_err(|_| Fault::allocation(AT))?;
    cells.extend((0..q.cells.len()).map(Some));
    cells.resize(c.nodes.len(), None);
    let mut complete = true;
    let mut splits = 0;
    for (index, node) in c.nodes.iter().enumerate() {
        b.work(2, AT)?;
        let cell = cells[index].ok_or_else(invalid)?;
        if index < q.cells.len()
            && (node.parent.is_some() || node.depth != 0 || node.window != q.window)
        {
            return Err(invalid());
        }
        match &node.status {
            Status::Split(cut, children) => {
                splits += 1;
                if splits > (count - roots) / 2 {
                    return Err(invalid());
                }
                split(&c.nodes, index, cut, *children, pi, b)?;
                for child in children {
                    let slot = cells.get_mut(*child).ok_or_else(invalid)?;
                    if slot.replace(cell).is_some() {
                        return Err(invalid());
                    }
                }
            }
            Status::Terminal(leaf) => {
                let scope = Scope {
                    pi,
                    values: &scopes[cell],
                };
                complete &= terminal(cas, q, &scope, &node.window, leaf, b)?;
            }
        }
    }
    if c.complete != complete || count - roots != 2 * splits {
        return Err(invalid());
    }
    Ok(())
}

/// Only ambient product-free real assignments without a base projection are covered.
pub(super) const fn root_region(region: &crate::domain_model::Region) -> bool {
    use crate::domain_model::{AmbientDomain, RegionExpr};
    region.lies_over.is_none()
        && region.scope.is_empty()
        && matches!(
            region.ambient,
            AmbientDomain::Real(_) | AmbientDomain::Assignments
        )
        && matches!(region.expression, RegionExpr::Ambient)
}

/// Check original coordinate scope and a concrete, box-admissible point when required.
pub(super) fn membership(
    cas: &Cas,
    q: &Question<'_>,
    cell: &Cell,
    b: &mut Budget,
) -> Result<(), Fault> {
    let context = cas.state.context(cas.checked(q.first.context, b)?, b)?;
    let region = cas.state.region(context.admissible, b)?;
    let existential = q.quantifier == Quantifier::Existential;
    let coordinate = |h: &Handle, b: &mut Budget| {
        use crate::model::{AtomicSort, Field, Sort};
        let item = cas.state.expression(cas.checked(h, b)?, b)?;
        if item.header != context.header_id
            || !item.scope.is_empty()
            || item.binding.is_some()
            || item.space.is_some()
            || item.sort != Sort::Value(AtomicSort::Scalar(Field::Real))
            || !matches!(item.operator, Operator::Free(_))
        {
            return Err(invalid());
        }
        Ok(())
    };
    coordinate(q.first.time, b)?;
    if context.parent.is_some()
        || !context.assumptions.is_empty()
        || !root_region(region)
        || cell.point.is_some() != existential
        || cell
            .point
            .as_ref()
            .is_some_and(|p| p.len() != cell.bounds.len())
    {
        return Err(invalid());
    }
    for (index, bound) in cell.bounds.iter().enumerate() {
        b.work(1, AT)?;
        coordinate(&bound.coordinate, b)?;
        let id = cas.checked(&bound.coordinate, b)?;
        if id == q.first.time.logical_id() {
            return Err(invalid());
        }
        b.work(size(index, AT)?, AT)?;
        if cell.bounds[..index]
            .iter()
            .any(|other| other.coordinate == bound.coordinate)
        {
            return Err(invalid());
        }
        if let Some(point) = &cell.point
            && !bound
                .interval
                .contains(&Interval::singleton(&point[index], b)?, b)?
        {
            return Err(invalid());
        }
    }
    Ok(())
}

/// Reconstruct the ordered coefficient inventory once per cell.
pub(super) fn constants(
    cas: &mut Cas,
    q: &Question<'_>,
    c: &Certificate,
    b: &mut Budget,
) -> Result<Vec<Vec<Interval>>, Fault> {
    let d = &q.first;
    let width = d
        .modes
        .len()
        .checked_mul(3)
        .and_then(|n| n.checked_add(3))
        .ok_or_else(invalid)?;
    let mut scopes = Vec::new();
    b.work(2, AT)?;
    scopes
        .try_reserve_exact(q.cells.len())
        .map_err(|_| Fault::allocation(AT))?;
    for (cell, row) in q.cells.iter().zip(&c.parameters) {
        b.work(3, AT)?;
        membership(cas, q, cell, b)?;
        if row.len() != width {
            return Err(invalid());
        }
        let mut values = Vec::new();
        values
            .try_reserve_exact(width)
            .map_err(|_| Fault::allocation(AT))?;
        let inputs = [d.epoch, d.offset, d.level]
            .into_iter()
            .chain(d.modes.iter().flat_map(|m| [&m.rate, &m.cosine, &m.sine]));
        for (h, evidence) in inputs.zip(row) {
            values.push(value(cas, d.context, cell, h, evidence, b)?);
        }
        scopes.push(values);
    }
    Ok(scopes)
}

/// Check derivative correspondence once, including all erased inputs.
pub(super) fn run(
    cas: &mut Cas,
    q: &Question<'_>,
    c: &Certificate,
    b: &mut Budget,
) -> Result<(), Fault> {
    b.work(1, AT)?;
    let count = size(c.nodes.len(), AT)?;
    let roots = size(q.cells.len(), AT)?;
    let entries = size(q.first.modes.len(), AT)?
        .saturating_mul(3)
        .saturating_add(3);
    let bytes = count
        .saturating_mul(size_of::<Option<usize>>() as u64)
        .saturating_add(roots.saturating_mul(size_of::<Vec<Interval>>() as u64))
        .saturating_add(
            roots
                .saturating_mul(entries)
                .saturating_mul(size_of::<Interval>() as u64),
        );
    b.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
    b.with_retained_payload(bytes, AT, |b| {
        let pi = premises(cas, q, c, b)?;
        tails(c, b)?;
        let scopes = constants(cas, q, c, b)?;
        forest(cas, q, c, &pi, &scopes, b)
    })
}

/// Validate shared scalar inputs independently of the subdivision.
pub(super) fn premises(
    cas: &mut Cas,
    q: &Question<'_>,
    c: &Certificate,
    b: &mut Budget,
) -> Result<Interval, Fault> {
    if q.first.order != Order::First
        || q.tau.is_negative()
        || q.tau.is_zero()
        || q.epsilon.is_negative()
        || q.epsilon.is_zero()
        || q.versions.is_empty()
    {
        return Err(invalid());
    }
    c.pi.check(b)?;
    let pi = Interval::new(c.pi.lower.clone(), c.pi.upper.clone(), b)?;
    valid(&q.window, &pi, b)?;
    let second = Derivative {
        order: Order::Second,
        target: q.second,
        ..q.first
    };
    for (question, proof) in [&q.first, &second].into_iter().zip(&c.derivatives) {
        let handle = cas.replay_sinusoid_derivative(question, proof, b)?;
        cas.sinusoid_derivative_claim(&handle, question, b)?;
    }
    Ok(pi)
}

/// Compare original theorem data in encounter order, preserving each phase check.
fn tails(c: &Certificate, b: &mut Budget) -> Result<(), Fault> {
    use super::{Reduction, SincosTaylorClaim};
    let mut verified: Vec<&SincosTaylorClaim> = Vec::new();
    for node in &c.nodes {
        b.work(1, AT)?;
        let Status::Terminal(leaf) = &node.status else {
            continue;
        };
        let recipes = match leaf.as_ref() {
            Leaf::Isolated(all, _) => all.as_slice(),
            Leaf::Endpoint(_, _, _, item, _) | Leaf::RootFree(item) => std::slice::from_ref(item),
            Leaf::Unresolved(_, last) => last.as_slice(),
        };
        for recipe in recipes {
            for reduction in &recipe.reductions {
                b.work(1, AT)?;
                let Reduction::Taylor(_, claim) = reduction else {
                    continue;
                };
                for value in [&claim.radius, &claim.sine_tail, &claim.cosine_tail] {
                    value.check(b, AT)?;
                }
                b.work(size(verified.len(), AT)?, AT)?;
                if verified.contains(&claim.as_ref()) {
                    continue;
                }
                let count = size(verified.len(), AT)?.saturating_add(1);
                b.check(BudgetKind::ProofNodes, count, AT)?;
                b.check(
                    BudgetKind::StagedPayloadBytes,
                    count.saturating_mul(size_of::<&SincosTaylorClaim>() as u64),
                    AT,
                )?;
                b.work(2, AT)?;
                verified
                    .try_reserve_exact(1)
                    .map_err(|_| Fault::allocation(AT))?;
                crate::trig::taylor::check_sincos_taylor(claim.as_ref().clone(), b)?;
                verified.push(claim);
            }
        }
    }
    Ok(())
}
