// SPDX-License-Identifier: AGPL-3.0-only
//! Successful proposals retain checked shared premises in the graph.
//! Only independent replay publishes a sinusoid isolation theorem.
use super::checker::{at, before, constants, disposition, equality, hull, premises};
use super::range::{GRID, Scope, sign};
use super::{
    AT, Anchor, Budget, BudgetKind, Cas, Certificate, Disposition, Face, Fault, FiniteSumRecipe,
    Interval, Leaf, Node, PiBoundCertificate, Predicate, Question, Rational, Reduction,
    SincosTaylorClaim, Status, ValueEvidence, Window, invalid, size,
};
use std::cmp::Ordering;

/// Owned search result, independently encodable after a resource stop.
#[derive(Debug)]
pub struct IsolationProposal {
    /// Entire covering including pending obligations.
    pub certificate: Certificate,
    /// Caller limit reached during subdivision, distinct from a planned stop.
    pub exhausted: Option<Fault>,
}

/// Portable equality at one exact face of the original question.
#[derive(Debug)]
pub struct SuppliedAnchor {
    /// Candidate subdivision face.
    pub face: Face,
    /// Equality for the requested function (first derivative for extrema).
    pub equality: Vec<u8>,
    /// Additional first derivative equality for a quadratic contact.
    pub stationary: Option<Vec<u8>>,
    /// Optional wider hull for strict two-sided evidence.
    pub neighborhood: Option<Window>,
}

/// Finite search inputs. Proof frames are consumed once per forest.
#[derive(Debug)]
pub struct IsolationPlan {
    /// Total records, including every initial cell.
    pub nodes: usize,
    /// Deepest admitted child.
    pub depth: u32,
    /// Maximum numerical and cut refinements per node.
    pub attempts: u32,
    /// Maximum supplied face inventory.
    pub anchor_limit: usize,
    /// Maximum simultaneous retained terminal recipes.
    pub evidence: usize,
    /// Ordered exact substitutions.
    pub anchors: Vec<SuppliedAnchor>,
    /// Common checked phase reduction.
    pub pi: PiBoundCertificate,
    /// Ordered residual preparations, one per attempt.
    pub schedule: Vec<SincosTaylorClaim>,
    /// Original ordered derivative proof frames.
    pub derivatives: [Vec<u8>; 2],
    /// Original coefficient evidence in cell order.
    pub parameters: Vec<Vec<ValueEvidence>>,
}

/// Prepay acquisition and disposal, independent of physical vector widths.
fn reserve<T>(n: usize, b: &mut Budget) -> Result<Vec<T>, Fault> {
    b.work(2, AT)?;
    let mut items = Vec::new();
    items
        .try_reserve_exact(n)
        .map_err(|_| Fault::allocation(AT))?;
    Ok(items)
}

/// Exact rational midpoint or bounded inner dyadic approximation.
fn bisect(w: &Window, pi: &Interval, attempts: u32, b: &mut Budget) -> Result<Option<Face>, Fault> {
    let two = Rational::from_ratio(2, 1, b)?;
    if w.lower.b.is_zero() && w.upper.b.is_zero() {
        return Ok(Some(Face {
            a: w.lower.a.add(&w.upper.a, b)?.div(&two, b)?,
            b: Rational::zero(),
        }));
    }
    let left = at(&w.lower, pi, b)?;
    let right = at(&w.upper, pi, b)?;
    let middle = left.upper().add(right.lower(), b)?.div(&two, b)?;
    for step in 0..attempts {
        b.work(1, AT)?;
        let scale = two.pow(i64::from(step) + 16, b)?;
        let a = middle.mul(&scale, b)?.floor(b)?.div(&scale, b)?;
        let cut = Face {
            a,
            b: Rational::zero(),
        };
        if before(&w.lower, &cut, pi, b)? && before(&cut, &w.upper, pi, b)? {
            return Ok(Some(cut));
        }
    }
    Ok(None)
}

/// Select a quadrant only if the entire shifted argument fits its checked radius.
fn reduce(
    u: &Interval,
    pi: &Interval,
    claim: &SincosTaylorClaim,
    b: &mut Budget,
) -> Result<Reduction, Fault> {
    let center = u.lower().add(u.upper(), b)?;
    let midpoint = pi
        .lower()
        .add(pi.upper(), b)?
        .div(&Rational::from_ratio(2, 1, b)?, b)?;
    let nearest = center
        .div(&midpoint, b)?
        .add(&Rational::from_ratio(1, 2, b)?, b)?
        .floor(b)?;
    let Some(index) = nearest.integer_exponent(b)? else {
        return Ok(Reduction::Full);
    };
    let shift = Interval::singleton(&Rational::from_ratio(index, 2, b)?, b)?;
    let residual = u.sub(&shift.mul(pi, GRID, b)?, GRID, b)?;
    if residual.abs(GRID, b)?.upper().compare(&claim.radius, b)? == Ordering::Greater {
        return Ok(Reduction::Full);
    }
    b.work(2, AT)?;
    Ok(Reduction::Taylor(index, Box::new(claim.clone())))
}

/// Local immutable premises for one visit.
struct Attempt<'a> {
    /// Original numerical scope.
    scope: Scope<'a>,
    /// Requested predicate and tolerance.
    question: &'a Question<'a>,
    /// Checked conditional Taylor theorem.
    claim: &'a SincosTaylorClaim,
    /// First pass for the requested predicate.
    order: u8,
}

impl Attempt<'_> {
    /// Evaluate consecutive orders using a single joint circular evaluation per mode.
    fn ranges<const N: usize>(
        &self,
        time: &Interval,
        b: &mut Budget,
    ) -> Result<[FiniteSumRecipe; N], Fault> {
        let [epoch, _, _, modes @ ..] = self.scope.values else {
            return Err(invalid());
        };
        let delta = time.sub(epoch, GRID, b)?;
        let mut reductions = reserve(modes.len() / 3, b)?;
        for [frequency, _, _] in modes.as_chunks::<3>().0 {
            b.work(1, AT)?;
            reductions.push(reduce(
                &frequency.mul(&delta, GRID, b)?,
                self.scope.pi,
                self.claim,
                b,
            )?);
        }
        let zero = Interval::singleton(&Rational::zero(), b)?;
        let mut sums = std::array::from_fn::<_, N, _>(|_| zero.clone());
        self.scope
            .evaluate(time, self.order, &mut sums, &reductions, b)?;
        // Move the original backing once. Each additional recipe needs its
        // own vector, quadrant bytes and prepaid boxed theorem edges.
        let mut owners = std::array::from_fn::<_, N, _>(|_| Vec::new());
        let (first, rest) = owners.split_first_mut().ok_or_else(invalid)?;
        for copy in rest {
            *copy = reserve(reductions.len(), b)?;
            for reduction in &reductions {
                b.work(1, AT)?;
                if matches!(reduction, Reduction::Taylor(..)) {
                    b.work(10, AT)?;
                }
                copy.push(reduction.clone());
            }
        }
        *first = reductions;
        let mut rows = owners.into_iter();
        Ok(sums.map(|claimed| FiniteSumRecipe {
            claimed,
            reductions: rows.next().unwrap_or_default(),
        }))
    }

    /// Check the exact boundary and the closed remainder under the same theorem.
    fn endpoint(
        &self,
        w: &Window,
        supplied: &SuppliedAnchor,
        right: bool,
        b: &mut Budget,
    ) -> Result<Option<Leaf>, Fault> {
        let owned = w.owned[usize::from(right)];
        let quadratic = supplied.stationary.is_some();
        let mut region = w.clone();
        let pi = self.scope.pi;
        let both = owned && (quadratic || self.question.predicate != Predicate::Level);
        if both && let Some(extra) = &supplied.neighborhood {
            if before(&extra.lower, &w.lower, pi, b)? {
                region.lower = extra.lower.clone();
            }
            if before(&w.upper, &extra.upper, pi, b)? {
                region.upper = extra.upper.clone();
            }
        }
        let region = &region;
        if both
            && (!before(&region.lower, &supplied.face, pi, b)?
                || !before(&supplied.face, &region.upper, pi, b)?)
        {
            return Ok(None);
        }
        let time = hull(region, pi, b)?;
        let recipe = if quadratic {
            let [_, _, curvature] = self.ranges(&time, b)?;
            curvature
        } else {
            let [_, slope] = self.ranges(&time, b)?;
            slope
        };
        let direction = sign(&recipe.claimed, b)?;
        if direction == 0 {
            return Ok(None);
        }
        let extra = supplied.stationary.as_ref().map_or(0, Vec::len);
        b.work(
            size(supplied.equality.len(), AT)?
                .saturating_add(size(extra, AT)?)
                .saturating_add(4),
            AT,
        )?;
        let law = supplied.stationary.as_ref().map_or_else(
            || Anchor::Simple(both.then(|| region.clone())),
            |proof| Anchor::Quadratic(region.clone(), proof.clone()),
        );
        Ok(Some(Leaf::Endpoint(
            right,
            supplied.equality.clone(),
            law,
            recipe,
            action(self.question, owned, direction, quadratic),
        )))
    }

    /// Preserve a valid whole-hull enclosure when a sign test is inconclusive.
    fn classify(
        &self,
        w: &Window,
        anchors: &[SuppliedAnchor],
        ordinal: u32,
        b: &mut Budget,
    ) -> Result<Leaf, Fault> {
        for proof in anchors {
            b.work(2, AT)?;
            if (proof.face == w.lower || proof.face == w.upper)
                && let Some(item) = self.endpoint(w, proof, proof.face == w.upper, b)?
            {
                return Ok(item);
            }
        }
        let region = hull(w, self.scope.pi, b)?;
        let [value, trend] = self.ranges(&region, b)?;
        if sign(&value.claimed, b)? != 0 {
            return Ok(Leaf::RootFree(value));
        }
        let direction = sign(&trend.claimed, b)?;
        if direction != 0 && region.width(b)?.compare(&self.question.tau, b)? != Ordering::Greater {
            let [left] = self.ranges(&at(&w.lower, self.scope.pi, b)?, b)?;
            let [right] = self.ranges(&at(&w.upper, self.scope.pi, b)?, b)?;
            if sign(&left.claimed, b)? == -direction && sign(&right.claimed, b)? == direction {
                return Ok(Leaf::Isolated(
                    [left, right, trend],
                    action(self.question, true, direction, false),
                ));
            }
        }
        Ok(Leaf::Unresolved(ordinal, Some(value)))
    }
}

/// Derive the unique admitted disposition through the existing predicate table.
fn action(q: &Question<'_>, owned: bool, sign: i8, quadratic: bool) -> Disposition {
    if !owned {
        return Disposition::Excluded;
    }
    if disposition(q, true, sign, quadratic, Disposition::Emit).is_ok() {
        Disposition::Emit
    } else {
        Disposition::Opposite
    }
}

/// Ordered controller storage.
struct Controller {
    /// Pending node and owning cell.
    stack: Vec<(usize, usize)>,
    /// Original roots.
    roots: Vec<usize>,
    /// Live recipe inventory.
    retained: usize,
}

/// Initialize a pending region before attempting any proof.
fn pending(parent: Option<usize>, depth: u32, window: Window) -> Node {
    Node {
        parent,
        depth,
        window,
        status: Status::Terminal(Box::new(Leaf::Unresolved(0, None))),
    }
}

/// Physical backing is independent of the logical tariff.
fn backing<T>(count: usize) -> Result<u64, Fault> {
    size(count, AT)?
        .checked_mul(size_of::<T>() as u64)
        .ok_or_else(invalid)
}

impl IsolationPlan {
    /// Bound simultaneous traversal, coefficient, candidate and evidence owners.
    pub(super) fn admission(&self, q: &Question<'_>, b: &mut Budget) -> Result<u64, Fault> {
        let p = q.cells.len();
        if p == 0
            || p > self.nodes
            || self.parameters.len() != p
            || self.anchors.len() > self.anchor_limit
            || self.schedule.len() > self.attempts as usize
        {
            return Err(invalid());
        }
        b.check(BudgetKind::ProofNodes, size(self.nodes, AT)?, AT)?;
        b.check(BudgetKind::ProofNodes, size(self.evidence, AT)?, AT)?;
        b.check(BudgetKind::Edges, size(self.nodes - p, AT)?, AT)?;
        b.check(BudgetKind::Depth, u64::from(self.depth), AT)?;
        b.check(BudgetKind::MatchAttempts, u64::from(self.attempts), AT)?;
        let modes = q.first.modes.len();
        let width = modes
            .checked_mul(3)
            .and_then(|n| n.checked_add(3))
            .ok_or_else(invalid)?;
        let mut bytes = size_of::<Controller>() as u64 + size_of::<Certificate>() as u64;
        for amount in [
            backing::<usize>(p)?,
            backing::<Vec<ValueEvidence>>(self.parameters.capacity())?,
            backing::<ValueEvidence>(p.checked_mul(width).ok_or_else(invalid)?)?,
            backing::<SuppliedAnchor>(self.anchors.capacity())?,
            backing::<SincosTaylorClaim>(self.schedule.capacity())?,
            backing::<Node>(self.nodes)?,
            backing::<Leaf>(self.nodes)?,
            backing::<(usize, usize)>(self.nodes)?,
            backing::<Vec<Interval>>(p)?,
            backing::<Interval>(p.checked_mul(width).ok_or_else(invalid)?)?,
            backing::<Reduction>(modes)?
                .saturating_add(backing::<SincosTaylorClaim>(modes)?)
                .saturating_mul(size(self.evidence, AT)?.saturating_add(9)),
        ] {
            bytes = bytes.checked_add(amount).ok_or_else(invalid)?;
        }
        for frame in &self.derivatives {
            bytes = bytes
                .checked_add(size(frame.capacity(), AT)?)
                .ok_or_else(invalid)?;
        }
        for row in &self.parameters {
            if row.len() != width {
                return Err(invalid());
            }
            b.work(size(row.len(), AT)?, AT)?;
            for input in row {
                if let ValueEvidence::OriginalEnclosure(_, proof) = input {
                    for count in [
                        proof.records.len(),
                        proof.derivatives.len(),
                        proof.powers.len(),
                        proof.exponentials.len(),
                        proof.logarithms.len(),
                    ] {
                        b.work(size(count, AT)?, AT)?;
                    }
                    let owner = size_of::<crate::enclosure::EnclosureCertificate>() as u64;
                    bytes = bytes
                        .checked_add(owner)
                        .and_then(|n| n.checked_add(crate::enclosure::certificate_bytes(proof)))
                        .ok_or_else(invalid)?;
                }
            }
        }
        let mut largest = 0;
        for anchor in &self.anchors {
            b.work(1, AT)?;
            let capacity = anchor.stationary.as_ref().map_or(0, Vec::capacity);
            bytes = bytes
                .checked_add(size(anchor.equality.capacity(), AT)?)
                .and_then(|n| n.checked_add(capacity as u64))
                .ok_or_else(invalid)?;
            let second = anchor.stationary.as_ref().map_or(0, Vec::len);
            let frames = size(anchor.equality.len(), AT)?.saturating_add(size(second, AT)?);
            largest = largest.max(frames);
        }
        bytes = bytes
            .checked_add(largest.saturating_mul(size(self.evidence, AT)?.saturating_add(1)))
            .ok_or_else(invalid)?;
        b.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
        Ok(bytes)
    }
}

/// Search context shared by the ordered stack.
struct Search<'a> {
    /// Original source.
    q: &'a Question<'a>,
    /// Common verified bounds.
    pi: &'a Interval,
    /// Proposed cuts in priority order.
    anchors: &'a [SuppliedAnchor],
    /// Checked preparations.
    schedule: &'a [SincosTaylorClaim],
    /// Maximum attempts.
    attempts: u32,
    /// Event pass.
    order: u8,
}

impl Search<'_> {
    /// Scan supplied faces once per attempt and once more for subdivision.
    fn visit(
        &self,
        values: &[Interval],
        w: &Window,
        split: bool,
        b: &mut Budget,
    ) -> Result<(Leaf, Option<Face>, u32), Fault> {
        let mut last = Leaf::Unresolved(0, None);
        for (index, claim) in self.schedule.iter().enumerate() {
            b.work(2, AT)?;
            let attempt = Attempt {
                scope: Scope {
                    values,
                    pi: self.pi,
                },
                question: self.q,
                order: self.order,
                claim,
            };
            let ordinal = u32::try_from(index + 1).map_err(|_| invalid())?;
            last = attempt.classify(w, self.anchors, ordinal, b)?;
            if !matches!(last, Leaf::Unresolved(..)) {
                return Ok((last, None, ordinal));
            }
        }
        let ordinal = u32::try_from(self.schedule.len()).map_err(|_| invalid())?;
        if split && ordinal > 0 && w.lower != w.upper {
            for anchor in self.anchors {
                b.work(2, AT)?;
                if before(&w.lower, &anchor.face, self.pi, b)?
                    && before(&anchor.face, &w.upper, self.pi, b)?
                {
                    return Ok((last, Some(anchor.face.clone()), ordinal));
                }
            }
            return Ok((last, bisect(w, self.pi, self.attempts, b)?, ordinal));
        }
        Ok((last, None, ordinal))
    }
}

impl Controller {
    /// Install a complete checked pair, inheriting just the two exterior owners.
    fn split(
        &mut self,
        nodes: &mut Vec<Node>,
        index: usize,
        cell: usize,
        cut: Face,
        b: &mut Budget,
    ) -> Result<(), Fault> {
        // Two edges at two each, two boxes at two each, four face
        // transfers and two stack visits. The parent takes the moved seam.
        b.work(14, AT)?;
        let parent = &nodes[index];
        let depth = parent.depth.checked_add(1).ok_or_else(invalid)?;
        let w = &parent.window;
        let left = pending(
            Some(index),
            depth,
            Window {
                lower: w.lower.clone(),
                upper: cut.clone(),
                owned: [w.owned[0], false],
            },
        );
        let right = pending(
            Some(index),
            depth,
            Window {
                lower: cut.clone(),
                upper: w.upper.clone(),
                owned: [true, w.owned[1]],
            },
        );
        let l = nodes.len();
        let r = l + 1;
        nodes.extend([left, right]);
        nodes[index].status = Status::Split(cut, [l, r]);
        self.stack.extend([(r, cell), (l, cell)]);
        Ok(())
    }

    /// Publish all shared premises before the first numerical visit.
    fn prepare(
        forest: &Certificate,
        plan: &IsolationPlan,
        q: &Question<'_>,
        cas: &mut Cas,
        b: &mut Budget,
    ) -> Result<(Interval, Vec<Vec<Interval>>, u8), Fault> {
        let pi = premises(cas, q, forest, b)?;
        let scopes = constants(cas, q, forest, b)?;
        let order = u8::from(matches!(
            q.predicate,
            Predicate::Minimum | Predicate::Maximum
        ));
        for anchor in &plan.anchors {
            b.work(1, AT)?;
            equality(cas, q, &anchor.face, order, &anchor.equality, b)?;
            if let Some(frame) = &anchor.stationary {
                if order != 0 {
                    return Err(invalid());
                }
                equality(cas, q, &anchor.face, 1, frame, b)?;
            }
            if let Some(region) = &anchor.neighborhood {
                super::checker::valid(region, &pi, b)?;
            }
        }
        for claim in &plan.schedule {
            b.work(1, AT)?;
            crate::trig::taylor::check_sincos_taylor(claim.clone(), b)?;
        }
        Ok((pi, scopes, order))
    }

    /// Exhaustion here always leaves an owned covering.
    fn walk(
        &mut self,
        forest: &mut Certificate,
        plan: &IsolationPlan,
        search: &Search<'_>,
        scopes: &[Vec<Interval>],
        b: &mut Budget,
    ) -> Result<Option<Fault>, Fault> {
        match self.search(forest, plan, search, scopes, b) {
            Ok(()) => Ok(None),
            Err(fault) if matches!(fault.kind, crate::FaultKind::Exhausted { .. }) => {
                forest.complete = false;
                Ok(Some(fault))
            }
            Err(fault) => Err(fault),
        }
    }

    /// The stack and every live node already have backing before entry.
    fn search(
        &mut self,
        forest: &mut Certificate,
        plan: &IsolationPlan,
        search: &Search<'_>,
        scopes: &[Vec<Interval>],
        b: &mut Budget,
    ) -> Result<(), Fault> {
        forest.complete = true;
        while let Some((index, cell)) = self.stack.pop() {
            if self.retained == plan.evidence {
                forest.complete = false;
                break;
            }
            b.work(3, AT)?;
            let node = &forest.nodes[index];
            let room = node.depth < plan.depth && plan.nodes - forest.nodes.len() >= 2;
            let (mut item, cut, ordinal) = search.visit(&scopes[cell], &node.window, room, b)?;
            if let Some(cut) = cut {
                self.split(&mut forest.nodes, index, cell, cut, b)?;
                continue;
            }
            let count = match &item {
                Leaf::Isolated(..) => 3,
                Leaf::Unresolved(_, last) => usize::from(last.is_some()),
                _ => 1,
            };
            if count > plan.evidence - self.retained {
                item = Leaf::Unresolved(ordinal, None);
            } else {
                b.work(size(count, AT)?.saturating_mul(3), AT)?;
                self.retained += count;
            }
            forest.complete &= !matches!(item, Leaf::Unresolved(..));
            let Status::Terminal(slot) = &mut forest.nodes[index].status else {
                return Err(invalid());
            };
            **slot = item;
        }
        Ok(())
    }
}

impl Cas {
    /// Propose a finite covering, including every pending region. Authenticate by replay.
    ///
    /// The caller supplies both ordered analytic closures and each coefficient row.
    /// The input question remains the original obligation on refusal. On success
    /// retain this owner until publication succeeds or the request is cancelled.
    ///
    /// # Errors
    /// Refuses invalid requests and exhaustion before shared preparation finishes.
    pub fn isolate_sinusoid(
        &mut self,
        q: &Question<'_>,
        mut plan: IsolationPlan,
        budget: &mut Budget,
    ) -> Result<IsolationProposal, Fault> {
        budget.with_work_phase("sinusoid isolation", "produce", |b| {
            b.work(1, AT)?;
            let bytes = plan.admission(q, b)?;
            let p = q.cells.len();
            let n = plan.nodes;
            b.with_retained_payload(bytes, AT, |b| {
                let mut control = Controller {
                    stack: reserve(n, b)?,
                    roots: reserve(p, b)?,
                    retained: 0,
                };
                let mut nodes = reserve(n, b)?;
                for cell in 0..p {
                    b.work(5, AT)?;
                    nodes.push(pending(None, 0, q.window.clone()));
                    control.roots.push(cell);
                }
                control
                    .stack
                    .extend(control.roots.iter().rev().map(|&i| (i, i)));
                let mut forest = Certificate {
                    pi: plan.pi.clone(),
                    derivatives: std::mem::take(&mut plan.derivatives),
                    parameters: std::mem::take(&mut plan.parameters),
                    nodes,
                    complete: false,
                };
                let (pi, scopes, order) =
                    self.transaction(b, |cas, b| Controller::prepare(&forest, &plan, q, cas, b))?;
                let search = Search {
                    q,
                    pi: &pi,
                    anchors: &plan.anchors,
                    schedule: &plan.schedule,
                    attempts: plan.attempts,
                    order,
                };
                let exhausted = control.walk(&mut forest, &plan, &search, &scopes, b)?;
                Ok(IsolationProposal {
                    certificate: forest,
                    exhausted,
                })
            })
        })
    }
}
