// SPDX-License-Identifier: AGPL-3.0-only
//! Bounded inverse of the version-one ordered proof frames.
use super::{
    AT, Anchor, Budget, BudgetKind, Cas, Certificate, Disposition, Encoder, Face, Fault,
    FiniteSumRecipe, Interval, Leaf, Node, PiBoundCertificate, Question, Reduction,
    RefinementPolicy, SincosTaylorClaim, Status, ValueEvidence, Window, invalid, size, wire,
};
use crate::wire_read::Reader;

/// Fixed admission widths include the inline owners only. Children pay separately.
const REDUCTION: u64 = 32;
/// One ordered input row.
const ROW: u64 = 32;
/// One literal or delegated coefficient.
const VALUE: u64 = 64;
/// One flat partition entry.
const NODE: u64 = 512;
/// One conditional circular theorem.
const TAYLOR: u64 = 256;
/// One terminal theorem.
const LEAF: u64 = 1024;
/// Original enclosure proof header with owned vector descriptors.
const ENCLOSURE: u64 = 1024;

const _: () = {
    assert!(size_of::<Reduction>() as u64 <= REDUCTION);
    assert!(size_of::<Vec<ValueEvidence>>() as u64 <= ROW);
    assert!(size_of::<ValueEvidence>() as u64 <= VALUE);
    assert!(size_of::<Node>() as u64 <= NODE);
    assert!(size_of::<SincosTaylorClaim>() as u64 <= TAYLOR);
    assert!(size_of::<Leaf>() as u64 <= LEAF);
    assert!(size_of::<super::EnclosureCertificate>() as u64 <= ENCLOSURE);
};

/// Keep the owned storage measure after the temporary native reader expires.
struct Input<'a, 'b> {
    /// Canonical bounded primitive reader.
    reader: Reader<'a, 'b>,
    /// Cumulative list, box and proof backing.
    retained: u64,
}

impl<'a, 'b> std::ops::Deref for Input<'a, 'b> {
    type Target = Reader<'a, 'b>;

    fn deref(&self) -> &Self::Target {
        &self.reader
    }
}

impl std::ops::DerefMut for Input<'_, '_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.reader
    }
}

impl Input<'_, '_> {
    /// The reader has already charged this backing. Carry only the live byte obligation.
    fn keep(&mut self, count: u64, width: u64) -> Result<(), Fault> {
        self.retained = count
            .checked_mul(width)
            .and_then(|n| self.retained.checked_add(n))
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
        self.budget
            .check(BudgetKind::StagedPayloadBytes, self.retained, AT)
    }

    /// Check the count and payload independently before the first reservation.
    fn records(&mut self, kind: BudgetKind, minimum: u64, width: u64) -> Result<usize, Fault> {
        let n = self.reader.count(kind, minimum, width)?;
        self.keep(size(n, AT)?, width)?;
        Ok(n)
    }

    /// Preflight each boxed child before reading its body.
    fn boxed(&mut self, width: u64) -> Result<(), Fault> {
        self.keep(1, width)?;
        self.reader.allocation(width)
    }
}

/// Check both semantic count and physical backing before growth.
fn list<T>(
    r: &mut Input<'_, '_>,
    minimum: u64,
    width: u64,
    mut item: impl FnMut(&mut Input<'_, '_>) -> Result<T, Fault>,
) -> Result<Vec<T>, Fault> {
    let count = r.records(BudgetKind::ProofNodes, minimum, width)?;
    r.budget.work(2, AT)?;
    let mut records = Vec::new();
    records
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    for _ in 0..count {
        r.budget.work(1, AT)?;
        records.push(item(r)?);
    }
    Ok(records)
}

/// Exact owned witness copy.
fn blob(r: &mut Input<'_, '_>) -> Result<Vec<u8>, Fault> {
    let count = r.records(BudgetKind::WitnessBytes, 1, 1)?;
    r.budget.work(size(count, AT)?.saturating_add(2), AT)?;
    let mut bytes = Vec::new();
    bytes
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    bytes.extend_from_slice(r.take(count)?);
    Ok(bytes)
}

/// Exact affine expression in pi.
fn face(r: &mut Input<'_, '_>) -> Result<Face, Fault> {
    Ok(Face {
        a: r.rational()?,
        b: r.rational()?,
    })
}

/// Decode ownership separately from the numerical closure.
fn window(r: &mut Input<'_, '_>) -> Result<Window, Fault> {
    Ok(Window {
        lower: face(r)?,
        upper: face(r)?,
        owned: [r.boolean()?, r.boolean()?],
    })
}

/// The index uses signed big-endian transport.
fn reduction(r: &mut Input<'_, '_>) -> Result<Reduction, Fault> {
    match r.byte()? {
        0 => Ok(Reduction::Full),
        1 => {
            let k = i64::from_be_bytes(r.take(8)?.try_into().map_err(|_| invalid())?);
            let degree = r.small()?;
            r.budget
                .check(BudgetKind::PolynomialDegree, u64::from(degree), AT)?;
            r.boxed(TAYLOR)?;
            r.budget.work(2, AT)?;
            Ok(Reduction::Taylor(
                k,
                Box::new(SincosTaylorClaim {
                    degree,
                    radius: r.rational()?,
                    sine_tail: r.rational()?,
                    cosine_tail: r.rational()?,
                }),
            ))
        }
        _ => Err(invalid()),
    }
}

/// Preserve mode order and outward target.
fn recipe(r: &mut Input<'_, '_>) -> Result<FiniteSumRecipe, Fault> {
    let claimed = Interval::new(r.rational()?, r.rational()?, r.budget)?;
    Ok(FiniteSumRecipe {
        claimed,
        reductions: list(r, 1, REDUCTION, reduction)?,
    })
}

/// Strict closed classification.
fn disposition(r: &mut Input<'_, '_>) -> Result<Disposition, Fault> {
    match r.byte()? {
        0 => Ok(Disposition::Emit),
        1 => Ok(Disposition::Opposite),
        2 => Ok(Disposition::Excluded),
        _ => Err(invalid()),
    }
}

/// No implicit conversion of a failed terminal into an unresolved one.
fn leaf(tag: u8, r: &mut Input<'_, '_>) -> Result<Leaf, Fault> {
    match tag {
        1 => Ok(Leaf::RootFree(recipe(r)?)),
        2 => {
            let action = disposition(r)?;
            Ok(Leaf::Isolated([recipe(r)?, recipe(r)?, recipe(r)?], action))
        }
        3 => {
            let right = r.boolean()?;
            let action = disposition(r)?;
            let equality = blob(r)?;
            let anchor = match r.byte()? {
                0 => Anchor::Simple(None),
                1 => Anchor::Simple(Some(window(r)?)),
                2 => Anchor::Quadratic(window(r)?, blob(r)?),
                _ => return Err(invalid()),
            };
            Ok(Leaf::Endpoint(right, equality, anchor, recipe(r)?, action))
        }
        4 => {
            let attempt = r.small()?;
            let last = r.boolean()?.then(|| recipe(r)).transpose()?;
            Ok(Leaf::Unresolved(attempt, last))
        }
        _ => Err(invalid()),
    }
}

/// Node indices are fixed-width local ordinals.
fn index(r: &mut Input<'_, '_>) -> Result<usize, Fault> {
    usize::try_from(r.index()?).map_err(|_| invalid())
}

/// Flat records avoid a recursion budget controlled by child references.
fn node(r: &mut Input<'_, '_>) -> Result<Node, Fault> {
    let parent = r.boolean()?.then(|| index(r)).transpose()?;
    let depth = r.small()?;
    r.budget.check(BudgetKind::Depth, u64::from(depth), AT)?;
    let window = window(r)?;
    let status = match r.byte()? {
        0 => Status::Split(face(r)?, [index(r)?, index(r)?]),
        tag @ 1..=4 => {
            r.boxed(LEAF)?;
            r.budget.work(2, AT)?;
            Status::Terminal(Box::new(leaf(tag, r)?))
        }
        _ => return Err(invalid()),
    };
    Ok(Node {
        parent,
        depth,
        window,
        status,
    })
}

/// Delegate original evidence to its versioned proof reader.
fn parameter(r: &mut Input<'_, '_>) -> Result<ValueEvidence, Fault> {
    match r.byte()? {
        0 => Ok(ValueEvidence::Literal),
        1 => {
            let policy = RefinementPolicy {
                version: r.small()?,
                precision: r.small()?,
                grid_ceiling: r.small()?,
                rounds: r.small()?,
                reduction_ceiling: r.small()?,
                term_ceiling: r.small()?,
                checking_work: r.unsigned()?,
            };
            if policy.version != 1 {
                return Err(invalid());
            }
            let length = r.records(BudgetKind::WitnessBytes, 1, 1)?;
            let bytes = r.take(length)?;
            r.boxed(ENCLOSURE)?;
            r.budget.work(2, AT)?;
            let proof = super::EnclosureCertificate::from_bytes(bytes, r.budget)?;
            Ok(ValueEvidence::OriginalEnclosure(policy, Box::new(proof)))
        }
        _ => Err(invalid()),
    }
}

/// Reconstruct the expected request before accepting any proof allocation.
pub(super) fn read(
    cas: &Cas,
    q: &Question<'_>,
    bytes: &[u8],
    b: &mut Budget,
) -> Result<(Certificate, u64), Fault> {
    let length = size(bytes.len(), AT)?;
    b.check(BudgetKind::WitnessBytes, length, AT)?;
    b.check(BudgetKind::OutputBytes, length, AT)?;
    b.work(1, AT)?;
    let mut r = Input {
        reader: Reader::new(bytes, b)?,
        retained: 0,
    };
    if r.take(8)? != b"NRZISO01" {
        return Err(invalid());
    }
    let mut expected = Encoder::witness(r.budget, AT);
    wire::request(cas, q, &mut expected)?;
    let prefix = expected.finish();
    r.budget.work(size(prefix.len(), AT)?, AT)?;
    if r.take(prefix.len())? != prefix {
        return Err(invalid());
    }
    drop(prefix);
    let version = r.small()?;
    if version != 1 {
        return Err(invalid());
    }
    let pi = PiBoundCertificate {
        version,
        terms: [r.small()?, r.small()?],
        sums: [r.rational()?, r.rational()?],
        lower: r.rational()?,
        upper: r.rational()?,
    };
    let derivatives = [blob(&mut r)?, blob(&mut r)?];
    let parameters = list(&mut r, 4, ROW, |row| list(row, 1, VALUE, parameter))?;
    let complete = r.boolean()?;
    let nodes = list(&mut r, 12, NODE, node)?;
    r.finished()?;
    let retained = r.retained;
    let forest = Certificate {
        pi,
        derivatives,
        parameters,
        nodes,
        complete,
    };
    b.with_retained_payload(retained, AT, |b| wire::compare(cas, q, &forest, bytes, b))?;
    Ok((forest, retained))
}
