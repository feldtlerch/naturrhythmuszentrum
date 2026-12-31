// SPDX-License-Identifier: AGPL-3.0-only
//! Equality inventory for the authenticated publication claim.

use super::{ExpectedUnionRequest, UnionBridgeClaim};
use crate::enclosure::lc_affine_fibre::{
    ClockPhaseSourceKind, PiAffine, TimingClockPhaseSourceKind, TimingSourceKind,
};
use crate::enclosure::lc_future_fibre_map::relation::question_work_handles;
use crate::enclosure::lc_future_ray::{FutureRayRequest, FutureRaySource};
use crate::pi_bounds::PiBoundCertificate;
use crate::{Location, Rational};

/// Count repeated fields independently of the storage representation.
struct Inventory(u64);

impl Inventory {
    /// Add a fixed contribution.
    fn add(&mut self, units: u64) -> Option<()> {
        self.0 = self.0.checked_add(units)?;
        Some(())
    }

    /// Count flat repeated records.
    fn copies(&mut self, count: usize, width: u64) -> Option<()> {
        self.add(u64::try_from(count).ok()?.checked_mul(width)?)
    }

    /// Count sign and independently rounded component extents.
    fn rational(&mut self, value: &Rational) -> Option<()> {
        let (numerator, denominator) = value.component_bits();
        self.add(1)?;
        self.add(numerator.div_ceil(8))?;
        self.add(denominator.div_ceil(8))
    }

    /// Include both coefficients.
    fn affine(&mut self, value: &PiAffine) -> Option<()> {
        self.rational(&value.base)?;
        self.rational(&value.pi)
    }

    /// Include both endpoints even for singleton declarations.
    fn ranges(&mut self, ranges: &[[Rational; 2]]) -> Option<()> {
        for [low, high] in ranges {
            self.rational(low)?;
            self.rational(high)?;
        }
        Some(())
    }

    /// Count version, two terms, sums and endpoints, then request revision.
    fn authority(&mut self, pi: &PiBoundCertificate) -> Option<()> {
        self.add(3)?;
        self.ranges(std::slice::from_ref(&pi.sums))?;
        self.rational(&pi.lower)?;
        self.rational(&pi.upper)?;
        self.add(1)
    }

    /// Count each branch including its supplied proof once.
    fn ray(&mut self, ray: &FutureRayRequest) -> Option<()> {
        self.add(1)?;
        self.rational(&ray.reference)?;
        self.affine(&ray.safe_reference)?;
        self.add(1)?;
        self.copies(ray.epoch.len(), 1)?;
        for branch in &ray.branches {
            self.add(3)?; // id, shift and source discriminant
            let wire = match &branch.source {
                FutureRaySource::Timing(request, certificate) => {
                    self.ranges(std::slice::from_ref(&request.rate))?;
                    self.ranges(std::slice::from_ref(&request.initial))?;
                    self.ranges(&request.rate_declarations)?;
                    self.ranges(&request.initial_declarations)?;
                    for item in &request.observations {
                        self.ranges(std::slice::from_ref(&item.time))?;
                        self.ranges(std::slice::from_ref(&item.phase))?;
                        self.ranges(&item.time_declarations)?;
                        self.ranges(&item.phase_declarations)?;
                        self.add(3)?; // lift and its domain
                    }
                    self.copies(request.epoch.len(), 1)?;
                    for value in &request.nominal {
                        self.rational(value)?;
                    }
                    for slot in &request.source_order {
                        use TimingSourceKind as Kind;
                        self.add(match slot.kind {
                            Kind::Rate | Kind::Initial => 2,
                            Kind::Time(_) | Kind::Phase(_) => 3,
                        })?;
                    }
                    self.copies(request.source_versions.len(), 1)?;
                    self.authority(&request.pi)?;
                    certificate.retained_wire()
                }
                FutureRaySource::ClockPhase(request, certificate) => {
                    self.ranges(std::slice::from_ref(&request.rate))?;
                    self.ranges(std::slice::from_ref(&request.initial))?;
                    self.ranges(&request.rate_declarations)?;
                    self.ranges(&request.initial_declarations)?;
                    self.ranges(std::slice::from_ref(&request.clock))?;
                    self.ranges(std::slice::from_ref(&request.offset))?;
                    self.ranges(&request.clock_declarations)?;
                    self.ranges(&request.offset_declarations)?;
                    for item in &request.observations {
                        self.rational(&item.reported)?;
                        self.ranges(&item.time_declarations)?;
                        self.ranges(&item.measured_declarations)?;
                        self.ranges(&item.physical_declarations)?;
                        self.add(3)?; // lift and its domain
                    }
                    self.copies(request.epoch.len(), 1)?;
                    for slot in &request.source_order {
                        use ClockPhaseSourceKind as Kind;
                        self.add(match slot.kind {
                            Kind::Rate | Kind::Initial | Kind::Clock | Kind::Offset => 2,
                            Kind::Time(_) | Kind::Measured(_) | Kind::Physical(_) => 3,
                        })?;
                    }
                    self.copies(request.source_versions.len(), 1)?;
                    self.authority(&request.pi)?;
                    certificate.retained_wire()
                }
                FutureRaySource::TimingClockPhase(request, certificate) => {
                    self.ranges(std::slice::from_ref(&request.rate))?;
                    self.ranges(std::slice::from_ref(&request.initial))?;
                    self.ranges(&request.rate_declarations)?;
                    self.ranges(&request.initial_declarations)?;
                    self.ranges(std::slice::from_ref(&request.clock))?;
                    self.ranges(std::slice::from_ref(&request.offset))?;
                    self.ranges(&request.clock_declarations)?;
                    self.ranges(&request.offset_declarations)?;
                    for item in &request.observations {
                        self.rational(&item.reported)?;
                        self.ranges(std::slice::from_ref(&item.error))?;
                        self.ranges(&item.error_declarations)?;
                        self.ranges(&item.time_declarations)?;
                        self.ranges(&item.measured_declarations)?;
                        self.ranges(&item.physical_declarations)?;
                        self.add(3)?; // lift and its domain
                    }
                    self.copies(request.epoch.len(), 1)?;
                    for slot in &request.source_order {
                        use TimingClockPhaseSourceKind as Kind;
                        self.add(match slot.kind {
                            Kind::Rate | Kind::Initial | Kind::Clock | Kind::Offset => 2,
                            Kind::Time(_)
                            | Kind::Measured(_)
                            | Kind::Physical(_)
                            | Kind::Error(_) => 3,
                        })?;
                    }
                    self.copies(request.source_versions.len(), 1)?;
                    self.authority(&request.pi)?;
                    certificate.retained_wire()
                }
            };
            self.copies(wire.len(), 1)?;
        }
        Some(())
    }

    /// Count handle roles and ordered association positions.
    fn bridge(&mut self, claim: &UnionBridgeClaim) -> Option<()> {
        let coordinates = &claim.coordinates;
        self.add(4)?; // cell, future time, rate and initial
        self.add(u64::from(coordinates.clock.is_some()))?;
        self.add(u64::from(coordinates.offset.is_some()))?;
        for item in &coordinates.observations {
            self.add(u64::from(item.time.is_some()))?;
            self.add(u64::from(item.error.is_some()))?;
            self.add(1)?;
        }
        self.copies(claim.roles.len(), 1)?;
        self.copies(claim.occurrences.len(), 2)?;
        self.copies(claim.leaf_guards.len(), 2)?;
        self.copies(claim.restrictions.len(), 7)?;
        self.add(2)?;
        self.affine(&claim.start)?;
        self.add(1)
    }
}

impl ExpectedUnionRequest {
    /// Complete retained equality input after bounded inventory replay.
    pub(crate) fn publication_units(&self, at: Location) -> Option<u64> {
        let mut units = Inventory(question_work_handles(&self.question, at).ok()?);
        units.ray(&self.sources)?;
        units.add(1)?;
        units.add(u64::from(self.rest.is_some()))?;
        units.copies(self.selectors.len(), 1)?;
        for child in &self.children {
            units.ray(child)?;
        }
        for bridge in &self.bridges {
            units.bridge(bridge)?;
        }
        for value in &self.values {
            units.rational(value)?;
        }
        units.copies(self.branches.len(), 2)?;
        units.affine(&self.start)?;
        Some(units.0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Cas;
    use crate::budget::{Budget, Limits};
    use crate::enclosure::lc_affine_fibre::{
        ClockPhaseCertificate, ClockPhaseObservation, ClockPhaseRequest, ClockPhaseSourceSlot,
        TimingClockPhaseCertificate, timing_clock_phase_test_request,
    };
    use crate::enclosure::lc_future_ray::future_ray_test_request;
    use crate::testing::common::TestResult;

    /// ´test:unit:lc-future-union-publication-inventory´
    #[test]
    fn supplied_source_occurrences() -> TestResult {
        let cas = Cas::new(Limits::blind_cubic())?;
        let mut budget = Budget::new(Limits::blind_cubic())?;
        let mut ray = future_ray_test_request(&cas)?;
        let FutureRaySource::Timing(_, proof) = &ray.branches[0].source else {
            return Err("expected timing".into());
        };
        let timing_wire = u64::try_from(proof.retained_wire().len())?;
        // Ray header 22, branch 3, rate and initial twice 22, observation 21,
        // epoch 12, nominal zero 2, order 10, versions 4, pi and revision 18.
        let mut units = Inventory(0);
        units.ray(&ray);
        assert_eq!(units.0, 114 + timing_wire);
        let mut branch = ray.branches[0].clone();
        let mut mixed = timing_clock_phase_test_request()?;
        mixed.observations[0].reported = Rational::from_ratio(257, 513, &mut budget)?;
        branch.source = FutureRaySource::TimingClockPhase(
            mixed.clone(),
            TimingClockPhaseCertificate::from_bytes(&[1, 2, 3], &mut budget)?,
        );
        ray.branches.push(branch.clone());
        // Branch 3, four interval pairs twice 42, reported 5, error twice 10,
        // three declarations 17, lift 3, epoch 11, order 20, versions 8,
        // authority 18 and supplied wire 3.
        let mut both = Inventory(0);
        both.ray(&ray);
        assert_eq!(both.0, units.0 + 140);
        let item = &mixed.observations[0];
        let clock = ClockPhaseRequest {
            rate: mixed.rate,
            rate_declarations: mixed.rate_declarations,
            initial: mixed.initial,
            initial_declarations: mixed.initial_declarations,
            clock: mixed.clock,
            clock_declarations: mixed.clock_declarations,
            offset: mixed.offset,
            offset_declarations: mixed.offset_declarations,
            observations: vec![ClockPhaseObservation {
                reported: item.reported.clone(),
                time_declarations: item.time_declarations.clone(),
                measured_declarations: item.measured_declarations.clone(),
                physical_declarations: item.physical_declarations.clone(),
                lift: item.lift,
                lift_domain: item.lift_domain,
            }],
            epoch: String::new(),
            source_order: vec![ClockPhaseSourceSlot {
                kind: ClockPhaseSourceKind::Time(0),
                declaration: 1,
            }],
            source_versions: Vec::new(),
            pi: mixed.pi,
            revision: 1,
        };
        branch.source = FutureRaySource::ClockPhase(
            clock,
            ClockPhaseCertificate::from_bytes(&[9], &mut budget)?,
        );
        ray.branches.extend([branch.clone(), branch]);
        let mut repeated = Inventory(0);
        repeated.ray(&ray);
        // No error, epoch or versions. One indexed slot and one opaque byte.
        assert_eq!(repeated.0, both.0 + 2 * (3 + 42 + 5 + 17 + 3 + 3 + 18 + 1));
        assert_eq!(Inventory(u64::MAX).add(1), None);
        assert_eq!(Inventory(0).copies(2, u64::MAX), None);
        Ok(())
    }
}
