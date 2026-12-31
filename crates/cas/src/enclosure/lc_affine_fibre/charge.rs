// SPDX-License-Identifier: AGPL-3.0-only
//! Checked receipt input measures shared by fibre and ray owners.

use super::{AT, ClockPhaseRequest, PiAffine, TimingClockPhaseRequest, TimingRequest};
use crate::budget::{Budget, BudgetKind};
use crate::{Fault, Rational};

/// Emit aggregate leaf observations without buffering request records.
pub(in crate::enclosure) fn mirror(action: &'static str, unit: &'static str, count: u64) {
    tracing::event!(name:"nrz.layout",target:"nrz::work",tracing::Level::TRACE,
        family="cas.enclosure",operation="fibre receipt",tariff_revision=1_u64,
        phase="receipt",action=action,count=count,unit=unit,
        outcome="completed",complete=true,loss=false);
}

/// The remainder is accumulated without spending until the whole input fits.
#[derive(Default)]
pub(in crate::enclosure) struct Measure {
    /// Checked scalar and slot subtotal.
    total: u64,
    /// Additional fibre-only declaration slots.
    declarations: u64,
}

impl Measure {
    /// Reject overflow before touching the ledger.
    pub(in crate::enclosure) fn add(&mut self, n: u64) -> Result<(), Fault> {
        self.total = self
            .total
            .checked_add(n)
            .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?;
        Ok(())
    }

    /// Check a vector header before traversal.
    pub(in crate::enclosure) const fn header(b: &Budget, n: usize) -> Result<(), Fault> {
        b.check(BudgetKind::MatrixEntries, n as u64, AT)
    }

    /// Price mathematical components independently, including a zero numerator.
    pub(in crate::enclosure) fn rational(&mut self, value: &Rational) -> Result<(), Fault> {
        let (n, d) = value.component_bits();
        self.add(n.div_ceil(8))?;
        self.add(d.div_ceil(8))
    }

    /// Include each supplied scalar.
    fn values(&mut self, values: &[Rational]) -> Result<(), Fault> {
        for value in values {
            self.rational(value)?;
        }
        Ok(())
    }

    /// Count declarations only for the fibre owner.
    fn ranges(&mut self, ranges: &[[Rational; 2]], b: &Budget) -> Result<(), Fault> {
        Self::header(b, ranges.len())?;
        self.declarations = self
            .declarations
            .checked_add(ranges.len() as u64)
            .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?;
        for pair in ranges {
            self.values(pair)?;
        }
        Ok(())
    }

    /// Count supplied coordinates and both rational components.
    pub(in crate::enclosure) fn point(
        &mut self,
        point: &[PiAffine],
        b: &Budget,
    ) -> Result<(), Fault> {
        Self::header(b, point.len())?;
        self.add(point.len() as u64)?;
        for value in point {
            self.rational(&value.base)?;
            self.rational(&value.pi)?;
        }
        Ok(())
    }

    /// Debit the complete checked remainder.
    pub(in crate::enclosure) fn pay(self, b: &mut Budget) -> Result<(), Fault> {
        b.work(self.total, AT)
    }
}

impl TimingRequest {
    /// The ray owner includes only source slots and scalar content.
    pub(in crate::enclosure) fn measure(
        &self,
        m: &mut Measure,
        b: &Budget,
        fibre: bool,
    ) -> Result<(), Fault> {
        Self::headers(self, b)?;
        m.add(self.epoch.len() as u64)?;
        m.add(self.source_order.len() as u64)?;
        m.add(self.source_versions.len() as u64)?;
        if fibre {
            m.add(self.observations.len() as u64)?;
        }
        m.values(&self.rate)?;
        m.values(&self.initial)?;
        m.ranges(&self.rate_declarations, b)?;
        m.ranges(&self.initial_declarations, b)?;

        m.values(&self.nominal)?;
        for item in &self.observations {
            m.values(&item.time)?;
            m.values(&item.phase)?;
            m.ranges(&item.time_declarations, b)?;
            m.ranges(&item.phase_declarations, b)?;
        }
        mirror("visit", "observations", self.observations.len() as u64);
        Ok(())
    }
    /// Bound outer headers before reading observations.
    pub(in crate::enclosure) fn headers(&self, b: &Budget) -> Result<(), Fault> {
        Measure::header(b, self.rate_declarations.len())?;
        Measure::header(b, self.initial_declarations.len())?;
        Measure::header(b, self.observations.len())?;
        Measure::header(b, self.nominal.len())?;
        Measure::header(b, self.source_order.len())?;
        Measure::header(b, self.source_versions.len())?;
        b.check(BudgetKind::NameBytes, self.epoch.len() as u64, AT)
    }
}

impl ClockPhaseRequest {
    /// The ray owner includes only source slots and scalar content.
    pub(in crate::enclosure) fn measure(
        &self,
        m: &mut Measure,
        b: &Budget,
        fibre: bool,
    ) -> Result<(), Fault> {
        Self::headers(self, b)?;
        m.add(self.epoch.len() as u64)?;
        m.add(self.source_order.len() as u64)?;
        m.add(self.source_versions.len() as u64)?;
        if fibre {
            m.add(self.observations.len() as u64)?;
        }
        m.values(&self.rate)?;
        m.ranges(&self.rate_declarations, b)?;
        m.values(&self.initial)?;
        m.ranges(&self.initial_declarations, b)?;
        m.values(&self.clock)?;
        m.ranges(&self.clock_declarations, b)?;
        m.values(&self.offset)?;
        m.ranges(&self.offset_declarations, b)?;
        for item in &self.observations {
            m.rational(&item.reported)?;
            m.ranges(&item.time_declarations, b)?;
            m.ranges(&item.measured_declarations, b)?;
            m.ranges(&item.physical_declarations, b)?;
        }
        mirror("visit", "observations", self.observations.len() as u64);
        Ok(())
    }
    /// Bound outer headers before reading observations.
    pub(in crate::enclosure) fn headers(&self, b: &Budget) -> Result<(), Fault> {
        Measure::header(b, self.rate_declarations.len())?;
        Measure::header(b, self.initial_declarations.len())?;
        Measure::header(b, self.clock_declarations.len())?;
        Measure::header(b, self.offset_declarations.len())?;
        Measure::header(b, self.observations.len())?;
        Measure::header(b, self.source_order.len())?;
        Measure::header(b, self.source_versions.len())?;
        b.check(BudgetKind::NameBytes, self.epoch.len() as u64, AT)
    }
}

impl TimingClockPhaseRequest {
    /// The ray owner includes only source slots and scalar content.
    pub(in crate::enclosure) fn measure(
        &self,
        m: &mut Measure,
        b: &Budget,
        fibre: bool,
    ) -> Result<(), Fault> {
        Self::headers(self, b)?;
        m.add(self.epoch.len() as u64)?;
        m.add(self.source_order.len() as u64)?;
        m.add(self.source_versions.len() as u64)?;
        if fibre {
            m.add(self.observations.len() as u64)?;
        }
        m.values(&self.rate)?;
        m.ranges(&self.rate_declarations, b)?;
        m.values(&self.initial)?;
        m.ranges(&self.initial_declarations, b)?;
        m.values(&self.clock)?;
        m.ranges(&self.clock_declarations, b)?;
        m.values(&self.offset)?;
        m.ranges(&self.offset_declarations, b)?;
        for item in &self.observations {
            m.rational(&item.reported)?;
            m.values(&item.error)?;
            m.ranges(&item.error_declarations, b)?;
            m.ranges(&item.time_declarations, b)?;
            m.ranges(&item.measured_declarations, b)?;
            m.ranges(&item.physical_declarations, b)?;
        }
        mirror("visit", "observations", self.observations.len() as u64);
        Ok(())
    }
    /// Bound outer headers before reading observations.
    pub(in crate::enclosure) fn headers(&self, b: &Budget) -> Result<(), Fault> {
        Measure::header(b, self.rate_declarations.len())?;
        Measure::header(b, self.initial_declarations.len())?;
        Measure::header(b, self.clock_declarations.len())?;
        Measure::header(b, self.offset_declarations.len())?;
        Measure::header(b, self.observations.len())?;
        Measure::header(b, self.source_order.len())?;
        Measure::header(b, self.source_versions.len())?;
        b.check(BudgetKind::NameBytes, self.epoch.len() as u64, AT)
    }
}

impl Measure {
    /// Include structural slots only for independent fibre owners.
    pub(in crate::enclosure) fn finish_fibre(mut self, b: &mut Budget) -> Result<(), Fault> {
        self.add(self.declarations)?;
        self.pay(b)
    }
}

/// Validate supplied witness headers before measuring any request field.
pub(in crate::enclosure) fn witness(b: &Budget, n: usize) -> Result<(), Fault> {
    b.check(BudgetKind::WitnessBytes, n as u64, AT)?;
    b.check(BudgetKind::StagedPayloadBytes, n as u64, AT)
}

/// Price supplied restoration coordinates after the apply child.
pub(in crate::enclosure) fn restore(point: &[PiAffine], b: &mut Budget) -> Result<(), Fault> {
    b.work(1, AT)?;
    let mut measure = Measure::default();
    measure.point(point, b)?;
    measure.pay(b)
}
