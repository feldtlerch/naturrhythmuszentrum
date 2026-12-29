// SPDX-License-Identifier: AGPL-3.0-only
//! Direct boundaries for the fixed identity visits.

use crate::budget::{Budget, BudgetKind, Limits};
use crate::graph::{LogicalId, VertexKind};
use crate::producer::Plan;
use crate::testing::common::TestResult;
use crate::{Cas, FaultKind, InvalidCode, Location};

/// A foreign root first pays exactly three Work at both reached entry probes.
/// ´test:unit:cas-probe-foreign-first-debits´
#[test]
fn foreign_first_debits() -> TestResult {
    let cas = Cas::new(Limits::default())?;
    let foreign = LogicalId {
        kind: VertexKind::Expression,
        serial: u64::MAX,
    };
    for ceiling in [19, 20] {
        let limits = Limits {
            work: ceiling,
            ..Limits::default()
        };
        let mut descriptor_budget = Budget::new(limits.clone())?;
        descriptor_budget.work(17, Location::new("prior probe Work"))?;
        let descriptor = crate::descriptor::measure(&cas.state, foreign, &mut descriptor_budget);
        assert_probe_result(&descriptor.map(|_| ()), ceiling, &descriptor_budget);

        let mut known_budget = Budget::new(limits)?;
        known_budget.work(17, Location::new("prior probe Work"))?;
        let mut plan = Plan::default();
        let known = crate::known::append(&mut plan, &cas, foreign, &mut known_budget);
        assert_probe_result(&known.map(|_| ()), ceiling, &known_budget);
    }
    Ok(())
}

fn assert_probe_result(result: &Result<(), crate::Fault>, ceiling: u64, budget: &Budget) {
    if ceiling == 19 {
        assert!(matches!(
            result,
            Err(crate::Fault {
                kind: FaultKind::Exhausted {
                    budget: BudgetKind::Work,
                    ..
                },
                ..
            })
        ));
        assert_eq!(budget.usage().work, 17);
    } else {
        assert!(matches!(
            result,
            Err(crate::Fault {
                kind: FaultKind::Invalid(InvalidCode::Reference),
                ..
            })
        ));
        assert_eq!(budget.usage().work, 20);
    }
}

/// A valid descriptor DAG charges its shared operand after the first visit.
/// ´test:unit:cas-probe-descriptor-shared-operand´
#[test]
fn descriptor_shared_operand() -> TestResult {
    for ceiling in [287, 288] {
        let mut fixture = crate::testing::admission::Fixture::new(0)?;
        let handles = fixture.cas.admit(
            &fixture.batch(),
            &mut crate::testing::common::default_budget()?,
        )?;
        let root = handles
            .get(1)
            .ok_or("shared expression missing")?
            .logical_id();
        let mut budget = Budget::new(Limits {
            work: ceiling,
            ..Limits::default()
        })?;
        budget.work(17, Location::new("prior probe Work"))?;
        let result = crate::descriptor::measure(&fixture.cas.state, root, &mut budget);
        if ceiling == 288 {
            assert!(result.is_ok(), "{result:?}");
            assert_eq!(budget.usage().work, ceiling);
        } else {
            assert!(matches!(
                result,
                Err(crate::Fault {
                    kind: FaultKind::Exhausted {
                        budget: BudgetKind::Work,
                        ..
                    },
                    ..
                })
            ));
            assert!(budget.usage().work <= ceiling);
        }
    }
    Ok(())
}
