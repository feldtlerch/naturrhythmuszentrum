// SPDX-License-Identifier: AGPL-3.0-only
//! Public native sensitivity admission, exact coefficients and semantic refusals.

use nrz_bindings::{
    BaseDimension, Declaration, Descriptor, Dimension, Evidence, ExponentPolicy, Kind, Measure,
    Registry, Role, Scale, SensitivityError, SensitivityKernel, SensitivityObligation,
    SensitivityOperand, SensitivityRecipe,
};
use nrz_cas::{
    Cas, Handle, Rational,
    limits::{Budget, Limits, LimitsOverride},
    proof::Statement,
    syntax::{Branch, Operator},
};

use crate::testing::declarations::{TestResult, derived, input, length};
use crate::testing::sensitivity::{
    coefficient, context, context_with_registry, equal_fraction, request_limits,
};

/// A fixed Reciprocal keeps its divisor obligation although its derivative seed is zero.
/// ´test:integration:native-paired-reciprocal-fixed-guard´
#[test]
fn native_paired_reciprocal_fixed_guard() -> TestResult {
    let mut builder = context(&["x", "s"])?;
    input(&mut builder, "x", &Descriptor::ratio())?;
    input(&mut builder, "s", &Descriptor::ratio())?;
    let original = builder.parse("fixed reciprocal", "1/x")?;
    let checked = builder.check_unary_pair(
        SensitivityRecipe::Reciprocal,
        &original,
        "s",
        &request_limits(),
    )?;
    assert_eq!(checked.entries()[0].kernel(), SensitivityKernel::Zero);
    assert_eq!(
        checked.obligations(),
        [SensitivityObligation::Nonzero {
            operand: SensitivityOperand::FixedInput("x".into()),
        }]
    );
    let mut receiving = context(&["x", "s"])?;
    input(&mut receiving, "x", &Descriptor::ratio())?;
    input(&mut receiving, "s", &Descriptor::ratio())?;
    let mut caller = Budget::new(Limits::default())?;
    let chain = receiving.start_local_derivative_chain(
        checked,
        "s",
        &LimitsOverride::default(),
        &mut caller,
    )?;
    assert_eq!(chain.depth(), 0);
    Ok(())
}

/// A fixed nonzero root remains conditional in both receiving routes.
/// ´test:integration:native-paired-reciprocal-fixed-receiving-refusals´
#[test]
fn native_paired_reciprocal_fixed_receiving_refusals() -> TestResult {
    let mut source = context(&["x", "s"])?;
    input(&mut source, "x", &Descriptor::ratio())?;
    input(&mut source, "s", &Descriptor::ratio())?;
    let original = source.parse("fixed reciprocal", "1/x")?;
    let checked = source.check_unary_pair(
        SensitivityRecipe::Reciprocal,
        &original,
        "s",
        &request_limits(),
    )?;

    let mut ambient = context(&["x", "s"])?;
    input(&mut ambient, "x", &Descriptor::ratio())?;
    input(&mut ambient, "s", &Descriptor::ratio())?;
    let next = ambient.parse("next square", "(1/x)^2")?;
    let mut caller = Budget::new(Limits::default())?;
    let refusal =
        ambient.check_chain_from_sensitivity(&checked, &next, "s", &request_limits(), &mut caller);
    assert!(
        matches!(refusal, Err(SensitivityError::Algebra(fault)) if matches!(fault.kind, nrz_cas::FaultKind::Invalid(nrz_cas::InvalidCode::EndpointMismatch)) && fault.location.operation == "typed proof admission")
    );

    let mut receiving = context(&["x", "s"])?;
    receiving.declare(
        "x".into(),
        Declaration::Constant {
            descriptor: Descriptor::ratio(),
            value: Rational::from_ratio(1, 1, &mut Budget::new(Limits::default())?)?,
            evidence: Evidence::default(),
        },
    )?;
    input(&mut receiving, "s", &Descriptor::ratio())?;
    let mut caller = Budget::new(Limits::default())?;
    let refusal =
        receiving.start_local_derivative_chain(checked, "s", &request_limits(), &mut caller);
    assert!(matches!(refusal, Err(SensitivityError::Coordinates)));
    Ok(())
}

/// The paired root has its own shared-q kernel; the multi-row entry stays strict.
/// ´test:integration:native-paired-reciprocal-coordinate-and-strict-general-entry´
#[test]
fn native_paired_reciprocal_coordinate_and_strict_general_entry() -> TestResult {
    let mut builder = context(&["x", "s"])?;
    input(&mut builder, "x", &Descriptor::ratio())?;
    input(&mut builder, "s", &Descriptor::ratio())?;
    let original = builder.parse("paired reciprocal", "1/x")?;
    let checked = builder.check_unary_pair(
        SensitivityRecipe::Reciprocal,
        &original,
        "x",
        &request_limits(),
    )?;
    assert_eq!(
        checked.entries()[0].kernel(),
        SensitivityKernel::PairedReciprocal { coordinate: 0 }
    );
    assert_eq!(
        checked.obligations(),
        [SensitivityObligation::Nonzero {
            operand: SensitivityOperand::Coordinate(0),
        }]
    );
    let mut strict = context(&["x", "s"])?;
    input(&mut strict, "x", &Descriptor::ratio())?;
    input(&mut strict, "s", &Descriptor::ratio())?;
    let original = strict.parse("strict reciprocal", "1/x")?;
    assert!(matches!(
        strict.check_sensitivity(
            SensitivityRecipe::Reciprocal,
            &[original],
            &["s".into()],
            &request_limits(),
        ),
        Err(SensitivityError::Coordinates)
    ));
    Ok(())
}

/// A percent input keeps its 1/100 scale in the raw paired-root derivative identity.
/// ´test:integration:native-paired-root-measure-identity´
#[test]
fn native_paired_root_measure_identity() -> TestResult {
    let mut builder = context(&["x"])?;
    let scale = Rational::from_ratio(1, 100, &mut Budget::new(Limits::default())?)?;
    let descriptor = Descriptor::new(
        Kind::Ratio,
        Measure::new("percent", Scale::Exact(scale), Rational::zero())?,
        Role::Difference,
    )?;
    input(&mut builder, "x", &descriptor)?;
    let original = builder.parse("scaled root", "sqrt(x)")?;
    let checked = builder.check_unary_pair(
        SensitivityRecipe::PositiveRoot,
        &original,
        "x",
        &request_limits(),
    )?;
    assert_eq!(
        checked.entries()[0].kernel(),
        SensitivityKernel::PairedPositiveRoot { coordinate: 0 }
    );
    assert_eq!(
        checked.obligations(),
        [SensitivityObligation::PositiveOperand {
            operand: SensitivityOperand::Coordinate(0)
        }]
    );
    Ok(())
}

/// A fixed root retains positivity even though its selected derivative seed is zero.
/// In a fresh context, `check_chain_from_sensitivity` refuses the next square
/// with `EndpointMismatch` at typed proof admission.
/// ´test:integration:native-paired-root-fixed-guard´
#[test]
fn native_paired_root_fixed_guard() -> TestResult {
    let mut builder = context(&["x", "s"])?;
    input(&mut builder, "x", &Descriptor::ratio())?;
    input(&mut builder, "s", &Descriptor::ratio())?;
    let original = builder.parse("fixed root", "sqrt(x)")?;
    let checked = builder.check_unary_pair(
        SensitivityRecipe::PositiveRoot,
        &original,
        "s",
        &request_limits(),
    )?;
    assert_eq!(checked.entries()[0].kernel(), SensitivityKernel::Zero);
    assert_eq!(
        checked.obligations(),
        [SensitivityObligation::PositiveOperand {
            operand: SensitivityOperand::FixedInput("x".into())
        }]
    );
    let mut ambient = context(&["x", "s"])?;
    input(&mut ambient, "x", &Descriptor::ratio())?;
    input(&mut ambient, "s", &Descriptor::ratio())?;
    let next = ambient.parse("next square", "sqrt(x)^2")?;
    let mut caller = Budget::new(Limits::default())?;
    let refusal =
        ambient.check_chain_from_sensitivity(&checked, &next, "s", &request_limits(), &mut caller);
    assert!(
        matches!(refusal, Err(SensitivityError::Algebra(fault)) if matches!(fault.kind, nrz_cas::FaultKind::Invalid(nrz_cas::InvalidCode::EndpointMismatch)) && fault.location.operation == "typed proof admission")
    );
    Ok(())
}

/// Only the paired entry admits the named positive root and its one input.
/// ´test:integration:native-paired-root-strict-entries´
#[test]
fn native_paired_root_strict_entries() -> TestResult {
    let mut builder = context(&["x"])?;
    input(&mut builder, "x", &Descriptor::ratio())?;
    let other_power = builder.parse("other power", "x^(1/3)")?;
    assert!(matches!(
        builder.check_unary_pair(
            SensitivityRecipe::PositiveRoot,
            &other_power,
            "x",
            &request_limits()
        ),
        Err(SensitivityError::UnsupportedRecipe)
    ));
    let mut builder = context(&["x"])?;
    input(&mut builder, "x", &Descriptor::ratio())?;
    let root = builder.parse("root", "sqrt(x)")?;
    assert!(matches!(
        builder.check_unary_pair(SensitivityRecipe::Reciprocal, &root, "x", &request_limits()),
        Err(SensitivityError::UnsupportedRecipe)
    ));
    let mut builder = context(&["x"])?;
    input(&mut builder, "x", &Descriptor::ratio())?;
    let root = builder.parse("root", "sqrt(x)")?;
    assert!(matches!(
        builder.check_sensitivity(
            SensitivityRecipe::PositiveRoot,
            &[root],
            &["x".into()],
            &request_limits()
        ),
        Err(SensitivityError::UnsupportedRecipe)
    ));
    Ok(())
}

/// Read one graph node's operator and ordered operands for a structural comparison.
fn node(cas: &Cas, handle: &Handle) -> TestResult<(Operator, Vec<Handle>)> {
    let mut ledger = Budget::new(Limits::default())?;
    let operator = cas.expression(handle, &mut ledger)?.0.clone();
    Ok((operator, cas.operands(handle, &mut ledger)?))
}

/// The proved cell is `(1/(2*t))*v`, with `t` the original's own scaled root, under both guards.
/// ´test:integration:native-paired-root-raw-derivative´
#[test]
fn native_paired_root_raw_derivative() -> TestResult {
    let scale = Rational::from_ratio(1, 100, &mut Budget::new(Limits::default())?)?;
    let percent = Descriptor::new(
        Kind::Ratio,
        Measure::new("percent", Scale::Exact(scale), Rational::zero())?,
        Role::Difference,
    )?;
    for (coordinate, seed, kernel, operand) in [
        (
            "x",
            (1, 100),
            SensitivityKernel::PairedPositiveRoot { coordinate: 0 },
            SensitivityOperand::Coordinate(0),
        ),
        (
            "s",
            (0, 1),
            SensitivityKernel::Zero,
            SensitivityOperand::FixedInput("x".into()),
        ),
    ] {
        let mut builder = context(&["x", "s"])?;
        input(&mut builder, "x", &percent)?;
        input(&mut builder, "s", &percent)?;
        let original = builder.parse("scaled root", "sqrt(x)")?;
        let checked = builder.check_unary_pair(
            SensitivityRecipe::PositiveRoot,
            &original,
            coordinate,
            &request_limits(),
        )?;
        assert_eq!(checked.entries()[0].kernel(), kernel);
        assert_eq!(
            checked.obligations(),
            [SensitivityObligation::PositiveOperand { operand }]
        );
        let [witness] = checked.jacobian().witnesses() else {
            return Err("expected one derivative proof".into());
        };
        assert!(witness.is_discharged());
        assert_eq!(witness.hypotheses().len(), 2);
        let Statement::Jacobian { input: source, .. } = &witness.judgment().statement else {
            return Err("expected the assembled derivative".into());
        };
        let cas = checked.declarations().cas()?;
        let (_, sources) = node(&cas, source)?;
        let [root] = sources.as_slice() else {
            return Err("expected one differentiated original".into());
        };
        let (operator, operands) = node(&cas, root)?;
        assert_eq!(operator, Operator::GeneralPower(Branch::StrictReal));
        let [base, exponent] = operands.as_slice() else {
            return Err("expected a base and an exponent".into());
        };
        equal_fraction(coefficient(&cas, base, &[("x", 125)])?, (5, 4))?;
        equal_fraction(coefficient(&cas, exponent, &[])?, (1, 2))?;

        let [entry] = checked.jacobian().entries() else {
            return Err("expected one derivative cell".into());
        };
        let (operator, operands) = node(&cas, entry.expression())?;
        assert_eq!(operator, Operator::Mul);
        let [partial, factor] = operands.as_slice() else {
            return Err("expected a partial and a seed".into());
        };
        equal_fraction(coefficient(&cas, factor, &[])?, seed)?;
        let (operator, operands) = node(&cas, partial)?;
        assert_eq!(operator, Operator::Div);
        let [one, doubled] = operands.as_slice() else {
            return Err("expected a quotient".into());
        };
        equal_fraction(coefficient(&cas, one, &[])?, (1, 1))?;
        let (operator, operands) = node(&cas, doubled)?;
        assert_eq!(operator, Operator::Mul);
        let [two, shared] = operands.as_slice() else {
            return Err("expected a doubled root".into());
        };
        equal_fraction(coefficient(&cas, two, &[])?, (2, 1))?;
        assert_eq!(shared, root);
    }
    Ok(())
}

/// The half-power spelling, a compound operand and a compound original stay outside the entry.
/// ´test:integration:native-paired-root-refused-originals´
#[test]
fn native_paired_root_refused_originals() -> TestResult {
    for body in [
        "x^(1/2)",
        "sqrt(x*x)",
        "sqrt(sqrt(x))",
        "sqrt(x)^2",
        "2*sqrt(x)",
    ] {
        let mut builder = context(&["x"])?;
        input(&mut builder, "x", &Descriptor::ratio())?;
        let original = builder.parse("neighbouring root", body)?;
        assert!(
            matches!(
                builder.check_unary_pair(
                    SensitivityRecipe::PositiveRoot,
                    &original,
                    "x",
                    &request_limits()
                ),
                Err(SensitivityError::UnsupportedRecipe)
            ),
            "{body}"
        );
    }
    Ok(())
}

/// A derived operand can depend on the coordinate, so no paired member may give it a zero seed.
/// ´test:integration:native-paired-dependent-operand-refusal´
#[test]
fn native_paired_dependent_operand_refusal() -> TestResult {
    for (recipe, body) in [
        (SensitivityRecipe::Square, "y^2"),
        (SensitivityRecipe::Reciprocal, "1/y"),
        (SensitivityRecipe::PositiveRoot, "sqrt(y)"),
    ] {
        let mut builder = context(&["s", "y"])?;
        input(&mut builder, "s", &Descriptor::ratio())?;
        derived(&mut builder, "y", "s^2", &Descriptor::ratio())?;
        let original = builder.parse("dependent operand", body)?;
        assert!(
            matches!(
                builder.check_unary_pair(recipe, &original, "s", &request_limits()),
                Err(SensitivityError::Coordinates)
            ),
            "{body}"
        );
    }
    Ok(())
}

/// Both root routes share one recipe; kernel, obligation and assumptions keep their results apart.
/// ´test:integration:native-root-routes-stay-distinct´
#[test]
fn native_root_routes_stay_distinct() -> TestResult {
    let mut builder = context(&["x", "t"])?;
    input(&mut builder, "x", &Descriptor::ratio())?;
    input(&mut builder, "t", &Descriptor::ratio())?;
    let original = builder.parse("paired root", "sqrt(x)")?;
    let paired = builder.check_unary_pair(
        SensitivityRecipe::PositiveRoot,
        &original,
        "x",
        &request_limits(),
    )?;
    let mut builder = context(&["x", "t"])?;
    input(&mut builder, "x", &Descriptor::ratio())?;
    input(&mut builder, "t", &Descriptor::ratio())?;
    let original = builder.parse("relation root", "sqrt(x)")?;
    let relation = builder.check_root_sensitivity(
        &[original],
        &["x".into()],
        &["t".into()],
        &request_limits(),
    )?;

    assert_eq!(paired.recipe(), relation.recipe());
    assert_eq!(
        paired.entries()[0].kernel(),
        SensitivityKernel::PairedPositiveRoot { coordinate: 0 }
    );
    assert_eq!(
        relation.entries()[0].kernel(),
        SensitivityKernel::PositiveRoot {
            coordinate: 0,
            output: 0
        }
    );
    assert_eq!(
        paired.obligations(),
        [SensitivityObligation::PositiveOperand {
            operand: SensitivityOperand::Coordinate(0)
        }]
    );
    assert_eq!(
        relation.obligations(),
        [SensitivityObligation::PositiveRoot {
            coordinate: 0,
            output: 0
        }]
    );
    let no_auxiliary_symbols: &[String] = &[];
    assert_eq!(paired.auxiliary_symbols(), no_auxiliary_symbols);
    assert_eq!(relation.auxiliary_symbols(), ["t"]);
    assert_eq!(paired.jacobian().coordinates(), ["x"]);
    assert_eq!(relation.jacobian().coordinates(), ["t", "x"]);
    assert_eq!(paired.jacobian().witnesses()[0].hypotheses().len(), 2);
    for witness in relation.jacobian().witnesses() {
        assert_eq!(witness.hypotheses(), []);
    }
    Ok(())
}

/// A nonsquare ordered Jacobian retains physical zero quotients and every input position.
/// ´test:integration:native-square-order-and-typed-zeros´
#[test]
fn native_square_order_and_typed_zeros() -> TestResult {
    let distance = length()?;
    let area = Kind::Named(
        "area".into(),
        Box::new(distance.dimension().power(
            &Rational::from_ratio(2, 1, &mut Budget::new(Limits::default())?)?,
            ExponentPolicy::Rational,
        )?),
    );
    let mut registry = Registry::new(ExponentPolicy::Rational);
    registry.register_power(
        distance.kind().clone(),
        Rational::from_ratio(2, 1, &mut Budget::new(Limits::default())?)?,
        area,
    )?;
    let mut builder = context_with_registry(registry, &["x", "y", "z"])?;
    input(&mut builder, "x", &distance)?;
    input(&mut builder, "y", &distance)?;
    let time = Descriptor::new(
        Kind::Named(
            "time".into(),
            Box::new(Dimension::base(BaseDimension::Time)),
        ),
        Measure::coherent(),
        Role::Difference,
    )?;
    input(&mut builder, "z", &time)?;
    let originals = [
        builder.parse("first", "x^2")?,
        builder.parse("second", "y^2")?,
    ];
    let checked = builder.check_sensitivity(
        SensitivityRecipe::Square,
        &originals,
        &["y".into(), "z".into(), "x".into()],
        &request_limits(),
    )?;
    assert_eq!(
        checked
            .entries()
            .iter()
            .map(nrz_bindings::SensitivityEntry::kernel)
            .collect::<Vec<_>>(),
        [
            SensitivityKernel::Zero,
            SensitivityKernel::Square { coordinate: 0 },
            SensitivityKernel::Zero,
            SensitivityKernel::Zero,
            SensitivityKernel::Square { coordinate: 2 },
            SensitivityKernel::Zero
        ]
    );
    assert_eq!(checked.obligations(), []);
    let cas = checked.declarations().cas()?;
    for (entry, expected) in checked.jacobian().entries().iter().zip([0, 10, 0, 0, 6, 0]) {
        equal_fraction(
            coefficient(&cas, entry.expression(), &[("x", 3), ("y", 5), ("z", 7)])?,
            (expected, 1),
        )?;
    }
    let zero = checked.entries().get(2).ok_or("missing typed zero")?;
    assert_eq!(
        zero.pairing().dimension(),
        &checked
            .outputs()
            .first()
            .ok_or("missing output")?
            .dimension()
            .quotient(time.dimension())?
    );
    assert_eq!(zero.pairing().other(), Some(&time));
    Ok(())
}

/// A reciprocal proof retains its premise even when physical declarations make no nonzero claim.
/// ´test:integration:native-reciprocal-retains-domain-premises´
#[test]
fn native_reciprocal_retains_domain_premises() -> TestResult {
    let mut builder = context(&["x", "y"])?;
    input(&mut builder, "x", &Descriptor::ratio())?;
    input(&mut builder, "y", &Descriptor::ratio())?;
    let originals = [
        builder.parse("quotient", "1/x")?,
        builder.parse("power", "y^-1")?,
    ];
    let checked = builder.check_sensitivity(
        SensitivityRecipe::Reciprocal,
        &originals,
        &["y".into(), "x".into()],
        &request_limits(),
    )?;
    assert_eq!(
        checked.obligations(),
        [
            SensitivityObligation::Nonzero {
                operand: nrz_bindings::SensitivityOperand::Coordinate(0),
            },
            SensitivityObligation::Nonzero {
                operand: nrz_bindings::SensitivityOperand::Coordinate(1),
            }
        ]
    );
    let witnesses = checked.jacobian().witnesses();
    let [witness] = witnesses else {
        return Err("missing native assembly".into());
    };
    assert!(witness.is_discharged());
    assert_eq!(witness.hypotheses().len(), 2);
    let cas = checked.declarations().cas()?;
    for (entry, expected) in
        checked
            .jacobian()
            .entries()
            .iter()
            .zip([(0, 1), (-1, 25), (-1, 9), (0, 1)])
    {
        equal_fraction(
            coefficient(&cas, entry.expression(), &[("x", 3), ("y", 5)])?,
            expected,
        )?;
    }
    Ok(())
}

/// Input scales enter the derivative chain rule and formal quotient measure separately.
/// ´test:integration:native-sensitivity-measure-chain-rule´
#[test]
fn native_sensitivity_measure_chain_rule() -> TestResult {
    for (recipe, body, expected) in [
        (SensitivityRecipe::Square, "x^2", (1, 40)),
        (SensitivityRecipe::Reciprocal, "1/x", (-4, 625)),
    ] {
        let mut builder = context(&["x"])?;
        let scale = Rational::from_ratio(1, 100, &mut Budget::new(Limits::default())?)?;
        let descriptor = Descriptor::new(
            Kind::Ratio,
            Measure::new("percent", Scale::Exact(scale), Rational::zero())?,
            Role::Difference,
        )?;
        input(&mut builder, "x", &descriptor)?;
        let original = builder.parse("scaled", body)?;
        let checked =
            builder.check_sensitivity(recipe, &[original], &["x".into()], &request_limits())?;
        let entry = checked
            .jacobian()
            .entries()
            .first()
            .ok_or("missing derivative")?;
        equal_fraction(
            coefficient(
                &*checked.declarations().cas()?,
                entry.expression(),
                &[("x", 125)],
            )?,
            expected,
        )?;
        assert_eq!(
            entry
                .pairing()
                .measure()
                .rational_scale()?
                .exact_string(&mut Budget::new(Limits::default())?)?,
            "100"
        );
    }
    Ok(())
}

/// A valid but unsupported formula cannot turn descriptor validity into an executable derivative.
/// ´test:integration:native-sensitivity-closed-recipe-refusal´
#[test]
fn native_sensitivity_closed_recipe_refusal() -> TestResult {
    for body in ["x*x", "x^3", "sqrt(x)", "0*x+x^2"] {
        let mut builder = context(&["x"])?;
        input(&mut builder, "x", &Descriptor::ratio())?;
        let original = builder.parse("unsupported", body)?;
        assert!(matches!(
            builder.check_sensitivity(
                SensitivityRecipe::Square,
                &[original],
                &["x".into()],
                &request_limits()
            ),
            Err(SensitivityError::UnsupportedRecipe)
        ));
    }
    Ok(())
}

/// Unused invalid originals preserve their diagnostic instead of being hidden by a native request.
/// ´test:integration:native-sensitivity-checks-unused-originals´
#[test]
fn native_sensitivity_checks_unused_originals() -> TestResult {
    let mut builder = context(&["x", "distance", "unused"])?;
    input(&mut builder, "x", &Descriptor::ratio())?;
    input(&mut builder, "distance", &length()?)?;
    derived(
        &mut builder,
        "unused",
        "0*(distance+1)",
        &Descriptor::ratio(),
    )?;
    let original = builder.parse("square", "x^2")?;
    let Err(SensitivityError::Original(error)) = builder.check_sensitivity(
        SensitivityRecipe::Square,
        &[original],
        &["x".into()],
        &request_limits(),
    ) else {
        return Err("hidden invalid declaration admitted".into());
    };
    assert_eq!(error.location.definitions, ["unused"]);
    assert!(error.location.span.is_some());
    Ok(())
}

/// Missing, repeated and dependent coordinates refuse before a partial schedule can escape.
/// ´test:integration:native-sensitivity-coordinate-refusals´
#[test]
fn native_sensitivity_coordinate_refusals() -> TestResult {
    for keys in [vec![], vec!["x", "x"], vec!["y"], vec!["alias"]] {
        let mut builder = context(&["x", "y", "alias"])?;
        input(&mut builder, "x", &Descriptor::ratio())?;
        input(&mut builder, "y", &Descriptor::ratio())?;
        derived(&mut builder, "alias", "x", &Descriptor::ratio())?;
        let original = builder.parse("square", "x^2")?;
        let coordinates = keys.into_iter().map(str::to_owned).collect::<Vec<_>>();
        assert!(matches!(
            builder.check_sensitivity(
                SensitivityRecipe::Square,
                &[original],
                &coordinates,
                &request_limits()
            ),
            Err(SensitivityError::Coordinates)
        ));
    }
    Ok(())
}

/// Schedule extent refusal retains the precise bounded CAS fault and never a partial result.
/// ´test:integration:native-sensitivity-extent-refusal´
#[test]
fn native_sensitivity_extent_refusal() -> TestResult {
    let mut builder = context(&["x", "y"])?;
    input(&mut builder, "x", &Descriptor::ratio())?;
    input(&mut builder, "y", &Descriptor::ratio())?;
    let original = builder.parse("square", "x^2")?;
    let limits = LimitsOverride {
        matrix_entries: Some(1),
        ..request_limits()
    };
    assert!(matches!(
        builder.check_sensitivity(
            SensitivityRecipe::Square,
            &[original],
            &["x".into(), "y".into()],
            &limits
        ),
        Err(SensitivityError::Algebra(nrz_cas::Fault {
            kind: nrz_cas::FaultKind::Exhausted {
                budget: nrz_cas::limits::BudgetKind::MatrixEntries,
                ..
            },
            ..
        }))
    ));
    Ok(())
}

/// Affine, discrete and unrelated named kinds cannot acquire native scalar sensitivities.
/// ´test:integration:native-sensitivity-physical-refusals´
#[test]
fn native_sensitivity_physical_refusals() -> TestResult {
    let distance = length()?;
    let point = Descriptor::new(distance.kind().clone(), Measure::coherent(), Role::Point)?;
    let count = Descriptor::new(
        Kind::Count("events".into(), nrz_bindings::CountDomain::NONNEGATIVE),
        Measure::coherent(),
        Role::Difference,
    )?;
    for descriptor in [point, count, distance] {
        let mut builder = context(&["x"])?;
        input(&mut builder, "x", &descriptor)?;
        let original = builder.parse("square", "x^2")?;
        assert!(
            builder
                .check_sensitivity(
                    SensitivityRecipe::Square,
                    &[original],
                    &["x".into()],
                    &request_limits()
                )
                .is_err()
        );
    }
    let mut builder = context(&["x", "note"])?;
    input(&mut builder, "x", &Descriptor::ratio())?;
    builder.declare(
        "note".into(),
        nrz_bindings::Declaration::Metadata("text".into()),
    )?;
    let original = builder.parse("square", "x^2")?;
    assert!(matches!(
        builder.check_sensitivity(
            SensitivityRecipe::Square,
            &[original],
            &["note".into()],
            &request_limits()
        ),
        Err(SensitivityError::Coordinates)
    ));
    Ok(())
}
