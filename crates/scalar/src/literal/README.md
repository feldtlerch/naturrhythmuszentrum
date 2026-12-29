<!-- SPDX-License-Identifier: CC0-1.0 -->

# Scalar literal test support · `guide:scalar:literal-test-support`

**Definition (Evidence scope)** · `def:scalar:literal-test-support`

Literal grammar and enclosure evaluation consume a finite shared work allowance before returning a candidate and its enclosure.

**Rule (Finite literal admission policy)** · `rule:scalar:literal-policy`

The default digit, exponent and work ceilings bound accepted literal descriptions and their evaluation. Intake pays 1+L before traversal of L spelling bytes. Each decode adds 1+p+D+E before exact or conservative arithmetic, where p is 24 or 53, D counts significand digits on both sides including zeros and E sums the magnitudes of their effective decimal scales. The entry and checked remainder pay separately. Each complete receipt includes intake once, even on refusal.

## Unit test matrix · `tab:scalar:literal-unit-test-matrix`

**Table (Unit test matrix)**

No unit tests in this folder.
