// SPDX-License-Identifier: AGPL-3.0-only
//! Public conformance and client lifecycles for immutable descriptor evidence.

use nrz_bindings as test_api;

#[path = "../src/testing/public.rs"]
mod testing;

#[path = "../src/testing/observer_dispatch.rs"]
mod observer_dispatch;

mod conformance;
mod integration;
