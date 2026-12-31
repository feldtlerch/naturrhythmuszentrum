// SPDX-License-Identifier: AGPL-3.0-only
//! Scoped scalar observers share two fallbacks and serialize callsite changes.

use std::{
    cell::Cell,
    sync::{LazyLock, Mutex, PoisonError},
};
use tracing::{Dispatch, Subscriber, subscriber};

// Keep callsites dynamically filtered even when the active observer always
// accepts a site. Other threads can emit there without a scoped subscriber.
struct Fallback;

impl Subscriber for Fallback {
    fn register_callsite(
        &self,
        _: &'static tracing::Metadata<'static>,
    ) -> tracing::subscriber::Interest {
        tracing::subscriber::Interest::sometimes()
    }

    fn enabled(&self, _: &tracing::Metadata<'_>) -> bool {
        false
    }

    fn new_span(&self, _: &tracing::span::Attributes<'_>) -> tracing::span::Id {
        tracing::span::Id::from_u64(1)
    }
    fn record(&self, _: &tracing::span::Id, _: &tracing::span::Record<'_>) {}
    fn record_follows_from(&self, _: &tracing::span::Id, _: &tracing::span::Id) {}
    fn event(&self, _: &tracing::Event<'_>) {}
    fn enter(&self, _: &tracing::span::Id) {}
    fn exit(&self, _: &tracing::span::Id) {}
}

static FALLBACKS: LazyLock<[Dispatch; 2]> =
    LazyLock::new(|| [Dispatch::new(Fallback), Dispatch::new(Fallback)]);

/// Install two permanent dispatchers returning `Interest::sometimes()` before
/// scalar observation callsites register, bypassing the sole-dispatcher shortcut.
#[allow(
    clippy::redundant_pub_crate,
    reason = "scalar observation sites access this helper through a private module"
)]
pub(super) fn ensure_fallbacks() {
    LazyLock::force(&FALLBACKS);
}

static OBSERVER_LOCK: Mutex<()> = Mutex::new(());
thread_local! {
    static OBSERVER_DEPTH: Cell<usize> = const { Cell::new(0) };
}

struct DepthGuard;

impl Drop for DepthGuard {
    fn drop(&mut self) {
        OBSERVER_DEPTH.with(|depth| {
            let previous = depth.get();
            depth.set(previous - 1);
            if previous > 1 {
                tracing::callsite::rebuild_interest_cache();
            }
        });
    }
}

/// Install a scoped observer while serializing callsite interest changes.
///
/// Nested scopes on this thread retain the outer lock and restore its interest
/// after the inner subscriber leaves.
/// Depth is thread-local, so joining a peer that opens an observer here deadlocks.
#[allow(
    clippy::redundant_pub_crate,
    reason = "sibling tests access this helper through a private module"
)]
pub(super) fn with_observer<T, S>(observer: S, run: impl FnOnce() -> T) -> T
where
    S: Subscriber + Send + Sync + 'static,
{
    let outer = OBSERVER_DEPTH.with(|depth| depth.get() == 0);
    let _lock = outer.then(|| OBSERVER_LOCK.lock().unwrap_or_else(PoisonError::into_inner));
    ensure_fallbacks();
    OBSERVER_DEPTH.with(|depth| depth.set(depth.get() + 1));
    let _depth = DepthGuard;
    subscriber::with_default(observer, || {
        tracing::callsite::rebuild_interest_cache();
        run()
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::{
        Arc, Barrier,
        atomic::{AtomicUsize, Ordering},
    };

    struct Counting(Arc<AtomicUsize>);

    impl Subscriber for Counting {
        fn enabled(&self, _: &tracing::Metadata<'_>) -> bool {
            true
        }
        fn new_span(&self, _: &tracing::span::Attributes<'_>) -> tracing::span::Id {
            tracing::span::Id::from_u64(1)
        }
        fn record(&self, _: &tracing::span::Id, _: &tracing::span::Record<'_>) {}
        fn record_follows_from(&self, _: &tracing::span::Id, _: &tracing::span::Id) {}
        fn event(&self, _: &tracing::Event<'_>) {
            self.0.fetch_add(1, Ordering::Relaxed);
        }
        fn enter(&self, _: &tracing::span::Id) {}
        fn exit(&self, _: &tracing::span::Id) {}
    }

    fn emit() {
        tracing::event!(tracing::Level::TRACE, action = "observer-scope");
    }

    fn emit_peer_site() {
        tracing::event!(tracing::Level::TRACE, action = "peer-registration");
    }

    /// Nested and concurrent scopes preserve the outer observer's callsite interest.
    /// ´test:unit:scalar-observer-nested-and-concurrent-dispatch´
    #[test]
    fn scalar_observer_nested_and_concurrent_dispatch() -> Result<(), Box<dyn std::error::Error>> {
        let count = Arc::new(AtomicUsize::new(0));
        let barrier = Arc::new(Barrier::new(2));
        let other_barrier = Arc::clone(&barrier);
        let other = std::thread::spawn(move || {
            other_barrier.wait();
            emit_peer_site();
            other_barrier.wait();
            let peer_count = Arc::new(AtomicUsize::new(0));
            with_observer(Counting(Arc::clone(&peer_count)), emit);
            assert_eq!(peer_count.load(Ordering::Relaxed), 1);
        });
        with_observer(Counting(Arc::clone(&count)), || {
            emit();
            with_observer(subscriber::NoSubscriber::new(), emit);
            barrier.wait();
            barrier.wait();
            assert_eq!(count.load(Ordering::Relaxed), 1);
            emit_peer_site();
            assert_eq!(count.load(Ordering::Relaxed), 2);
            for _ in 0..100 {
                emit();
                std::thread::yield_now();
            }
            emit();
        });
        other.join().map_err(|_| "observer peer panicked")?;
        assert_eq!(count.load(Ordering::Relaxed), 103);
        Ok(())
    }
}
