# CI cache notes

The `Verify proofs` workflow caches the resolved dependency tree (`.lake/packages`)
under a key derived only from `lean-toolchain` and `lake-manifest.json`.

Consequences:

- Adding or editing files that are not Lean dependencies (docs, PDFs, the
  proof sources themselves) reuses the same cache entry.
- The root project's `.lake/build` is deliberately not cached. The comparator
  must build `Challenge` and `Solution` inside its sandbox.
- This file exists to verify that a non-proof change triggers a cache hit.
