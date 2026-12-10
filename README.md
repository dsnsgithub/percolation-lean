# Formalization of Berlyand & Wehr (1997) in Lean 4

Lean 4 (`v4.36.0`) formalization of:

> **Leonid Berlyand and Jan Wehr**, *"Non-Gaussian Limiting Behavior of the Percolation Threshold in a Large System"*, *Communications in Mathematical Physics* **185**, 73–92 (1997).

All 16 theorems and propositions proved in the paper are formally verified with **zero `sorry`s** and **only the three standard Lean axioms** (`propext`, `Quot.sound`, `Classical.choice`), certified by `lake comparator`.

## Repository Structure

| File | Paper Coverage |
|---|---|
| `PercolationThreshold/Defs.lean` | Core definitions (Defs. 1.1–1.5, Assumptions 1.1–1.2, 3.1, Karamata representation, CDFs, Gaussian CDF, model structures) |
| `PercolationThreshold/Combinatorics.lean` | Exact finite-volume combinatorics & exponential Hoeffding bounds (Eqs. 2.4–2.10, 3.5–3.8, 3.14) |
| `PercolationThreshold/LLN.lean` | **Theorem 1.3** (Law of Large Numbers) & **Corollary 2.1** (Convergence of means) |
| `PercolationThreshold/CorrelationLength.lean` | **Proposition 1.1** ($\xi \asymp \zeta$), **Proposition A1.1** (2D rescaling exponential bounds), **Proposition A2.1** (Karamata integral bound), **Proposition 1.2** (Eqs. 1.20–1.22) |
| `PercolationThreshold/Fluctuations.lean` | Layer-cake moment identity (Eqs. 3.2–3.3), Harris-condition scaling, **Proposition 3.1**, **Proposition 3.2** (plus general $m$-th moment bounds), **Theorem 1.7** |
| `PercolationThreshold/NonGaussian.lean` | Helly's selection theorem, **Proposition 4.1**, **Proposition 4.2**, Mill's ratio Gaussian bound, **Proposition 4.3**, Convergence of Types, **Theorem 4.1**, **Theorem 1.8** |
| `Challenge.lean` | Trusted challenge module (imports only `PercolationThreshold.Defs`, statements with `sorry`) |
| `Solution.lean` | Complete solution module proving all 16 challenge theorems |
| `comparator.json` | Configuration for `lake comparator` |

## Building and Verifying

```bash
# 1. Fetch Mathlib precompiled cache (optional, speeds up first build)
lake exe cache get

# 2. Build both Challenge and Solution
lake build Challenge Solution

# 3. Verify with lake comparator (requires bubblewrap `bwrap` on Linux)
lake comparator
```
