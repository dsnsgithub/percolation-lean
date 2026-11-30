# Exact value of site p_c on Z² — exploration notes (branch `pc/exact-value-exploration`)

Goal of this track: look for routes to an *exact* characterization or closed form of
`SquareSite.criticalProbability`, test candidate closed forms against the best numerics,
formalize whatever becomes provable, and document negative results.

**Bottom line.** No closed form was found, and none of the classical exact-solution
mechanisms applies to site percolation on Z². What this branch adds is (a) a set of
kernel-checked *exclusion certificates* (rational and quadratic numbers near p_c, and the
triangular bond threshold), (b) one conditional theorem turning the published numerical
estimates into statements about `criticalProbability` itself, and (c) reproducible numerical
evidence (exhaustive searches, PSLQ, exact critical polynomials) that rules out
"simple" closed forms up to explicit heights.

The three honesty categories below are kept strictly separate.

---

## (a) Kernel-checked unconditional theorems (Comparator targets)

All in `SquareSite/ExactValue.lean` (definitions in `SquareSite/ExactValueModel.lean`),
stated in `Challenge.lean`, proved in `Solution.lean`, listed in `comparator.json`.
`#print axioms` for each: `[propext, Classical.choice, Quot.sound]`. No `sorry`,
no `native_decide`; the one computation uses `decide +kernel`.

Envelope used throughout: `E = [0.592746050782, 0.592746050794]`. It contains every
published high-precision estimate with its error bar: Jacobsen 2015 `0.59274605079210(2)`,
Mertens 2022 `0.592746050786(3)`, and `0.5927460507896(1)`, `0.59274605079016(1)` (as
collected at numberdb T152). Note the published values disagree with each other in the
12th decimal beyond their stated errors, which is why the envelope is this wide.

1. `SquareSite.ExactValue.farey_gap`
   ```
   ∀ {p₁ q₁ p₂ q₂ a b : ℤ}, 0 < q₁ → 0 < q₂ → p₂*q₁ - p₁*q₂ = 1 →
     p₁*b < a*q₁ → a*q₂ < p₂*b → q₁ + q₂ ≤ b
   ```
   (A fraction strictly between Farey neighbours has denominator ≥ q₁+q₂.)

2. `SquareSite.ExactValue.rational_exclusion`
   ```
   (a : ℤ) (b : ℕ) (hb0 : 0 < b) (hb : b < 245935) :
     ¬ ((592746050782/10^12 : ℝ) ≤ a/b ∧ (a/b : ℝ) ≤ 592746050794/10^12)
   ```
   Optimal: the simplest rational in E is 145777/245935 ≈ 0.5927460507858 (its Farey
   parents 106865/180288 and 38912/65647 bracket E, which is how the proof works).

3. `SquareSite.ExactValue.quadratic_exclusion`
   ```
   (c₀ c₁ c₂ : ℤ) (h₁ : |c₁| ≤ 100) (h₂ : |c₂| ≤ 100) (hne : ¬(c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0))
   (x : ℝ) (hx : x ∈ Icc (592746050782/10^12) (592746050794/10^12)) :
     (c₀ : ℝ) + c₁*x + c₂*x^2 ≠ 0
   ```
   `c₀` is unrestricted. Proof: integer interval arithmetic `quadOK` checked for all
   40 401 pairs `(c₁,c₂)` by the kernel (`decide +kernel`, ~1 min), plus a real-to-integer
   transfer lemma. (Exhaustive Python search shows heights up to 1339 are also clean; the
   first polynomial whose interval test fails is −1340x²+909x−68, root
   0.59274605078079, which is actually just *outside* E. The kernel bound 100 was chosen for
   build time, ~1.4 ms per pair in the kernel.)

4. `SquareSite.ExactValue.critical_ne_triangular_bond`
   ```
   (criticalProbability : ℝ) ≠ 2 * Real.sin (Real.pi / 18)
   ```
   Uses the repo's unconditional lower bound `p_c > 0.35518486` and `sin x ≤ x`, `π < 3.15`.
   (2 sin(π/18) ≈ 0.347296 is the exact triangular-lattice bond threshold.)

5. `SquareSite.ExactValue.square_not_self_matching`
   ```
   ∃ a b : Site, Comparison.matchingAdjacent a b ∧ b ∉ neighbors a
   ```
   Formal record that Z² is not self-matching (its matching graph adds diagonals), which is
   exactly why the Sykes–Essam/Kesten "self-matching ⇒ p_c = 1/2" argument (triangular site
   percolation) does not apply.

## (b) Theorems that still carry hypotheses

6. `SquareSite.ExactValue.envelope_consequences`
   ```
   (h : (criticalProbability : ℝ) ∈ Icc (592746050782/10^12) (592746050794/10^12)) :
     (∀ (a : ℤ) (b : ℕ), 0 < b → b < 245935 → (criticalProbability : ℝ) ≠ a / b) ∧
     (∀ c₀ c₁ c₂ : ℤ, |c₁| ≤ 100 → |c₂| ≤ 100 → ¬(c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0) →
        (c₀ : ℝ) + c₁ * p_c + c₂ * p_c^2 ≠ 0)
   ```
   **Conditional** on the hypothesis `h`, which is a *numerical* (non-rigorous, transfer
   matrix / finite-size extrapolation) statement. It is not proved and nothing on this branch
   proves it. The arithmetic part is fully kernel-checked; only the location of p_c is assumed.

The best **unconditionally formalized** two-sided bound on this branch is unchanged from
main: `0.35518486 < a ≤ p_c ≤ 1` (`radius_two_threshold_bound`; the upper bound is only the
trivial `criticalProbability : unitInterval`). Other branches work on lower/upper bounds.

## (c) Ideas, numerics and negative results (not proofs)

### 1. Exact-solvability mechanisms and why each fails for Z² site

* **Self-matching / duality (gives triangular site = 1/2).** Site percolation on a planar
  graph G pairs with its matching graph G* (Sykes–Essam; Kesten: p_c(G) + p_c(G*) = 1 for
  periodic matching pairs). For the triangular lattice G = G*, so p_c = 1/2. For Z², G* is
  the *-lattice (8 neighbours), G ≠ G* (theorem 5), and duality only yields the relation
  `p_c + p_c* = 1` (the hypothesis `hdual` of `exploration_reduction`), one equation for two
  unknowns. Nothing pins either value.
* **Star–triangle / Yang–Baxter (bond Z² = 1/2, triangular bond = 2 sin(π/18), honeycomb
  bond = 1 − 2 sin(π/18)).** These use a *bond* model on a triangle/star with a solvable
  3-site generating function. Site percolation on Z² is bond percolation on no
  planar 3-uniform self-dual hypergraph that we know of: writing it as a hypergraph needs
  hyperedges on 4-site plaquettes (or a site model on the covering/matching lattice), and the
  Wierman–Ziff criterion `P(all 3 connected) = P(none connected)` is only proven for
  self-dual 3-uniform hypergraphs. No known substitution keeps Z² site inside the
  solvable class; substitution only gives *bounds* (Wierman; Wierman–Oberly 0.666894).
* **Basis (in)dependence of critical polynomials — the sharpest negative evidence.** For
  every exactly solved 2D threshold, the Jacobsen–Scullard critical polynomial
  P_B(p) = P(2D-wrapping cluster) − P(no wrapping cluster) on an m×n torus basis B has the
  exact threshold as a root for *every* B. We computed P_B exactly (C enumeration,
  `research/exact-value-scripts/critpoly.c`):

  | basis | triangular site root | square site root |
  |---|---|---|
  | 2×2 | 0.5 | 0.541196100146197 (= √(1−1/√2)) |
  | 3×3 | 0.5 | 0.586511455112676 |
  | 4×2 | 0.5 | 0.563864986818846 |
  | 4×4 | 0.5 | 0.590672112331028 |
  | 5×5 | 0.5 | 0.591988256518334 |

  Exact polynomials: triangular 2×2: `−(2p−1)(2p²−2p−1)`; triangular 3×3:
  `−(2p−1)(2p²−2p−1)(p⁶−3p⁵+9p⁴−13p³+6p²+1)` — the factor (2p−1) appears for every basis.
  Square 2×2: `1 − 4p² + 2p⁴` (up to sign); square 3×3: `4p⁹−18p⁸+18p⁷−6p³+1` (up to sign); no common
  factor, roots move with B and approach 0.5927… from below. This basis dependence is the
  standard signature of a *non*-solvable threshold. (m×1 square bases are degenerate:
  the vertical step wraps onto the same site.)

### 2. Closed-form candidate tests (envelope E, width 1.2·10⁻¹¹)

All scripts in `research/exact-value-scripts/`; every float hit is re-checked in exact
or 40-digit arithmetic. A planted-value control (e.g. (3√2−2)/5, 1−2 sin(π/18)) is found
immediately by the same code.

* **Rationals**: none with denominator < 245 935 in E (proved, theorem 2).
* **Algebraic numbers, exhaustive** (`alg_search.py`, any c₀, interval arithmetic):
  degree 2 / height ≤ 1339: none (one interval-test near miss at height 1340, root outside E);
  degree 3 / height ≤ 300: none; degree 4 / height ≤ 80: none; degree 5 / height ≤ 30: none.
  These limits are where accidental hits start to be expected (≈ (2H)^d·d·H·|E|), i.e. the
  available precision cannot discriminate beyond them.
* **PSLQ** on `[1, x, …, x^d]` at x = 0.59274605079210, tol 10⁻¹¹ (`pslq_degrees.py`): first
  apparent relations have heights 297794, 2543, 232, 104, 102, 21, 26, 15, 10, 15, 9 for
  d = 2…12. They are noise at this precision (the degree 7–12 ones sit 2–9·10⁻¹³ from Jacobsen's
  value, outside his error bar). Conclusion: an algebraic p_c of degree ≥ 7 with small
  height cannot be ruled out or detected with ~11–13 trustworthy digits.
* **Linear combinations of two classical constants** (`const_search.py`):
  `c₀ + c₁x + aK₁ + bK₂ = 0` with |c₁|,|a|,|b| ≤ 100, c₀ any, over all 136 pairs from
  {π, 1/π, π², √2, √3, √5, √7, ∛2, φ, ln2, ln3, ln5, e, γ, Catalan, ζ(3), sin(π/18)}: **no hit**.
* **Trigonometric family** (`trig_search.py`), the shape of all known exact 2D thresholds:
  `c₁x + a·f(πk/n) + c₀ = 0`, f ∈ {sin, cos, tan}, n ≤ 1000, |c₁|,|a| ≤ 40: only one hit,
  `37x = 59 ± 40 tan(172π/723)` → 0.59274605079335, which is inside the wide envelope but
  1.25·10⁻¹² from Jacobsen's value (≈60 of his error bars) and outside Mertens' bar: an
  expected accident, not a candidate. With n ≤ 300, |c|,|a| ≤ 20: no hits.

### 3. Exact functional characterizations that are (or could be) formalized

* Already on main: `p_c = lim_k lim_n M_{k,n}` (explicit rationals), the monotone rational
  lower-bound search `rationalLowerBound` (exhaustive only under `hsub`), and the
  finite-domain exit test. These are exact characterizations but not closed forms; each
  converges with no computable rate unless sharpness (`hsub`) is proved.
* Critical-polynomial roots r_B (table above) are computable algebraic numbers that converge
  to p_c numerically like |B|^{-4}; there is **no proof** that r_B → p_c for site Z²
  (Jacobsen–Scullard conjecture; proved only in solvable cases). If one could prove that
  r_B brackets p_c (e.g. r_B ≤ p_c for square bases, which holds empirically for all bases
  we computed), it would give a fast-converging certified lower bound sequence — the most
  promising "exact characterization" route we found, but it is an open problem, not a
  formalization task.

### Dead ends (and why)

* "Find the closed form by PSLQ": precision of the published estimates (~11–13 digits, with
  inter-study disagreement at the 12th) only supports exclusion at small height (above).
* Kernel enumeration of larger quadratic heights: the kernel costs ~1.4 ms per (c₁,c₂) pair;
  height 200 took ~7 min and would double comparator time (two kernels). Kept height 100.
* Any unconditional exclusion of values near 0.59 needs nontrivial rigorous bounds near p_c;
  only `p_c > 0.355` is formalized on main, so only thresholds below 0.355 (triangular bond)
  can be excluded unconditionally today.

### Concrete next steps

1. When another branch formalizes an upper bound U < 0.6527 (e.g. Wierman–Oberly 0.666894 is
   *not* enough; the 2611.01212 claim 0.63345 would be), add `p_c ≠ 1 − 2 sin(π/18)`
   (honeycomb bond); a lower bound > 1/2 gives `p_c ≠ 1/2` (bond Z² and triangular site).
2. Replace the interval-arithmetic quadratic check by a lattice-reduction certificate
   (for each c₂ a Farey-type certificate on the fractional parts) to reach height ~2000 cheaply.
3. Try to prove a one-sided monotonicity of critical-polynomial roots for site Z² (open).

## Verification

`lean-slot lake env lake comparator` on this branch (Grok Bot box, Linux; /usr/bin/bwrap is installed, the log does not print a sandbox preflight line), commit
with all 34 targets (28 from main + 6 new `ExactValue` targets): both the nanoda kernel and the
Lean default kernel accept the solution, "Your solution is okay!". Transcript:
`research/exact-value-comparator.txt`. `#print axioms` for every new target:
`[propext, Classical.choice, Quot.sound]`.
