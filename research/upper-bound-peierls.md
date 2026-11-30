# Upper bound on p_c (branch `pc/upper-bound-peierls`)

Goal of this track: the first nontrivial, *unconditional* formal upper bound
`(criticalProbability : ℝ) ≤ U` with an explicit rational `U < 1`.

## (a) Kernel-checked, unconditional (only propext, Quot.sound, Classical.choice)

| Lean name (comparator target) | Statement |
|---|---|
| `SquareSite.block_upper_bound` | `(criticalProbability : ℝ) ≤ 946/1000` |
| `SquareSite.critical_two_sided` | `(35518486/100000000 : ℝ) < criticalProbability ∧ (criticalProbability : ℝ) ≤ 946/1000` |

So the best unconditionally formalized two-sided bound on this branch is

    0.35518486 < p_c ≤ 0.946

(the lower bound is the existing `radius_two_threshold_bound` on main; numerically p_c ≈ 0.592746).

Supporting library (new files):

* `SquareSite/BlockGeometry.lean` – deterministic part.
  * `Blocks.Good o k c`: level-0 block = site, good iff open; level-(k+1) block = 3×3 array
    of level-k blocks (`sub c d = (3c₁+d₁, 3c₂+d₂)`), good iff its bad pattern is
    `Blocks.Admissible`: ≤ 1 bad cell per side, no corner cut off by its two edge
    neighbours, and if the centre is bad at most one other cell is bad.
  * `Blocks.Skel o k c`: union of skeletons of the good sub-blocks.
  * `Blocks.grid_conn_adm`: the good cells of an admissible pattern are grid-connected
    (centre hub, or a walk around the ring `Blocks.ringL`; the ring facts are a `decide`).
  * `Blocks.skel_conn k`: for good blocks the skeleton is nonempty and open-connected, and
    skeletons of horizontally/vertically adjacent good blocks are joined by an open path
    (pigeonhole `Blocks.pick3` on the three facing pairs).
  * `Blocks.infinite_of_good : (∀ k, Good o k (0,0)) → (Set.ofPred (Reach o)).Infinite`.
  * `Blocks.region`, `Blocks.good_congr` (goodness depends only on the block's sites),
    `Blocks.region_disjoint` (distinct blocks of one level are disjoint).
* `SquareSite/BlockUpper.lean` – probability.
  * `Blocks.measure_bad_inter`: bad events of distinct same-level blocks are independent
    (via `iIndepFun_infinitePi` + `iIndepFun.indepFun_finset` on the restrictions).
  * `Blocks.bad_succ_subset`: a bad block contains one of 12 same-side pairs, 4
    corner-cutting pairs or 28 triples {centre, x, y} of bad sub-blocks.
  * `Blocks.measure_triple`: triple independence via `Blocks.Local` events on disjoint
    finite site sets.
  * `Blocks.measure_bad_le`: `P(bad_k) ≤ q ρ^k`, `q = 1 - p`, `ρ = 16 q + 28 q²`
    (renormalisation inequality `P(bad_{k+1}) ≤ 16 ε² + 28 ε³`).
  * `Blocks.theta_pos : 17 q + 28 q² < 1 → 0 < theta p` (union bound over levels, geometric
    series), `Blocks.criticalProbability_le`, `Blocks.criticalProbability_le_946`.

History: the first version (commit 2c8805a) used "≤ 1 bad sub-block" and gave p_c ≤ 0.973
(`37 q < 1`); it is superseded by the admissible-pattern version.

The argument contains no planar topology (no circuits, no Jordan curve, no duality): only
a fault-tolerant hierarchical connectivity invariant plus independence of disjoint blocks.
That is why it was formalizable quickly, and also why the constant is weak.

## (b) Conditional results

None added on this branch.

## (c) Ideas, numerics, dead ends

1. **Oriented percolation + local potential (dead end).** Plan: show oriented site
   percolation (steps (1,0),(0,1)) survives via a supermartingale `φ(R_n)` for the
   antidiagonal process `R_{n+1} = (R_n ∪ (R_n+1)) ∩ open`. I tested (numerically, LP over
   transfer matrices, scripts not committed) potentials of product form
   `φ(A) = σ ρ^{|A|} ∏_{gaps} h(gap)` (includes `κ^{#components} ρ^{|N(A)|}`).
   They cannot work for any p < 1: bulk balance on long runs forces `h(g) = ρ^g`
   (the hull potential), and the hull potential fails on sparse sets where a far component
   can die. Any local (product-form) potential has this problem; the right objects are
   Holley–Liggett/Liggett renewal-measure potentials `φ(A) = P(Y ∩ A = ∅)`, whose
   supermartingale property needs a real argument (Liggett 1995 gets oriented bounds this
   way). Not pursued further.
2. **Hierarchical blocks, v1 (done, U = 0.973).** "≤ 1 bad of 9", condition `37 q < 1`.
3. **Improved block family (done, U = 0.946).** Declare a 3×3 block good when its bad
   set B has ≤ 1 bad cell on each side (row/column of the boundary) and the good cells are
   grid-connected. Facing pairs still exist between any two adjacent good blocks, and the
   internal connectivity argument is unchanged. Minimal forbidden patterns: 16 pairs and
   12 triples. The formalized version over-counts the triples as all 28 `{centre,x,y}`
   (simpler statement), condition `17 q + 28 q² < 1`, i.e. `q < 0.0540`: **p_c ≤ 0.946**.
   Using the exact 12 triples would give 0.944; the fixed point of the recursion
   (ignoring the union bound over levels) is ≈ 0.94. Larger grids (5×5, …) are worse
   because the number of minimal forbidden patterns grows too fast, so ≈ 0.94 is the
   ceiling of fault-tolerant block schemes without planar topology.
5. **Facts reported by another effort (not used here):** `(1-p_c)·θ(p) ≥ p - p_c` for
   `p ≥ p_c`, and `p < p_c ⇔` some finite set containing the origin has expected exit count
   `< 1`. Neither gives an upper bound by itself without a lower bound on θ at some p.
   PR #7 needs `U < 0.6527` to rule out `p_c = 1 - 2 sin(π/18)`; this branch does **not**
   reach that (0.946). Note that the classical rigorous upper bounds I am aware of
   (Wierman's substitution method ≈ 0.6795, van den Berg–Ermakov ≈ 0.68) are themselves
   above 0.6527, so `U < 0.6527` would require going beyond those published methods
   (to be double-checked against the current literature); it is not a realistic next
   step for this track.
4. **Real Peierls / *-circuits.** The classical route (`closed *-circuit around a finite
   cluster`, count ≤ n·8·7^{n-1}) would give roughly U ≈ 0.86–0.9 naively and Wierman-type
   substitution ≈ 0.68, but requires formalizing boundary *-connectivity of finite planar
   clusters (Kesten / Timár 2013 "Boundary-connectivity via graph theory"). That lemma is the
   real bottleneck for any good upper bound and is the recommended next formalization
   target: once `finite cluster ⇒ closed *-circuit` exists, the counting and probability
   parts can reuse the independence/measure plumbing from `BlockUpper.lean`.

## Verification

* `lake build` succeeds; `#print axioms` for both new targets:
  `[propext, Classical.choice, Quot.sound]`.
* `lake env lake comparator` on the box (commit with p_c ≤ 0.946, all 26 targets):
  `nanoda kernel accepts the solution`, `Lean default kernel accepts the solution`,
  `Your solution is okay!`.
