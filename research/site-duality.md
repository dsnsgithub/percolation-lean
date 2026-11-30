# Site duality `p_c + p_c* = 1` (branch `pc/site-duality`)

Goal: `hdual : (criticalProbability : ℝ) + (matchingCritical : ℝ) = 1` (used by
`Comparison.exploration_reduction`). Coordinator priority: the half `1 ≤ p_c + p_c*`
(needed by the 0.5592 lower-bound chain, PR #4).

All files are new and live under `SquareSite/Duality/`. They are wired into
`Challenge.lean`, `Solution.lean` and `comparator.json` as 10 new targets in namespace
`SquareSite.Duality`. `lake env lake comparator` reported "Your solution is okay!" on this
box: the Lean kernel and nanoda both accept, and only `propext`, `Quot.sound` and
`Classical.choice` are used. No `sorry`, `native_decide` or new axioms appear outside
Challenge.

## (a) Kernel-checked, unconditional

| Comparator target | Statement | Proof |
|---|---|---|
| `matching_theta_dominates` | `theta p ≤ matchingTheta p` | `MatchingBasics.theta_le_matchingTheta` |
| `matching_critical_le_critical` | `matchingCritical ≤ criticalProbability` | `MatchingBasics` |
| `board_crossing_dichotomy` | `openCrossingLR c m n ∨ closedStarCrossingBT c m n` (any colouring `c`, board `[0,m]×[0,n]`) | `Rectangle.crossing_dichotomy` |
| `board_crossing_exclusion` | `¬ (openCrossingLR c m n ∧ closedStarCrossingBT c m n)` | `Exclusion.crossing_exclusion` |
| `square_crossing_duality` | `crossProb p n + starCrossProb (σ p) n = 1` | `Probability.crossProb_add_starCrossProb` |
| `square_crossing_union_bound` | `crossProb p n ≤ (n+1) * clusterTail n p` | `SubcriticalCrossing.crossProb_le_tail` |

Definitions (in `SquareSite/Duality/Crossing.lean`):
- `openCrossingLR c m n` means there is an open nearest-neighbour path inside the board
  from column 0 to column m.
- `closedStarCrossingBT c m n` means there is a closed matching-graph (`*`, diagonals
  allowed) path inside the board from row 0 to row n.
- `crossProb p n = marks.real {u | openCrossingLR (occupiedAt p u) n n}`.
- `starCrossProb q n` is the probability that the matching graph at density `q`
  (open iff `u z ≤ q`) has an open bottom-top crossing of `[0,n]²`.

Proof ideas:
- **Dichotomy (Hex-type).** Frame the board: columns −1 and m+1 open, rows −1 and n+1
  closed. Mixed unit edges are paired inside each unit cell. A cell with two mixed sides
  pairs them. A checkerboard cell has four mixed sides, which are paired around their
  open corners. In the resulting graph, every mixed edge has degree equal to the number of
  cells containing it. So only the four mixed frame edges have odd degree. The handshake
  lemma (`SimpleGraph.exists_ne_odd_degree_of_exists_odd_degree`, applied to the
  component) links the bottom-left frame edge to another frame edge. Along a component,
  open ends are joined by open NN paths and closed ends by closed `*`-paths; all local
  cell facts are checked by `decide` over 16 colourings. Each possible partner yields one
  of the two crossings.
- **Exclusion (discrete Jordan).** Extend the open crossing γ into columns −1 and m+1. Let
  `h(w)` be the parity of the number of γ-steps crossing the column gap `x|x+1` above row y.
  Telescoping along γ gives `h = 1` on the bottom row and `h = 0` on the top row. Two local
  identities (vertical move, and a horizontal move via a degree count) show that `h` is
  invariant along every `*`-step between sites off γ. So a closed `*`-crossing would have
  to meet γ.
- **Probability.** The two crossing events are complements. The reflection `u ↦ 1−u`
  preserves `marks` (`infinitePi_map_pi` + `unitInterval.measurePreserving_symm`). Ties
  `u z = p` are null (`NullSingletonClass`).
- **Union bound.** An LR crossing puts more than n sites into the cluster of a left-column
  site. Translation invariance (`map_infinitePi_infinitePi_of_inj`) turns this into
  `clusterTail`.

## (b) Kernel-checked but conditional (hypotheses explicit)

| Target | Hypotheses | Conclusion |
|---|---|---|
| `dual_lower_half_of_crossing` | `∀ p > p_c, crossProb p → 1`; `∀ q > p_c*, starCrossProb q → 1` | `1 ≤ p_c + p_c*` |
| `dual_upper_half_of_crossing` | `∀ p < p_c, crossProb p → 0`; `∀ q < p_c*, starCrossProb q → 0` | `p_c + p_c* ≤ 1` |
| `dual_upper_half_of_tail` | `hsub` (`∀ p < p_c, n·clusterTail n p → 0`); `∀ q < p_c*, starCrossProb q → 0` | `p_c + p_c* ≤ 1` |
| `dual_of_crossing_estimates` | all four crossing estimates | `p_c + p_c* = 1` (= `hdual`) |

Note: `hsub` is exactly what `pc/astra-sharpness` proves as `subcritical_tail_decay`.
Once that branch is merged, `dual_upper_half_of_tail` depends only on subcritical
crossing decay for the *matching* graph. That would follow from the same sharpness
argument run on the matching lattice (8 neighbours instead of 4).

## (c) What remains, ideas and dead ends

**The priority half `1 ≤ p_c + p_c*` is NOT proved unconditionally.** It is equivalent to
ruling out a density `p` at which site percolation (NN) and closed `*`-percolation
percolate simultaneously. The classical proofs need one of the following:
1. **Zhang's argument:** translation ergodicity / 0-1 law, uniqueness of the infinite
   cluster (Burton–Keane) for both models, the Harris–FKG inequality, the square-root
   trick, and the planar exclusion lemma. Only the planar exclusion lemma is formalized
   here (`crossing_exclusion`, for rectangles; the annulus/quadrant variant Zhang needs
   would follow the same parity method).
2. **RSW plus supercritical crossing estimates:** `crossProb p n → 1` for `p > p_c` (and
   the same for the matching graph). With those, `dual_lower_half_of_crossing` closes the
   gap immediately. These estimates themselves need RSW and sharpness.

Weaker hypotheses would also suffice for this half: `liminf crossProb p n > 1/2` and
`liminf starCrossProb q n ≥ 1/2` above the respective thresholds. The identity
`crossProb p n + starCrossProb (1-p) n = 1` shows that symmetric self-duality alone does
not decide the question.

Dead ends and notes:
- A column-by-column sweep for the dichotomy fails: open paths may go back left, so the
  naive invariant is false (counterexample found while designing). The cell-pairing
  handshake proof avoids this.
- Triangulation-based Gale proofs need adaptive diagonals. Pairing sides inside a square
  cell is simpler and needs no geometry beyond unit cells.

Next steps:
1. Run the sharpness proof (`pc/astra-sharpness`) on the matching graph to obtain
   subcritical `*`-crossing decay. Then `p_c + p_c* ≤ 1` becomes unconditional.
2. For `1 ≤ p_c + p_c*`: formalize Harris–FKG for increasing cylinder events (PR #9 has
   cylinder-independence lemmas and Russo's formula), then a box-crossing RSW for site
   percolation (Bollobás–Riordan / Tassion), or Zhang's argument with Burton–Keane.
