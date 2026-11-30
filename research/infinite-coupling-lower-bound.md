# Infinite-lattice coupling for the lower bound p_c ≥ 0.5592…

Branch: `pc/infinite-coupling-lower-bound`. Source argument: `assets/square_site_percolation_bound.pdf`
(docs branch), pages 4–6 ("Domination by the exploration", "Why this implies an infinite-lattice
lower bound", "The polynomial certificate").

**Bottom line:** `p_c ≥ 0.559226` (or `≥ 0.5592361`) is **still not unconditional** on this branch.
The best two-sided bound that is unconditionally formalized here is the same as on `main`:
`0.35518486 < a ≤ p_c ≤ 1`, where `28a³ − 16a⁴ = 1` (`radius_two_threshold_bound`).
This branch shrinks the gap in three ways:
1. It removes `htransfer` in favour of a structured coupling hypothesis, which is exactly what the
   note's exploration builds.
2. It weakens `hdual` to the single half that is actually used.
3. It formalizes the history-coupling step (connecting batches through the whole public history) for
   any finite-horizon adaptive exploration, and plugs the existing kernel-checked local transports
   into it.

## (a) Kernel-checked, unconditional (Comparator: Lean kernel + nanoda accept all 37 targets)

All of the following are in `Challenge.lean` / `Solution.lean` / `comparator.json`.
`lake env lake comparator` printed "Your solution is okay!" on the box (Bubblewrap available).
Each theorem's `#print axioms` output is `[propext, Classical.choice, Quot.sound]`.

| Target | Statement (abridged) | Proof module |
|---|---|---|
| `Comparison.square_in_matching` | `theta p ≤ matchingTheta p` | `SquareSite/Coupling.lean` |
| `Comparison.harris_half_of_dual` | `1 ≤ p_c + p_c* → 1/2 ≤ p_c` | Coupling |
| `Comparison.exploration_reduction_half` | as `exploration_reduction`, but with `hdual : 1 ≤ p_c + p_c*` only | Coupling |
| `Comparison.coupling_transfer` | `ComparisonCoupling q p → (0 < theta q → 0 < layerTheta p)` | Coupling |
| `Comparison.coupling_lower_bound` | `q + p = 1 → 1 ≤ p_c + p_c* → ComparisonCoupling q p → q ≤ p_c` | Coupling |
| `Comparison.root_column_probability` | `layerMarks.real (rootColumnOpen p) = p²` | Coupling |
| `Comparison.conditioned_coupling_lower_bound` | `q + p = 1 → 0 < p → 1 ≤ p_c + p_c* → ConditionedCoupling q p → q ≤ p_c` | Coupling |
| `History.adaptive_history_coupling` | finite-horizon history coupling (below) | `SquareSite/History.lean` |
| `History.local_transport_batch` | every `Local.MaskTransport` with independent rows is a valid batch table | `SquareSite/HistoryBatch.lean` |

Definitions (in model modules imported by Challenge):
- `SquareSite/CouplingModel.lean`
  - `rootColumnOpen p`.
  - `ComparisonCoupling q p`: a measure ν on `Ranks × LayerRanks` with first marginal `marks`, second marginal `≤ c • layerMarks` for some finite `c`, and ν-a.s. `percolates q` (square lattice) ⇒ the lower root percolates in the two-layer graph L at `p`.
  - `ConditionedCoupling q p`: the same, but with second marginal exactly `layerMarks` conditioned on `rootColumnOpen p`. This is the form the note's exploration produces.
- `SquareSite/HistoryModel.lean`
  - `Explore V`: a tree. Each node reveals a batch `B` and carries a joint table `w ξ y` (comparison mask ξ, recorded mask y). Its continuation `next y` is chosen from the record, so later tables may depend on the entire public history.
  - `WellFormed q e R`: batches are fresh, each `w` is nonnegative and supported on `ξ ⊆ y`, and its rows are the Bernoulli(q) product law on `B`.
  - `joint`: the joint expectation of (union of records `Y`, revealed set `D`, comparison field `X`). Comparison draws fill revealed sites; independent reserves fill the rest.
  - `recordExpect`: the sequential record process with column-sum laws.

`adaptive_history_coupling` says that for `0 ≤ q ≤ 1` and a well-formed exploration on a finite site set `R`:
(i) the comparison field has exactly the independent Bernoulli(q) law on `R`;
(ii) the records have the sequential law given by the column sums;
(iii) a.s. `X ∩ D ⊆ Y`, so every comparison success on a revealed site is a recorded success;
(iv) the functional is positive, and (v) it is normalized.
This formalizes the paper's paragraph "Start with independent Bernoulli(q) reserve bits … every finite
step preserves the product marginal" for every finite horizon. Two points matter here. The row condition
alone forces the product law (column sums never enter (i)). Adaptivity is handled by letting each subtree
carry its own tables.

## (b) Results that still carry hypotheses

- `coupling_lower_bound` / `conditioned_coupling_lower_bound` need
  - `hdual' : 1 ≤ p_c + p_c*`. This is the half of Russo's identity; another agent is working on `hdual`, and only this inequality is needed now.
  - The existence of a `(Conditioned)Coupling` at `q = 5592361/10000000` (or `279613/500000`), with `p = 1 − q`.
- Given `hdual'` alone, the branch proves `1/2 ≤ p_c` (`harris_half_of_dual`).

## What is still missing for an unconditional `ConditionedCoupling q₀ (1−q₀)` (exact list)

1. **The exploration itself on Z².** This means the depth-first stack exploration of L on columns, with these pieces:
   - majority/minority slots;
   - the random discard rule `d(a,r)` and retention `h`;
   - the public history;
   - the "missing neighbour" lemma (a vertex with two majority slots was a majority child or a root child).

   It is a deterministic or measurable function of the L-marks plus fresh uniforms. Not started in Lean.
2. **The posterior/likelihood step.** Given any finite public history, the conditional law of the next recorded mask must equal `observedMass q₀ h₀ s v · tunedSettings` for some `v ∈ [inputFloor, 1]`. This needs:
   - the likelihood factorization (page 3);
   - the simultaneous induction `R ≥ T`, inputs `≥ N`, `≥ Z` along the root path (page 4), which uses `ratioTests`. `tuned_local_tests` already checks those inequalities.

   This is the hardest remaining piece. It is a statement about conditional probabilities of an adaptive process on infinitely many coordinates.
3. **Finite-horizon → infinite.** Truncate the exploration at `n` batches. `adaptive_history_coupling` then gives a coupling on finitely many sites for each `n`. Two routes remain:
   - Pass to the limit (Kolmogorov / `Measure.infinitePi` consistency, or a tightness argument).
   - Avoid the limit with the observation that `percolates q` is a decreasing intersection of the cylinder events `clusterSizeEvent q n` (`clusterSize_inter`), while the L-side event "the root column reaches distance n" is also cylindrical. A sequence of finite couplings with uniformly bounded constant `c = p⁻²` would then give `theta q ≤ c · layerTheta p` directly, if one proves the finite version of `coupling_transfer` for cylinder events and takes `n → ∞` on both sides. This is likely the cheapest route.
4. **The deterministic "polynomial certificate" step (page 6).** If infinitely many columns expand, L percolates. If the exploration stops, comparison-open paths from the root stay inside recorded successes, so (iii) above gives L-percolation of the root column. On the infinite-horizon version, "the exploration stops" must be handled too (a DFS that never returns to a pending child).
5. **Slot-to-site relabelling.** `local_transport_batch` gives valid tables on slot batch `range (m+k)`. Mapping slots to the actual child sites is mechanical (`Finset.map` with an embedding) but not done.

Already done on main and reused here: `tuned_batch_coupling` (local monotone transports for every real input
`v ∈ [floor,1]`), `matching_graph_embedding`, `layer_le_matching`, `tuned_local_tests`.

## (c) Ideas, observations and dead ends

- `htransfer` itself is vacuous for `q < p_c` (since `theta q = 0`). Any unconditional proof of it at `q₀` is equivalent in strength to the bound. No shortcut exists without a real coupling.
- A trivial deterministic coupling exists: an S-site at density `(1−q)²` corresponds to a two-open column. It only gives `htransfer` for `q ≤ (3−√5)/2 ≈ 0.382`, which with `hdual'` is weaker than `1/2`. Dead end.
- Only `1 ≤ p_c + p_c*` is used, never `≤`. Recommend that the hdual worker target this half first (for bond percolation it is the Harris-type direction).
- I checked the note's step "Conditional on all public records to date, the earlier comparison draws contain no extra information." In the finite abstraction this is exactly why only the **row sums** matter for the product marginal; `joint_comparison_marginal` uses only `WellFormed`'s row condition. This suggests the infinite version should be proved in the same "tree of tables" form, not via conditional expectations.
- I found no logical gap in pages 5–6. The case "DFS never returns to a pending child" is covered by the infinite-expansion branch (L percolates anyway). The root comparison bit uses its reserve, which is independent.

## Next steps (in order of cost/benefit)
1. Do the finite-cylinder version of `coupling_transfer` from item 3. Combined with `adaptive_history_coupling`, this would reduce everything to items 1, 2 and 4 for finite truncations.
2. Define the exploration (item 1) as an `Explore Site` tree built from the local rule, truncated at depth n.
3. Prove the posterior identity (item 2) by induction on the history, using `ratioTests` from `tuned_local_tests`.


## Round 2 (all in Comparator; 47 targets accepted by the Lean kernel and nanoda)

Newly closed (category a):
- **Finite→infinite passage.** `SquareSite/LayerCylinders.lean`.
  - `Comparison.layer_cluster_limit`: the events `layerClusterEvent p n` are measurable and `⋂ n, layerClusterEvent p n = graphPercolates layerAdjacent ((0,0),0) p`.
  - `Comparison.finite_coupling_transfer`: `FiniteComparisonCouplings q p → (0 < theta q → 0 < layerTheta p)`. The hypothesis is a coupling for each `n`, with one uniform constant `c ≠ ∞`, in which `clusterSizeEvent q n` forces `layerClusterEvent p n`.
  - `Comparison.finite_conditioned_lower_bound`: `q+p=1 → 0<p → 1 ≤ p_c+p_c* → FiniteConditionedCouplings q p → q ≤ p_c`. Here the constant is `p⁻²` (conditioning on the root column).
- **Relabelling.** `History.relabelled_transport_table`: a slot `MaskTransport` relabelled by an injective `φ` to child sites gives a valid `WellFormed` step table on `B = (range (m+k)).image φ`. This covers the row sums (product law), the support (`ξ ⊆ y`) and nonnegativity.
- **Public DFS exploration.** `SquareSite/ExplorationModel.lean` and `SquareSite/Exploration.lean`.
  - The model has `State`, `Entry`, `step`, `rootState`, `run`, `slotDirs` (free majority slots first, then the minority slot) and the stack invariant `Inv`.
  - `Exploration.exploration_invariant`: `Inv (run (rootState y) records)`.
  - `Exploration.exploration_minority_slot`: at most 1 free minority slot.
  - `Exploration.exploration_missing_neighbour`: a child whose orientation differs from its parent's has at most 1 free majority slot.
  - `Exploration.exploration_two_majority`: a vertex with two majority slots is a root child or a majority child.
- **Hidden local rule.** `SquareSite/LocalRuleModel.lean` defines `hiddenMass`: an enumeration of child column states, natural two-layer connections, the discard rule d(a,r) and the retention rule h, in either orientation.
  - `Comparison.Local.hidden_rule_tuned` and `hidden_rule_revised`: `hiddenMass … = maskMass …` for every shape, mask, parent state and orientation (by `decide +kernel`). So the `maskMass` likelihoods used in all the local tests are exactly the probabilities the rule produces.
- **Algebraic induction steps** (module theorem, not a Comparator target; axioms checked).
  - `Comparison.Local.tuned_induction_steps`: from the kernel-checked ratio tests, for every real descendant product `P ≥ (1/5)^j`, cut-edge factors `t, hin ∈ [0,1]` and inputs `v`, the three bounds hold:
    - the descendant ratio is ≥ T;
    - the orientation-change input is ≥ N;
    - the same-orientation input is ≥ Z.
  - Generic versions: `descendant_step`, `orientation_step`, `same_orientation_step`.

Still open (category b/c), handed over to the external Codex agent per the coordinator:
1. Building the `Explore Site` tree from `run`/`slotDirs` with the relabelled tables. This needs the batch shape to be in `shapes`, which follows from the slot lemmas above. Empty batches need a trivial table.
2. The probabilistic posterior identity: given the public history, the parent's posterior on (W,S,C) is ∝ (q, qv, p) with v ∈ [floor,1]. This is the likelihood factorization over the history tree. The algebraic steps are done; the conditional-probability bookkeeping is not.
3. The deterministic certificate:
   - (stopped) the comparison cluster lies inside the recorded successes, and those are L-connected;
   - (not stopped after n+1 expansions) the L-cluster has more than n sites.

   Together these give the a.s. implication in `FiniteConditionedCouplings`.
4. `1 ≤ p_c + p_c*` (another worker).
