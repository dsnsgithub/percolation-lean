# Subcritical sharpness (branch `pc/subcritical-sharpness`)

Status: **stopped early by the coordinator** (another agent owns sharpness / `hsub`).
Nothing here changes an existing target statement. No new Comparator targets were added.
The new modules are not imported by `Solution`, so plain `lake build` does not build them.
Build them with `lake build SquareSite.Escape` (that also builds Cylinder, Russo,
BallGeometry and Decay). The only edit to existing code: `reached_after_exit` in
`SquareSite/ExitGeometry.lean` is now public instead of private.

## (a) Kernel-checked, unconditional (axioms: propext, Classical.choice, Quot.sound)

`#print axioms` output for the main results is reproduced by `research/axioms_check.lean`.

* `SquareSite/Cylinder.lean`. This is a generic tool for events that depend on finitely many sites.
  * `cyl_event_eq`, `cyl_measurable`, `cyl_mass`: if `P` depends only on the sites of a finite set `F`, then
    `marks.real {u | P (occupiedAt p u)} = cylPoly F P p`, an explicit polynomial.
  * `indep_split (A) … : marks.real (E₁ ∩ E₂) = marks.real E₁ * marks.real E₂`. This holds for measurable
    `E₁` determined by the ranks on `A` and `E₂` determined by the ranks on `Aᶜ`.
* `SquareSite/Russo.lean`. This is Russo's formula for finite increasing events.
  * `cylPoly_hasDerivAt (hmono : IncreasingProp P) p :
     HasDerivAt (cylPoly F P) (∑ x ∈ F, ∑ b ∈ pivMasks F P x, p^|b| (1-p)^|F \ insert x b|) p`
  * `russo_pivotal_sum`: `(1-p) * derivative = ∑ x ∈ F, P_p(x closed pivotal)`.
    It uses `closedPivotal_dependsOnly` and `cylMasks_closedPivotal`.
* `SquareSite/BallGeometry.lean`:
  * `ball_add`: `a ∈ ball m → b ∈ ball k → a+b ∈ ball (m+k)`.
  * `ball_abs`, `ball_card_le : (ball n).card ≤ (2n+1)^2`.
  * Neighbour lemmas: `neighbors_add`, `neighbors_sub'`, `neighbors_symm`, `neighbor_mem_ball`.
* `SquareSite/Decay.lean` (exponential one-arm decay from a finite exit test):
  * `farProb p N` = P(the origin cluster leaves `ball N`). It is measurable via the cylinder tool.
  * `farProb_step (hd : (0,0) ∈ D) (hDR : D ⊆ ball R) :
     farProb p (N+R+1) ≤ exitCost D p * farProb p N`. This is a quantitative renewal inequality.
  * `farProb_le_pow : farProb p N ≤ exitCost D p ^ (N/(R+1))`.
  * `clusterTail_le_farProb : (2N+1)^2 ≤ n → clusterTail n p ≤ farProb p N`.
  * **`tail_decay_of_exitCost (hd : (0,0) ∈ D) (hDR : D ⊆ ball R) (hc : exitCost D p < 1) :
     Tendsto (fun n ↦ n * clusterTail n p) atTop (𝓝 0)`**.
    This discharges `hsub` at every p that passes a finite test.
* `SquareSite/Escape.lean` (the Duminil-Copin–Tassion differential inequality, site version, with `exitCost` as φ_p(S)):
  * `Escapes o n z`: an open path from `z` (whose own state is ignored) to the outside of `ball (n+1)`.
    `escProb p n = cylPoly (ball (n+2)) …` (`escProb_eq_poly`). It is monotone in p.
  * `stopSet n o` is the set of non-escaping sites.
    `stopSet_insensitive` shows it is a stopping set, determined by the sites outside it.
  * `stop_exit_indep`: the exit event of S is independent of `{stopSet = S}`.
  * `stop_exit_pivotal`: every exit of the origin cluster inside the stopping set is closed-pivotal.
  * **`pivotal_sum_lower : (∀ S ⊆ ball (n+1), (0,0) ∈ S → 1 ≤ exitCost S p) →
     1 - escProb p n ≤ ∑ x ∈ ball (n+2), P_p(x closed pivotal for escaping)`**.
    Combined with Russo, this is `(1-p) g_n'(p) ≥ 1 - g_n(p)`.

## (b) Written but not yet compiling: `research/wip/Sharpness.lean`

This file finishes the argument. Its compiler errors are in `research/wip/Sharpness.errors.txt`.
All of them are small API or elaboration issues:
* the name for the mean value theorem,
* a `simpa` for a limit,
* `induction'` (unavailable) in `exists_ball_superset`,
* one coercion of `sSup` to ℝ.

The file's intended theorems are:
* `escProb_integrated`: by the mean value theorem, `(r-q)(1-escProb r n) ≤ escProb r n` when every
  domain has expected exit ≥ 1 on (q,r).
* `escProb_le_clusterTail : escProb p n ≤ 4 clusterTail n p`, by translation invariance.
* `theta_pos_of_exitCost_ge_one`: the DCT upper half, θ(r) > 0.
* `critical_eq_sSup_finiteTestSet`, `one_arm_exponential_decay`, `subcritical_tail_estimate`.
  The last one is `hsub`, unconditionally.

None of these is claimed as proved.

## (c) Notes
* The tail decay obtained is stretched-exponential in cluster size (≈ ρ^{√n}).
  It is exponential in radius (`farProb`).
  It is enough for `hsub`, and for any schedule with κ(n) polynomial in n.
  It is not enough for a schedule that needs a true e^{-cn} cluster-size tail.
* Reusable for UPPER bounds:
  * `cylPoly_hasDerivAt` / `russo_pivotal_sum` (Russo on any finite increasing event).
  * `indep_split` (independence for disjoint site sets).
  * The cylinder lemmas, which make finite events measurable and polynomial.
  * The stopping-set machinery.
  * `escProb_integrated` (once it compiles). It yields `θ(r) ≥ (r-q)(1-…)`-type lower bounds on θ.
    So a certificate that all domains S ⊆ ball(n+1) have `exitCost S c ≥ 1` on an interval would give p_c ≤ r.
    This is a DCT-style route to an upper bound, but it needs a uniform lower bound on exitCost over ALL S.
    That cannot be checked by finite enumeration as stated.
