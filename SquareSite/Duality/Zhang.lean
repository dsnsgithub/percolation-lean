module

public import SquareSite.Duality.Uniqueness
public import SquareSite.Duality.MatchingBasics

/-! # Zhang's argument: `1 ≤ p_c + p_c*` and `1/2 ≤ p_c`

Proves the non-trivial lower bound `(1/2 : ℝ) ≤ (criticalProbability : ℝ)` on `ℤ²` site percolation
by contradiction via Zhang's (1988) argument:

1. If `criticalProbability + matchingCritical < 1`, choose a density `p` with `criticalProbability < p`
   and `matchingCritical < 1 - p`, so `0 < theta p` and `0 < matchingTheta (1 - p)`.
2. By ergodicity (`ZeroOne`), almost surely there exist both an infinite open nearest-neighbour
   `S`-cluster and an infinite closed matching-lattice `S*`-cluster.
3. Choose a finite box `box N` hit with probability `> 1 - 1/10000` by both infinite clusters,
   then combine Harris–FKG (`Harris`), finite-to-infinite monotone limits (`tendsto_measure_iInter_atTop`),
   and 90-degree rotational symmetry (`rot90Marks_preserving`) to get arm probabilities `≥ 9/10`
   on each of the four sides in `(box N)ᶜ`.
4. Hence with positive probability, `(box N)ᶜ` simultaneously has infinite top and bottom open
   `S`-arms and infinite left and right closed `S*`-arms, even when conditioning `box N` to be closed
   (`indep_split`).
5. By Burton–Keane uniqueness (`ae_atMostOneInf`), the top and bottom open `S`-arms connect inside
   `(box N)ᶜ`. Closing this path inside `box N` yields a closed `S`-walk whose interior/exterior
   parity (`Exclusion`) separates the two infinite closed `S*`-arms, a contradiction.

Combined with `matchingCritical_le_criticalProbability` (`MatchingBasics`), `1 ≤ p_c + p_c* ≤ 2 * p_c`,
so `1/2 ≤ criticalProbability`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set SimpleGraph Filter
open scoped BigOperators ENNReal Topology unitInterval

namespace SquareSite.Duality

open SquareSite.Comparison

section GraphHelpers

theorem matchingAdj_symm {a b : Site} (h : matchingAdjacent a b) : matchingAdjacent b a := by
  rcases h with ⟨hne, h1, h2, h3, h4⟩
  refine ⟨hne.symm, ?_, ?_, ?_, ?_⟩ <;> omega

theorem matchingAdj_ne {a b : Site} (h : matchingAdjacent a b) : a ≠ b :=
  h.1

theorem matchingAdj_shift {a b t : Site} :
    matchingAdjacent a b ↔ matchingAdjacent (a + t) (b + t) := by
  simp only [matchingAdjacent, Prod.fst_add, Prod.snd_add, ne_eq, add_left_inj]
  constructor <;> intro h <;> refine ⟨h.1, ?_, ?_, ?_, ?_⟩ <;> omega

theorem siteAdj_rot90 {a b : Site} :
    Adj (rot90Site a) (rot90Site b) ↔ Adj a b := by
  obtain ⟨ax, ay⟩ := a
  obtain ⟨bx, by'⟩ := b
  have h1 : |-ay - -by'| = |ay - by'| := by
    rw [show (-ay - -by') = -(ay - by') by ring, abs_neg]
  simp only [Adj, rot90Site, h1]
  omega

theorem matchingAdj_rot90 {a b : Site} :
    matchingAdjacent (rot90Site a) (rot90Site b) ↔ matchingAdjacent a b := by
  obtain ⟨ax, ay⟩ := a
  obtain ⟨bx, by'⟩ := b
  simp only [matchingAdjacent, rot90Site, ne_eq, Prod.mk.injEq]
  constructor <;> rintro ⟨hne, h1, h2, h3, h4⟩
  · exact ⟨fun ⟨hx, hy⟩ ↦ hne ⟨by omega, by omega⟩, by omega, by omega, by omega, by omega⟩
  · exact ⟨fun ⟨hx, hy⟩ ↦ hne ⟨by omega, by omega⟩, by omega, by omega, by omega, by omega⟩

/-- Matching-lattice (`*`) simple graph on `Site`. -/
def starSiteGraph : SimpleGraph Site where
  Adj := matchingAdjacent
  symm := ⟨fun _ _ h ↦ matchingAdj_symm h⟩
  loopless := ⟨fun _ h ↦ matchingAdj_ne h rfl⟩

/-- Subgraph of open sites in the matching graph for `o : Site → Bool`. -/
def starGraph (o : Site → Bool) : SimpleGraph Site :=
  withinGraph starSiteGraph {z | o z = true}

/-- Subgraph of closed sites in the matching graph for `o : Site → Bool`. -/
def closedStarGraph (o : Site → Bool) : SimpleGraph Site :=
  starGraph fun z ↦ !o z

@[simp] theorem starGraph_adj {o : Site → Bool} {u v : Site} :
    (starGraph o).Adj u v ↔ matchingAdjacent u v ∧ o u = true ∧ o v = true := by
  simp [starGraph, withinGraph_adj, starSiteGraph]

@[simp] theorem closedStarGraph_adj {o : Site → Bool} {u v : Site} :
    (closedStarGraph o).Adj u v ↔ matchingAdjacent u v ∧ o u = false ∧ o v = false := by
  simp [closedStarGraph, starGraph_adj]

/-- Infinite closed `S*`-cluster at `x` for `o`. -/
def infStar (o : Site → Bool) (x : Site) : Prop :=
  Set.Infinite {y | (closedStarGraph o).Reachable x y}

private theorem reachable_iff_reflTransGen (G : SimpleGraph Site) (x y : Site) :
    G.Reachable x y ↔ Relation.ReflTransGen G.Adj x y := by
  constructor
  · rintro ⟨π⟩
    induction π with
    | nil => exact Relation.ReflTransGen.refl
    | cons h _ ih => exact Relation.ReflTransGen.head h ih
  · intro h
    induction h with
    | refl => rfl
    | tail _ h ih => exact ih.trans (SimpleGraph.Adj.reachable h)

private theorem openPath_iff_reachable (edge : Site → Site → Prop)
    (G : (Site → Bool) → SimpleGraph Site)
    (hG : ∀ o u v, (G o).Adj u v ↔ edge u v ∧ o u = true ∧ o v = true)
    (o : Site → Bool) (ho : o (0, 0) = true) (z : Site) :
    openPath edge (fun w ↦ o w = true) (0, 0) z ↔ (G o).Reachable (0, 0) z := by
  rw [reachable_iff_reflTransGen]
  simp only [openPath, ho, true_and]
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c hbc hs ih =>
      have hb : o b = true := by
        cases hbc with
        | refl => exact ho
        | tail _ hprev => exact hprev.2
      exact Relation.ReflTransGen.tail ih ((hG o b c).mpr ⟨hs.1, hb, hs.2⟩)
  · intro h
    refine Relation.ReflTransGen.mono (fun a b hab ↦ ?_) _ _ h
    obtain ⟨he, _, hb⟩ := (hG o a b).mp hab
    exact ⟨he, hb⟩

private theorem reachable_eq_singleton_of_closed (G : (Site → Bool) → SimpleGraph Site)
    (hG : ∀ o u v, (G o).Adj u v → o u = true)
    (o : Site → Bool) (ho : o (0, 0) = false) (z : Site) :
    (G o).Reachable (0, 0) z → z = (0, 0) := by
  rintro ⟨π⟩
  cases π with
  | nil => rfl
  | cons h _ => exact absurd (hG o _ _ h) (by simp [ho])

private theorem reach_iff_infCluster_zero (o : Site → Bool) :
    Set.Infinite {z | Reach (fun w ↦ o w = true) z} ↔ infCluster o (0, 0) := by
  by_cases h0 : o (0, 0) = true
  · have hset : {z | Reach (fun w ↦ o w = true) z} = {z | (openGraph o).Reachable (0, 0) z} := by
      ext z
      simp only [Set.mem_ofPred_eq]
      exact openPath_iff_reachable Adj openGraph (fun _ _ _ ↦ openGraph_adj) o h0 z
    simp only [infCluster, hset]
  · have h0f : o (0, 0) = false := Bool.eq_false_iff.mpr h0
    have hl : {z | Reach (fun w ↦ o w = true) z} = ∅ := by
      ext z; simp [Reach, h0f]
    have hr : {z | (openGraph o).Reachable (0, 0) z} ⊆ {(0, 0)} := by
      intro z hz
      exact reachable_eq_singleton_of_closed openGraph (fun o u v h ↦ (openGraph_adj.mp h).2.1) o h0f z hz
    simp only [infCluster, hl]
    exact ⟨fun h ↦ absurd Set.finite_empty h, fun h ↦ absurd ((Set.finite_singleton (0, 0)).subset hr) h⟩

private theorem openPath_matching_iff_infStar (o : Site → Bool) :
    Set.Infinite {z | openPath matchingAdjacent (fun w ↦ o w = true) (0, 0) z} ↔
      Set.Infinite {z | (starGraph o).Reachable (0, 0) z} := by
  by_cases h0 : o (0, 0) = true
  · have hset : {z | openPath matchingAdjacent (fun w ↦ o w = true) (0, 0) z} =
        {z | (starGraph o).Reachable (0, 0) z} := by
      ext z
      simp only [Set.mem_ofPred_eq]
      exact openPath_iff_reachable matchingAdjacent starGraph (fun _ _ _ ↦ starGraph_adj) o h0 z
    rw [hset]
  · have h0f : o (0, 0) = false := Bool.eq_false_iff.mpr h0
    have hl : {z | openPath matchingAdjacent (fun w ↦ o w = true) (0, 0) z} = ∅ := by
      ext z; simp [openPath, h0f]
    have hr : {z | (starGraph o).Reachable (0, 0) z} ⊆ {(0, 0)} :=
      fun z hz ↦ reachable_eq_singleton_of_closed starGraph (fun o u v h ↦ (starGraph_adj.mp h).2.1) o h0f z hz
    rw [hl]
    exact ⟨fun h ↦ absurd Set.finite_empty h, fun h ↦ absurd ((Set.finite_singleton (0, 0)).subset hr) h⟩

theorem theta_mono : Monotone theta := by
  intro p₁ p₂ hp
  have hsub : {u : Ranks | Set.Infinite {z | Reach (fun w ↦ u w ≤ p₁) z}} ⊆
      {u : Ranks | Set.Infinite {z | Reach (fun w ↦ u w ≤ p₂) z}} := by
    intro u hu
    dsimp only [Set.mem_ofPred_eq] at hu ⊢
    have hu' : Set.Infinite {z | Reach (fun w ↦ occupiedAt p₁ u w = true) z} := by
      simpa only [occupiedAt, decide_eq_true_eq] using hu
    rw [reach_iff_infCluster_zero] at hu'
    have hinf₂ : infCluster (occupiedAt p₂ u) (0, 0) := by
      refine hu'.mono fun z hz ↦ ?_
      have hle : openGraph (occupiedAt p₁ u) ≤ openGraph (occupiedAt p₂ u) := by
        intro a b hab
        simp only [openGraph_adj, occupiedAt, decide_eq_true_eq] at hab ⊢
        exact ⟨hab.1, hab.2.1.trans hp, hab.2.2.trans hp⟩
      exact SimpleGraph.Reachable.mono hle hz
    rw [← reach_iff_infCluster_zero] at hinf₂
    simpa only [occupiedAt, decide_eq_true_eq] using hinf₂
  have hm : MeasurableSet {u : Ranks | Set.Infinite {z | Reach (fun w ↦ u w ≤ p₂) z}} := by
    have heq : {u : Ranks | Set.Infinite {z | Reach (fun w ↦ u w ≤ p₂) z}} =
        {u : Ranks | infCluster (occupiedAt p₂ u) (0, 0)} := by
      ext u
      have e : {z | Reach (fun w ↦ u w ≤ p₂) z} =
          {z | Reach (fun w ↦ occupiedAt p₂ u w = true) z} := by
        simp [occupiedAt]
      simp only [Set.mem_ofPred_eq, e, reach_iff_infCluster_zero]
    rw [heq]
    exact infCluster_measurable (0, 0) p₂
  exact measureReal_mono hsub (measure_ne_top _ _)

theorem criticalProbability_lt_imp_pos_theta {p : unitInterval} (hp : criticalProbability < p) :
    0 < theta p := by
  have hne : ∃ q ∈ {q : unitInterval | 0 < theta q}, q < p := by
    by_contra h
    push Not at h
    exact not_le_of_gt hp (le_sInf h)
  obtain ⟨q, hq_pos, hqp⟩ := hne
  exact lt_of_lt_of_le hq_pos (theta_mono hqp.le)

theorem matchingCritical_lt_imp_pos_matchingTheta {q : unitInterval} (hq : matchingCritical < q) :
    0 < matchingTheta q := by
  have hne : ∃ r ∈ {r : unitInterval | 0 < matchingTheta r}, r < q := by
    by_contra h
    push Not at h
    exact not_le_of_gt hq (le_sInf h)
  obtain ⟨r, hr_pos, hrq⟩ := hne
  exact lt_of_lt_of_le hr_pos (matchingTheta_mono hrq.le)

end GraphHelpers

section StarClusterProperties

private theorem infinite_reachable_iff_generic (G : SimpleGraph Site) (x : Site) :
    Set.Infinite {y | G.Reachable x y} ↔
      ∀ M : ℕ, ∃ y, M ≤ y.1.natAbs + y.2.natAbs ∧ G.Reachable x y := by
  constructor
  · intro hinf M
    by_contra h
    push Not at h
    have hsub : {y | G.Reachable x y} ⊆ (box M : Set Site) := by
      intro y hy
      by_contra hmem
      rw [Finset.mem_coe, mem_box] at hmem
      have hle : M ≤ y.1.natAbs + y.2.natAbs := by omega
      exact h y hle hy
    exact hinf ((box M).finite_toSet.subset hsub)
  · intro hunb hfin
    let K := hfin.toFinset.sup fun y : Site ↦ y.1.natAbs + y.2.natAbs
    obtain ⟨y, hyK, hyr⟩ := hunb (K + 1)
    have hy : y ∈ hfin.toFinset := hfin.mem_toFinset.mpr hyr
    have hle : y.1.natAbs + y.2.natAbs ≤ K :=
      Finset.le_sup (f := fun y : Site ↦ y.1.natAbs + y.2.natAbs) hy
    omega

private theorem isWalk_within_dependsOnly (G : (Site → Bool) → SimpleGraph Site)
    (hG : ∀ o o' u v, o u = o' u → o v = o' v → ((G o).Adj u v ↔ (G o').Adj u v))
    (R : Set Site) (x : Site) (l : List Site) :
    DependsOnly (x :: l).toFinset fun o ↦ IsWalk (withinGraph (G o) R).Adj x l := by
  induction l generalizing x with
  | nil => intro o o' _ _; trivial
  | cons b rest ih =>
    intro o o' heq ⟨hstep, hrest⟩
    have hx : x ∈ (x :: b :: rest).toFinset := by simp
    have hb : b ∈ (x :: b :: rest).toFinset := by simp
    refine ⟨?_, ih b o o' (fun z hz ↦ heq z (by simp only [List.mem_toFinset, List.mem_cons] at hz ⊢; exact Or.inr hz)) hrest⟩
    simp only [withinGraph_adj] at hstep ⊢
    exact ⟨(hG o o' x b (heq x hx) (heq b hb)).mp hstep.1, hstep.2⟩

theorem infWithin_measurable (G : (Site → Bool) → SimpleGraph Site)
    (hG : ∀ o o' u v, o u = o' u → o v = o' v → ((G o).Adj u v ↔ (G o').Adj u v))
    (R : Set Site) (x : Site) (p : unitInterval) :
    MeasurableSet {u : Ranks | Set.Infinite {y | (withinGraph (G (occupiedAt p u)) R).Reachable x y}} := by
  have hm_walk : ∀ l : List Site,
      MeasurableSet {u : Ranks | IsWalk (withinGraph (G (occupiedAt p u)) R).Adj x l} :=
    fun l ↦ cyl_measurable (isWalk_within_dependsOnly G hG R x l) p
  have heq : {u : Ranks | Set.Infinite {y | (withinGraph (G (occupiedAt p u)) R).Reachable x y}} =
      ⋂ M : ℕ, ⋃ y : Site, ⋃ l : List Site,
        if M ≤ y.1.natAbs + y.2.natAbs ∧ lastOf x l = y then
          {u : Ranks | IsWalk (withinGraph (G (occupiedAt p u)) R).Adj x l}
        else ∅ := by
    ext u
    simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, infinite_reachable_iff_generic]
    refine forall_congr' fun M ↦ ?_
    constructor
    · rintro ⟨y, hyM, hyr⟩
      obtain ⟨l, hl, hlast⟩ := (reachable_iff_exists_isWalk _ x y).mp hyr
      refine ⟨y, l, ?_⟩
      simp [hyM, hlast, hl]
    · rintro ⟨y, l, hyl⟩
      split_ifs at hyl with hc
      · exact ⟨y, hc.1, (reachable_iff_exists_isWalk _ x y).mpr ⟨l, hyl, hc.2⟩⟩
      · exact False.elim hyl
  rw [heq]
  refine MeasurableSet.iInter fun M ↦ MeasurableSet.iUnion fun y ↦ MeasurableSet.iUnion fun l ↦ ?_
  split_ifs
  · exact hm_walk l
  · exact MeasurableSet.empty

private theorem openGraph_local (o o' : Site → Bool) (u v : Site)
    (hu : o u = o' u) (hv : o v = o' v) :
    (openGraph o).Adj u v ↔ (openGraph o').Adj u v := by
  simp [openGraph_adj, hu, hv]

private theorem starGraph_local (o o' : Site → Bool) (u v : Site)
    (hu : o u = o' u) (hv : o v = o' v) :
    (starGraph o).Adj u v ↔ (starGraph o').Adj u v := by
  simp [starGraph_adj, hu, hv]

private theorem closedStarGraph_local (o o' : Site → Bool) (u v : Site)
    (hu : o u = o' u) (hv : o v = o' v) :
    (closedStarGraph o).Adj u v ↔ (closedStarGraph o').Adj u v := by
  simp [closedStarGraph_adj, hu, hv]

theorem infStar_measurable (x : Site) (p : unitInterval) :
    MeasurableSet {u : Ranks | infStar (occupiedAt p u) x} := by
  have heq : {u : Ranks | infStar (occupiedAt p u) x} =
      {u : Ranks | Set.Infinite {y | (withinGraph (closedStarGraph (occupiedAt p u)) Set.univ).Reachable x y}} := by
    ext u
    simp only [Set.mem_ofPred_eq, infStar]
    have e : withinGraph (closedStarGraph (occupiedAt p u)) Set.univ = closedStarGraph (occupiedAt p u) := by
      ext a b; simp
    rw [e]
  rw [heq]
  exact infWithin_measurable closedStarGraph closedStarGraph_local Set.univ x p

private theorem reach_closedStar_shift (o : Site → Bool) (t x y : Site) :
    (closedStarGraph fun z ↦ o (z + t)).Reachable x y ↔
      (closedStarGraph o).Reachable (x + t) (y + t) := by
  simp only [reachable_iff_exists_isWalk]
  have fwd : ∀ (a : Site) (l : List Site),
      IsWalk (closedStarGraph fun z ↦ o (z + t)).Adj a l →
      IsWalk (closedStarGraph o).Adj (a + t) (l.map (· + t)) ∧
        lastOf (a + t) (l.map (· + t)) = lastOf a l + t := by
    intro a l
    induction l generalizing a with
    | nil => intro _; exact ⟨trivial, rfl⟩
    | cons b rest ih =>
      rintro ⟨hab, hrest⟩
      simp only [closedStarGraph_adj] at hab
      obtain ⟨hw, hl⟩ := ih b hrest
      refine ⟨⟨?_, hw⟩, hl⟩
      simp only [closedStarGraph_adj]
      exact ⟨matchingAdj_shift.mp hab.1, hab.2⟩
  have bwd : ∀ (a : Site) (l : List Site),
      IsWalk (closedStarGraph o).Adj a l →
      IsWalk (closedStarGraph fun z ↦ o (z + t)).Adj (a - t) (l.map (· - t)) ∧
        lastOf (a - t) (l.map (· - t)) = lastOf a l - t := by
    intro a l
    induction l generalizing a with
    | nil => intro _; exact ⟨trivial, rfl⟩
    | cons b rest ih =>
      rintro ⟨hab, hrest⟩
      simp only [closedStarGraph_adj] at hab
      obtain ⟨hw, hl⟩ := ih b hrest
      refine ⟨⟨?_, hw⟩, hl⟩
      simp only [closedStarGraph_adj, sub_add_cancel]
      have hma := matchingAdj_shift (a := a - t) (b := b - t) (t := t)
      simp only [sub_add_cancel] at hma
      exact ⟨hma.mpr hab.1, hab.2⟩
  constructor
  · rintro ⟨l, hl, hlast⟩
    obtain ⟨hw, hll⟩ := fwd x l hl
    exact ⟨l.map (· + t), hw, hlast ▸ hll⟩
  · rintro ⟨l, hl, hlast⟩
    obtain ⟨hw, hll⟩ := bwd (x + t) l hl
    refine ⟨l.map (· - t), ?_, ?_⟩
    · simpa [add_sub_cancel_right] using hw
    · simpa [add_sub_cancel_right, hlast] using hll

theorem infStar_exists_ae_one (p : unitInterval) (hpos : 0 < matchingTheta (σ p)) :
    marks.real {u : Ranks | ∃ x : Site, infStar (occupiedAt p u) x} = 1 := by
  let A : Set Ranks := {u : Ranks | ∃ x : Site, infStar (occupiedAt p u) x}
  have hAm : MeasurableSet A := by
    have heq : A = ⋃ x : Site, {u : Ranks | infStar (occupiedAt p u) x} := by
      ext u; simp [A]
    rw [heq]
    exact MeasurableSet.iUnion fun x ↦ infStar_measurable x p
  have hshift : shiftMarks (1, 0) ⁻¹' A = A := by
    have inf_shift : ∀ (o : Site → Bool) (x : Site),
        infStar (fun z ↦ o (z + (1, 0))) x ↔ infStar o (x + (1, 0)) := by
      intro o x
      have himg : {y | (closedStarGraph o).Reachable (x + (1, 0)) y} =
          (· + (1, 0)) '' {y | (closedStarGraph fun z ↦ o (z + (1, 0))).Reachable x y} := by
        ext y
        simp only [Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · intro hy
          exact ⟨y - (1, 0), (reach_closedStar_shift o (1, 0) x (y - (1, 0))).mpr
            (by simpa [sub_add_cancel] using hy), sub_add_cancel y (1, 0)⟩
        · rintro ⟨z, hz, rfl⟩
          exact (reach_closedStar_shift o (1, 0) x z).mp hz
      simp only [infStar, himg]
      exact (Set.infinite_image_iff (add_left_injective (1, 0)).injOn).symm
    ext u
    simp only [A, Set.mem_preimage, Set.mem_ofPred_eq]
    have eocc : occupiedAt p (shiftMarks (1, 0) u) = fun z ↦ occupiedAt p u (z + (1, 0)) := rfl
    rw [eocc]
    constructor
    · rintro ⟨x, hx⟩; exact ⟨x + (1, 0), (inf_shift _ x).mp hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨x - (1, 0), (inf_shift _ (x - (1, 0))).mpr (by simpa [sub_add_cancel] using hx)⟩
  have h01 := marks_zero_one_of_shift (1, 0) (by simp) hAm hshift
  let refl : Ranks → Ranks := fun u z ↦ σ (u z)
  let B : Set Ranks := {v : Ranks | Set.Infinite {z | (starGraph (occupiedAt (σ p) v)).Reachable (0, 0) z}}
  have hBm : MeasurableSet B := by
    have heq : B = {v : Ranks | Set.Infinite {z | (withinGraph (starGraph (occupiedAt (σ p) v)) Set.univ).Reachable (0, 0) z}} := by
      ext v
      simp only [B, Set.mem_ofPred_eq]
      have e : withinGraph (starGraph (occupiedAt (σ p) v)) Set.univ = starGraph (occupiedAt (σ p) v) := by
        ext a b; simp
      rw [e]
    rw [heq]
    exact infWithin_measurable starGraph starGraph_local Set.univ (0, 0) (σ p)
  have hB_mass : marks.real B = matchingTheta (σ p) := by
    have heqB : B = graphPercolates matchingAdjacent (0, 0) (σ p) := by
      ext v
      simp only [B, graphPercolates, Set.mem_ofPred_eq, ← openPath_matching_iff_infStar (occupiedAt (σ p) v),
        occupiedAt, decide_eq_true_eq]
    rw [heqB]
    rfl
  have hpre : marks (refl ⁻¹' B) = marks B :=
    reflect_preserving.measure_preimage hBm.nullMeasurableSet
  have hN := tie_all_null p
  have hzero_mass : marks {u : Ranks | infStar (occupiedAt p u) (0, 0)} = marks (refl ⁻¹' B) := by
    have hag : ∀ u : Ranks, u ∉ {u : Ranks | ∃ z : Site, u z = p} →
        ∀ z : Site, (!(occupiedAt p u z)) = occupiedAt (σ p) (refl u) z := by
      intro u hu z
      simp only [Set.mem_ofPred_eq, not_exists] at hu
      have hne : u z ≠ p := hu z
      by_cases h : u z ≤ p
      · have hnot : ¬ p ≤ u z := fun h' ↦ hne (le_antisymm h h')
        simp [occupiedAt, refl, unitInterval.symm_le_symm, h, hnot]
      · have hlt : p ≤ u z := le_of_lt (not_le.1 h)
        simp [occupiedAt, refl, unitInterval.symm_le_symm, h, hlt]
    refine measure_congr (ae_eq_set.2 ⟨measure_mono_null ?_ hN, measure_mono_null ?_ hN⟩)
    · rintro u ⟨h1, h2⟩
      by_contra hu
      have heq : (fun z ↦ !(occupiedAt p u z)) = occupiedAt (σ p) (refl u) :=
        funext fun z ↦ hag u hu z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, B, infStar, closedStarGraph] at h1 h2
      exact h2 (heq ▸ h1)
    · rintro u ⟨h1, h2⟩
      by_contra hu
      have heq : (fun z ↦ !(occupiedAt p u z)) = occupiedAt (σ p) (refl u) :=
        funext fun z ↦ hag u hu z
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, B, infStar, closedStarGraph] at h1 h2
      exact h2 (heq ▸ h1)
  have hzero_real : marks.real {u : Ranks | infStar (occupiedAt p u) (0, 0)} = matchingTheta (σ p) := by
    rw [measureReal_def, hzero_mass, hpre, ← measureReal_def, hB_mass]
  have hsub : {u : Ranks | infStar (occupiedAt p u) (0, 0)} ⊆ A := fun u hu ↦ ⟨(0, 0), hu⟩
  have hposA : 0 < marks.real A :=
    lt_of_lt_of_le (hzero_real ▸ hpos) (measureReal_mono hsub (measure_ne_top _ _))
  rcases h01 with h0 | h1
  · exact absurd h0 (ne_of_gt hposA)
  · exact h1

theorem infCluster_exists_ae_one (p : unitInterval) (hpos : 0 < theta p) :
    marks.real {u : Ranks | ∃ x : Site, infCluster (occupiedAt p u) x} = 1 := by
  have heq : {u : Ranks | ∃ x : Site, infCluster (occupiedAt p u) x} =
      {u : Ranks | atLeastKInf 1 (occupiedAt p u)} := by
    ext u
    simp only [Set.mem_ofPred_eq, atLeastKInf]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨fun _ ↦ x, fun _ ↦ hx, fun i j hij ↦ absurd (Fin.ext (by omega)) hij⟩
    · rintro ⟨f, hf, _⟩
      exact ⟨f 0, hf 0⟩
  have hsub : {u : Ranks | infCluster (occupiedAt p u) (0, 0)} ⊆
      {u : Ranks | atLeastKInf 1 (occupiedAt p u)} := by
    rw [← heq]
    exact fun u hu ↦ ⟨(0, 0), hu⟩
  have hzero : marks.real {u : Ranks | infCluster (occupiedAt p u) (0, 0)} = theta p := by
    congr 1
    ext u
    simp only [Set.mem_ofPred_eq, ← reach_iff_infCluster_zero (occupiedAt p u),
      occupiedAt, decide_eq_true_eq]
  have hpos1 : 0 < marks.real {u : Ranks | atLeastKInf 1 (occupiedAt p u)} :=
    lt_of_lt_of_le (hzero ▸ hpos) (measureReal_mono hsub (measure_ne_top _ _))
  rcases atLeastKInf_zero_one 1 p with h0 | h1
  · exact absurd h0 (ne_of_gt hpos1)
  · rw [heq]; exact h1

end StarClusterProperties

section BoundaryArms

/-- Top `S`-boundary of `box N`: `[-N, N] × {N + 1}`. -/
def topS (N : ℕ) : Finset Site :=
  (Finset.Icc (-(N : ℤ)) N).image fun x ↦ (x, (N : ℤ) + 1)

def leftS (N : ℕ) : Finset Site := (topS N).image rot90Site
def botS (N : ℕ) : Finset Site := (leftS N).image rot90Site
def rightS (N : ℕ) : Finset Site := (botS N).image rot90Site

/-- Top `S*`-boundary of `box N`: `[-N, N + 1] × {N + 1}`, whose 90-degree rotations partition `box (N + 1) \ box N`. -/
def topC (N : ℕ) : Finset Site :=
  (Finset.Icc (-(N : ℤ)) (N + 1)).image fun x ↦ (x, (N : ℤ) + 1)

def leftC (N : ℕ) : Finset Site := (topC N).image rot90Site
def botC (N : ℕ) : Finset Site := (leftC N).image rot90Site
def rightC (N : ℕ) : Finset Site := (botC N).image rot90Site

theorem mem_topS {N : ℕ} {z : Site} :
    z ∈ topS N ↔ -(N : ℤ) ≤ z.1 ∧ z.1 ≤ N ∧ z.2 = (N : ℤ) + 1 := by
  simp only [topS, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2, rfl⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨z.1, ⟨h1, h2⟩, Prod.ext rfl h3.symm⟩

private theorem mem_image_rot90 {B : Finset Site} {z : Site} :
    z ∈ B.image rot90Site ↔ (z.2, -z.1) ∈ B := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa [rot90Site] using hw
  · intro hz
    exact ⟨(z.2, -z.1), hz, by simp [rot90Site]⟩

theorem mem_leftS {N : ℕ} {z : Site} :
    z ∈ leftS N ↔ z.1 = -(N : ℤ) - 1 ∧ -(N : ℤ) ≤ z.2 ∧ z.2 ≤ N := by
  simp only [leftS, mem_image_rot90, mem_topS]
  omega

theorem mem_botS {N : ℕ} {z : Site} :
    z ∈ botS N ↔ -(N : ℤ) ≤ z.1 ∧ z.1 ≤ N ∧ z.2 = -(N : ℤ) - 1 := by
  simp only [botS, mem_image_rot90, mem_leftS]
  omega

theorem mem_rightS {N : ℕ} {z : Site} :
    z ∈ rightS N ↔ z.1 = (N : ℤ) + 1 ∧ -(N : ℤ) ≤ z.2 ∧ z.2 ≤ N := by
  simp only [rightS, mem_image_rot90, mem_botS]
  omega

theorem mem_topC {N : ℕ} {z : Site} :
    z ∈ topC N ↔ -(N : ℤ) ≤ z.1 ∧ z.1 ≤ (N : ℤ) + 1 ∧ z.2 = (N : ℤ) + 1 := by
  simp only [topC, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2, rfl⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨z.1, ⟨h1, h2⟩, Prod.ext rfl h3.symm⟩

theorem mem_leftC {N : ℕ} {z : Site} :
    z ∈ leftC N ↔ z.1 = -(N : ℤ) - 1 ∧ -(N : ℤ) ≤ z.2 ∧ z.2 ≤ (N : ℤ) + 1 := by
  simp only [leftC, mem_image_rot90, mem_topC]
  omega

theorem mem_botC {N : ℕ} {z : Site} :
    z ∈ botC N ↔ -(N : ℤ) - 1 ≤ z.1 ∧ z.1 ≤ N ∧ z.2 = -(N : ℤ) - 1 := by
  simp only [botC, mem_image_rot90, mem_leftC]
  omega

theorem mem_rightC {N : ℕ} {z : Site} :
    z ∈ rightC N ↔ z.1 = (N : ℤ) + 1 ∧ -(N : ℤ) - 1 ≤ z.2 ∧ z.2 ≤ N := by
  simp only [rightC, mem_image_rot90, mem_botC]
  omega

private theorem rot90Site_mem_box {r : ℕ} {z : Site} :
    rot90Site z ∈ box r ↔ z ∈ box r := by
  simp only [mem_box, rot90Site]
  omega

private theorem topS_subset_annulus {N : ℕ} :
    topS N ⊆ box (N + 1) \ box N := by
  intro z hz
  rw [mem_topS] at hz
  simp only [Finset.mem_sdiff, mem_box]
  omega

private theorem topC_subset_annulus {N : ℕ} :
    topC N ⊆ box (N + 1) \ box N := by
  intro z hz
  rw [mem_topC] at hz
  simp only [Finset.mem_sdiff, mem_box]
  omega

private theorem image_rot90_subset_annulus {N : ℕ} {B : Finset Site}
    (hB : B ⊆ box (N + 1) \ box N) :
    B.image rot90Site ⊆ box (N + 1) \ box N := by
  intro z hz
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
  have h := hB hw
  simp only [Finset.mem_sdiff, rot90Site_mem_box] at h ⊢
  exact h

private theorem adj_exit_mem_sides {N : ℕ} {a b : Site}
    (ha : a ∈ box N) (hb : b ∉ box N) (hadj : Adj a b) :
    b ∈ topS N ∪ leftS N ∪ botS N ∪ rightS N := by
  rw [mem_box] at ha
  simp only [mem_box, not_and_or, not_le] at hb
  rw [← mem_neighbors_iff_adj] at hadj
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton] at hadj
  simp only [Finset.mem_union, mem_topS, mem_leftS, mem_botS, mem_rightS]
  rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hb with hb | hb | hb | hb <;> omega

private theorem matching_exit_mem_sides {N : ℕ} {a b : Site}
    (ha : a ∈ box N) (hb : b ∉ box N) (hadj : matchingAdjacent a b) :
    b ∈ topC N ∪ leftC N ∪ botC N ∪ rightC N := by
  rw [mem_box] at ha
  simp only [mem_box, not_and_or, not_le] at hb
  simp only [matchingAdjacent] at hadj
  simp only [Finset.mem_union, mem_topC, mem_leftC, mem_botC, mem_rightC]
  rcases hb with hb | hb | hb | hb <;> omega

/-- Infinite arm event from finite seed set `B` remaining in `(box N)ᶜ`. -/
def armInf (G : (Site → Bool) → SimpleGraph Site) (N : ℕ) (B : Finset Site) (o : Site → Bool) : Prop :=
  ∃ w ∈ B, Set.Infinite {y | (withinGraph (G o) (↑(box N) : Set Site)ᶜ).Reachable w y}

/-- Finite-horizon arm event from `B` to `box M \ box (M - 1)` within `box M \ box N`. -/
def armFin (G : (Site → Bool) → SimpleGraph Site) (N : ℕ) (B : Finset Site) (M : ℕ)
    (o : Site → Bool) : Prop :=
  ∃ w ∈ B, ∃ y ∈ box M \ box (M - 1), (withinGraph (G o) ↑(box M \ box N)).Reachable w y

private theorem armInf_measurable (G : (Site → Bool) → SimpleGraph Site)
    (hG : ∀ o o' u v, o u = o' u → o v = o' v → ((G o).Adj u v ↔ (G o').Adj u v))
    (N : ℕ) (B : Finset Site) (p : unitInterval) :
    MeasurableSet {u : Ranks | armInf G N B (occupiedAt p u)} := by
  have heq : {u : Ranks | armInf G N B (occupiedAt p u)} =
      ⋃ w ∈ B, {u : Ranks | Set.Infinite {y | (withinGraph (G (occupiedAt p u)) (↑(box N) : Set Site)ᶜ).Reachable w y}} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, armInf, exists_prop]
  rw [heq]
  exact Finset.measurableSet_biUnion B fun w _ ↦
    infWithin_measurable G hG (↑(box N) : Set Site)ᶜ w p

private theorem armFin_dependsOnly (G : (Site → Bool) → SimpleGraph Site)
    (hG : ∀ o o' u v, o u = o' u → o v = o' v → ((G o).Adj u v ↔ (G o').Adj u v))
    (N : ℕ) (B : Finset Site) (M : ℕ) :
    DependsOnly (box M) (armFin G N B M) := by
  intro o o' heq ⟨w, hw, y, hy, ⟨π⟩⟩
  refine ⟨w, hw, y, hy, ?_⟩
  have hin : ∀ a b, (withinGraph (G o) ↑(box M \ box N)).Adj a b →
      (withinGraph (G o') ↑(box M \ box N)).Adj a b := by
    intro a b hab
    simp only [withinGraph_adj, Finset.mem_coe, Finset.mem_sdiff] at hab ⊢
    exact ⟨(hG o o' a b (heq a hab.2.1.1) (heq b hab.2.2.1)).mp hab.1, hab.2⟩
  exact ⟨π.mapLe hin⟩

private theorem walk_exit_annulus {G : SimpleGraph Site}
    (hG : ∀ {a b}, G.Adj a b → matchingAdjacent a b)
    {N M : ℕ} (hNM : N + 2 ≤ M) {R : Set Site} (hR : R ⊆ (↑(box N) : Set Site)ᶜ)
    {w y : Site} (hw : w ∈ box (N + 1)) (hy : y ∉ box (M - 1))
    (hr : (withinGraph G R).Reachable w y) :
    ∃ b ∈ box M \ box (M - 1), (withinGraph G ↑(box M \ box N)).Reachable w b := by
  obtain ⟨π⟩ := hr
  have hwM : w ∈ (↑(box (M - 1)) : Set Site) :=
    box_mono (by omega : N + 1 ≤ M - 1) hw
  have hyx : ∃ x ∈ π.support, x ∉ (↑(box (M - 1)) : Set Site) :=
    ⟨y, π.end_mem_support, hy⟩
  obtain ⟨a, b, ha, hb, hab, _, hrwa⟩ :=
    exists_adj_reachable_withinGraph_of_walk (withinGraph G R) π hwM hyx
  have hadj : G.Adj a b := (withinGraph_adj.mp hab).1
  have hm : matchingAdjacent a b := hG hadj
  have haM1 : a ∈ box (M - 1) := ha
  have hbM1 : b ∉ box (M - 1) := hb
  have hbM : b ∈ box M := by
    rw [mem_box] at haM1 ⊢
    simp only [matchingAdjacent] at hm
    omega
  have hbN : b ∉ box N := fun hbn ↦ hbM1 (box_mono (by omega : N ≤ M - 1) hbn)
  have hb_mem : b ∈ box M \ box (M - 1) := Finset.mem_sdiff.mpr ⟨hbM, hbM1⟩
  have hsub : (R ∩ ↑(box (M - 1))) ⊆ ↑(box M \ box N) := by
    intro z hz
    simp only [Finset.mem_coe, Finset.mem_sdiff]
    exact ⟨box_mono (by omega : M - 1 ≤ M) hz.2, hR hz.1⟩
  have hr1 : (withinGraph G ↑(box M \ box N)).Reachable w a := by
    rw [withinGraph_withinGraph] at hrwa
    exact SimpleGraph.Reachable.mono (withinGraph_mono G hsub) hrwa
  have hr2 : (withinGraph G ↑(box M \ box N)).Adj a b := by
    refine ⟨hadj, Finset.mem_sdiff.mpr ⟨box_mono (by omega : M - 1 ≤ M) haM1, hR (withinGraph_adj.mp hab).2.1⟩,
      Finset.mem_sdiff.mpr ⟨hbM, hbN⟩⟩
  exact ⟨b, hb_mem, hr1.trans (SimpleGraph.Adj.reachable hr2)⟩

private theorem armInf_iff_forall_armFin {G : (Site → Bool) → SimpleGraph Site}
    (hG : ∀ o a b, (G o).Adj a b → matchingAdjacent a b)
    {N : ℕ} {B : Finset Site} (hB : B ⊆ box (N + 1)) (o : Site → Bool) :
    armInf G N B o ↔ ∀ k : ℕ, armFin G N B (k + N + 2) o := by
  constructor
  · rintro ⟨w, hwB, hinf⟩ k
    have hfin : (box (k + N + 2 - 1) : Set Site).Finite := Finset.finite_toSet _
    obtain ⟨y, hyr, hy_out⟩ := (hinf.sdiff hfin).nonempty
    obtain ⟨b, hb_mem, hrb⟩ := walk_exit_annulus (G := G o) (hG o _ _) (by omega)
      Subset.rfl (hB hwB) hy_out hyr
    exact ⟨w, hwB, b, hb_mem, hrb⟩
  · intro hall
    by_contra hnot
    simp only [armInf, not_exists, not_and] at hnot
    classical
    let U : Finset Site := B.biUnion fun w ↦
      if h : w ∈ B then (Set.not_infinite.mp (hnot w h)).toFinset else ∅
    let K : ℕ := U.sup fun z : Site ↦ z.1.natAbs + z.2.natAbs
    obtain ⟨w, hwB, y, hy_ann, hry⟩ := hall K
    have hy_reach : (withinGraph (G o) (↑(box N) : Set Site)ᶜ).Reachable w y := by
      have hsub : (↑(box (K + N + 2) \ box N) : Set Site) ⊆ (↑(box N) : Set Site)ᶜ :=
        fun z hz ↦ (Finset.mem_sdiff.mp hz).2
      exact SimpleGraph.Reachable.mono (withinGraph_mono _ hsub) hry
    have hyU : y ∈ U := by
      rw [Finset.mem_biUnion]
      refine ⟨w, hwB, ?_⟩
      simp only [hwB, ↓reduceDIte, Set.Finite.mem_toFinset]
      exact hy_reach
    have hle : y.1.natAbs + y.2.natAbs ≤ K :=
      Finset.le_sup (f := fun z : Site ↦ z.1.natAbs + z.2.natAbs) hyU
    simp only [Finset.mem_sdiff, mem_box] at hy_ann
    omega

private theorem armFin_antitone {G : (Site → Bool) → SimpleGraph Site}
    (hG : ∀ o a b, (G o).Adj a b → matchingAdjacent a b)
    {N : ℕ} {B : Finset Site} (hB : B ⊆ box (N + 1)) (o : Site → Bool) :
    Antitone (fun k : ℕ ↦ armFin G N B (k + N + 2) o) := by
  intro k₁ k₂ hk ⟨w, hwB, y, hy_ann, hry⟩
  have hsub : (↑(box (k₂ + N + 2) \ box N) : Set Site) ⊆ (↑(box N) : Set Site)ᶜ :=
    fun z hz ↦ (Finset.mem_sdiff.mp hz).2
  have hy_out : y ∉ box (k₁ + N + 2 - 1) := by
    simp only [Finset.mem_sdiff] at hy_ann
    intro hy1
    exact hy_ann.2 (box_mono (by omega : k₁ + N + 2 - 1 ≤ k₂ + N + 2 - 1) hy1)
  obtain ⟨b, hb_mem, hrb⟩ := walk_exit_annulus (G := G o) (hG o _ _) (by omega) hsub (hB hwB) hy_out hry
  exact ⟨w, hwB, b, hb_mem, hrb⟩

private theorem arm_rot90_eq (G : (Site → Bool) → SimpleGraph Site)
    (hG : ∀ o o' u v, o u = o' u → o v = o' v → ((G o).Adj u v ↔ (G o').Adj u v))
    (hrot : ∀ o u v, (G fun z ↦ o (rot90Site z)).Adj u v ↔ (G o).Adj (rot90Site u) (rot90Site v))
    (N : ℕ) (B : Finset Site) (p : unitInterval) :
    (marks.real {u : Ranks | armInf G N (B.image rot90Site) (occupiedAt p u)} =
      marks.real {u : Ranks | armInf G N B (occupiedAt p u)}) ∧
    ∀ M : ℕ,
      marks.real {u : Ranks | armFin G N (B.image rot90Site) M (occupiedAt p u)} =
        marks.real {u : Ranks | armFin G N B M (occupiedAt p u)} := by
  let rotInv : Site → Site := fun z ↦ (z.2, -z.1)
  have hinvL : ∀ z, rotInv (rot90Site z) = z := fun z ↦ by simp [rotInv, rot90Site]
  have hinvR : ∀ z, rot90Site (rotInv z) = z := fun z ↦ by simp [rotInv, rot90Site]
  have reach_rot90 : ∀ (R : Set Site) (hR : ∀ z, rot90Site z ∈ R ↔ z ∈ R)
      (o : Site → Bool) (x y : Site),
      (withinGraph (G fun z ↦ o (rot90Site z)) R).Reachable x y ↔
        (withinGraph (G o) R).Reachable (rot90Site x) (rot90Site y) := by
    intro R hR o x y
    simp only [reachable_iff_exists_isWalk]
    have fwd : ∀ (a : Site) (l : List Site),
        IsWalk (withinGraph (G fun z ↦ o (rot90Site z)) R).Adj a l →
        IsWalk (withinGraph (G o) R).Adj (rot90Site a) (l.map rot90Site) ∧
          lastOf (rot90Site a) (l.map rot90Site) = rot90Site (lastOf a l) := by
      intro a l
      induction l generalizing a with
      | nil => intro _; exact ⟨trivial, rfl⟩
      | cons b rest ih =>
        rintro ⟨hab, hrest⟩
        simp only [withinGraph_adj] at hab
        obtain ⟨hw, hl⟩ := ih b hrest
        refine ⟨⟨⟨(hrot o a b).mp hab.1, (hR a).mpr hab.2.1, (hR b).mpr hab.2.2⟩, hw⟩, hl⟩
    have bwd : ∀ (a : Site) (l : List Site),
        IsWalk (withinGraph (G o) R).Adj a l →
        IsWalk (withinGraph (G fun z ↦ o (rot90Site z)) R).Adj (rotInv a) (l.map rotInv) ∧
          lastOf (rotInv a) (l.map rotInv) = rotInv (lastOf a l) := by
      intro a l
      induction l generalizing a with
      | nil => intro _; exact ⟨trivial, rfl⟩
      | cons b rest ih =>
        rintro ⟨hab, hrest⟩
        simp only [withinGraph_adj] at hab
        obtain ⟨hw, hl⟩ := ih b hrest
        refine ⟨⟨?_, hw⟩, hl⟩
        simp only [withinGraph_adj]
        refine ⟨(hrot o (rotInv a) (rotInv b)).mpr ?_, (hR _).mp ?_, (hR _).mp ?_⟩
        · simpa [hinvR] using hab.1
        · simpa [hinvR] using hab.2.1
        · simpa [hinvR] using hab.2.2
    constructor
    · rintro ⟨l, hl, hlast⟩
      obtain ⟨hw, hll⟩ := fwd x l hl
      exact ⟨l.map rot90Site, hw, hlast ▸ hll⟩
    · rintro ⟨l, hl, hlast⟩
      obtain ⟨hw, hll⟩ := bwd (rot90Site x) l hl
      refine ⟨l.map rotInv, ?_, ?_⟩
      · simpa [hinvL] using hw
      · simpa [hinvL, hlast] using hll
  have hR_compl : ∀ z, rot90Site z ∈ (↑(box N) : Set Site)ᶜ ↔ z ∈ (↑(box N) : Set Site)ᶜ := by
    intro z; simp [rot90Site_mem_box]
  have hInf_eq : {u : Ranks | armInf G N (B.image rot90Site) (occupiedAt p u)} =
      rot90Marks ⁻¹' {u : Ranks | armInf G N B (occupiedAt p u)} := by
    ext u
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, armInf, Finset.mem_image]
    have eocc : occupiedAt p (rot90Marks u) = fun z ↦ occupiedAt p u (rot90Site z) := rfl
    rw [eocc]
    constructor
    · rintro ⟨w', ⟨w, hw, rfl⟩, hinf⟩
      refine ⟨w, hw, ?_⟩
      have himg : {y | (withinGraph (G (occupiedAt p u)) (↑(box N) : Set Site)ᶜ).Reachable (rot90Site w) y} =
          rot90Site '' {y | (withinGraph (G fun z ↦ occupiedAt p u (rot90Site z))
            (↑(box N) : Set Site)ᶜ).Reachable w y} := by
        ext y
        simp only [Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · intro hy
          exact ⟨rotInv y, (reach_rot90 _ hR_compl (occupiedAt p u) w (rotInv y)).mpr
            (by simpa [hinvR] using hy), hinvR y⟩
        · rintro ⟨z, hz, rfl⟩
          exact (reach_rot90 _ hR_compl (occupiedAt p u) w z).mp hz
      rw [himg] at hinf
      exact (Set.infinite_image_iff rot90Site_inj.injOn).mp hinf
    · rintro ⟨w, hw, hinf⟩
      refine ⟨rot90Site w, ⟨w, hw, rfl⟩, ?_⟩
      have himg : {y | (withinGraph (G (occupiedAt p u)) (↑(box N) : Set Site)ᶜ).Reachable (rot90Site w) y} =
          rot90Site '' {y | (withinGraph (G fun z ↦ occupiedAt p u (rot90Site z))
            (↑(box N) : Set Site)ᶜ).Reachable w y} := by
        ext y
        simp only [Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · intro hy
          exact ⟨rotInv y, (reach_rot90 _ hR_compl (occupiedAt p u) w (rotInv y)).mpr
            (by simpa [hinvR] using hy), hinvR y⟩
        · rintro ⟨z, hz, rfl⟩
          exact (reach_rot90 _ hR_compl (occupiedAt p u) w z).mp hz
      rw [himg]
      exact (Set.infinite_image_iff rot90Site_inj.injOn).mpr hinf
  refine ⟨?_, fun M ↦ ?_⟩
  · rw [hInf_eq, measureReal_def,
      rot90Marks_preserving.measure_preimage (armInf_measurable G hG N B p).nullMeasurableSet]
    rfl
  · have hR_ann : ∀ z, rot90Site z ∈ (↑(box M \ box N) : Set Site) ↔ z ∈ (↑(box M \ box N) : Set Site) := by
      intro z; simp [rot90Site_mem_box]
    have hFin_eq : {u : Ranks | armFin G N (B.image rot90Site) M (occupiedAt p u)} =
        rot90Marks ⁻¹' {u : Ranks | armFin G N B M (occupiedAt p u)} := by
      ext u
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, armFin, Finset.mem_image]
      have eocc : occupiedAt p (rot90Marks u) = fun z ↦ occupiedAt p u (rot90Site z) := rfl
      rw [eocc]
      constructor
      · rintro ⟨w', ⟨w, hw, rfl⟩, y, hy, hry⟩
        refine ⟨w, hw, rotInv y, ?_, ?_⟩
        · simp only [Finset.mem_sdiff] at hy ⊢
          refine ⟨?_, ?_⟩
          · rw [← rot90Site_mem_box, hinvR]; exact hy.1
          · rw [← rot90Site_mem_box, hinvR]; exact hy.2
        · exact (reach_rot90 _ hR_ann (occupiedAt p u) w (rotInv y)).mpr (by simpa [hinvR] using hry)
      · rintro ⟨w, hw, y, hy, hry⟩
        refine ⟨rot90Site w, ⟨w, hw, rfl⟩, rot90Site y, ?_, ?_⟩
        · simpa [rot90Site_mem_box] using hy
        · exact (reach_rot90 _ hR_ann (occupiedAt p u) w y).mp hry
    rw [hFin_eq, measureReal_def,
      rot90Marks_preserving.measure_preimage
        (cyl_measurable (armFin_dependsOnly G hG N B M) p).nullMeasurableSet]
    rfl

private theorem open_union_covers_inf {N : ℕ} {o : Site → Bool}
    (hx : ∃ x ∈ box N, infCluster o x) :
    armInf openGraph N (topS N) o ∨ armInf openGraph N (leftS N) o ∨
      armInf openGraph N (botS N) o ∨ armInf openGraph N (rightS N) o := by
  obtain ⟨x, hxN, hinf⟩ := hx
  let B : Finset Site := topS N ∪ leftS N ∪ botS N ∪ rightS N
  have hdiff : Set.Infinite {y | y ∉ box N ∧ (openGraph o).Reachable x y} := by
    have heq : {y | y ∉ box N ∧ (openGraph o).Reachable x y} =
        {y | (openGraph o).Reachable x y} \ (box N : Set Site) := by
      ext y; simp [and_comm]
    rw [heq]
    exact hinf.sdiff (Finset.finite_toSet _)
  have hsub : {y | y ∉ box N ∧ (openGraph o).Reachable x y} ⊆
      ⋃ w ∈ B, {y | (withinGraph (openGraph o) (↑(box N) : Set Site)ᶜ).Reachable w y} := by
    rintro y ⟨hyN, hyr⟩
    obtain ⟨π⟩ := hyr
    have hprev := exists_adj_reachable_withinGraph_of_walk (openGraph o) π.reverse
      (show y ∈ (↑(box N) : Set Site)ᶜ from hyN)
      ⟨x, π.reverse.end_mem_support, fun hxn ↦ hxn hxN⟩
    obtain ⟨w, b, hw, hb, hwb, _, hrw⟩ := hprev
    have hbn : b ∈ box N := by simpa using hb
    have hadj : Adj b w := site_adj_symm (openGraph_adj.mp hwb).1
    refine Set.mem_iUnion₂.mpr ⟨w, adj_exit_mem_sides hbn hw hadj, hrw.symm⟩
  have hBinf : ∃ w ∈ B, Set.Infinite {y | (withinGraph (openGraph o) (↑(box N) : Set Site)ᶜ).Reachable w y} := by
    by_contra h
    push Not at h
    exact hdiff ((Set.Finite.biUnion (Finset.finite_toSet B) fun w hw ↦ h w hw).subset hsub)
  obtain ⟨w, hwB, hw_inf⟩ := hBinf
  simp only [B, Finset.mem_union] at hwB
  rcases hwB with ((hw | hw) | hw) | hw
  · exact Or.inl ⟨w, hw, hw_inf⟩
  · exact Or.inr (Or.inl ⟨w, hw, hw_inf⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨w, hw, hw_inf⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨w, hw, hw_inf⟩))

private theorem closed_union_covers_inf {N : ℕ} {o : Site → Bool}
    (hx : ∃ x ∈ box N, infStar o x) :
    armInf closedStarGraph N (topC N) o ∨ armInf closedStarGraph N (leftC N) o ∨
      armInf closedStarGraph N (botC N) o ∨ armInf closedStarGraph N (rightC N) o := by
  obtain ⟨x, hxN, hinf⟩ := hx
  let B : Finset Site := topC N ∪ leftC N ∪ botC N ∪ rightC N
  have hdiff : Set.Infinite {y | y ∉ box N ∧ (closedStarGraph o).Reachable x y} := by
    have heq : {y | y ∉ box N ∧ (closedStarGraph o).Reachable x y} =
        {y | (closedStarGraph o).Reachable x y} \ (box N : Set Site) := by
      ext y; simp [and_comm]
    rw [heq]
    exact hinf.sdiff (Finset.finite_toSet _)
  have hsub : {y | y ∉ box N ∧ (closedStarGraph o).Reachable x y} ⊆
      ⋃ w ∈ B, {y | (withinGraph (closedStarGraph o) (↑(box N) : Set Site)ᶜ).Reachable w y} := by
    rintro y ⟨hyN, hyr⟩
    obtain ⟨π⟩ := hyr
    have hprev := exists_adj_reachable_withinGraph_of_walk (closedStarGraph o) π.reverse
      (show y ∈ (↑(box N) : Set Site)ᶜ from hyN)
      ⟨x, π.reverse.end_mem_support, fun hxn ↦ hxn hxN⟩
    obtain ⟨w, b, hw, hb, hwb, _, hrw⟩ := hprev
    have hbn : b ∈ box N := by simpa using hb
    have hadj : matchingAdjacent b w := matchingAdj_symm (closedStarGraph_adj.mp hwb).1
    refine Set.mem_iUnion₂.mpr ⟨w, matching_exit_mem_sides hbn hw hadj, hrw.symm⟩
  have hBinf : ∃ w ∈ B, Set.Infinite {y | (withinGraph (closedStarGraph o) (↑(box N) : Set Site)ᶜ).Reachable w y} := by
    by_contra h
    push Not at h
    exact hdiff ((Set.Finite.biUnion (Finset.finite_toSet B) fun w hw ↦ h w hw).subset hsub)
  obtain ⟨w, hwB, hw_inf⟩ := hBinf
  simp only [B, Finset.mem_union] at hwB
  rcases hwB with ((hw | hw) | hw) | hw
  · exact Or.inl ⟨w, hw, hw_inf⟩
  · exact Or.inr (Or.inl ⟨w, hw, hw_inf⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨w, hw, hw_inf⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨w, hw, hw_inf⟩))

private theorem harris_four_increasing (F : Finset Site) (P₀ P₁ P₂ P₃ : (Site → Bool) → Prop)
    (hD₀ : DependsOnly F P₀) (hD₁ : DependsOnly F P₁)
    (hD₂ : DependsOnly F P₂) (hD₃ : DependsOnly F P₃)
    (hI₀ : Increasing P₀) (hI₁ : Increasing P₁)
    (hI₂ : Increasing P₂) (hI₃ : Increasing P₃)
    (p : unitInterval) :
    marks.real {u | P₀ (occupiedAt p u)} * marks.real {u | P₁ (occupiedAt p u)} *
        (marks.real {u | P₂ (occupiedAt p u)} * marks.real {u | P₃ (occupiedAt p u)}) ≤
      marks.real {u | P₀ (occupiedAt p u) ∧ P₁ (occupiedAt p u) ∧
        P₂ (occupiedAt p u) ∧ P₃ (occupiedAt p u)} := by
  have hD₀₁ : DependsOnly F fun o ↦ P₀ o ∧ P₁ o :=
    fun o o' h ⟨h0, h1⟩ ↦ ⟨hD₀ o o' h h0, hD₁ o o' h h1⟩
  have hI₀₁ : Increasing fun o ↦ P₀ o ∧ P₁ o :=
    fun o o' h ⟨h0, h1⟩ ↦ ⟨hI₀ o o' h h0, hI₁ o o' h h1⟩
  have hD₂₃ : DependsOnly F fun o ↦ P₂ o ∧ P₃ o :=
    fun o o' h ⟨h2, h3⟩ ↦ ⟨hD₂ o o' h h2, hD₃ o o' h h3⟩
  have hI₂₃ : Increasing fun o ↦ P₂ o ∧ P₃ o :=
    fun o o' h ⟨h2, h3⟩ ↦ ⟨hI₂ o o' h h2, hI₃ o o' h h3⟩
  have h01 := harris F P₀ P₁ hD₀ hD₁ hI₀ hI₁ p
  have h23 := harris F P₂ P₃ hD₂ hD₃ hI₂ hI₃ p
  have h_all := harris F (fun o ↦ P₀ o ∧ P₁ o) (fun o ↦ P₂ o ∧ P₃ o) hD₀₁ hD₂₃ hI₀₁ hI₂₃ p
  have hset : {u : Ranks | (P₀ (occupiedAt p u) ∧ P₁ (occupiedAt p u)) ∧
        P₂ (occupiedAt p u) ∧ P₃ (occupiedAt p u)} =
      {u : Ranks | P₀ (occupiedAt p u) ∧ P₁ (occupiedAt p u) ∧
        P₂ (occupiedAt p u) ∧ P₃ (occupiedAt p u)} := by
    ext u; simp [and_assoc]
  rw [hset] at h_all
  calc marks.real {u | P₀ (occupiedAt p u)} * marks.real {u | P₁ (occupiedAt p u)} *
        (marks.real {u | P₂ (occupiedAt p u)} * marks.real {u | P₃ (occupiedAt p u)})
      ≤ marks.real {u | P₀ (occupiedAt p u) ∧ P₁ (occupiedAt p u)} *
          marks.real {u | P₂ (occupiedAt p u) ∧ P₃ (occupiedAt p u)} :=
        mul_le_mul h01 h23 (mul_nonneg measureReal_nonneg measureReal_nonneg) measureReal_nonneg
    _ ≤ marks.real {u | P₀ (occupiedAt p u) ∧ P₁ (occupiedAt p u) ∧
          P₂ (occupiedAt p u) ∧ P₃ (occupiedAt p u)} := h_all

private theorem harris_four_decreasing (F : Finset Site) (P₀ P₁ P₂ P₃ : (Site → Bool) → Prop)
    (hD₀ : DependsOnly F P₀) (hD₁ : DependsOnly F P₁)
    (hD₂ : DependsOnly F P₂) (hD₃ : DependsOnly F P₃)
    (hDec₀ : ∀ o o', (∀ z, o z = true → o' z = true) → P₀ o' → P₀ o)
    (hDec₁ : ∀ o o', (∀ z, o z = true → o' z = true) → P₁ o' → P₁ o)
    (hDec₂ : ∀ o o', (∀ z, o z = true → o' z = true) → P₂ o' → P₂ o)
    (hDec₃ : ∀ o o', (∀ z, o z = true → o' z = true) → P₃ o' → P₃ o)
    (p : unitInterval) :
    marks.real {u | P₀ (occupiedAt p u)} * marks.real {u | P₁ (occupiedAt p u)} *
        (marks.real {u | P₂ (occupiedAt p u)} * marks.real {u | P₃ (occupiedAt p u)}) ≤
      marks.real {u | P₀ (occupiedAt p u) ∧ P₁ (occupiedAt p u) ∧
        P₂ (occupiedAt p u) ∧ P₃ (occupiedAt p u)} := by
  have hD₀₁ : DependsOnly F fun o ↦ P₀ o ∧ P₁ o :=
    fun o o' h ⟨h0, h1⟩ ↦ ⟨hD₀ o o' h h0, hD₁ o o' h h1⟩
  have hDec₀₁ : ∀ o o', (∀ z, o z = true → o' z = true) → (P₀ o' ∧ P₁ o') → P₀ o ∧ P₁ o :=
    fun o o' h ⟨h0, h1⟩ ↦ ⟨hDec₀ o o' h h0, hDec₁ o o' h h1⟩
  have hD₂₃ : DependsOnly F fun o ↦ P₂ o ∧ P₃ o :=
    fun o o' h ⟨h2, h3⟩ ↦ ⟨hD₂ o o' h h2, hD₃ o o' h h3⟩
  have hDec₂₃ : ∀ o o', (∀ z, o z = true → o' z = true) → (P₂ o' ∧ P₃ o') → P₂ o ∧ P₃ o :=
    fun o o' h ⟨h2, h3⟩ ↦ ⟨hDec₂ o o' h h2, hDec₃ o o' h h3⟩
  have h01 := harris_decreasing F P₀ P₁ hD₀ hD₁ hDec₀ hDec₁ p
  have h23 := harris_decreasing F P₂ P₃ hD₂ hD₃ hDec₂ hDec₃ p
  have h_all := harris_decreasing F (fun o ↦ P₀ o ∧ P₁ o) (fun o ↦ P₂ o ∧ P₃ o) hD₀₁ hD₂₃ hDec₀₁ hDec₂₃ p
  have hset : {u : Ranks | (P₀ (occupiedAt p u) ∧ P₁ (occupiedAt p u)) ∧
        P₂ (occupiedAt p u) ∧ P₃ (occupiedAt p u)} =
      {u : Ranks | P₀ (occupiedAt p u) ∧ P₁ (occupiedAt p u) ∧
        P₂ (occupiedAt p u) ∧ P₃ (occupiedAt p u)} := by
    ext u; simp [and_assoc]
  rw [hset] at h_all
  calc marks.real {u | P₀ (occupiedAt p u)} * marks.real {u | P₁ (occupiedAt p u)} *
        (marks.real {u | P₂ (occupiedAt p u)} * marks.real {u | P₃ (occupiedAt p u)})
      ≤ marks.real {u | P₀ (occupiedAt p u) ∧ P₁ (occupiedAt p u)} *
          marks.real {u | P₂ (occupiedAt p u) ∧ P₃ (occupiedAt p u)} :=
        mul_le_mul h01 h23 (mul_nonneg measureReal_nonneg measureReal_nonneg) measureReal_nonneg
    _ ≤ marks.real {u | P₀ (occupiedAt p u) ∧ P₁ (occupiedAt p u) ∧
          P₂ (occupiedAt p u) ∧ P₃ (occupiedAt p u)} := h_all

private theorem gt_nine_tenths_of_pow_four_lt {α : ℝ} (hp : (1 - α) ^ 4 < 1 / 10000) :
    (9 / 10 : ℝ) < α := by
  by_contra h
  push Not at h
  have hge : (1 / 10 : ℝ) ≤ 1 - α := by linarith
  have h4 : (1 / 10 : ℝ) ^ 4 ≤ (1 - α) ^ 4 := pow_le_pow_left₀ (by norm_num) hge 4
  norm_num at h4
  linarith

private theorem open_arms_ge_nine_tenths (p : unitInterval) (N : ℕ)
    (hopen : 1 - 1 / 10000 < marks.real {u : Ranks | ∃ x ∈ box N, infCluster (occupiedAt p u) x}) :
    (9 / 10 : ℝ) ≤ marks.real {u : Ranks | armInf openGraph N (topS N) (occupiedAt p u)} ∧
      (9 / 10 : ℝ) ≤ marks.real {u : Ranks | armInf openGraph N (botS N) (occupiedAt p u)} := by
  have hS_ann : topS N ⊆ box (N + 1) ∧ leftS N ⊆ box (N + 1) ∧ botS N ⊆ box (N + 1) ∧ rightS N ⊆ box (N + 1) := by
    have h0 : topS N ⊆ box (N + 1) \ box N := topS_subset_annulus
    have h1 := image_rot90_subset_annulus h0
    have h2 := image_rot90_subset_annulus h1
    have h3 := image_rot90_subset_annulus h2
    exact ⟨h0.trans Finset.sdiff_subset, h1.trans Finset.sdiff_subset,
      h2.trans Finset.sdiff_subset, h3.trans Finset.sdiff_subset⟩
  have hrotS : ∀ o u v, (openGraph fun z ↦ o (rot90Site z)).Adj u v ↔
      (openGraph o).Adj (rot90Site u) (rot90Site v) := by
    intro o u v
    simp only [openGraph_adj, siteAdj_rot90]
  have rot_L := arm_rot90_eq openGraph openGraph_local hrotS N (topS N) p
  have rot_B := arm_rot90_eq openGraph openGraph_local hrotS N (leftS N) p
  have rot_R := arm_rot90_eq openGraph openGraph_local hrotS N (botS N) p
  have h_topFin : ∀ k : ℕ,
      (9 / 10 : ℝ) < marks.real {u : Ranks | armFin openGraph N (topS N) (k + N + 2) (occupiedAt p u)} := by
    intro k
    let M := k + N + 2
    have hm : ∀ B : Finset Site,
        MeasurableSet {u : Ranks | armFin openGraph N B M (occupiedAt p u)} :=
      fun B ↦ cyl_measurable (armFin_dependsOnly openGraph openGraph_local N B M) p
    have hDepNot : ∀ B : Finset Site, DependsOnly (box M) fun o ↦ ¬ armFin openGraph N B M o :=
      fun B o o' heq hn ha ↦ hn (armFin_dependsOnly openGraph openGraph_local N B M o' o
        (fun z hz ↦ (heq z hz).symm) ha)
    have hInc : ∀ B : Finset Site, Increasing (armFin openGraph N B M) := by
      intro B o o' hle ⟨w, hw, y, hy, ⟨π⟩⟩
      refine ⟨w, hw, y, hy, ⟨π.mapLe fun a b hab ↦ ?_⟩⟩
      simp only [withinGraph_adj, openGraph_adj] at hab ⊢
      exact ⟨⟨hab.1.1, hle a hab.1.2.1, hle b hab.1.2.2⟩, hab.2⟩
    have hDecNot : ∀ B : Finset Site,
        ∀ o o', (∀ z, o z = true → o' z = true) → ¬ armFin openGraph N B M o' → ¬ armFin openGraph N B M o :=
      fun B o o' hle hn ha ↦ hn (hInc B o o' hle ha)
    have hfkg := harris_four_decreasing (box M)
      (fun o ↦ ¬ armFin openGraph N (topS N) M o)
      (fun o ↦ ¬ armFin openGraph N (leftS N) M o)
      (fun o ↦ ¬ armFin openGraph N (botS N) M o)
      (fun o ↦ ¬ armFin openGraph N (rightS N) M o)
      (hDepNot _) (hDepNot _) (hDepNot _) (hDepNot _)
      (hDecNot _) (hDecNot _) (hDecNot _) (hDecNot _) p
    have hsub_compl :
        {u : Ranks | ¬ armFin openGraph N (topS N) M (occupiedAt p u) ∧
          ¬ armFin openGraph N (leftS N) M (occupiedAt p u) ∧
          ¬ armFin openGraph N (botS N) M (occupiedAt p u) ∧
          ¬ armFin openGraph N (rightS N) M (occupiedAt p u)} ⊆
        {u : Ranks | ∃ x ∈ box N, infCluster (occupiedAt p u) x}ᶜ := by
      rintro u ⟨hT, hL, hB, hR⟩ hE
      have hG : ∀ o a b, (openGraph o).Adj a b → matchingAdjacent a b := by
        intro o a b h
        have ha := (openGraph_adj.mp h).1
        have hne := site_adj_ne ha
        have hx : |a.1 - b.1| ≤ 1 := by simp only [Adj] at ha; linarith [abs_nonneg (a.2 - b.2)]
        have hy : |a.2 - b.2| ≤ 1 := by simp only [Adj] at ha; linarith [abs_nonneg (a.1 - b.1)]
        rw [abs_le] at hx hy
        exact ⟨hne, by omega, by omega, by omega, by omega⟩
      rcases open_union_covers_inf hE with h | h | h | h
      · exact hT ((armInf_iff_forall_armFin hG hS_ann.1 _).mp h k)
      · exact hL ((armInf_iff_forall_armFin hG hS_ann.2.1 _).mp h k)
      · exact hB ((armInf_iff_forall_armFin hG hS_ann.2.2.1 _).mp h k)
      · exact hR ((armInf_iff_forall_armFin hG hS_ann.2.2.2 _).mp h k)
    have hE_meas : MeasurableSet {u : Ranks | ∃ x ∈ box N, infCluster (occupiedAt p u) x} := by
      have heq : {u : Ranks | ∃ x ∈ box N, infCluster (occupiedAt p u) x} =
          ⋃ x ∈ box N, {u : Ranks | infCluster (occupiedAt p u) x} := by ext u; simp
      rw [heq]
      exact Finset.measurableSet_biUnion (box N) fun x _ ↦ infCluster_measurable x p
    have hcompl_lt : marks.real {u : Ranks | ∃ x ∈ box N, infCluster (occupiedAt p u) x}ᶜ < 1 / 10000 := by
      rw [measureReal_compl hE_meas, probReal_univ]
      linarith
    have h_and_lt :
        marks.real {u : Ranks | ¬ armFin openGraph N (topS N) M (occupiedAt p u) ∧
          ¬ armFin openGraph N (leftS N) M (occupiedAt p u) ∧
          ¬ armFin openGraph N (botS N) M (occupiedAt p u) ∧
          ¬ armFin openGraph N (rightS N) M (occupiedAt p u)} < 1 / 10000 :=
      lt_of_le_of_lt (measureReal_mono hsub_compl (measure_ne_top _ _)) hcompl_lt
    have heq_compl : ∀ B : Finset Site,
        {u : Ranks | ¬ armFin openGraph N B M (occupiedAt p u)} =
          {u : Ranks | armFin openGraph N B M (occupiedAt p u)}ᶜ := fun B ↦ rfl
    have hreal_compl : ∀ B : Finset Site,
        marks.real {u : Ranks | ¬ armFin openGraph N B M (occupiedAt p u)} =
          1 - marks.real {u : Ranks | armFin openGraph N B M (occupiedAt p u)} := by
      intro B
      rw [heq_compl B, measureReal_compl (hm B), probReal_univ]
    rw [hreal_compl, hreal_compl, hreal_compl, hreal_compl] at hfkg
    rw [show rightS N = (botS N).image rot90Site from rfl, rot_R.2 M,
      show botS N = (leftS N).image rot90Site from rfl, rot_B.2 M,
      show leftS N = (topS N).image rot90Site from rfl, rot_L.2 M] at hfkg
    have hpow : (1 - marks.real {u : Ranks | armFin openGraph N (topS N) M (occupiedAt p u)}) ^ 4 < 1 / 10000 := by
      have hprod : (1 - marks.real {u : Ranks | armFin openGraph N (topS N) M (occupiedAt p u)}) ^ 4 =
          (1 - marks.real {u : Ranks | armFin openGraph N (topS N) M (occupiedAt p u)}) *
            (1 - marks.real {u : Ranks | armFin openGraph N (topS N) M (occupiedAt p u)}) *
            ((1 - marks.real {u : Ranks | armFin openGraph N (topS N) M (occupiedAt p u)}) *
              (1 - marks.real {u : Ranks | armFin openGraph N (topS N) M (occupiedAt p u)})) := by ring
      rw [hprod]
      exact hfkg.trans_lt h_and_lt
    exact gt_nine_tenths_of_pow_four_lt hpow
  let s : ℕ → Set Ranks := fun k ↦ {u : Ranks | armFin openGraph N (topS N) (k + N + 2) (occupiedAt p u)}
  have hG : ∀ o a b, (openGraph o).Adj a b → matchingAdjacent a b := by
    intro o a b h
    have ha := (openGraph_adj.mp h).1
    have hne := site_adj_ne ha
    have hx : |a.1 - b.1| ≤ 1 := by simp only [Adj] at ha; linarith [abs_nonneg (a.2 - b.2)]
    have hy : |a.2 - b.2| ≤ 1 := by simp only [Adj] at ha; linarith [abs_nonneg (a.1 - b.1)]
    rw [abs_le] at hx hy
    exact ⟨hne, by omega, by omega, by omega, by omega⟩
  have hs_anti : Antitone s := fun k₁ k₂ hk u hu ↦
    armFin_antitone hG hS_ann.1 (occupiedAt p u) hk hu
  have hs_meas : ∀ k, MeasurableSet (s k) := fun k ↦
    cyl_measurable (armFin_dependsOnly openGraph openGraph_local N (topS N) (k + N + 2)) p
  have hs_inter : (⋂ k, s k) = {u : Ranks | armInf openGraph N (topS N) (occupiedAt p u)} := by
    ext u
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, s]
    exact (armInf_iff_forall_armFin hG hS_ann.1 (occupiedAt p u)).symm
  have htend := tendsto_measure_iInter_atTop (μ := marks) (fun k ↦ (hs_meas k).nullMeasurableSet)
    hs_anti ⟨0, measure_ne_top marks _⟩
  rw [hs_inter] at htend
  have htend_real : Tendsto (fun k ↦ marks.real (s k)) atTop
      (𝓝 (marks.real {u : Ranks | armInf openGraph N (topS N) (occupiedAt p u)})) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp htend
  have hgeT : (9 / 10 : ℝ) ≤ marks.real {u : Ranks | armInf openGraph N (topS N) (occupiedAt p u)} :=
    ge_of_tendsto htend_real
      (Eventually.of_forall fun k ↦ show (9 / 10 : ℝ) ≤ marks.real (s k) from (h_topFin k).le)
  refine ⟨hgeT, ?_⟩
  rw [show botS N = (leftS N).image rot90Site from rfl, rot_B.1,
    show leftS N = (topS N).image rot90Site from rfl, rot_L.1]
  exact hgeT

private theorem closed_arms_ge_nine_tenths (p : unitInterval) (N : ℕ)
    (hclosed : 1 - 1 / 10000 < marks.real {u : Ranks | ∃ x ∈ box N, infStar (occupiedAt p u) x}) :
    (9 / 10 : ℝ) ≤ marks.real {u : Ranks | armInf closedStarGraph N (leftC N) (occupiedAt p u)} ∧
      (9 / 10 : ℝ) ≤ marks.real {u : Ranks | armInf closedStarGraph N (rightC N) (occupiedAt p u)} := by
  have hC_ann : topC N ⊆ box (N + 1) ∧ leftC N ⊆ box (N + 1) ∧ botC N ⊆ box (N + 1) ∧ rightC N ⊆ box (N + 1) := by
    have h0 : topC N ⊆ box (N + 1) \ box N := topC_subset_annulus
    have h1 := image_rot90_subset_annulus h0
    have h2 := image_rot90_subset_annulus h1
    have h3 := image_rot90_subset_annulus h2
    exact ⟨h0.trans Finset.sdiff_subset, h1.trans Finset.sdiff_subset,
      h2.trans Finset.sdiff_subset, h3.trans Finset.sdiff_subset⟩
  have hrotC : ∀ o u v, (closedStarGraph fun z ↦ o (rot90Site z)).Adj u v ↔
      (closedStarGraph o).Adj (rot90Site u) (rot90Site v) := by
    intro o u v
    simp only [closedStarGraph_adj, matchingAdj_rot90]
  have rot_L := arm_rot90_eq closedStarGraph closedStarGraph_local hrotC N (topC N) p
  have rot_B := arm_rot90_eq closedStarGraph closedStarGraph_local hrotC N (leftC N) p
  have rot_R := arm_rot90_eq closedStarGraph closedStarGraph_local hrotC N (botC N) p
  have hG : ∀ o a b, (closedStarGraph o).Adj a b → matchingAdjacent a b :=
    fun _ _ _ h ↦ (closedStarGraph_adj.mp h).1
  have h_topFin : ∀ k : ℕ,
      (9 / 10 : ℝ) < marks.real {u : Ranks | armFin closedStarGraph N (topC N) (k + N + 2) (occupiedAt p u)} := by
    intro k
    let M := k + N + 2
    have hm : ∀ B : Finset Site,
        MeasurableSet {u : Ranks | armFin closedStarGraph N B M (occupiedAt p u)} :=
      fun B ↦ cyl_measurable (armFin_dependsOnly closedStarGraph closedStarGraph_local N B M) p
    have hDepNot : ∀ B : Finset Site, DependsOnly (box M) fun o ↦ ¬ armFin closedStarGraph N B M o :=
      fun B o o' heq hn ha ↦ hn (armFin_dependsOnly closedStarGraph closedStarGraph_local N B M o' o
        (fun z hz ↦ (heq z hz).symm) ha)
    have hDec : ∀ B : Finset Site,
        ∀ o o', (∀ z, o z = true → o' z = true) → armFin closedStarGraph N B M o' → armFin closedStarGraph N B M o := by
      intro B o o' hle ⟨w, hw, y, hy, ⟨π⟩⟩
      refine ⟨w, hw, y, hy, ⟨π.mapLe fun a b hab ↦ ?_⟩⟩
      simp only [withinGraph_adj, closedStarGraph_adj] at hab ⊢
      have hfalse : ∀ z, o' z = false → o z = false := fun z hz ↦ by
        by_contra hc
        have ht : o z = true := Bool.eq_true_of_not_eq_false hc
        rw [hle z ht] at hz; simp at hz
      exact ⟨⟨hab.1.1, hfalse a hab.1.2.1, hfalse b hab.1.2.2⟩, hab.2⟩
    have hIncNot : ∀ B : Finset Site, Increasing fun o ↦ ¬ armFin closedStarGraph N B M o :=
      fun B o o' hle hn ha ↦ hn (hDec B o o' hle ha)
    have hfkg := harris_four_increasing (box M)
      (fun o ↦ ¬ armFin closedStarGraph N (topC N) M o)
      (fun o ↦ ¬ armFin closedStarGraph N (leftC N) M o)
      (fun o ↦ ¬ armFin closedStarGraph N (botC N) M o)
      (fun o ↦ ¬ armFin closedStarGraph N (rightC N) M o)
      (hDepNot _) (hDepNot _) (hDepNot _) (hDepNot _)
      (hIncNot _) (hIncNot _) (hIncNot _) (hIncNot _) p
    have hsub_compl :
        {u : Ranks | ¬ armFin closedStarGraph N (topC N) M (occupiedAt p u) ∧
          ¬ armFin closedStarGraph N (leftC N) M (occupiedAt p u) ∧
          ¬ armFin closedStarGraph N (botC N) M (occupiedAt p u) ∧
          ¬ armFin closedStarGraph N (rightC N) M (occupiedAt p u)} ⊆
        {u : Ranks | ∃ x ∈ box N, infStar (occupiedAt p u) x}ᶜ := by
      rintro u ⟨hT, hL, hB, hR⟩ hE
      rcases closed_union_covers_inf hE with h | h | h | h
      · exact hT ((armInf_iff_forall_armFin hG hC_ann.1 _).mp h k)
      · exact hL ((armInf_iff_forall_armFin hG hC_ann.2.1 _).mp h k)
      · exact hB ((armInf_iff_forall_armFin hG hC_ann.2.2.1 _).mp h k)
      · exact hR ((armInf_iff_forall_armFin hG hC_ann.2.2.2 _).mp h k)
    have hE_meas : MeasurableSet {u : Ranks | ∃ x ∈ box N, infStar (occupiedAt p u) x} := by
      have heq : {u : Ranks | ∃ x ∈ box N, infStar (occupiedAt p u) x} =
          ⋃ x ∈ box N, {u : Ranks | infStar (occupiedAt p u) x} := by ext u; simp
      rw [heq]
      exact Finset.measurableSet_biUnion (box N) fun x _ ↦ infStar_measurable x p
    have hcompl_lt : marks.real {u : Ranks | ∃ x ∈ box N, infStar (occupiedAt p u) x}ᶜ < 1 / 10000 := by
      rw [measureReal_compl hE_meas, probReal_univ]
      linarith
    have h_and_lt :
        marks.real {u : Ranks | ¬ armFin closedStarGraph N (topC N) M (occupiedAt p u) ∧
          ¬ armFin closedStarGraph N (leftC N) M (occupiedAt p u) ∧
          ¬ armFin closedStarGraph N (botC N) M (occupiedAt p u) ∧
          ¬ armFin closedStarGraph N (rightC N) M (occupiedAt p u)} < 1 / 10000 :=
      lt_of_le_of_lt (measureReal_mono hsub_compl (measure_ne_top _ _)) hcompl_lt
    have heq_compl : ∀ B : Finset Site,
        {u : Ranks | ¬ armFin closedStarGraph N B M (occupiedAt p u)} =
          {u : Ranks | armFin closedStarGraph N B M (occupiedAt p u)}ᶜ := fun B ↦ rfl
    have hreal_compl : ∀ B : Finset Site,
        marks.real {u : Ranks | ¬ armFin closedStarGraph N B M (occupiedAt p u)} =
          1 - marks.real {u : Ranks | armFin closedStarGraph N B M (occupiedAt p u)} := by
      intro B
      rw [heq_compl B, measureReal_compl (hm B), probReal_univ]
    rw [hreal_compl, hreal_compl, hreal_compl, hreal_compl] at hfkg
    rw [show rightC N = (botC N).image rot90Site from rfl, rot_R.2 M,
      show botC N = (leftC N).image rot90Site from rfl, rot_B.2 M,
      show leftC N = (topC N).image rot90Site from rfl, rot_L.2 M] at hfkg
    have hpow : (1 - marks.real {u : Ranks | armFin closedStarGraph N (topC N) M (occupiedAt p u)}) ^ 4 < 1 / 10000 := by
      have hprod : (1 - marks.real {u : Ranks | armFin closedStarGraph N (topC N) M (occupiedAt p u)}) ^ 4 =
          (1 - marks.real {u : Ranks | armFin closedStarGraph N (topC N) M (occupiedAt p u)}) *
            (1 - marks.real {u : Ranks | armFin closedStarGraph N (topC N) M (occupiedAt p u)}) *
            ((1 - marks.real {u : Ranks | armFin closedStarGraph N (topC N) M (occupiedAt p u)}) *
              (1 - marks.real {u : Ranks | armFin closedStarGraph N (topC N) M (occupiedAt p u)})) := by ring
      rw [hprod]
      exact hfkg.trans_lt h_and_lt
    exact gt_nine_tenths_of_pow_four_lt hpow
  let s : ℕ → Set Ranks := fun k ↦ {u : Ranks | armFin closedStarGraph N (topC N) (k + N + 2) (occupiedAt p u)}
  have hs_anti : Antitone s := fun k₁ k₂ hk u hu ↦
    armFin_antitone hG hC_ann.1 (occupiedAt p u) hk hu
  have hs_meas : ∀ k, MeasurableSet (s k) := fun k ↦
    cyl_measurable (armFin_dependsOnly closedStarGraph closedStarGraph_local N (topC N) (k + N + 2)) p
  have hs_inter : (⋂ k, s k) = {u : Ranks | armInf closedStarGraph N (topC N) (occupiedAt p u)} := by
    ext u
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, s]
    exact (armInf_iff_forall_armFin hG hC_ann.1 (occupiedAt p u)).symm
  have htend := tendsto_measure_iInter_atTop (μ := marks) (fun k ↦ (hs_meas k).nullMeasurableSet)
    hs_anti ⟨0, measure_ne_top marks _⟩
  rw [hs_inter] at htend
  have htend_real : Tendsto (fun k ↦ marks.real (s k)) atTop
      (𝓝 (marks.real {u : Ranks | armInf closedStarGraph N (topC N) (occupiedAt p u)})) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp htend
  have hgeT : (9 / 10 : ℝ) ≤ marks.real {u : Ranks | armInf closedStarGraph N (topC N) (occupiedAt p u)} :=
    ge_of_tendsto htend_real
      (Eventually.of_forall fun k ↦ show (9 / 10 : ℝ) ≤ marks.real (s k) from (h_topFin k).le)
  constructor
  · rw [show leftC N = (topC N).image rot90Site from rfl, rot_L.1]; exact hgeT
  · rw [show rightC N = (botC N).image rot90Site from rfl, rot_R.1,
      show botC N = (leftC N).image rot90Site from rfl, rot_B.1,
      show leftC N = (topC N).image rot90Site from rfl, rot_L.1]
    exact hgeT

end BoundaryArms

section TopologicalContradiction

private def lineRight (x y : ℤ) : ℕ → List Site
  | 0 => []
  | n + 1 => (x + 1, y) :: lineRight (x + 1) y n

private def lineLeft (x y : ℤ) : ℕ → List Site
  | 0 => []
  | n + 1 => (x - 1, y) :: lineLeft (x - 1) y n

private def lineDown (x y : ℤ) : ℕ → List Site
  | 0 => []
  | n + 1 => (x, y - 1) :: lineDown x (y - 1) n

private theorem lineRight_spec (x y : ℤ) (n : ℕ) :
    IsWalk Adj (x, y) (lineRight x y n) ∧
      lastOf (x, y) (lineRight x y n) = (x + n, y) ∧
      ∀ z ∈ lineRight x y n, z.2 = y ∧ x + 1 ≤ z.1 ∧ z.1 ≤ x + n := by
  induction n generalizing x with
  | zero => exact ⟨trivial, by simp [lastOf, lineRight], fun _ h ↦ by simp [lineRight] at h⟩
  | succ k ih =>
    obtain ⟨hw, hl, hmem⟩ := ih (x + 1)
    refine ⟨⟨by simp [Adj], hw⟩, ?_, ?_⟩
    · simp only [lastOf, lineRight, hl]; exact Prod.ext (by omega) rfl
    · intro z hz
      simp only [lineRight, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨rfl, by omega, by omega⟩
      · obtain ⟨hz2, hz1a, hz1b⟩ := hmem z hz
        exact ⟨hz2, by omega, by omega⟩

private theorem lineLeft_spec (x y : ℤ) (n : ℕ) :
    IsWalk Adj (x, y) (lineLeft x y n) ∧
      lastOf (x, y) (lineLeft x y n) = (x - n, y) ∧
      ∀ z ∈ lineLeft x y n, z.2 = y ∧ x - n ≤ z.1 ∧ z.1 ≤ x - 1 := by
  induction n generalizing x with
  | zero => exact ⟨trivial, by simp [lastOf, lineLeft], fun _ h ↦ by simp [lineLeft] at h⟩
  | succ k ih =>
    obtain ⟨hw, hl, hmem⟩ := ih (x - 1)
    refine ⟨⟨by simp [Adj], hw⟩, ?_, ?_⟩
    · simp only [lastOf, lineLeft, hl]; exact Prod.ext (by omega) rfl
    · intro z hz
      simp only [lineLeft, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨rfl, by omega, by omega⟩
      · obtain ⟨hz2, hz1a, hz1b⟩ := hmem z hz
        exact ⟨hz2, by omega, by omega⟩

private theorem lineDown_spec (x y : ℤ) (n : ℕ) :
    IsWalk Adj (x, y) (lineDown x y n) ∧
      lastOf (x, y) (lineDown x y n) = (x, y - n) ∧
      ∀ z ∈ lineDown x y n, z.1 = x ∧ y - n ≤ z.2 ∧ z.2 ≤ y - 1 := by
  induction n generalizing y with
  | zero => exact ⟨trivial, by simp [lastOf, lineDown], fun _ h ↦ by simp [lineDown] at h⟩
  | succ k ih =>
    obtain ⟨hw, hl, hmem⟩ := ih (y - 1)
    refine ⟨⟨by simp [Adj], hw⟩, ?_, ?_⟩
    · simp only [lastOf, lineDown, hl]; exact Prod.ext rfl (by omega)
    · intro z hz
      simp only [lineDown, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨rfl, by omega, by omega⟩
      · obtain ⟨hz1, hz2a, hz2b⟩ := hmem z hz
        exact ⟨hz1, by omega, by omega⟩

private theorem sx_append (f : Site → Site → Bool) (a : Site) (l₁ l₂ : List Site) :
    sx f a (l₁ ++ l₂) = xor (sx f a l₁) (sx f (lastOf a l₁) l₂) := by
  induction l₁ generalizing a with
  | nil => simp [sx, lastOf]
  | cons b rest ih =>
    simp only [List.cons_append, sx, lastOf, ih b, Bool.xor_assoc]

private theorem lastOf_append (a : Site) (l₁ l₂ : List Site) :
    lastOf a (l₁ ++ l₂) = lastOf (lastOf a l₁) l₂ := by
  induction l₁ generalizing a with
  | nil => rfl
  | cons b rest ih => exact ih b

private theorem sx_lineRight_vedge (a b x y : ℤ) (n : ℕ) :
    sx (vedge a b) (x, y) (lineRight x y n) = false := by
  induction n generalizing x with
  | zero => simp [lineRight, sx]
  | succ k ih =>
    simp only [lineRight, sx, ih (x + 1), Bool.xor_false, vedge, decide_eq_false_iff_not]
    omega

private theorem sx_lineLeft_vedge (a b x y : ℤ) (n : ℕ) :
    sx (vedge a b) (x, y) (lineLeft x y n) = false := by
  induction n generalizing x with
  | zero => simp [lineLeft, sx]
  | succ k ih =>
    simp only [lineLeft, sx, ih (x - 1), Bool.xor_false, vedge, decide_eq_false_iff_not]
    omega

private theorem sx_lineDown_hedge (a b x y : ℤ) (n : ℕ) :
    sx (hedge a b) (x, y) (lineDown x y n) = false := by
  induction n generalizing y with
  | zero => simp [lineDown, sx]
  | succ k ih =>
    simp only [lineDown, sx, ih (y - 1), Bool.xor_false, hedge, decide_eq_false_iff_not]
    omega

private theorem sx_lineRight_hedge (a b x y : ℤ) (n : ℕ) :
    sx (hedge a b) (x, y) (lineRight x y n) = decide (b = y ∧ x ≤ a ∧ a < x + n) := by
  induction n generalizing x with
  | zero =>
    simp [lineRight, sx]
  | succ k ih =>
    simp only [lineRight, sx, ih (x + 1)]
    have he : hedge a b (x, y) (x + 1, y) = decide (b = y ∧ a = x) := by
      simp only [hedge, decide_eq_decide]
      omega
    rw [he]
    by_cases hby : b = y <;> by_cases hax : a = x <;>
      by_cases h1 : x + 1 ≤ a <;> by_cases h2 : a < x + 1 + k <;>
      simp [hby, hax, h1, h2] <;> omega

private theorem sx_lineLeft_hedge (a b x y : ℤ) (n : ℕ) :
    sx (hedge a b) (x, y) (lineLeft x y n) = decide (b = y ∧ x - n ≤ a ∧ a < x) := by
  induction n generalizing x with
  | zero =>
    simp [lineLeft, sx]
  | succ k ih =>
    simp only [lineLeft, sx, ih (x - 1)]
    have he : hedge a b (x, y) (x - 1, y) = decide (b = y ∧ a = x - 1) := by
      simp only [hedge, decide_eq_decide]
      omega
    rw [he]
    by_cases hby : b = y <;> by_cases hax : a = x - 1 <;>
      by_cases h1 : x - 1 - k ≤ a <;> by_cases h2 : a < x - 1 <;>
      simp [hby, hax, h1, h2] <;> omega

private theorem sx_lineDown_vedge (a b x y : ℤ) (n : ℕ) :
    sx (vedge a b) (x, y) (lineDown x y n) = decide (a = x ∧ y - n ≤ b ∧ b < y) := by
  induction n generalizing y with
  | zero =>
    simp [lineDown, sx]
  | succ k ih =>
    simp only [lineDown, sx, ih (y - 1)]
    have he : vedge a b (x, y) (x, y - 1) = decide (a = x ∧ b = y - 1) := by
      simp only [vedge, decide_eq_decide]
      omega
    rw [he]
    by_cases hax : a = x <;> by_cases hby : b = y - 1 <;>
      by_cases h1 : y - 1 - k ≤ b <;> by_cases h2 : b < y - 1 <;>
      simp [hax, hby, h1, h2] <;> omega

private noncomputable def innerPath (N : ℕ) (xT xB : ℤ) : List Site :=
  let step1 : List Site := [(xT, (N : ℤ))]
  let horizTop : List Site :=
    if xT ≤ 0 then lineRight xT N xT.natAbs else lineLeft xT N xT.natAbs
  let vertCol : List Site := lineDown 0 N (2 * N)
  let horizBot : List Site :=
    if 0 ≤ xB then lineRight 0 (-N) xB.natAbs else lineLeft 0 (-N) xB.natAbs
  let stepLast : List Site := [(xB, -(N : ℤ) - 1)]
  step1 ++ horizTop ++ vertCol ++ horizBot ++ stepLast

private theorem innerPath_walk_and_last (N : ℕ) {xT xB : ℤ} :
    IsWalk Adj (xT, (N : ℤ) + 1) (innerPath N xT xB) ∧
      lastOf (xT, (N : ℤ) + 1) (innerPath N xT xB) = (xB, -(N : ℤ) - 1) := by
  dsimp only [innerPath]
  have h1 : IsWalk Adj (xT, (N : ℤ) + 1) [(xT, (N : ℤ))] ∧
      lastOf (xT, (N : ℤ) + 1) [(xT, (N : ℤ))] = (xT, (N : ℤ)) :=
    ⟨⟨by simp [Adj], trivial⟩, rfl⟩
  have h2 : IsWalk Adj (xT, (N : ℤ))
      (if xT ≤ 0 then lineRight xT N xT.natAbs else lineLeft xT N xT.natAbs) ∧
      lastOf (xT, (N : ℤ))
      (if xT ≤ 0 then lineRight xT N xT.natAbs else lineLeft xT N xT.natAbs) = (0, (N : ℤ)) := by
    split_ifs with h
    · have sp := lineRight_spec xT N xT.natAbs
      refine ⟨sp.1, ?_⟩
      rw [sp.2.1]; rcases Int.natAbs_eq xT with h' | h' <;> exact Prod.ext (by omega) rfl
    · have sp := lineLeft_spec xT N xT.natAbs
      refine ⟨sp.1, ?_⟩
      rw [sp.2.1]; rcases Int.natAbs_eq xT with h' | h' <;> exact Prod.ext (by omega) rfl
  have h3 : IsWalk Adj (0, (N : ℤ)) (lineDown 0 N (2 * N)) ∧
      lastOf (0, (N : ℤ)) (lineDown 0 N (2 * N)) = (0, -(N : ℤ)) := by
    have sp := lineDown_spec 0 N (2 * N)
    refine ⟨sp.1, ?_⟩
    rw [sp.2.1]; exact Prod.ext rfl (by omega)
  have h4 : IsWalk Adj (0, -(N : ℤ))
      (if 0 ≤ xB then lineRight 0 (-N) xB.natAbs else lineLeft 0 (-N) xB.natAbs) ∧
      lastOf (0, -(N : ℤ))
      (if 0 ≤ xB then lineRight 0 (-N) xB.natAbs else lineLeft 0 (-N) xB.natAbs) = (xB, -(N : ℤ)) := by
    split_ifs with h
    · have sp := lineRight_spec 0 (-N) xB.natAbs
      refine ⟨sp.1, ?_⟩
      rw [sp.2.1]; rcases Int.natAbs_eq xB with h' | h' <;> exact Prod.ext (by omega) rfl
    · have sp := lineLeft_spec 0 (-N) xB.natAbs
      refine ⟨sp.1, ?_⟩
      rw [sp.2.1]; rcases Int.natAbs_eq xB with h' | h' <;> exact Prod.ext (by omega) rfl
  have h5 : IsWalk Adj (xB, -(N : ℤ)) [(xB, -(N : ℤ) - 1)] ∧
      lastOf (xB, -(N : ℤ)) [(xB, -(N : ℤ) - 1)] = (xB, -(N : ℤ) - 1) :=
    ⟨⟨by simp [Adj], trivial⟩, rfl⟩
  have w12 := walk_append h1.1 (by rw [h1.2]; exact h2.1)
  have l12 : lastOf (xT, (N : ℤ) + 1) ([(xT, (N : ℤ))] ++
      (if xT ≤ 0 then lineRight xT N xT.natAbs else lineLeft xT N xT.natAbs)) = (0, (N : ℤ)) := by
    rw [w12.2, h1.2, h2.2]
  have w13 := walk_append w12.1 (by rw [l12]; exact h3.1)
  have l13 : lastOf (xT, (N : ℤ) + 1) (([(xT, (N : ℤ))] ++
      (if xT ≤ 0 then lineRight xT N xT.natAbs else lineLeft xT N xT.natAbs)) ++
      lineDown 0 N (2 * N)) = (0, -(N : ℤ)) := by
    rw [w13.2, l12, h3.2]
  have w14 := walk_append w13.1 (by rw [l13]; exact h4.1)
  have l14 : lastOf (xT, (N : ℤ) + 1) ((([(xT, (N : ℤ))] ++
      (if xT ≤ 0 then lineRight xT N xT.natAbs else lineLeft xT N xT.natAbs)) ++
      lineDown 0 N (2 * N)) ++
      (if 0 ≤ xB then lineRight 0 (-N) xB.natAbs else lineLeft 0 (-N) xB.natAbs)) = (xB, -(N : ℤ)) := by
    rw [w14.2, l13, h4.2]
  have w15 := walk_append w14.1 (by rw [l14]; exact h5.1)
  refine ⟨w15.1, ?_⟩
  rw [w15.2, l14, h5.2]

private theorem innerPath_mem (N : ℕ) {xT xB : ℤ}
    (hxT : -(N : ℤ) ≤ xT ∧ xT ≤ N) (hxB : -(N : ℤ) ≤ xB ∧ xB ≤ N)
    {z : Site} (hz : z ∈ innerPath N xT xB) :
    z ∈ box N ∨ z = (xB, -(N : ℤ) - 1) := by
  dsimp only [innerPath] at hz
  simp only [List.mem_append, List.mem_singleton] at hz
  rcases hz with (((rfl | hz) | hz) | hz) | rfl
  · left; rw [mem_box]; omega
  · left; rw [mem_box]
    split_ifs at hz with h
    · have sp := (lineRight_spec xT N xT.natAbs).2.2 z hz
      rcases Int.natAbs_eq xT with h' | h' <;> omega
    · have sp := (lineLeft_spec xT N xT.natAbs).2.2 z hz
      rcases Int.natAbs_eq xT with h' | h' <;> omega
  · left; rw [mem_box]
    have sp := (lineDown_spec 0 N (2 * N)).2.2 z hz; omega
  · left; rw [mem_box]
    split_ifs at hz with h
    · have sp := (lineRight_spec 0 (-N) xB.natAbs).2.2 z hz
      rcases Int.natAbs_eq xB with h' | h' <;> omega
    · have sp := (lineLeft_spec 0 (-N) xB.natAbs).2.2 z hz
      rcases Int.natAbs_eq xB with h' | h' <;> omega
  · right; rfl

private theorem sx_innerPath_values (N : ℕ) (hN : 2 ≤ N) {xT xB : ℤ}
    (hxT : -(N : ℤ) ≤ xT ∧ xT ≤ N) (hxB : -(N : ℤ) ≤ xB ∧ xB ≤ N) :
    (sx (hedge (-N) N) (xT, (N : ℤ) + 1) (innerPath N xT xB) = decide (xT = -(N : ℤ))) ∧
    (∀ y : ℤ, -(N : ℤ) ≤ y → y ≤ N →
      sx (vedge (-N) y) (xT, (N : ℤ) + 1) (innerPath N xT xB) =
        if y = (N : ℤ) then decide (xT = -(N : ℤ)) else false) ∧
    (∀ y : ℤ, -(N : ℤ) ≤ y → y ≤ (N : ℤ) - 2 →
      sx (hedge (-N) (y + 1)) (xT, (N : ℤ) + 1) (innerPath N xT xB) = false) ∧
    (∀ y : ℤ, -(N : ℤ) ≤ y → y ≤ (N : ℤ) - 1 →
      sx (hedge N (y + 1)) (xT, (N : ℤ) + 1) (innerPath N xT xB) = false) ∧
    (sx (hedge N (-N)) (xT, (N : ℤ) + 1) (innerPath N xT xB) = false) ∧
    (∀ x : ℤ, -(N : ℤ) ≤ x → x ≤ (N : ℤ) - 1 →
      sx (vedge (x + 1) 0) (xT, (N : ℤ) + 1) (innerPath N xT xB) = decide (x + 1 = 0)) := by
  let ht : List Site := if xT ≤ 0 then lineRight xT N xT.natAbs else lineLeft xT N xT.natAbs
  let hb : List Site := if 0 ≤ xB then lineRight 0 (-N) xB.natAbs else lineLeft 0 (-N) xB.natAbs
  have split_sx : ∀ f : Site → Site → Bool,
      sx f (xT, (N : ℤ) + 1) (innerPath N xT xB) =
        xor (f (xT, (N : ℤ) + 1) (xT, (N : ℤ)))
          (xor (sx f (xT, N) ht)
            (xor (sx f (0, N) (lineDown 0 N (2 * N)))
              (xor (sx f (0, -N) hb)
                (f (xB, -N) (xB, -(N : ℤ) - 1))))) := by
    intro f
    have h2 : lastOf (xT, (N : ℤ)) ht = (0, (N : ℤ)) := by
      dsimp only [ht]
      split_ifs
      · rw [(lineRight_spec _ _ _).2.1]
        rcases Int.natAbs_eq xT with h' | h' <;> exact Prod.ext (by omega) rfl
      · rw [(lineLeft_spec _ _ _).2.1]
        rcases Int.natAbs_eq xT with h' | h' <;> exact Prod.ext (by omega) rfl
    have h3 : lastOf (0, (N : ℤ)) (lineDown 0 N (2 * N)) = (0, -(N : ℤ)) := by
      rw [(lineDown_spec _ _ _).2.1]; exact Prod.ext rfl (by omega)
    have h4 : lastOf (0, -(N : ℤ)) hb = (xB, -(N : ℤ)) := by
      dsimp only [hb]
      split_ifs
      · rw [(lineRight_spec _ _ _).2.1]
        rcases Int.natAbs_eq xB with h' | h' <;> exact Prod.ext (by omega) rfl
      · rw [(lineLeft_spec _ _ _).2.1]
        rcases Int.natAbs_eq xB with h' | h' <;> exact Prod.ext (by omega) rfl
    change sx f (xT, (N : ℤ) + 1)
      (([(xT, (N : ℤ))] ++ ht ++ lineDown 0 N (2 * N) ++ hb ++ [(xB, -(N : ℤ) - 1)])) = _
    simp only [sx_append, lastOf_append, lastOf, sx, Bool.xor_false, Bool.xor_assoc, h2, h3, h4]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [split_sx]
    have e1 : hedge (-N) N (xT, (N : ℤ) + 1) (xT, N) = false := by simp [hedge]
    have e3 : sx (hedge (-N) N) (0, N) (lineDown 0 N (2 * N)) = false := sx_lineDown_hedge _ _ _ _ _
    have e4 : sx (hedge (-N) N) (0, -N) hb = false := by
      dsimp only [hb]; split_ifs
      · rw [sx_lineRight_hedge]; simp; omega
      · rw [sx_lineLeft_hedge]; simp; omega
    have e5 : hedge (-N) N (xB, -N) (xB, -(N : ℤ) - 1) = false := by simp [hedge]; omega
    rw [e1, e3, e4, e5]
    simp only [Bool.false_xor, Bool.xor_false]
    dsimp only [ht]
    split_ifs
    · rw [sx_lineRight_hedge]
      refine decide_eq_decide.mpr ?_
      rcases Int.natAbs_eq xT with h' | h' <;> omega
    · rw [sx_lineLeft_hedge]
      refine decide_eq_decide.mpr ?_
      rcases Int.natAbs_eq xT with h' | h' <;> omega
  · intro y hy1 hy2
    rw [split_sx]
    have e1 : vedge (-N) y (xT, (N : ℤ) + 1) (xT, N) =
        if y = N then decide (xT = -(N : ℤ)) else false := by
      by_cases hyN : y = N
      · subst hyN; simp [vedge]
      · simp [vedge, hyN]; omega
    have e2 : sx (vedge (-N) y) (xT, N) ht = false := by
      dsimp only [ht]
      split_ifs <;> [exact sx_lineRight_vedge _ _ _ _ _; exact sx_lineLeft_vedge _ _ _ _ _]
    have e3 : sx (vedge (-N) y) (0, N) (lineDown 0 N (2 * N)) = false := by
      rw [sx_lineDown_vedge]; simp; omega
    have e4 : sx (vedge (-N) y) (0, -N) hb = false := by
      dsimp only [hb]
      split_ifs <;> [exact sx_lineRight_vedge _ _ _ _ _; exact sx_lineLeft_vedge _ _ _ _ _]
    have e5 : vedge (-N) y (xB, -N) (xB, -(N : ℤ) - 1) = false := by
      simp [vedge]; omega
    rw [e1, e2, e3, e4, e5]
    simp
  · intro y hy1 hy2
    rw [split_sx]
    have e1 : hedge (-N) (y + 1) (xT, (N : ℤ) + 1) (xT, N) = false := by simp [hedge]; omega
    have e2 : sx (hedge (-N) (y + 1)) (xT, N) ht = false := by
      dsimp only [ht]; split_ifs
      · rw [sx_lineRight_hedge]; simp; omega
      · rw [sx_lineLeft_hedge]; simp; omega
    have e3 := sx_lineDown_hedge (-N) (y + 1) 0 N (2 * N)
    have e4 : sx (hedge (-N) (y + 1)) (0, -N) hb = false := by
      dsimp only [hb]; split_ifs
      · rw [sx_lineRight_hedge]; simp; omega
      · rw [sx_lineLeft_hedge]; simp; omega
    have e5 : hedge (-N) (y + 1) (xB, -N) (xB, -(N : ℤ) - 1) = false := by simp [hedge]; omega
    rw [e1, e2, e3, e4, e5]; simp
  · intro y hy1 hy2
    rw [split_sx]
    have e1 : hedge N (y + 1) (xT, (N : ℤ) + 1) (xT, N) = false := by simp [hedge]; omega
    have e2 : sx (hedge N (y + 1)) (xT, N) ht = false := by
      dsimp only [ht]; split_ifs
      · rw [sx_lineRight_hedge, decide_eq_false_iff_not]; rcases Int.natAbs_eq xT with h' | h' <;> omega
      · rw [sx_lineLeft_hedge, decide_eq_false_iff_not]; rcases Int.natAbs_eq xT with h' | h' <;> omega
    have e3 := sx_lineDown_hedge N (y + 1) 0 N (2 * N)
    have e4 : sx (hedge N (y + 1)) (0, -N) hb = false := by
      dsimp only [hb]; split_ifs
      · rw [sx_lineRight_hedge, decide_eq_false_iff_not]; omega
      · rw [sx_lineLeft_hedge, decide_eq_false_iff_not]; omega
    have e5 : hedge N (y + 1) (xB, -N) (xB, -(N : ℤ) - 1) = false := by simp [hedge]; omega
    rw [e1, e2, e3, e4, e5]; simp
  · rw [split_sx]
    have e1 : hedge N (-N) (xT, (N : ℤ) + 1) (xT, N) = false := by simp [hedge]; omega
    have e2 : sx (hedge N (-N)) (xT, N) ht = false := by
      dsimp only [ht]; split_ifs
      · rw [sx_lineRight_hedge, decide_eq_false_iff_not]; omega
      · rw [sx_lineLeft_hedge, decide_eq_false_iff_not]; omega
    have e3 := sx_lineDown_hedge N (-N) 0 N (2 * N)
    have e4 : sx (hedge N (-N)) (0, -N) hb = false := by
      dsimp only [hb]; split_ifs
      · rw [sx_lineRight_hedge, decide_eq_false_iff_not]; rcases Int.natAbs_eq xB with h' | h' <;> omega
      · rw [sx_lineLeft_hedge, decide_eq_false_iff_not]; rcases Int.natAbs_eq xB with h' | h' <;> omega
    have e5 : hedge N (-N) (xB, -N) (xB, -(N : ℤ) - 1) = false := by simp [hedge]
    rw [e1, e2, e3, e4, e5]; simp
  · intro x hx1 hx2
    rw [split_sx]
    have e1 : vedge (x + 1) 0 (xT, (N : ℤ) + 1) (xT, N) = false := by simp [vedge]; omega
    have e2 : sx (vedge (x + 1) 0) (xT, N) ht = false := by
      dsimp only [ht]
      split_ifs <;> [exact sx_lineRight_vedge _ _ _ _ _; exact sx_lineLeft_vedge _ _ _ _ _]
    have e3 : sx (vedge (x + 1) 0) (0, N) (lineDown 0 N (2 * N)) = decide (x + 1 = 0) := by
      rw [sx_lineDown_vedge]
      refine decide_eq_decide.mpr ?_
      omega
    have e4 : sx (vedge (x + 1) 0) (0, -N) hb = false := by
      dsimp only [hb]
      split_ifs <;> [exact sx_lineRight_vedge _ _ _ _ _; exact sx_lineLeft_vedge _ _ _ _ _]
    have e5 : vedge (x + 1) 0 (xB, -N) (xB, -(N : ℤ) - 1) = false := by simp [vedge]; omega
    rw [e1, e2, e3, e4, e5]; simp

private theorem sx_false_of_forall {f : Site → Site → Bool} {a : Site} {l : List Site}
    (hf : ∀ u ∈ a :: l, ∀ v ∈ a :: l, f u v = false) : sx f a l = false := by
  induction l generalizing a with
  | nil => rfl
  | cons b rest ih =>
    simp only [sx]
    rw [hf a (by simp) b (by simp),
      ih (fun u hu v hv ↦ hf u (by simp only [List.mem_cons] at hu ⊢; tauto)
        v (by simp only [List.mem_cons] at hv ⊢; tauto))]
    rfl

private theorem cross_of_below (x y : ℤ) {u v : Site} (h : Adj u v) (hu : y < u.2) :
    cross x y u v = xor (decide (u.1 ≤ x)) (decide (v.1 ≤ x)) := by
  obtain ⟨p, q⟩ := u
  obtain ⟨r, s⟩ := v
  rw [← mem_neighbors_iff_adj] at h
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  simp only at hu ⊢
  rcases h with h1 | h1 | h1 | h1
  · simp only [h1.1, h1.2]
    by_cases hpx : p ≤ x <;> by_cases hpx1 : p + 1 ≤ x <;> simp [cross, hu, hpx, hpx1] <;> omega
  · simp only [h1.1, h1.2]
    by_cases hpx : p ≤ x <;> by_cases hpx1 : p - 1 ≤ x <;> simp [cross, hu, hpx, hpx1] <;> omega
  · simp only [h1.1, h1.2, cross, Bool.xor_self, decide_eq_false_iff_not, not_and]; omega
  · simp only [h1.1, h1.2, cross, Bool.xor_self, decide_eq_false_iff_not, not_and]; omega

private theorem closed_walk_parity_ops {a : Site} {C : List Site}
    (hw : IsWalk Adj a C) (hclosed : lastOf a C = a) :
    let h : Site → Bool := fun z ↦ sx (cross z.1 z.2) a C
    (∀ x y : ℤ, h (x, y) = xor (h (x, y + 1)) (sx (hedge x (y + 1)) a C)) ∧
    (∀ x y : ℤ, xor (h (x, y)) (h (x + 1, y)) = sx (vedge (x + 1) y) a C) ∧
    (∀ M : ℕ, (∀ z ∈ a :: C, z ∈ box M) → ∀ q : Site, q ∉ box (M + 2) → h q = false) := by
  intro h
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun M hM q hq ↦ ?_⟩
  · dsimp only [h]
    rw [← sx_xor]
    exact sx_congr (fun u v ↦ cross_split x y u v) a C
  · dsimp only [h]
    have htele := sx_telescope (R := Adj) (K := fun _ ↦ True)
      (f := fun u v ↦ xor (xor (cross x y u v) (cross (x + 1) y u v)) (vedge (x + 1) y u v))
      (g := fun z ↦ decide (z.1 = x + 1 ∧ y < z.2))
      (fun _ _ _ _ ↦ trivial)
      (fun u v _ huv ↦ shift_identity x y ((mem_neighbors_iff_adj u v).mpr huv))
      a C trivial hw
    rw [hclosed, Bool.xor_self, sx_xor, sx_xor] at htele
    have hbool : ∀ b₁ b₂ b₃ : Bool, xor (xor b₁ b₂) b₃ = false → xor b₁ b₂ = b₃ := by decide
    exact hbool _ _ _ htele
  · rw [mem_box] at hq
    simp only [not_and_or, not_le] at hq
    by_cases h_bot : q.2 < -(M : ℤ)
    · have hw_box : ∀ (x : Site) (l : List Site), IsWalk Adj x l → (∀ z ∈ x :: l, z ∈ box M) →
          IsWalk (fun u v ↦ Adj u v ∧ -(M : ℤ) ≤ u.2 ∧ -(M : ℤ) ≤ v.2) x l := by
        intro x l hxl hxM
        induction l generalizing x with
        | nil => trivial
        | cons b rest ih =>
          refine ⟨⟨hxl.1, (mem_box.mp (hxM x (by simp))).2.2.1,
            (mem_box.mp (hxM b (by simp))).2.2.1⟩,
            ih b hxl.2 (fun z hz ↦ hxM z (by simp [hz]))⟩
      have htele := sx_telescope
        (R := fun u v ↦ Adj u v ∧ -(M : ℤ) ≤ u.2 ∧ -(M : ℤ) ≤ v.2)
        (K := fun _ ↦ True)
        (f := fun u v ↦ cross q.1 q.2 u v) (g := fun z ↦ decide (z.1 ≤ q.1))
        (fun _ _ _ _ ↦ trivial)
        (fun u v _ ⟨huv, hu2, _⟩ ↦ cross_of_below q.1 q.2 huv (lt_of_lt_of_le h_bot hu2))
        a C trivial (hw_box a C hw hM)
      rw [hclosed, Bool.xor_self] at htele
      exact htele
    · refine sx_false_of_forall fun u hu v hv ↦ ?_
      have huM := mem_box.mp (hM u hu)
      have hvM := mem_box.mp (hM v hv)
      simp only [cross, decide_eq_false_iff_not]
      rcases hq with hq | hq | hq | hq <;> omega

private theorem isWalk_adj_of_openGraph {o : Site → Bool} {a : Site} {l : List Site}
    (h : IsWalk (openGraph o).Adj a l) : IsWalk Adj a l := by
  induction l generalizing a with
  | nil => trivial
  | cons b rest ih => exact ⟨(openGraph_adj.mp h.1).1, ih h.2⟩

private theorem bool_eq_of_xor_false : ∀ b₁ b₂ : Bool, xor b₁ b₂ = false → b₁ = b₂ := by
  decide

private theorem bool_eq_of_xor_cancel :
    ∀ b₁ b₂ b₃ b₄ : Bool, xor b₁ b₂ = b₄ → b₃ = xor b₂ b₄ → b₁ = b₃ := by
  decide

private theorem h_star_step {a : Site} {C : List Site}
    (hw : IsWalk Adj a C) (hclosed : lastOf a C = a)
    {u v : Site} (hu : u ∉ a :: C) (hv : v ∉ a :: C) (hadj : matchingAdjacent u v) :
    sx (cross u.1 u.2) a C = sx (cross v.1 v.2) a C := by
  obtain ⟨vmove, hmove, _⟩ := closed_walk_parity_ops hw hclosed
  have ha_ne : ∀ z, z ∉ a :: C → a ≠ z ∧ z ∉ C := fun z hz ↦
    ⟨fun e ↦ hz (e ▸ List.mem_cons_self), fun hc ↦ hz (List.mem_cons_of_mem a hc)⟩
  have h_up : ∀ x y : ℤ, (x, y + 1) ∉ a :: C → sx (cross x y) a C = sx (cross x (y + 1)) a C := by
    intro x y hmem
    have ⟨hne, hnc⟩ := ha_ne _ hmem
    have h0 : sx (hedge x (y + 1)) a C = false :=
      sx_zero (fun p q hpq ↦ (hedge_ends hpq).1) a C hne hnc
    have vm := vmove x y
    dsimp only at vm
    rw [vm, h0, Bool.xor_false]
  have h_right : ∀ x y : ℤ, (x + 1, y) ∉ a :: C → sx (cross x y) a C = sx (cross (x + 1) y) a C := by
    intro x y hmem
    have ⟨hne, hnc⟩ := ha_ne _ hmem
    have h0 : sx (vedge (x + 1) y) a C = false :=
      sx_zero (fun p q hpq ↦ (vedge_ends hpq).1) a C hne hnc
    have hm := hmove x y
    dsimp only at hm
    rw [h0] at hm
    exact bool_eq_of_xor_false _ _ hm
  have h_diagNE : ∀ x y : ℤ, (x + 1, y + 1) ∉ a :: C →
      sx (cross x y) a C = sx (cross (x + 1) (y + 1)) a C := by
    intro x y hmem
    have ⟨hne, hnc⟩ := ha_ne _ hmem
    have hh : sx (hedge x (y + 1)) a C = false :=
      sx_zero (fun p q hpq ↦ (hedge_ends hpq).2) a C hne hnc
    have hv' : sx (vedge (x + 1) (y + 1)) a C = false :=
      sx_zero (fun p q hpq ↦ (vedge_ends hpq).1) a C hne hnc
    have e1 := vmove x y
    have e2 := hmove x (y + 1)
    dsimp only at e1 e2
    rw [hh, Bool.xor_false] at e1
    rw [hv'] at e2
    exact e1.trans (bool_eq_of_xor_false _ _ e2)
  have h_diagSE : ∀ x y : ℤ, (x, y + 1) ∉ a :: C → (x + 1, y) ∉ a :: C →
      sx (cross x (y + 1)) a C = sx (cross (x + 1) y) a C := by
    intro x y h1 h2
    exact (h_up x y h1).symm.trans (h_right x y h2)
  obtain ⟨ux, uy⟩ := u
  obtain ⟨vx, vy⟩ := v
  simp only [matchingAdjacent, ne_eq, Prod.mk.injEq] at hadj
  have hd : (vx = ux ∧ vy = uy + 1) ∨ (vx = ux ∧ vy + 1 = uy) ∨
      (vx = ux + 1 ∧ vy = uy) ∨ (vx + 1 = ux ∧ vy = uy) ∨
      (vx = ux + 1 ∧ vy = uy + 1) ∨ (vx + 1 = ux ∧ vy + 1 = uy) ∨
      (vx = ux + 1 ∧ vy + 1 = uy) ∨ (vx + 1 = ux ∧ vy = uy + 1) := by omega
  rcases hd with h | h | h | h | h | h | h | h
  · rw [h.1, h.2] at hv ⊢; exact h_up ux uy hv
  · have hy : uy = vy + 1 := by omega
    rw [← h.1, hy] at hu ⊢; exact (h_up vx vy hu).symm
  · rw [h.1, h.2] at hv ⊢; exact h_right ux uy hv
  · have hx : ux = vx + 1 := by omega
    rw [hx, ← h.2] at hu ⊢; exact (h_right vx vy hu).symm
  · rw [h.1, h.2] at hv ⊢; exact h_diagNE ux uy hv
  · have hx : ux = vx + 1 := by omega
    have hy : uy = vy + 1 := by omega
    rw [hx, hy] at hu ⊢; exact (h_diagNE vx vy hu).symm
  · have hy : uy = vy + 1 := by omega
    rw [h.1] at hv ⊢; rw [hy] at hu ⊢; exact h_diagSE ux vy hu hv
  · have hx : ux = vx + 1 := by omega
    have hy : vy = uy + 1 := h.2
    rw [hx] at hu ⊢; rw [hy] at hv ⊢; exact (h_diagSE vx uy hv hu).symm

private theorem col_walk_const {a : Site} {C : List Site}
    (hw : IsWalk Adj a C) (hclosed : lastOf a C = a) (x : ℤ) {y₁ y₂ : ℤ} (hy : y₁ ≤ y₂)
    (hh : ∀ y : ℤ, y₁ ≤ y → y < y₂ → sx (hedge x (y + 1)) a C = false) :
    sx (cross x y₁) a C = sx (cross x y₂) a C := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, y₂ = y₁ + k := ⟨(y₂ - y₁).toNat, by omega⟩
  subst hk
  clear hy
  induction k generalizing y₁ with
  | zero => simp
  | succ m ih =>
    have vmove := (closed_walk_parity_ops hw hclosed).1
    have h0 : sx (hedge x (y₁ + 1)) a C = false := hh y₁ le_rfl (by omega)
    have hstep : sx (cross x y₁) a C = sx (cross x (y₁ + 1)) a C := by
      dsimp only at vmove
      rw [vmove x y₁, h0, Bool.xor_false]
    have hrest : sx (cross x (y₁ + 1)) a C = sx (cross x (y₁ + ((m + 1 : ℕ) : ℤ))) a C := by
      rw [show (y₁ + ((m + 1 : ℕ) : ℤ)) = (y₁ + 1) + m from by omega]
      exact ih (y₁ := y₁ + 1) fun y h1 h2 ↦ hh y (by omega) (by omega)
    exact hstep.trans hrest

private theorem row_walk_const {a : Site} {C : List Site}
    (hw : IsWalk Adj a C) (hclosed : lastOf a C = a) (y : ℤ) {x₁ x₂ : ℤ} (hx : x₁ ≤ x₂)
    (hv : ∀ x : ℤ, x₁ ≤ x → x < x₂ → sx (vedge (x + 1) y) a C = false) :
    sx (cross x₁ y) a C = sx (cross x₂ y) a C := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, x₂ = x₁ + k := ⟨(x₂ - x₁).toNat, by omega⟩
  subst hk
  clear hx
  induction k generalizing x₁ with
  | zero => simp
  | succ m ih =>
    have hmove := (closed_walk_parity_ops hw hclosed).2.1
    have h0 : sx (vedge (x₁ + 1) y) a C = false := hv x₁ le_rfl (by omega)
    have hstep : sx (cross x₁ y) a C = sx (cross (x₁ + 1) y) a C := by
      have hm := hmove x₁ y
      dsimp only at hm
      rw [h0] at hm
      exact bool_eq_of_xor_false _ _ hm
    have hrest : sx (cross (x₁ + 1) y) a C = sx (cross (x₁ + ((m + 1 : ℕ) : ℤ)) y) a C := by
      rw [show (x₁ + ((m + 1 : ℕ) : ℤ)) = (x₁ + 1) + m from by omega]
      exact ih (x₁ := x₁ + 1) fun x h1 h2 ↦ hv x (by omega) (by omega)
    exact hstep.trans hrest

private theorem no_openTB_and_closedStarLR {N : ℕ} (hN : 3 ≤ N) {o : Site → Bool}
    (hbox : ∀ z ∈ box N, o z = false)
    {wT wB wL wR : Site} (hwT : wT ∈ topS N) (hwB : wB ∈ botS N)
    (hwL : wL ∈ leftC N) (hwR : wR ∈ rightC N)
    {P_out : List Site} (hP_walk : IsWalk (openGraph o).Adj wB P_out)
    (hP_last : lastOf wB P_out = wT)
    (hL_inf : Set.Infinite {y | (withinGraph (closedStarGraph o) (↑(box N) : Set Site)ᶜ).Reachable wL y})
    (hR_inf : Set.Infinite {y | (withinGraph (closedStarGraph o) (↑(box N) : Set Site)ᶜ).Reachable wR y}) :
    False := by
  obtain ⟨xT, yT⟩ := wT
  obtain ⟨xB, yB⟩ := wB
  rw [mem_topS] at hwT
  rw [mem_botS] at hwB
  simp only at hwT hwB
  obtain ⟨hxT1, hxT2, rfl⟩ := hwT
  obtain ⟨hxB1, hxB2, rfl⟩ := hwB
  have hP_Adj : IsWalk Adj (xB, -(N : ℤ) - 1) P_out := isWalk_adj_of_openGraph hP_walk
  have hP_open : ∀ z ∈ (xB, -(N : ℤ) - 1) :: P_out, o z = true := by
    have hhead : o (xB, -(N : ℤ) - 1) = true := by
      cases P_out with
      | nil => simp [lastOf] at hP_last; omega
      | cons b rest => exact (openGraph_adj.mp hP_walk.1).2.1
    have htail : ∀ z ∈ P_out, o z = true :=
      walk_forall (fun _ _ h ↦ (openGraph_adj.mp h).2.2) (xB, -(N : ℤ) - 1) P_out hP_walk
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact hhead
    · exact htail z hz'
  have hP_outBox : ∀ z ∈ (xB, -(N : ℤ) - 1) :: P_out, z ∉ box N := by
    intro z hz hzbox
    have h1 := hP_open z hz
    have h2 := hbox z hzbox
    simp_all
  have hPin := innerPath_walk_and_last N (xT := xT) (xB := xB)
  let C : List Site := P_out ++ innerPath N xT xB
  have hC_walk_and_last := walk_append hP_Adj (hP_last ▸ hPin.1)
  have hC_walk : IsWalk Adj (xB, -(N : ℤ) - 1) C := hC_walk_and_last.1
  have hC_closed : lastOf (xB, -(N : ℤ) - 1) C = (xB, -(N : ℤ) - 1) := by
    rw [hC_walk_and_last.2, hP_last, hPin.2]
  have hC_disj_closed : ∀ z ∈ (xB, -(N : ℤ) - 1) :: C, z ∈ box N ∨ o z = true := by
    intro z hz
    rw [show (xB, -(N : ℤ) - 1) :: C = ((xB, -(N : ℤ) - 1) :: P_out) ++ innerPath N xT xB from rfl,
      List.mem_append] at hz
    rcases hz with hz1 | hz2
    · exact Or.inr (hP_open z hz1)
    · rcases innerPath_mem N ⟨hxT1, hxT2⟩ ⟨hxB1, hxB2⟩ hz2 with h1 | rfl
      · exact Or.inl h1
      · exact Or.inr (hP_open _ List.mem_cons_self)
  let listSites : Finset Site := ((xB, -(N : ℤ) - 1) :: C).toFinset
  let M : ℕ := max (N + 1) (listSites.sup fun z : Site ↦ z.1.natAbs + z.2.natAbs)
  have hC_boxM : ∀ z ∈ (xB, -(N : ℤ) - 1) :: C, z ∈ box M := by
    intro z hz
    have hle : z.1.natAbs + z.2.natAbs ≤ listSites.sup fun w : Site ↦ w.1.natAbs + w.2.natAbs :=
      Finset.le_sup (f := fun w : Site ↦ w.1.natAbs + w.2.natAbs) (show z ∈ listSites from List.mem_toFinset.mpr hz)
    rw [mem_box]
    omega
  let h : Site → Bool := fun z ↦ sx (cross z.1 z.2) (xB, -(N : ℤ) - 1) C
  obtain ⟨vmove, hmove, h_out⟩ := closed_walk_parity_ops hC_walk hC_closed
  have h_zero_of_inf : ∀ w ∈ box M,
      Set.Infinite {y | (withinGraph (closedStarGraph o) (↑(box N) : Set Site)ᶜ).Reachable w y} →
      h w = false := by
    intro w hwM hinf
    obtain ⟨y, hy_reach, hy_out⟩ := (hinf.sdiff (box (M + 2)).finite_toSet).nonempty
    have hne_wy : w ≠ y := fun e ↦ hy_out (e ▸ box_mono (by omega : M ≤ M + 2) hwM)
    obtain ⟨π⟩ := hy_reach
    have hπ_prop : ∀ v ∈ π.support, v ∉ (xB, -(N : ℤ) - 1) :: C := by
      have hsupp : ∀ v ∈ π.support, v ∉ box N ∧ o v = false := by
        intro v hv
        cases π with
        | nil => exact absurd rfl hne_wy
        | @cons a b c hab rest =>
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact ⟨(withinGraph_adj.mp hab).2.1, (closedStarGraph_adj.mp (withinGraph_adj.mp hab).1).2.1⟩
          · have step_mem : ∀ {s t : Site}
                (q : (withinGraph (closedStarGraph o) (↑(box N) : Set Site)ᶜ).Walk s t)
                (hs : s ∉ box N ∧ o s = false) (v : Site), v ∈ q.support → v ∉ box N ∧ o v = false := by
              intro s t q hs v hvq
              induction q with
              | nil => rw [Walk.support_nil, List.mem_singleton] at hvq; subst hvq; exact hs
              | @cons a' b' c' hab' q' ih =>
                rcases List.mem_cons.mp hvq with rfl | hvq'
                · exact hs
                · exact ih ⟨(withinGraph_adj.mp hab').2.2,
                    (closedStarGraph_adj.mp (withinGraph_adj.mp hab').1).2.2⟩ hvq'
            exact step_mem rest ⟨(withinGraph_adj.mp hab).2.2,
              (closedStarGraph_adj.mp (withinGraph_adj.mp hab).1).2.2⟩ v hv'
      intro v hv_supp hvC
      rcases hC_disj_closed v hvC with h1 | h2
      · exact (hsupp v hv_supp).1 h1
      · exact Bool.noConfusion ((hsupp v hv_supp).2.symm.trans h2)
    have hconst : ∀ {s t : Site}
        (q : (withinGraph (closedStarGraph o) (↑(box N) : Set Site)ᶜ).Walk s t),
        (∀ v ∈ q.support, v ∉ (xB, -(N : ℤ) - 1) :: C) → h s = h t := by
      intro s t q hq
      induction q with
      | nil => rfl
      | @cons a' b' c' hab' q' ih =>
        have ha' : a' ∉ (xB, -(N : ℤ) - 1) :: C := hq a' (by simp)
        have hb' : b' ∉ (xB, -(N : ℤ) - 1) :: C := hq b' (by simp)
        have hadj' : matchingAdjacent a' b' := (closedStarGraph_adj.mp (withinGraph_adj.mp hab').1).1
        exact (h_star_step hC_walk hC_closed ha' hb' hadj').trans
          (ih fun v hv ↦ hq v (by simp [hv]))
    exact (hconst π hπ_prop).trans (h_out M hC_boxM y hy_out)
  have hwL_boxM : wL ∈ box M := by
    rw [mem_leftC] at hwL
    rw [mem_box]; omega
  have hwR_boxM : wR ∈ box M := by
    rw [mem_rightC] at hwR
    rw [mem_box]; omega
  have hwL_false : h wL = false := h_zero_of_inf wL hwL_boxM hL_inf
  have hwR_false : h wR = false := h_zero_of_inf wR hwR_boxM hR_inf
  have hnotC : ∀ {w : Site}
      (hw_inf : Set.Infinite {y | (withinGraph (closedStarGraph o) (↑(box N) : Set Site)ᶜ).Reachable w y})
      (hwM : w ∈ box M), w ∉ (xB, -(N : ℤ) - 1) :: C := by
    intro w hw_inf hwM hwC
    obtain ⟨y, hy_reach, hy_out⟩ := (hw_inf.sdiff (box (M + 2)).finite_toSet).nonempty
    have hne : w ≠ y := fun e ↦ hy_out (e ▸ box_mono (by omega : M ≤ M + 2) hwM)
    obtain ⟨π⟩ := hy_reach
    cases π with
    | nil => exact hne rfl
    | @cons _ b _ hab _ =>
      have hw_out := (withinGraph_adj.mp hab).2.1
      have hw_cl := (closedStarGraph_adj.mp (withinGraph_adj.mp hab).1).2.1
      rcases hC_disj_closed w hwC with h1 | h2
      · exact hw_out h1
      · exact Bool.noConfusion (hw_cl.symm.trans h2)
  have hwL_notC : wL ∉ (xB, -(N : ℤ) - 1) :: C := hnotC hL_inf hwL_boxM
  have hwR_notC : wR ∉ (xB, -(N : ℤ) - 1) :: C := hnotC hR_inf hwR_boxM
  have hP_sx_box : ∀ f : Site → Site → Bool,
      (∀ u v : Site, f u v = true → u ∈ box N ∨ v ∈ box N) →
      sx f (xB, -(N : ℤ) - 1) P_out = false := by
    intro f hf
    clear hP_last hPin hC_walk hC_closed hC_disj_closed hC_boxM hwL_false hwR_false hwL_notC hwR_notC
    have aux : ∀ a : Site, ∀ l : List Site, (∀ z ∈ a :: l, z ∉ box N) → sx f a l = false := by
      intro a l hl
      induction l generalizing a with
      | nil => rfl
      | cons b rest ih =>
        simp only [sx]
        have hf0 : f a b = false := by
          by_contra hc
          rcases hf a b (Bool.eq_true_of_not_eq_false hc) with h1 | h2
          · exact hl a (by simp) h1
          · exact hl b (by simp) h2
        rw [hf0, ih b (fun z hz ↦ hl z (by simp [hz]))]
        rfl
    exact aux (xB, -(N : ℤ) - 1) P_out hP_outBox
  have hC_sx_inner : ∀ f : Site → Site → Bool,
      (∀ u v : Site, f u v = true → u ∈ box N ∨ v ∈ box N) →
      sx f (xB, -(N : ℤ) - 1) C = sx f (xT, (N : ℤ) + 1) (innerPath N xT xB) := by
    intro f hf
    dsimp only [C]
    rw [sx_append, hP_last, hP_sx_box f hf, Bool.false_xor]
  have h_in_box : ∀ {u v q : Site}, (u = q ∨ v = q) → q ∈ box N → u ∈ box N ∨ v ∈ box N := by
    rintro u v q (rfl | rfl) hq <;> [exact Or.inl hq; exact Or.inr hq]
  obtain ⟨s_hN, s_vN, s_hL, s_hR, s_hRN, s_v0⟩ := sx_innerPath_values N (by omega) ⟨hxT1, hxT2⟩ ⟨hxB1, hxB2⟩
  have hh_colL : ∀ {y₁ y₂ : ℤ}, -(N : ℤ) ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ (N : ℤ) - 1 →
      h (-N, y₁) = h (-N, y₂) := by
    intro y₁ y₂ hy1 hy12 hy2
    refine col_walk_const hC_walk hC_closed (-N) hy12 fun y h1 h2 ↦ ?_
    rw [hC_sx_inner _ (fun u v huv ↦ h_in_box (hedge_ends huv).1 (by rw [mem_box]; omega))]
    exact s_hL y (by omega) (by omega)
  have h_wL_eq : h wL = h (-N, 0) := by
    rw [mem_leftC] at hwL
    rcases hwL with ⟨hwL1, hwL2, hwL3⟩
    have hwL_eq : wL = (-(N : ℤ) - 1, wL.2) := Prod.ext hwL1 rfl
    rw [hwL_eq] at hwL_false hwL_notC ⊢
    by_cases hy_top : wL.2 = (N : ℤ) + 1
    · rw [hy_top] at hwL_notC ⊢
      have hv1 : h (-(N : ℤ) - 1, (N : ℤ) + 1) = h (-(N : ℤ) - 1, N) := by
        have h0 : sx (hedge (-(N : ℤ) - 1) ((N : ℤ) + 1)) (xB, -(N : ℤ) - 1) C = false :=
          sx_zero (fun p q hpq ↦ (hedge_ends hpq).1) _ C
            (fun e ↦ hwL_notC (e ▸ List.mem_cons_self))
            (fun hc ↦ hwL_notC (List.mem_cons_of_mem _ hc))
        have vm := vmove (-(N : ℤ) - 1) N
        dsimp only at vm
        rw [h0, Bool.xor_false] at vm
        exact vm.symm
      have hm1 : xor (h (-(N : ℤ) - 1, N)) (h (-N, N)) = decide (xT = -(N : ℤ)) := by
        have hm := hmove (-(N : ℤ) - 1) N
        dsimp only at hm
        rw [show (-(N : ℤ) - 1 + 1) = -(N : ℤ) from by omega] at hm
        rw [hm, hC_sx_inner _ (fun u v huv ↦ h_in_box (vedge_ends huv).1 (by rw [mem_box]; omega))]
        simpa using s_vN N (by omega) le_rfl
      have vm2 : h (-N, (N : ℤ) - 1) = xor (h (-N, N)) (decide (xT = -(N : ℤ))) := by
        have vm := vmove (-N) ((N : ℤ) - 1)
        dsimp only at vm
        rw [show (N : ℤ) - 1 + 1 = N from by omega] at vm
        change h (-N, (N : ℤ) - 1) = xor (h (-N, N)) (sx (hedge (-N) N) (xB, -(N : ℤ) - 1) C) at vm
        rw [vm, hC_sx_inner _ (fun u v huv ↦ h_in_box (hedge_ends huv).1 (by rw [mem_box]; omega)), s_hN]
      exact hv1.trans ((bool_eq_of_xor_cancel _ _ _ _ hm1 vm2).trans
        (hh_colL (by omega : -(N : ℤ) ≤ 0) (by omega : (0 : ℤ) ≤ (N : ℤ) - 1) le_rfl).symm)
    · by_cases hy_N : wL.2 = (N : ℤ)
      · rw [hy_N]
        have hm1 : xor (h (-(N : ℤ) - 1, N)) (h (-N, N)) = decide (xT = -(N : ℤ)) := by
          have hm := hmove (-(N : ℤ) - 1) N
          dsimp only at hm
          rw [show (-(N : ℤ) - 1 + 1) = -(N : ℤ) from by omega] at hm
          rw [hm, hC_sx_inner _ (fun u v huv ↦ h_in_box (vedge_ends huv).1 (by rw [mem_box]; omega))]
          simpa using s_vN N (by omega) le_rfl
        have vm2 : h (-N, (N : ℤ) - 1) = xor (h (-N, N)) (decide (xT = -(N : ℤ))) := by
          have vm := vmove (-N) ((N : ℤ) - 1)
          dsimp only at vm
          rw [show (N : ℤ) - 1 + 1 = N from by omega] at vm
          change h (-N, (N : ℤ) - 1) = xor (h (-N, N)) (sx (hedge (-N) N) (xB, -(N : ℤ) - 1) C) at vm
          rw [vm, hC_sx_inner _ (fun u v huv ↦ h_in_box (hedge_ends huv).1 (by rw [mem_box]; omega)), s_hN]
        exact (bool_eq_of_xor_cancel _ _ _ _ hm1 vm2).trans
          (hh_colL (by omega : -(N : ℤ) ≤ 0) (by omega : (0 : ℤ) ≤ (N : ℤ) - 1) le_rfl).symm
      · have hm1 : h (-(N : ℤ) - 1, wL.2) = h (-N, wL.2) := by
          have hm := hmove (-(N : ℤ) - 1) wL.2
          dsimp only at hm
          rw [show (-(N : ℤ) - 1 + 1) = -(N : ℤ) from by omega] at hm
          have h0 : sx (vedge (-N) wL.2) (xB, -(N : ℤ) - 1) C = false := by
            rw [hC_sx_inner _ (fun u v huv ↦ h_in_box (vedge_ends huv).1 (by rw [mem_box]; omega))]
            simp [s_vN wL.2 hwL2 (by omega), hy_N]
          rw [h0] at hm
          exact bool_eq_of_xor_false _ _ hm
        by_cases hy0 : wL.2 ≤ 0
        · exact hm1.trans (hh_colL hwL2 hy0 (by omega))
        · exact hm1.trans (hh_colL (by omega) (by omega) (by omega)).symm
  have hh_colR : ∀ {y₁ y₂ : ℤ}, -(N : ℤ) ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ N →
      h (N, y₁) = h (N, y₂) := by
    intro y₁ y₂ hy1 hy12 hy2
    refine col_walk_const hC_walk hC_closed N hy12 fun y h1 h2 ↦ ?_
    rw [hC_sx_inner _ (fun u v huv ↦ h_in_box (hedge_ends huv).1 (by rw [mem_box]; omega))]
    exact s_hR y (by omega) (by omega)
  have h_wR_eq : h wR = h (N, 0) := by
    rw [mem_rightC] at hwR
    rcases hwR with ⟨hwR1, hwR2, hwR3⟩
    have hwR_eq : wR = ((N : ℤ) + 1, wR.2) := Prod.ext hwR1 rfl
    rw [hwR_eq] at hwR_false hwR_notC ⊢
    have hm1 : h ((N : ℤ) + 1, wR.2) = h (N, wR.2) := by
      have hm := hmove N wR.2
      dsimp only at hm
      have h0 : sx (vedge (N + 1) wR.2) (xB, -(N : ℤ) - 1) C = false :=
        sx_zero (fun p q hpq ↦ (vedge_ends hpq).1) _ C
          (fun e ↦ hwR_notC (e ▸ List.mem_cons_self))
          (fun hc ↦ hwR_notC (List.mem_cons_of_mem _ hc))
      rw [h0] at hm
      exact (bool_eq_of_xor_false _ _ hm).symm
    by_cases hy_bot : wR.2 = -(N : ℤ) - 1
    · rw [hy_bot] at hm1 ⊢
      have vm1 : h (N, -(N : ℤ) - 1) = h (N, -N) := by
        have vm := vmove N (-(N : ℤ) - 1)
        dsimp only at vm
        rw [show (-(N : ℤ) - 1 + 1) = -(N : ℤ) from by omega] at vm
        have h0 : sx (hedge N (-N)) (xB, -(N : ℤ) - 1) C = false := by
          rw [hC_sx_inner _ (fun u v huv ↦ h_in_box (hedge_ends huv).1 (by rw [mem_box]; omega))]
          exact s_hRN
        rw [h0, Bool.xor_false] at vm
        exact vm
      exact hm1.trans (vm1.trans (hh_colR le_rfl (by omega) (by omega)))
    · by_cases hy0 : wR.2 ≤ 0
      · exact hm1.trans (hh_colR (by omega) hy0 (by omega))
      · exact hm1.trans (hh_colR (by omega) (by omega) hwR3).symm
  have h_row_L : h (-N, 0) = h (-1, 0) := by
    refine row_walk_const hC_walk hC_closed 0 (by omega) fun x h1 h2 ↦ ?_
    rw [hC_sx_inner _ (fun u v huv ↦ h_in_box (vedge_ends huv).1 (by rw [mem_box]; omega))]
    rw [s_v0 x (by omega) (by omega)]
    simp; omega
  have h_row_M : xor (h (-1, 0)) (h (0, 0)) = true := by
    have hm := hmove (-1) 0
    dsimp only at hm
    rw [show (-1 : ℤ) + 1 = 0 from by omega] at hm
    rw [hm, hC_sx_inner _ (fun u v huv ↦ h_in_box (vedge_ends huv).1 (by rw [mem_box]; omega))]
    have hs := s_v0 (-1) (by omega) (by omega)
    simpa using hs
  have h_row_R : h (0, 0) = h (N, 0) := by
    refine row_walk_const hC_walk hC_closed 0 (by omega) fun x h1 h2 ↦ ?_
    rw [hC_sx_inner _ (fun u v huv ↦ h_in_box (vedge_ends huv).1 (by rw [mem_box]; omega))]
    rw [s_v0 x (by omega) (by omega)]
    simp; omega
  rw [h_wL_eq, h_row_L] at hwL_false
  rw [h_wR_eq, ← h_row_R] at hwR_false
  rw [hwL_false, hwR_false] at h_row_M
  simp at h_row_M

end TopologicalContradiction

section MainTheorems

private theorem armInf_dependsOutsideBox (G : (Site → Bool) → SimpleGraph Site)
    (hG : ∀ o o' u v, o u = o' u → o v = o' v → ((G o).Adj u v ↔ (G o').Adj u v))
    (N : ℕ) (B : Finset Site) (p : unitInterval) :
    ∀ u v : Ranks, (∀ z ∈ (↑(box N) : Set Site)ᶜ, u z = v z) →
      armInf G N B (occupiedAt p u) → armInf G N B (occupiedAt p v) := by
  intro u v heq ⟨w, hwB, hinf⟩
  refine ⟨w, hwB, hinf.mono fun y hy ↦ ?_⟩
  have hle : withinGraph (G (occupiedAt p u)) (↑(box N) : Set Site)ᶜ ≤
      withinGraph (G (occupiedAt p v)) (↑(box N) : Set Site)ᶜ := by
    intro a b hab
    simp only [withinGraph_adj] at hab ⊢
    have ha : occupiedAt p u a = occupiedAt p v a := by simp [occupiedAt, heq a hab.2.1]
    have hb : occupiedAt p u b = occupiedAt p v b := by simp [occupiedAt, heq b hab.2.2]
    exact ⟨(hG _ _ a b ha hb).mp hab.1, hab.2⟩
  exact SimpleGraph.Reachable.mono hle hy

private theorem midpoint_mem (a b : unitInterval) :
    ((a : ℝ) + 1 - b) / 2 ∈ unitInterval := by
  have := a.2; have := b.2
  simp only [Set.mem_Icc] at *
  constructor <;> linarith

/-- **Zhang's duality inequality**: `1 ≤ p_c + p_c*`. -/
theorem one_le_critical_add_matching_of_uniqueness :
    1 ≤ (criticalProbability : ℝ) + (matchingCritical : ℝ) := by
  by_contra hlt
  push Not at hlt
  let p : unitInterval := ⟨_, midpoint_mem criticalProbability matchingCritical⟩
  have h1 : criticalProbability < p := by
    show (criticalProbability : ℝ) < ((criticalProbability : ℝ) + 1 - matchingCritical) / 2
    linarith
  have h2 : matchingCritical < σ p := by
    show (matchingCritical : ℝ) < 1 - ((criticalProbability : ℝ) + 1 - matchingCritical) / 2
    linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_le_of_lt criticalProbability.2.1 h1
  have hp_lt1 : (p : ℝ) < 1 := by
    show ((criticalProbability : ℝ) + 1 - matchingCritical) / 2 < 1
    have := matchingCritical.2.1
    linarith
  have hθ : 0 < theta p := criticalProbability_lt_imp_pos_theta h1
  have hθs : 0 < matchingTheta (σ p) := matchingCritical_lt_imp_pos_matchingTheta h2
  have hE1 := infCluster_exists_ae_one p hθ
  have hE2 := infStar_exists_ae_one p hθs
  let Eo : ℕ → Set Ranks := fun r ↦ {u : Ranks | ∃ x ∈ box r, infCluster (occupiedAt p u) x}
  let Ec : ℕ → Set Ranks := fun r ↦ {u : Ranks | ∃ x ∈ box r, infStar (occupiedAt p u) x}
  have ho_mono : Monotone Eo := by
    rintro r₁ r₂ hr u ⟨x, hx, hinf⟩
    exact ⟨x, box_mono hr hx, hinf⟩
  have hc_mono : Monotone Ec := by
    rintro r₁ r₂ hr u ⟨x, hx, hinf⟩
    exact ⟨x, box_mono hr hx, hinf⟩
  have ho_union : (⋃ r : ℕ, Eo r) = {u : Ranks | ∃ x : Site, infCluster (occupiedAt p u) x} := by
    ext u
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Eo]
    constructor
    · rintro ⟨_, x, _, hx⟩; exact ⟨x, hx⟩
    · rintro ⟨x, hx⟩; exact ⟨x.1.natAbs + x.2.natAbs, x, by rw [mem_box]; omega, hx⟩
  have hc_union : (⋃ r : ℕ, Ec r) = {u : Ranks | ∃ x : Site, infStar (occupiedAt p u) x} := by
    ext u
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Ec]
    constructor
    · rintro ⟨_, x, _, hx⟩; exact ⟨x, hx⟩
    · rintro ⟨x, hx⟩; exact ⟨x.1.natAbs + x.2.natAbs, x, by rw [mem_box]; omega, hx⟩
  have ho_tend : Tendsto (fun r ↦ marks.real (Eo r)) atTop (𝓝 1) := by
    have h := tendsto_measure_iUnion_atTop (μ := marks) ho_mono
    rw [ho_union] at h
    have h1m : marks {u : Ranks | ∃ x : Site, infCluster (occupiedAt p u) x} = 1 :=
      (ENNReal.toReal_eq_one_iff _).mp (by simpa [measureReal_def] using hE1)
    rw [h1m] at h
    exact (ENNReal.tendsto_toReal (by simp)).comp h
  have hc_tend : Tendsto (fun r ↦ marks.real (Ec r)) atTop (𝓝 1) := by
    have h := tendsto_measure_iUnion_atTop (μ := marks) hc_mono
    rw [hc_union] at h
    have h1m : marks {u : Ranks | ∃ x : Site, infStar (occupiedAt p u) x} = 1 :=
      (ENNReal.toReal_eq_one_iff _).mp (by simpa [measureReal_def] using hE2)
    rw [h1m] at h
    exact (ENNReal.tendsto_toReal (by simp)).comp h
  have hev : ∀ᶠ r in atTop, 1 - 1 / 10000 < marks.real (Eo r) ∧ 1 - 1 / 10000 < marks.real (Ec r) :=
    (ho_tend.eventually (lt_mem_nhds (by norm_num))).and
      (hc_tend.eventually (lt_mem_nhds (by norm_num)))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
  let N := max N₀ 3
  have hN3 : 3 ≤ N := le_max_right N₀ 3
  obtain ⟨hEoN, hEcN⟩ := hN₀ N (le_max_left N₀ 3)
  obtain ⟨hOT, hOB⟩ := open_arms_ge_nine_tenths p N hEoN
  obtain ⟨hCL, hCR⟩ := closed_arms_ge_nine_tenths p N hEcN
  let OT : Set Ranks := {u : Ranks | armInf openGraph N (topS N) (occupiedAt p u)}
  let OB : Set Ranks := {u : Ranks | armInf openGraph N (botS N) (occupiedAt p u)}
  let CL : Set Ranks := {u : Ranks | armInf closedStarGraph N (leftC N) (occupiedAt p u)}
  let CR : Set Ranks := {u : Ranks | armInf closedStarGraph N (rightC N) (occupiedAt p u)}
  have hmOT := armInf_measurable openGraph openGraph_local N (topS N) p
  have hmOB := armInf_measurable openGraph openGraph_local N (botS N) p
  have hmCL := armInf_measurable closedStarGraph closedStarGraph_local N (leftC N) p
  have hmCR := armInf_measurable closedStarGraph closedStarGraph_local N (rightC N) p
  let E : Set Ranks := OT ∩ OB ∩ CL ∩ CR
  have hmE : MeasurableSet E := ((hmOT.inter hmOB).inter hmCL).inter hmCR
  have hE_pos : 0 < marks.real E := by
    have hc_eq : Eᶜ = OTᶜ ∪ OBᶜ ∪ CLᶜ ∪ CRᶜ := by
      ext u; simp [E]
    have h_union : marks.real (Eᶜ) ≤ marks.real (OTᶜ) + marks.real (OBᶜ) +
        marks.real (CLᶜ) + marks.real (CRᶜ) := by
      rw [hc_eq]
      have u1 := measureReal_union_le (μ := marks) (OTᶜ ∪ OBᶜ ∪ CLᶜ) (CRᶜ)
      have u2 := measureReal_union_le (μ := marks) (OTᶜ ∪ OBᶜ) (CLᶜ)
      have u3 := measureReal_union_le (μ := marks) (OTᶜ) (OBᶜ)
      linarith
    have hcOT : marks.real (OTᶜ) ≤ 1 / 10 := by rw [measureReal_compl hmOT, probReal_univ]; linarith
    have hcOB : marks.real (OBᶜ) ≤ 1 / 10 := by rw [measureReal_compl hmOB, probReal_univ]; linarith
    have hcCL : marks.real (CLᶜ) ≤ 1 / 10 := by rw [measureReal_compl hmCL, probReal_univ]; linarith
    have hcCR : marks.real (CRᶜ) ≤ 1 / 10 := by rw [measureReal_compl hmCR, probReal_univ]; linarith
    have hcE : marks.real (Eᶜ) ≤ 4 / 10 := by linarith
    rw [measureReal_compl hmE, probReal_univ] at hcE
    linarith
  let CloseBox : Set Ranks := pattern p (box N) ∅
  have hmCB : MeasurableSet CloseBox := pattern_measurable p (box N) ∅
  have hCB_mass : marks.real CloseBox = (1 - (p : ℝ)) ^ (box N).card := by
    have h := pattern_mass p (s := box N) (a := ∅) (Finset.empty_subset _)
    simpa [CloseBox] using h
  have hCB_pos : 0 < marks.real CloseBox := by
    rw [hCB_mass]
    exact pow_pos (sub_pos.mpr hp_lt1) _
  have dE : ∀ u v : Ranks, (∀ z ∈ (↑(box N) : Set Site)ᶜ, u z = v z) → u ∈ E → v ∈ E := by
    intro u v heq ⟨⟨⟨hu1, hu2⟩, hu3⟩, hu4⟩
    exact ⟨⟨⟨armInf_dependsOutsideBox openGraph openGraph_local N (topS N) p u v heq hu1,
      armInf_dependsOutsideBox openGraph openGraph_local N (botS N) p u v heq hu2⟩,
      armInf_dependsOutsideBox closedStarGraph closedStarGraph_local N (leftC N) p u v heq hu3⟩,
      armInf_dependsOutsideBox closedStarGraph closedStarGraph_local N (rightC N) p u v heq hu4⟩
  have dCB : ∀ u v : Ranks, (∀ z ∈ ((↑(box N) : Set Site)ᶜ)ᶜ, u z = v z) →
      u ∈ CloseBox → v ∈ CloseBox := by
    intro u v heq hu
    rw [compl_compl] at heq
    rw [pattern_mem] at hu ⊢
    intro z hz
    have e : occupiedAt p v z = occupiedAt p u z := by simp [occupiedAt, heq z hz]
    rw [e]; exact hu z hz
  have hind := indep_split (↑(box N) : Set Site)ᶜ hmE hmCB dE dCB
  have hECB_pos : 0 < marks.real (E ∩ CloseBox) := by
    rw [hind]; exact mul_pos hE_pos hCB_pos
  have huniq := ae_atMostOneInf p hp_pos
  let U₁ : Set Ranks := {u : Ranks | atMostOneInf (occupiedAt p u)}
  have huniq_compl : marks.real (U₁ᶜ) = 0 := by
    have hmU : MeasurableSet U₁ := (atLeastKInf_measurable 2 p).compl
    rw [measureReal_compl hmU, probReal_univ, huniq, sub_self]
  have hne : (E ∩ CloseBox ∩ U₁).Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    have hsub : E ∩ CloseBox ⊆ U₁ᶜ := fun u hu hmem ↦ by
      have : u ∈ E ∩ CloseBox ∩ U₁ := ⟨hu, hmem⟩
      rw [h_empty] at this
      exact this
    have hle := measureReal_mono hsub (measure_ne_top marks _)
    rw [huniq_compl] at hle
    linarith
  obtain ⟨u, ⟨⟨⟨⟨hwT_arm, hwB_arm⟩, hwL_arm⟩, hwR_arm⟩, hCB⟩, hU₁⟩ := hne
  let o := occupiedAt p u
  have hbox_closed : ∀ z ∈ box N, o z = false := fun z hz ↦ (pattern_mem.mp hCB) z hz
  obtain ⟨wT, hwT_mem, hwT_inf⟩ := hwT_arm
  obtain ⟨wB, hwB_mem, hwB_inf⟩ := hwB_arm
  obtain ⟨wL, hwL_mem, hwL_inf⟩ := hwL_arm
  obtain ⟨wR, hwR_mem, hwR_inf⟩ := hwR_arm
  have hwT_allInf : infCluster o wT :=
    hwT_inf.mono (fun _ hy ↦ SimpleGraph.Reachable.mono (withinGraph_le _ _) hy)
  have hwB_allInf : infCluster o wB :=
    hwB_inf.mono (fun _ hy ↦ SimpleGraph.Reachable.mono (withinGraph_le _ _) hy)
  have hreach_BT : (openGraph o).Reachable wB wT := by
    by_contra hn
    refine hU₁ ⟨![wB, wT], fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> assumption
    · fin_cases i <;> fin_cases j <;> simp at hij
      · exact hn
      · exact fun h ↦ hn h.symm
  obtain ⟨P_out, hP_walk, hP_last⟩ := (reachable_iff_exists_isWalk _ wB wT).mp hreach_BT
  exact no_openTB_and_closedStarLR hN3 hbox_closed hwT_mem hwB_mem hwL_mem hwR_mem
    hP_walk hP_last hwL_inf hwR_inf

/-- **Half-bound on `ℤ²` site percolation**: `1/2 ≤ p_c`. -/
theorem half_le_critical : (1 / 2 : ℝ) ≤ (criticalProbability : ℝ) := by
  have h1 := one_le_critical_add_matching_of_uniqueness
  have h2 : (matchingCritical : ℝ) ≤ (criticalProbability : ℝ) :=
    matchingCritical_le_criticalProbability
  linarith

end MainTheorems

end SquareSite.Duality

