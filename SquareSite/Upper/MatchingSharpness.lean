module

public import SquareSite.Core.Base
public import SquareSite.FiniteRange.Tail
public import SquareSite.Upper.Susceptibility
public import SquareSite.Duality.SubcriticalCrossing

/-! Sharpness on the eight-neighbour matching lattice, followed by the upper
matching inequality from finite-board crossing duality. -/

public section

open Set MeasureTheory Filter Classical
open scoped Topology

namespace SquareSite.Comparison

private theorem king_iff {z w} : w ∈ matchingNeighbors z ↔ matchingAdjacent z w := by
  rcases z with ⟨x,y⟩
  rcases w with ⟨u,v⟩
  change ((u,v) ∈ (({x-1,x,x+1} : Finset ℤ).product {y-1,y,y+1}).erase (x,y)) ↔ _
  simp [matchingAdjacent, Finset.mem_product, Prod.mk.injEq]
  omega

theorem matching_shift {z w : Site} (t : Site) (h : matchingAdjacent z w) :
    matchingAdjacent (z-t) (w-t) := by
  rcases z with ⟨x,y⟩
  rcases w with ⟨u,v⟩
  rcases t with ⟨i,j⟩
  simp [matchingAdjacent, Prod.mk_sub_mk, Prod.mk.injEq] at h ⊢
  omega

private theorem matching_path {q : unitInterval} {u : Ranks} {z} :
    FiniteRange.Path matchingNeighbors (occupiedAt q u) z ↔ openPath matchingAdjacent (fun v ↦ u v ≤ q) (0,0) z := by
  constructor
  · intro h
    induction h with
    | origin ho => exact ⟨of_decide_eq_true ho, .refl⟩
    | step _ he ho ih => exact ⟨ih.1, ih.2.tail ⟨king_iff.mp he,of_decide_eq_true ho⟩⟩
  · rintro ⟨ho,hr⟩
    induction hr with
    | refl => exact .origin (decide_eq_true ho)
    | tail _ step ih => exact .step ih (king_iff.mpr step.1) (decide_eq_true step.2)

private theorem infinite_eq (q : unitInterval) :
    FiniteRange.infiniteEvent matchingNeighbors q = graphPercolates matchingAdjacent (0,0) q := by
  ext u
  change (Set.ofPred (FiniteRange.Path matchingNeighbors (occupiedAt q u))).Infinite ↔
    (Set.ofPred (openPath matchingAdjacent (fun v ↦ u v ≤ q) (0,0))).Infinite
  have eq : Set.ofPred (FiniteRange.Path matchingNeighbors (occupiedAt q u)) =
      Set.ofPred (openPath matchingAdjacent (fun v ↦ u v ≤ q) (0,0)) := by
    ext z
    exact matching_path
  rw [eq]

private theorem size_eq (q : unitInterval) (n : ℕ) :
    FiniteRange.largeCluster matchingNeighbors q n = matchingSizeEvent q n := by
  ext u
  simp only [FiniteRange.largeCluster, matchingSizeEvent, mem_ofPred_eq, matching_path]

theorem matchingSize_measurable (q : unitInterval) (n : ℕ) : MeasurableSet (matchingSizeEvent q n) :=
  size_eq q n ▸ FiniteRange.largeCluster_measurable matchingNeighbors q n

theorem matching_scaled_tail (q : unitInterval) (hq : q < matchingCritical) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)*marks.real (matchingSizeEvent q n)) atTop (𝓝 0) := by
  obtain ⟨t,hqt,ht⟩ := exists_between hq
  have hz : matchingTheta t = 0 := le_antisymm (le_of_not_gt (fun h ↦
    ht.not_ge (sInf_le (s := {s | 0 < matchingTheta s}) h))) measureReal_nonneg
  have hm : marks.real (FiniteRange.infiniteEvent matchingNeighbors t) = 0 := by rwa [infinite_eq]
  obtain ⟨d,hd,hw⟩ := FiniteRange.certificate_of_extinction hqt
    (lt_of_lt_of_le (show (t : ℝ) < matchingCritical from ht) matchingCritical.2.2) hm
  have hs := FiniteRange.summable_connectivity
    (N := matchingNeighbors) (fun x {_ _} h ↦ king_iff.mpr (matching_shift x (king_iff.mp h))) d hd q hw
  simpa only [size_eq] using FiniteRange.scaled_largeCluster matchingNeighbors q hs

/-- A finite exit witness for the matching graph bounds its infinite-lattice critical density. -/
theorem matching_lower_of_test (d : Finset Site) (hd : (0,0) ∈ d) (q : unitInterval)
    (hw : FiniteRange.potential matchingNeighbors d q < 1) : q ≤ matchingCritical := by
  have hs := FiniteRange.summable_connectivity (N := matchingNeighbors)
    (fun x {_ _} h ↦ king_iff.mpr (matching_shift x (king_iff.mp h))) d hd q hw
  have lim := FiniteRange.scaled_largeCluster matchingNeighbors q hs
  have pos (n : ℕ) : 0 ≤ marks.real (FiniteRange.largeCluster matchingNeighbors q n) := measureReal_nonneg
  have zero : Tendsto (fun n ↦ marks.real (FiniteRange.largeCluster matchingNeighbors q n)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall pos) _ lim
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact le_mul_of_one_le_left (pos n) (by exact_mod_cast hn)
  have extinct : matchingTheta q ≤ 0 := by
    apply ge_of_tendsto zero (Eventually.of_forall (fun n ↦ ?_))
    rw [matchingTheta, ← infinite_eq]
    apply measureReal_mono _ (measure_ne_top _ _)
    intro u hu
    obtain ⟨s,hsub,hcard⟩ := Set.Infinite.exists_subset_card_eq hu (n+1)
    exact ⟨s,by omega,fun z hz ↦ hsub hz⟩
  apply le_sInf
  intro r hr
  by_contra! h
  exact (show 0 < matchingTheta r from hr).not_ge ((Duality.matchingTheta_mono h.le).trans extinct)

end SquareSite.Comparison

namespace SquareSite.Duality
open Comparison

/-- Each matching step changes height by at most one. -/
private theorem path_rows {R : Site → Site → Prop} (hR : ∀ a b, R a b → matchingAdjacent a b)
    {a b : Site} (h : Relation.ReflTransGen R a b) :
    ∀ i, a.2 ≤ i → i ≤ b.2 → ∃ z, Relation.ReflTransGen R a z ∧ z.2 = i := by
  induction h with
  | refl => exact fun i h1 h2 ↦ ⟨_, .refl, le_antisymm h1 h2⟩
  | @tail v w hv he ih =>
    intro i hai hiw
    by_cases h : i ≤ v.2
    · exact ih i hai h
    · have lim := (hR v w he).2.2.2.2
      exact ⟨w, hv.tail he, by omega⟩

private theorem star_cover (q : unitInterval) (n : ℕ) :
    {u : Ranks | closedStarCrossingBT (fun z ↦ !decide (u z ≤ q)) n n} ⊆
      ⋃ x ∈ Finset.Icc (0:ℤ) n,
        (fun (u : Ranks) z ↦ u (z+(x,0))) ⁻¹' matchingSizeEvent q n := by
  rintro u ⟨a,b,ha,h₀,ho,hb,hr⟩
  obtain ⟨ax,ay⟩ := a
  dsimp only at h₀
  subst ay
  let start : Site := (ax,0)
  have rows := path_rows (fun _ _ (he : closedStarStep _ n n _ _) ↦ he.1) hr
  let I := Finset.Icc (0 : ℤ) n
  have pick (i : ℤ) : ∃ w : Site, i ∈ I →
      Relation.ReflTransGen (closedStarStep (fun z ↦ !decide (u z ≤ q)) n n) start w ∧ w.2=i := by
    by_cases hi : i ∈ I
    · obtain ⟨w,hw⟩ := rows i (Finset.mem_Icc.mp hi).1 (hb ▸ (Finset.mem_Icc.mp hi).2)
      exact ⟨w,fun _ ↦ hw⟩
    · exact ⟨start,fun h ↦ (hi h).elim⟩
  choose W hW using pick
  simp only [mem_iUnion]
  refine ⟨ax, Finset.mem_Icc.mpr ⟨ha.1,ha.2.1⟩, I.image (fun i ↦ W i - start), ?_, ?_⟩
  · have inj : Set.InjOn (fun i ↦ W i - start) (I : Set ℤ) := by
      intro i hi j hj he
      rw [← (hW i hi).2, ← (hW j hj).2, sub_left_inj.mp he]
    rw [Finset.card_image_of_injOn inj]
    simp [I, Int.card_Icc]
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    have path := Relation.ReflTransGen.lift
      (r := closedStarStep (fun z ↦ !decide (u z ≤ q)) n n)
      (p := fun a b ↦ matchingAdjacent a b ∧ u (b+start) ≤ q)
      (fun z : Site ↦ z-start)
      (fun v w he ↦ ⟨matching_shift start he.1, by simpa using he.2.2⟩) start (W i) (hW i hi).1
    change Relation.ReflTransGen _ (start-start) (W i-start) at path
    rw [sub_self] at path
    refine ⟨?_, path⟩
    change u (((0,0) : Site)+start) ≤ q
    simpa [start] using ho

theorem star_crossing_size_bound (q : unitInterval) (n : ℕ) :
    starCrossProb q n ≤ (n+1 : ℝ) * marks.real (matchingSizeEvent q n) := by
  let event := fun x : ℤ ↦ (fun (u : Ranks) z ↦ u (z+(x,0))) ⁻¹' matchingSizeEvent q n
  calc
    _ ≤ marks.real (⋃ x ∈ Finset.Icc (0:ℤ) n, event x) := measureReal_mono (star_cover q n) (measure_ne_top _ _)
    _ ≤ ∑ x ∈ Finset.Icc (0:ℤ) n, marks.real (event x) := measureReal_biUnion_finset_le _ _
    _ = ∑ _x ∈ Finset.Icc (0:ℤ) n, marks.real (matchingSizeEvent q n) := by
      apply Finset.sum_congr rfl
      intro x _
      exact (shift_preserving (x,0)).measureReal_preimage (matchingSize_measurable q n).nullMeasurableSet
    _ = _ := by simp [Int.card_Icc]

theorem subcritical_star_crossing (q : unitInterval) (hq : q < matchingCritical) :
    Tendsto (starCrossProb q) atTop (𝓝 0) := by
  let T := fun n ↦ marks.real (matchingSizeEvent q n)
  have h := matching_scaled_tail q hq
  have ht : Tendsto T atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun _ ↦ measureReal_nonneg)) _ h
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact le_mul_of_one_le_left measureReal_nonneg (by exact_mod_cast hn)
  apply squeeze_zero (fun _ ↦ measureReal_nonneg) (star_crossing_size_bound q)
  simpa only [add_mul, one_mul, add_zero] using h.add ht

theorem critical_sum_upper : (criticalProbability : ℝ) + (matchingCritical : ℝ) ≤ 1 :=
  critical_add_matching_le_one_of_tail subcritical_scaled_tail subcritical_star_crossing

end SquareSite.Duality
