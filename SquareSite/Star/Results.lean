module

public import SquareSite.Star.Bounds
public import SquareSite.FiniteRange.Integrated
public import SquareSite.FiniteRange.Convolution

/-! Specialization of the local SquareSite finite-cluster argument to the
eight-neighbour matching graph. See the project note for provenance. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology BigOperators unitInterval

namespace SquareSite.Star

/-- The polynomial counts distinct exterior sites averaged over the actual interior open mask. -/
theorem maskMean_exits (d : Finset Site) (hd : (0,0) ∈ d) (p : unitInterval) :
    maskMean d p (fun a ↦ ((exits d (insideCluster d (fun z ↦ decide (z ∈ a)))).card : ℝ)) =
      exitCost d (p : ℝ) := by
  classical
  let E := fun (a : Finset Site) ↦ exits d (insideCluster d (fun z ↦ decide (z ∈ a)))
  have sub (a) : E a ⊆ exits d d := exits_mono d (insideCluster_subset ..)
  have count (a) : ((E a).card : ℝ) = ∑ x ∈ exits d d, if x ∈ E a then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (sub a)]
    simp
  change maskMean d p (fun a ↦ ((E a).card : ℝ)) = _
  simp_rw [count]
  rw [exitCost_eq_sum d hd, maskMean]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  change maskMean d p (fun a ↦ if x ∈ E a then 1 else 0) = _
  rw [maskMean_event]
  congr 1
  ext u
  change x ∈ exits d (insideCluster d _) ↔ x ∈ exits d (insideCluster d _)
  simp [insideCluster]

abbrev Escapes := FiniteRange.Escapes neighbors
noncomputable abbrev armIndicator := FiniteRange.armIndicator neighbors
noncomputable abbrev armProbability := FiniteRange.armProbability neighbors

theorem Escapes.mono {d a b : Finset Site} (hab : a ⊆ b) {z} (h : Escapes d a z) : Escapes d b z :=
  FiniteRange.Escapes.mono hab h

private theorem matching_path {o : Site → Bool} {v} : FiniteRange.Path neighbors o v ↔ BReach o v := by
  constructor <;> intro h <;> induction h with
  | origin h => exact .origin h
  | step _ edge hv ih => exact .step ih edge hv

private theorem matching_inside (d : Finset Site) (o : Site → Bool) :
    FiniteRange.inside neighbors d o = insideCluster d o := by
  ext v
  rw [FiniteRange.inside_iff, insideCluster_iff, matching_path]

theorem matching_potential (d : Finset Site) (hd : (0,0) ∈ d) (p : unitInterval) :
    FiniteRange.potential neighbors d p = exitCost d (p : ℝ) := by
  unfold FiniteRange.potential
  simp only [matching_inside]
  exact maskMean_exits d hd p

theorem arm_derivative_bound (d : Finset Site) (hd : (0,0) ∈ d) (p : unitInterval)
    (hall : ∀ s : Finset Site, (0,0) ∈ s → 1 ≤ exitCost s (p : ℝ)) :
    1-armProbability d p ≤ (1-(p : ℝ)) * deriv (armProbability d) p := by
  exact FiniteRange.arm_derivative_bound neighbors d hd p (fun s hs ↦
    (matching_potential s hs p).symm ▸ hall s hs)

theorem exitCost_mono (d : Finset Site) (hd : (0,0) ∈ d) :
    Monotone (fun p : unitInterval ↦ exitCost d (p : ℝ)) := by
  intro p q hpq
  change exitCost d (p : ℝ) ≤ exitCost d (q : ℝ)
  rw [exitCost_eq_sum d hd, exitCost_eq_sum d hd]
  apply Finset.sum_le_sum
  intro x _
  apply measureReal_mono _ (measure_ne_top _ _)
  intro u hu
  exact exits_mono d (insideCluster_mono d (fun z h ↦
    (show occupiedAt q u z = true from decide_eq_true ((show u z ≤ p from of_decide_eq_true h).trans hpq)))) hu

private theorem no_escape_of_stops (p : unitInterval) (n : ℕ) (u : Ranks) (hs : stops (occupiedAt p u) n) :
    ¬ Escapes (ball (n+1)) ((ball (n+1)).filter (fun z ↦ occupiedAt p u z = true)) (0,0) := by
  let o := occupiedAt p u
  have inBall {v} (hr : BReach o v) : v ∈ ball n :=
    reached_mono_sites (o' := fun _ ↦ true) (fun _ _ ↦ rfl) n (mem_reached_of_stops hs hr)
  have impossible {v} (h : Escapes (ball (n+1)) ((ball (n+1)).filter (fun z ↦ o z = true)) v) :
      (v=(0,0) ∨ ∃ y, BReach o y ∧ v ∈ neighbors y) → False := by
    induction h with
    | outside hout =>
      rintro (rfl | ⟨y, hy, he⟩)
      · exact hout (origin_mem_ball _)
      · exact hout (by
          change _ ∈ reached (fun _ ↦ true) n ∪ _
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨y, inBall hy, he⟩, rfl⟩))
    | @step v w hmem he _ ih =>
      intro h
      have hopen := (Finset.mem_filter.mp hmem).2
      have hv : BReach o v := by
        rcases h with rfl | ⟨y, hy, edge⟩
        · exact .origin hopen
        · exact .step hy edge hopen
      exact ih (Or.inr ⟨v,hv,he⟩)
  exact fun h ↦ impossible h (Or.inl rfl)

/-- Reaching a wired boundary at radius n+1 forces growth past step n. -/
theorem armProbability_le_tail (n : ℕ) (p : unitInterval) :
    armProbability (ball (n+1)) p ≤ clusterTail n p := by
  classical
  unfold armProbability FiniteRange.armProbability FiniteRange.armIndicator
  rw [maskMean_event, clusterTail_eq_measure]
  apply measureReal_mono _ (measure_ne_top _ _)
  intro u h
  exact (cluster_larger_iff n).mpr
    (card_reached_of_not_stops (fun hs ↦ no_escape_of_stops p n u hs h))

private theorem finite_arm_lower {c p : unitInterval} (hcp : c ≤ p) (hp : (p : ℝ) < 1)
    (hall : ∀ s : Finset Site, (0,0) ∈ s → 1 ≤ exitCost s (c : ℝ))
    (d : Finset Site) (hd : (0,0) ∈ d) :
    (p : ℝ) - c ≤ (1-(c : ℝ))*armProbability d p :=
  FiniteRange.finite_arm_lower neighbors hcp hp
    (fun r hr ↦ (matching_potential r hr c).symm ▸ hall r hr) d hd

/-- Site mean-field bound above any parameter at which all finite exit tests fail. -/
theorem mean_field_of_exit_costs (c p : unitInterval) (hcp : c ≤ p)
    (hall : ∀ d : Finset Site, (0,0) ∈ d → 1 ≤ exitCost d (c : ℝ)) :
    (p : ℝ) - c ≤ (1-(c : ℝ)) * Comparison.matchingTheta p := by
  rcases lt_or_eq_of_le p.2.2 with hp | hp
  · apply ge_of_tendsto ((tendsto_clusterTail p).const_mul (1-(c : ℝ)))
    exact Eventually.of_forall fun n ↦ (finite_arm_lower hcp hp hall _ (origin_mem_ball (n+1))).trans
      (mul_le_mul_of_nonneg_left (armProbability_le_tail n p) (sub_nonneg.mpr c.2.2))
  · have h : p = 1 := Subtype.ext hp
    simp [h, theta_one]

/-- The infinite-cluster density has a linear lower bound throughout the supercritical interval. -/
theorem theta_mean_field (p : unitInterval) (hp : Comparison.matchingCritical ≤ p) :
    (p : ℝ) - Comparison.matchingCritical ≤ (1-(Comparison.matchingCritical : ℝ)) * Comparison.matchingTheta p :=
  mean_field_of_exit_costs _ _ hp critical_exitCost_ge_one

/-- A finite witness exists at exactly the strictly subcritical parameters. -/
theorem subcritical_iff_exit (p : unitInterval) :
    p < Comparison.matchingCritical ↔ ∃ d : Finset Site, (0,0) ∈ d ∧ exitCost d (p : ℝ) < 1 := by
  constructor
  · intro hp
    by_contra! hn
    obtain ⟨t,hpt,ht⟩ := exists_between hp
    have h := mean_field_of_exit_costs p t hpt.le hn
    have hz : Comparison.matchingTheta t ≤ 0 := le_of_not_gt fun hpos ↦ ht.not_ge (sInf_le (s := {s | 0 < Comparison.matchingTheta s}) hpos)
    exact (sub_pos.mpr (show (p : ℝ) < t from hpt)).not_ge
      (h.trans (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr p.2.2) hz))
  · rintro ⟨d, hd, h⟩
    refine lt_of_le_of_ne (finite_exit_criterion d hd p h).2 ?_
    rintro rfl
    exact h.not_ge (critical_exitCost_ge_one d hd)

/-- Subtracting the finite cluster tail from any test density gives a certified lower bound. -/
theorem density_sub_tail_le (n : ℕ) (p : unitInterval) :
    (p : ℝ) - clusterTail n p ≤ (Comparison.matchingCritical : ℝ) := by
  have h0 : 0 ≤ Comparison.matchingTheta p := measureReal_nonneg
  have higher : Comparison.matchingTheta p ≤ clusterTail n p := by
    rw [clusterTail_eq_measure, theta_eq_percolates, ← clusterSize_inter]
    exact measureReal_mono (iInter_subset _ n) (measure_ne_top _ _)
  rcases le_total p Comparison.matchingCritical with h | h
  · linarith only [show (p : ℝ) ≤ Comparison.matchingCritical from h, higher, h0]
  · have mf := theta_mean_field p h
    have m := mul_le_of_le_one_left h0 (sub_le_self 1 Comparison.matchingCritical.2.1)
    linarith only [mf, m, higher]

private theorem reached_rankMask (n : ℕ) (p : unitInterval) (u : Ranks) :
    reached (fun z ↦ decide (z ∈ (ball n).filter (fun v ↦ occupiedAt p u v = true))) n =
      reached (occupiedAt p u) n := by
  apply reached_congr
  intro z hz
  simp [hz]

private theorem reached_probability (n : ℕ) (p : unitInterval) (P : Finset Site → Prop)
    [DecidablePred P] :
    maskMean (ball n) p (fun a ↦ if P (reached (fun z ↦ decide (z ∈ a)) n) then 1 else 0) =
      marks.real {u | P (reached (occupiedAt p u) n)} := by
  rw [maskMean_event]
  congr 1
  ext u
  simp only [mem_ofPred_eq, reached_rankMask]

private theorem reach_measurable (p : unitInterval) (z : Site) :
    MeasurableSet {u | BReach (occupiedAt p u) z} := by
  have eq : {u | BReach (occupiedAt p u) z} = ⋃ n, {u | z ∈ reached (occupiedAt p u) n} := by
    ext u
    simp [reach_iff_mem_reached]
  rw [eq]
  apply MeasurableSet.iUnion
  intro n
  have h := rankMask_measurable (ball n) p (fun a ↦ z ∈ reached (fun v ↦ decide (v ∈ a)) n)
  simpa only [reached_rankMask] using h

private noncomputable def connectivity (p : unitInterval) (z : Site) : ℝ :=
  marks.real {u | BReach (occupiedAt p u) z}

private theorem connection_exit_bound (d : Finset Site) (hd : (0,0) ∈ d) (p : unitInterval) (z : Site) :
    connectivity p z ≤ (if z ∈ d then 1 else 0) +
      ∑ k ∈ rootedAnimals d, ∑ x ∈ exits d k,
        marks.real (pattern p (exposedSites d k) k) * connectivity p (z-x) := by
  classical
  by_cases hzd : z ∈ d
  · rw [ite_eq_left hzd]
    apply (show connectivity p z ≤ 1 from measureReal_le_one).trans
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg measureReal_nonneg measureReal_nonneg)
  rw [ite_eq_right hzd, zero_add]
  let event := fun (k : Finset Site) (x : Site) ↦ pattern p (exposedSites d k) k ∩
    {u : Ranks | z-x ∈ remainder (occupiedAt p u) (exposedSites d k) x}
  have cover : {u | BReach (occupiedAt p u) z} ⊆ ⋃ k ∈ rootedAnimals d, ⋃ x ∈ exits d k, event k x := by
    intro u hu
    have hr : BReach (occupiedAt p u) z := hu
    obtain h | ⟨x,hx,hrem⟩ := reached_after_exit hd hr
    · exact False.elim (hzd (insideCluster_subset _ _ h))
    · simp only [mem_iUnion]
      exact ⟨_, actual_rootedAnimal hd hr.origin_open, x, hx, actual_pattern d p u, hrem⟩
  calc
    _ ≤ marks.real (⋃ k ∈ rootedAnimals d, ⋃ x ∈ exits d k, event k x) :=
      measureReal_mono cover (measure_ne_top _ _)
    _ ≤ ∑ k ∈ rootedAnimals d, marks.real (⋃ x ∈ exits d k, event k x) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ rootedAnimals d, ∑ x ∈ exits d k, marks.real (event k x) :=
      Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _
    _ ≤ _ := Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun x _ ↦
      pattern_residual_bound p _ k x (fun o ↦ BReach o (z-x))
        (fun h hreach ↦ BReach.mono_occupied h hreach) (reach_measurable p _)

private theorem finite_connection_sum (d : Finset Site) (hd : (0,0) ∈ d) (p : unitInterval)
    (hcost : exitCost d (p : ℝ) < 1) (s : Finset Site) :
    ∑ z ∈ s, connectivity p z ≤ d.card / (1 - exitCost d (p : ℝ)) := by
  apply translated_sum_bound (connectivity p) (fun _ ↦ measureReal_le_one) d (rootedAnimals d)
    (exits d) (fun k ↦ marks.real (pattern p (exposedSites d k) k)) (fun _ ↦ measureReal_nonneg)
    (exitCost d (p : ℝ)) _ hcost (connection_exit_bound d hd p) s
  unfold exitCost
  apply Finset.sum_congr rfl
  intro k _
  rw [pattern_mass p (show k ⊆ exposedSites d k from Finset.subset_union_left)]

private theorem sum_maskMean {ι : Type*} (s : Finset ι) (d : Finset Site) (p : ℝ)
    (f : ι → Finset Site → ℝ) :
    (∑ i ∈ s, maskMean d p (f i)) = maskMean d p (fun a ↦ ∑ i ∈ s, f i a) := by
  simp only [maskMean, Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem truncated_size_le (n : ℕ) (p : unitInterval) :
    ∑ j ∈ Finset.range n, clusterTail j p ≤ ∑ z ∈ ball n, connectivity p z := by
  classical
  let r := fun a : Finset Site ↦ reached (fun z ↦ decide (z ∈ a)) n
  have sub (a) : r a ⊆ ball n := reached_mono_sites (fun _ _ ↦ rfl) n
  let size := fun (j : ℕ) (a : Finset Site) ↦ if j < (r a).card then (1:ℝ) else 0
  let atSite := fun (z : Site) (a : Finset Site) ↦ if z ∈ r a then (1:ℝ) else 0
  have size_mean (j) (hj : j ∈ Finset.range n) :
      clusterTail j p = maskMean (ball n) p (size j) := by
    rw [clusterTail_eq_measure]
    dsimp only [size, r]
    rw [reached_probability n p (fun a ↦ j < a.card)]
    congr 1
    ext u
    constructor
    · intro hu
      exact ((cluster_larger_iff j).mp hu).trans_le (Finset.card_le_card
        (reached_mono_time (occupiedAt p u) (Finset.mem_range.mp hj).le))
    · intro hu
      exact ⟨_, hu, fun z hz ↦ reach_iff_mem_reached.mpr ⟨n,hz⟩⟩
  have bound (a : Finset Site) :
      ∑ j ∈ Finset.range n, size j a ≤ ∑ z ∈ ball n, atSite z a := by
    dsimp only [size, atSite]
    rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (sub a)]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le]
    have inc : (Finset.range n).filter (fun j ↦ j < (r a).card) ⊆ Finset.range (r a).card :=
      fun _ h ↦ Finset.mem_range.mpr (Finset.mem_filter.mp h).2
    simpa using Finset.card_le_card inc
  calc
    _ = ∑ j ∈ Finset.range n, maskMean (ball n) p (size j) := Finset.sum_congr rfl size_mean
    _ = _ := sum_maskMean _ _ _ _
    _ ≤ maskMean (ball n) p (fun a ↦ ∑ z ∈ ball n, atSite z a) :=
      maskMean_mono _ _ (fun a _ ↦ bound a)
    _ = _ := (sum_maskMean (ball n) _ (p : ℝ) atSite).symm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro z _
      dsimp only [atSite, r]
      rw [reached_probability n p (fun a ↦ z ∈ a)]
      exact measureReal_mono (fun u hz ↦ reach_iff_mem_reached.mpr ⟨n,hz⟩) (measure_ne_top _ _)

/-- A finite exit certificate gives an explicit uniform bound on the truncated
mean cluster sizes. Their supremum is the full expected cluster size. -/
theorem susceptibility_bound (d : Finset Site) (hd : (0,0) ∈ d) (p : unitInterval)
    (hcost : exitCost d (p : ℝ) < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, clusterTail j p ≤ d.card / (1-exitCost d (p : ℝ)) :=
  (truncated_size_le n p).trans (finite_connection_sum d hd p hcost (ball n))

theorem subcritical_scaled_tail (p : unitInterval) (hp : p < Comparison.matchingCritical) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)*clusterTail n p) atTop (𝓝 0) := by
  obtain ⟨d,hd,hcost⟩ := (subcritical_iff_exit p).mp hp
  let T := fun n ↦ clusterTail n p
  have pos (n) : 0 ≤ T n := by dsimp [T]; rw [clusterTail_eq_measure]; exact measureReal_nonneg
  have dec : Antitone T := by
    intro i j hij
    dsimp only [T]
    rw [clusterTail_eq_measure, clusterTail_eq_measure]
    apply measureReal_mono _ (measure_ne_top _ _)
    rintro u ⟨s, hs, hu⟩
    exact ⟨s, lt_of_le_of_lt hij hs, hu⟩
  have sum := summable_of_sum_range_le pos (susceptibility_bound d hd p hcost)
  exact scaled_tail_of_summable pos dec sum

end SquareSite.Star
