module

public import SquareSite.Sharpness
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! A subcritical finite exit certificate bounds the expected cluster size.
Taking a supremum over translates keeps the bound uniform over finite observation
sets, without any assumption on the rate of decay of the cluster. -/

public section

open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace SquareSite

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
    MeasurableSet {u | Reach (occupiedAt p u) z} := by
  have eq : {u | Reach (occupiedAt p u) z} = ⋃ n, {u | z ∈ reached (occupiedAt p u) n} := by
    ext u
    simp [reach_iff_mem_reached]
  rw [eq]
  apply MeasurableSet.iUnion
  intro n
  have h := rankMask_measurable (ball n) p (fun a ↦ z ∈ reached (fun v ↦ decide (v ∈ a)) n)
  simpa only [reached_rankMask] using h

private noncomputable def connectivity (p : unitInterval) (z : Site) : ℝ :=
  marks.real {u | Reach (occupiedAt p u) z}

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
  have cover : {u | Reach (occupiedAt p u) z} ⊆ ⋃ k ∈ rootedAnimals d, ⋃ x ∈ exits d k, event k x := by
    intro u hu
    have hr : Reach (occupiedAt p u) z := hu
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
      pattern_residual_bound p _ k x (fun o ↦ Reach o (z-x))
        (fun h hreach ↦ Reach.mono_occupied h hreach) (reach_measurable p _)

private theorem finite_connection_sum (d : Finset Site) (hd : (0,0) ∈ d) (p : unitInterval)
    (hcost : exitCost d (p : ℝ) < 1) (s : Finset Site) :
    ∑ z ∈ s, connectivity p z ≤ d.card / (1 - exitCost d (p : ℝ)) := by
  classical
  let mass := fun v : Site ↦ ∑ z ∈ s, connectivity p (z-v)
  let M := ⨆ v, mass v
  let w := fun k ↦ marks.real (pattern p (exposedSites d k) k)
  have bdd : BddAbove (range mass) := by
    refine ⟨(s.card : ℝ), ?_⟩
    rintro _ ⟨v, rfl⟩
    calc
      mass v ≤ ∑ _z ∈ s, (1:ℝ) := Finset.sum_le_sum fun _ _ ↦ measureReal_le_one
      _ = _ := by simp
  have leM (v) : mass v ≤ M := le_ciSup bdd v
  have est (v : Site) : mass v ≤ d.card + exitCost d (p : ℝ)*M := by
    have inside : (∑ z ∈ s, if z-v ∈ d then (1:ℝ) else 0) ≤ d.card := by
      let t := s.filter fun z ↦ z-v ∈ d
      have sub : t.image (fun z ↦ z-v) ⊆ d := by
        intro y hy
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
        exact (Finset.mem_filter.mp hz).2
      have inj : Function.Injective (fun z : Site ↦ z-v) := fun _ _ h ↦ sub_left_inj.mp h
      have hc := Finset.card_le_card sub
      rw [Finset.card_image_of_injective _ inj] at hc
      rw [← Finset.sum_filter]; simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hc
    have reorganize :
        (∑ z ∈ s, ∑ k ∈ rootedAnimals d, ∑ x ∈ exits d k, w k * connectivity p (z-v-x)) =
        ∑ k ∈ rootedAnimals d, ∑ x ∈ exits d k, w k * mass (v+x) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      simp only [mass, Finset.mul_sum, sub_sub]
    have inequality := Finset.sum_le_sum (s := s) (fun z _ ↦ connection_exit_bound d hd p (z-v))
    change mass v ≤ ∑ z ∈ s, ((if z-v ∈ d then (1:ℝ) else 0) +
      ∑ k ∈ rootedAnimals d, ∑ x ∈ exits d k, w k * connectivity p (z-v-x)) at inequality
    rw [Finset.sum_add_distrib, reorganize] at inequality
    apply inequality.trans (add_le_add inside ?_)
    calc
      _ ≤ ∑ k ∈ rootedAnimals d, ∑ _x ∈ exits d k, w k*M :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_left (leM (v+x)) measureReal_nonneg
      _ = exitCost d (p : ℝ)*M := by
        rw [exitCost, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        simp [w, pattern_mass p (show k ⊆ exposedSites d k from Finset.subset_union_left), mul_assoc]
  have bound : M ≤ d.card + exitCost d (p : ℝ)*M := ciSup_le est
  have hM : M ≤ d.card / (1-exitCost d (p : ℝ)) := by
    apply (le_div_iff₀ (sub_pos.mpr hcost)).mpr
    linarith only [bound]
  simpa [mass] using (leM 0).trans hM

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

theorem subcritical_scaled_tail (p : unitInterval) (hp : p < criticalProbability) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)*clusterTail n p) atTop (𝓝 0) := by
  obtain ⟨d,hd,hcost⟩ := (subcritical_iff_exit p).mp hp
  let T := fun n ↦ clusterTail n p
  let S := fun n ↦ ∑ j ∈ Finset.range n, T j
  have pos (n) : 0 ≤ T n := by dsimp [T]; rw [clusterTail_eq_measure]; exact measureReal_nonneg
  have dec : Antitone T := by
    intro i j hij
    dsimp only [T]
    rw [clusterTail_eq_measure, clusterTail_eq_measure]
    apply measureReal_mono _ (measure_ne_top _ _)
    rintro u ⟨s, hs, hu⟩
    exact ⟨s, lt_of_le_of_lt hij hs, hu⟩
  have sum := summable_of_sum_range_le pos (susceptibility_bound d hd p hcost)
  have lim : Tendsto S atTop (𝓝 (∑' j, T j)) := sum.hasSum.tendsto_sum_nat
  have half : Tendsto (fun n : ℕ ↦ n/2) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ (eventually_ge_atTop (2*b)).mono (fun n hn ↦ by omega)
  have upper (n : ℕ) : (n : ℝ)*T n ≤ 2*(S n - S (n/2)) := by
    let k := n/2
    have klen : k + (n-k) = n := by dsimp [k]; omega
    have block : ((n-k : ℕ) : ℝ)*T n ≤ ∑ j ∈ Finset.range (n-k), T (k+j) := by
      calc
        _ = ∑ _j ∈ Finset.range (n-k), T n := by simp
        _ ≤ _ := Finset.sum_le_sum fun j hj ↦ dec (by have := Finset.mem_range.mp hj; omega)
    have identity : S k + (∑ j ∈ Finset.range (n-k), T (k+j)) = S n := by
      simpa only [S, klen] using (Finset.sum_range_add T k (n-k)).symm
    have hlen : (n : ℝ) ≤ 2*((n-k : ℕ) : ℝ) := by exact_mod_cast (show n ≤ 2*(n-k) by dsimp [k]; omega)
    change _ ≤ 2*(S n-S k)
    linarith only [mul_le_mul_of_nonneg_right hlen (pos n), block, identity]
  apply squeeze_zero (fun n ↦ mul_nonneg (Nat.cast_nonneg n) (pos n)) upper
  simpa only [Function.comp_def, sub_self, mul_zero] using (lim.sub (lim.comp half)).const_mul 2

end SquareSite
