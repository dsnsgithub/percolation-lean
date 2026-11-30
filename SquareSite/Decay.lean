module

public import SquareSite.Cylinder
public import SquareSite.BallGeometry
public import SquareSite.ExitBounds
public import Mathlib.Analysis.SpecificLimits.Normed

/-! A finite domain with fewer than one expected exit gives exponential decay of the
probability that the origin cluster leaves a large ball. Iterating the exit inequality on
finite balls, instead of on the infinite-cluster density, makes every step quantitative.
As a consequence `n * clusterTail n p` tends to zero. -/

public section

open MeasureTheory Set Filter
open scoped BigOperators unitInterval Topology

namespace SquareSite

/-- The origin cluster contains a site outside the ball of radius `N`. -/
@[expose] def farProp (N : ℕ) (o : Site → Bool) : Prop := ∃ z, z ∉ ball N ∧ Reach o z

@[expose] def farEvent (p : unitInterval) (N : ℕ) : Set Ranks := {u | farProp N (occupiedAt p u)}

@[expose] noncomputable def farProb (p : unitInterval) (N : ℕ) : ℝ := marks.real (farEvent p N)

private theorem far_aux {N : ℕ} {o o' : Site → Bool} (h : ∀ z ∈ ball (N+1), o z = o' z)
    {z : Site} (hz : Reach o z) : farProp N o' ∨ (z ∈ ball N ∧ Reach o' z) := by
  induction hz with
  | origin ho =>
    right
    have h0 : ((0,0) : Site) ∈ ball N := origin_mem_ball N
    exact ⟨h0, .origin ((h _ (ball_subset_succ N h0)).symm.trans ho)⟩
  | @step u v _ he ho ih =>
    rcases ih with hf | ⟨hu, hr⟩
    · exact Or.inl hf
    · have hv1 := neighbor_mem_ball hu he
      have hr' : Reach o' v := .step hr he ((h _ hv1).symm.trans ho)
      by_cases hv : v ∈ ball N
      · exact Or.inr ⟨hv, hr'⟩
      · exact Or.inl ⟨v, hv, hr'⟩

theorem farProp_dependsOnly (N : ℕ) : DependsOnly (ball (N+1)) (farProp N) := by
  rintro o o' h ⟨z, hz, hr⟩
  rcases far_aux h hr with hf | ⟨hb, _⟩
  · exact hf
  · exact absurd hb hz

theorem farEvent_measurable (p : unitInterval) (N : ℕ) : MeasurableSet (farEvent p N) :=
  cyl_measurable (farProp_dependsOnly N) p

theorem farProb_nonneg (p : unitInterval) (N : ℕ) : 0 ≤ farProb p N := measureReal_nonneg

theorem farProb_le_one (p : unitInterval) (N : ℕ) : farProb p N ≤ 1 := measureReal_le_one

theorem farProb_antitone (p : unitInterval) : Antitone (farProb p) := by
  intro N N' hN
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro u ⟨z, hz, hr⟩
  exact ⟨z, fun h ↦ hz (ball_mono hN h), hr⟩

private def extRanks (f : Finset Site) (x : Site)
    (r : ({z : Site // z ∉ f} → unitInterval)) : Ranks :=
  fun v ↦ if h : x + v ∈ f then 1 else r ⟨x + v, h⟩

private theorem extRanks_measurable (f : Finset Site) (x : Site) :
    Measurable (extRanks f x) := by
  apply measurable_pi_iff.mpr
  intro v
  unfold extRanks
  split
  · exact measurable_const
  · exact measurable_pi_apply _

private def extFar (p : unitInterval) (f : Finset Site) (x : Site) (N : ℕ) : Set Ranks :=
  (fun (u : Ranks) (v : {z : Site // z ∉ f}) ↦ u v) ⁻¹' (extRanks f x ⁻¹' farEvent p N)

private theorem extFar_measurable (p : unitInterval) (f : Finset Site) (x : Site) (N : ℕ) :
    MeasurableSet (extFar p f x N) :=
  ((farEvent_measurable p N).preimage (extRanks_measurable f x)).preimage
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)

private theorem extFar_mass_le (p : unitInterval) (f : Finset Site) (x : Site) (N : ℕ) :
    marks.real (extFar p f x N) ≤ farProb p N := by
  let shift := fun (u : Ranks) (v : Site) ↦ u (x+v)
  have sub : extFar p f x N ⊆ shift ⁻¹' farEvent p N := by
    rintro u ⟨z, hz, hr⟩
    refine ⟨z, hz, ?_⟩
    apply Reach.mono_occupied _ hr
    intro v hv
    apply decide_eq_true
    have h := of_decide_eq_true hv
    change u (x+v) ≤ p
    by_cases hmem : x+v ∈ f
    · have h1 : (1 : unitInterval) ≤ p := by simpa [extRanks, hmem] using h
      exact (unitInterval.le_one _).trans h1
    · simpa [extRanks, hmem] using h
  have hmap : marks.map shift = marks := Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Site ↦ (volume : Measure unitInterval)) (f := fun v ↦ x+v)
    (fun _ _ h ↦ add_left_cancel h)
  calc
    _ ≤ marks.real (shift ⁻¹' farEvent p N) := measureReal_mono sub (measure_ne_top _ _)
    _ = farProb p N := by
      have mp : MeasurePreserving shift marks marks :=
        ⟨Measurable.of_eval fun v ↦ measurable_pi_apply _, hmap⟩
      exact mp.measureReal_preimage (farEvent_measurable p N).nullMeasurableSet

private theorem pattern_extFar_le (p : unitInterval) (f k : Finset Site) (x : Site) (N : ℕ) :
    marks.real (pattern p f k ∩ extFar p f x N) ≤ marks.real (pattern p f k) * farProb p N := by
  rw [indep_split (f : Set Site) (pattern_measurable p f k) (extFar_measurable p f x N)]
  · exact mul_le_mul_of_nonneg_left (extFar_mass_le p f x N) measureReal_nonneg
  · intro u v huv hu
    simp only [pattern, Set.mem_pi] at hu ⊢
    intro z hz
    rw [← huv z hz]
    exact hu z hz
  · intro u v huv hu
    simp only [extFar, mem_preimage] at hu ⊢
    have e : (fun w : {z : Site // z ∉ f} ↦ v w.1) = (fun w ↦ u w.1) :=
      funext fun w ↦ (huv w (by simp)).symm
    rw [e]
    exact hu

theorem exitCost_nonneg {D : Finset Site} (hd : (0,0) ∈ D) (p : unitInterval) :
    0 ≤ exitCost D (p : ℝ) := by
  rw [exitCost_eq_sum D hd p]
  exact Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg

/-- One renewal step: leaving a ball of radius `N + R + 1` forces an exit from `D`
followed by an independent exterior excursion of radius `N`. -/
theorem farProb_step {D : Finset Site} (hd : (0,0) ∈ D) {R : ℕ} (hDR : D ⊆ ball R)
    (p : unitInterval) (N : ℕ) :
    farProb p (N + (R+1)) ≤ exitCost D (p : ℝ) * farProb p N := by
  let event := fun (k : Finset Site) (x : Site) ↦
    pattern p (exposedSites D k) k ∩ extFar p (exposedSites D k) x N
  have cover : farEvent p (N + (R+1)) ⊆ ⋃ k ∈ rootedAnimals D, ⋃ x ∈ exits D k, event k x := by
    rintro u ⟨z, hz, hr⟩
    have ho := hr.origin_open
    rcases reached_after_exit hd hr with hk | ⟨x, hx, hrem⟩
    · exfalso
      apply hz
      exact ball_mono (by omega) (hDR (insideCluster_subset D _ hk))
    · simp only [mem_iUnion]
      refine ⟨insideCluster D (occupiedAt p u), actual_rootedAnimal hd ho, x, hx,
        actual_pattern D p u, ?_⟩
      refine ⟨z - x, ?_, ?_⟩
      · intro hzx
        apply hz
        have hxR : x ∈ ball (R+1) := by
          obtain ⟨v, hv, he⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hx).1
          exact neighbor_mem_ball (hDR (insideCluster_subset D _ hv)) he
        have := ball_add hzx hxR
        simpa [sub_add_cancel] using this
      · apply Reach.mono_occupied _ hrem
        intro v hv
        obtain ⟨hf, ho⟩ := Bool.and_eq_true_iff.mp hv
        have hn := of_decide_eq_true hf
        simpa [occupiedAt, extRanks, hn] using ho
  calc
    farProb p (N + (R+1)) ≤ marks.real (⋃ k ∈ rootedAnimals D, ⋃ x ∈ exits D k, event k x) :=
      measureReal_mono cover (measure_ne_top _ _)
    _ ≤ ∑ k ∈ rootedAnimals D, marks.real (⋃ x ∈ exits D k, event k x) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ rootedAnimals D, ∑ x ∈ exits D k, marks.real (event k x) :=
      Finset.sum_le_sum fun k _ ↦ measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ rootedAnimals D, ∑ _x ∈ exits D k,
          marks.real (pattern p (exposedSites D k) k) * farProb p N :=
      Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun x _ ↦ pattern_extFar_le p _ k x N
    _ = exitCost D (p : ℝ) * farProb p N := by
      rw [exitCost, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [pattern_mass p (show k ⊆ exposedSites D k from Finset.subset_union_left)]
      simp [mul_assoc]

theorem farProb_le_pow {D : Finset Site} (hd : (0,0) ∈ D) {R : ℕ} (hDR : D ⊆ ball R)
    (p : unitInterval) (N : ℕ) : farProb p N ≤ exitCost D (p : ℝ) ^ (N / (R+1)) := by
  have c0 := exitCost_nonneg hd p
  have iter : ∀ m : ℕ, farProb p (m * (R+1)) ≤ exitCost D (p : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simpa using farProb_le_one p 0
    | succ m ih =>
      have h := farProb_step hd hDR p (m * (R+1))
      rw [show m * (R+1) + (R+1) = (m+1) * (R+1) by ring] at h
      calc _ ≤ _ := h
        _ ≤ exitCost D (p : ℝ) * exitCost D (p : ℝ) ^ m := mul_le_mul_of_nonneg_left ih c0
        _ = _ := by ring
  exact (farProb_antitone p (Nat.div_mul_le_self N (R+1))).trans (iter _)

theorem clusterTail_le_farProb {n N : ℕ} (h : (2*N+1)^2 ≤ n) (p : unitInterval) :
    clusterTail n p ≤ farProb p N := by
  rw [clusterTail_eq_measure]
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro u ⟨s, hs, hr⟩
  by_contra hno
  have sub : s ⊆ ball N := by
    intro z hz
    by_contra hzN
    exact hno ⟨z, hzN, hr z hz⟩
  have := (Finset.card_le_card sub).trans (ball_card_le N)
  omega

private theorem sqrt_bounds (n : ℕ) : Nat.sqrt n * Nat.sqrt n ≤ n ∧
    n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := ⟨Nat.sqrt_le n, Nat.lt_succ_sqrt n⟩

/-- Exponential decay from a finite test: if some finite domain has fewer than one
expected exit at `p`, then `n * clusterTail n p → 0`. -/
theorem tail_decay_of_exitCost {D : Finset Site} (hd : (0,0) ∈ D) {R : ℕ} (hDR : D ⊆ ball R)
    {p : unitInterval} (hc : exitCost D (p : ℝ) < 1) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * clusterTail n p) atTop (𝓝 0) := by
  set c := exitCost D (p : ℝ) with hcdef
  have c0 : 0 ≤ c := exitCost_nonneg hd p
  set r : ℝ := max c (1/2) with hrdef
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr1 : r < 1 := max_lt hc (by norm_num)
  have hcr : c ≤ r := le_max_left _ _
  set K := R + 1 with hK
  have hK0 : 0 < K := Nat.succ_pos R
  let j : ℕ → ℕ := fun n ↦ ((Nat.sqrt n - 1) / 2) / K
  have bound : ∀ n : ℕ, 1 ≤ n → (n : ℝ) * clusterTail n p ≤
      ((3*K : ℕ) : ℝ)^2 * (((j n : ℕ) : ℝ) + 1)^2 * r^(j n) := by
    intro n hn
    obtain ⟨hs1, hs2⟩ := sqrt_bounds n
    set m := Nat.sqrt n
    set N := (m - 1) / 2 with hN
    have hm : 1 ≤ m := by
      by_contra h
      have : m = 0 := by omega
      rw [this] at hs2
      omega
    have h2N : 2*N+1 ≤ m := by omega
    have hsq : (2*N+1)^2 ≤ n := by
      rw [sq]; exact (Nat.mul_le_mul h2N h2N).trans hs1
    have ht : clusterTail n p ≤ r ^ (j n) :=
      (clusterTail_le_farProb hsq p).trans ((farProb_le_pow hd hDR p N).trans
        (pow_le_pow_left₀ c0 hcr _))
    have hjN : N < K * (j n + 1) := Nat.lt_mul_div_succ N hK0
    have hKj : 1 ≤ K * (j n + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hm1 : m + 1 ≤ 3*K * (j n + 1) := by
      have : m + 1 ≤ 2*N+3 := by omega
      have e : 3*K*(j n + 1) = 3*(K*(j n+1)) := by ring
      omega
    have hnle : n ≤ (3*K * (j n + 1))^2 := by
      rw [sq]; exact hs2.le.trans (Nat.mul_le_mul hm1 hm1)
    have hnR : (n : ℝ) ≤ ((3*K : ℕ) : ℝ)^2 * (((j n : ℕ) : ℝ) + 1)^2 := by
      have := (Nat.cast_le (α := ℝ)).mpr hnle
      push_cast at this ⊢
      nlinarith [this]
    have tail0 : 0 ≤ clusterTail n p := by rw [clusterTail_eq_measure]; exact measureReal_nonneg
    calc (n : ℝ) * clusterTail n p ≤ (((3*K : ℕ) : ℝ)^2 * (((j n : ℕ) : ℝ) + 1)^2) * r^(j n) :=
          mul_le_mul hnR ht tail0 (by positivity)
      _ = _ := by ring
  have hj : Tendsto j atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro b
    refine ⟨(2*(b*K)+1)^2, fun n hn ↦ ?_⟩
    obtain ⟨_, hs2⟩ := sqrt_bounds n
    have hm : 2*(b*K)+1 ≤ Nat.sqrt n := by
      by_contra h
      push Not at h
      have h' : Nat.sqrt n + 1 ≤ 2*(b*K)+1 := by omega
      have := Nat.mul_le_mul h' h'
      rw [sq] at hn
      omega
    apply (Nat.le_div_iff_mul_le hK0).mpr
    omega
  have hg : Tendsto (fun i : ℕ ↦ ((i : ℝ) + 1)^2 * r^i) atTop (𝓝 0) := by
    have h0 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2
      (show |r| < 1 by rw [abs_of_pos hr0]; exact hr1)
    have h1 := ((tendsto_add_atTop_iff_nat 1).mpr h0).const_mul r⁻¹
    rw [mul_zero] at h1
    convert h1 using 1
    funext i
    push_cast
    rw [pow_succ]
    field_simp
    ring
  have hlim : Tendsto (fun n : ℕ ↦ ((3*K : ℕ) : ℝ)^2 * (((j n : ℕ) : ℝ) + 1)^2 * r^(j n))
      atTop (𝓝 0) := by
    have := (hg.comp hj).const_mul (((3*K : ℕ) : ℝ)^2)
    rw [mul_zero] at this
    convert this using 1
    funext n
    simp only [Function.comp_def]
    ring
  apply squeeze_zero' _ _ hlim
  · exact Eventually.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg _)
      (by rw [clusterTail_eq_measure]; exact measureReal_nonneg)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact bound n hn

end SquareSite
