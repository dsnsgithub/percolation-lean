module

public import SquareSite.Duality.Probability
public import SquareSite.Core.ClusterTail
public import Mathlib.Probability.Independence.InfinitePi

/-! # Subcritical crossings from the subcritical tail estimate

An open left-right crossing of `[0,n]²` puts more than `n` sites into the open cluster of one
of the `n+1` sites of the left column. By translation invariance and a union bound,
`crossProb p n ≤ (n+1) · clusterTail n p`. Hence the subcritical tail estimate
`n · clusterTail n p → 0` (the hypothesis `hsub` of the main repository, proved on the
sharpness branch) gives `crossProb p n → 0` below `p_c`, and then
`p_c + p_c* ≤ 1` needs only the analogous subcritical crossing decay for the matching graph. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology unitInterval

namespace SquareSite.Duality

open SquareSite.Comparison

theorem neighbors_shift {a b t : Site} : b ∈ neighbors a ↔ b - t ∈ neighbors (a - t) := by
  obtain ⟨x, y⟩ := a; obtain ⟨z, w⟩ := b; obtain ⟨r, s⟩ := t
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Prod.mk_sub_mk]
  omega

/-- A nearest-neighbour path visits every column between its endpoints. -/
theorem path_columns {R : Site → Site → Prop} (hR : ∀ u v, R u v → v ∈ neighbors u) {a b : Site}
    (h : Relation.ReflTransGen R a b) :
    ∀ x, a.1 ≤ x → x ≤ b.1 → ∃ w, Relation.ReflTransGen R a w ∧ w.1 = x := by
  induction h with
  | refl => exact fun x h1 h2 ↦ ⟨a, .refl, le_antisymm h1 h2⟩
  | @tail u v hau huv ih =>
    intro x h1 h2
    by_cases hx : x ≤ u.1
    · exact ih x h1 hx
    · refine ⟨v, hau.tail huv, ?_⟩
      have hn := hR u v huv
      obtain ⟨p, q⟩ := u; obtain ⟨r, s⟩ := v
      simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hn
      simp only at hx h2 ⊢
      omega

/-- The open cluster of the site `t` has more than `n` sites. -/
def bigClusterAt (p : unitInterval) (n : ℕ) (t : Site) : Set Ranks :=
  {u | ∃ s : Finset Site, n < s.card ∧ ∀ w ∈ s, occupiedAt p u t = true ∧
    Relation.ReflTransGen (fun a b ↦ b ∈ neighbors a ∧ occupiedAt p u b = true) t w}

theorem reach_of_path {o : Site → Bool} {w : Site} (h0 : o (0, 0) = true)
    (h : Relation.ReflTransGen (fun a b ↦ b ∈ neighbors a ∧ o b = true) (0, 0) w) : BReach o w := by
  induction h with
  | refl => exact .origin h0
  | tail _ hst ih => exact .step ih hst.1 hst.2

theorem shift_preserving (t : Site) :
    MeasurePreserving (fun (u : Ranks) z ↦ u (z + t)) marks marks := by
  refine ⟨Measurable.of_eval fun z ↦ measurable_pi_apply _, ?_⟩
  unfold marks
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Site ↦ (volume : Measure unitInterval))
    (add_left_injective t)

theorem bigClusterAt_le (p : unitInterval) (n : ℕ) (t : Site) :
    marks.real (bigClusterAt p n t) ≤ clusterTail n p := by
  have sub : bigClusterAt p n t ⊆
      (fun (u : Ranks) z ↦ u (z + t)) ⁻¹' clusterSizeEvent p n := by
    rintro u ⟨s, hs, hw⟩
    refine ⟨s.image (· - t), ?_, ?_⟩
    · rwa [Finset.card_image_of_injective _ (sub_left_injective)]
    · intro z hz
      obtain ⟨w, hw', rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨ht, hpath⟩ := hw w hw'
      apply reach_of_path
      · have e : ((0, 0) : Site) + t = t := by ext <;> simp
        simp only [occupiedAt] at ht ⊢
        simp only [e]; exact ht
      · have := Relation.ReflTransGen.lift
          (r := fun a b ↦ b ∈ neighbors a ∧ occupiedAt p u b = true)
          (p := fun a b ↦ b ∈ neighbors a ∧ occupiedAt p (fun z ↦ u (z + t)) b = true)
          (fun a : Site ↦ a - t)
          (fun a b hab ↦ ⟨neighbors_shift.1 hab.1, by simpa [occupiedAt] using hab.2⟩) t w hpath
        have e : t - t = ((0, 0) : Site) := sub_self t
        simp only [Function.onFun] at this
        rw [e] at this
        exact this
  rw [clusterTail_eq_measure]
  calc marks.real (bigClusterAt p n t)
      ≤ marks.real ((fun (u : Ranks) z ↦ u (z + t)) ⁻¹' clusterSizeEvent p n) :=
        measureReal_mono sub (measure_ne_top _ _)
    _ = _ := by
        unfold Measure.real
        rw [(shift_preserving t).measure_preimage
          (clusterSizeEvent_measurable p n).nullMeasurableSet]

theorem crossing_subset (p : unitInterval) (n : ℕ) :
    {u | openCrossingLR (occupiedAt p u) n n} ⊆
      ⋃ y ∈ Finset.Icc (0 : ℤ) n, bigClusterAt p n (0, y) := by
  classical
  rintro u ⟨a, b, ha, ha0, hac, hb, hab⟩
  have hcols := path_columns (fun _ _ h ↦ h.1) hab
  have pick : ∀ x : ℤ, ∃ w, (0 ≤ x → x ≤ n → Relation.ReflTransGen (openStep _ n n) a w ∧ w.1 = x) :=
    fun x ↦ if h : 0 ≤ x ∧ x ≤ n then
      (hcols x (by rw [ha0]; exact h.1) (by rw [hb]; exact h.2)).imp fun _ hw _ _ ↦ hw
    else ⟨a, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose W hW using pick
  simp only [mem_iUnion, Finset.mem_Icc]
  obtain ⟨x0, y0⟩ := a
  simp only at ha0
  subst ha0
  refine ⟨y0, ⟨ha.2.2.1, ha.2.2.2⟩, (Finset.Icc (0 : ℤ) n).image W, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, Int.card_Icc]
    · omega
    · intro x hx y hy hxy
      simp only [Finset.coe_Icc, mem_Icc] at hx hy
      rw [← (hW x hx.1 hx.2).2, ← (hW y hy.1 hy.2).2, hxy]
  · intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
    simp only [Finset.mem_Icc] at hx
    refine ⟨hac, ?_⟩
    exact Relation.ReflTransGen.mono (fun _ _ h ↦ ⟨h.1, h.2.2⟩) _ _ (hW x hx.1 hx.2).1

/-- **Union bound.** -/
theorem crossProb_le_tail (p : unitInterval) (n : ℕ) :
    crossProb p n ≤ (n + 1) * clusterTail n p := by
  unfold crossProb
  calc marks.real {u | openCrossingLR (occupiedAt p u) n n}
      ≤ marks.real (⋃ y ∈ Finset.Icc (0 : ℤ) n, bigClusterAt p n (0, y)) :=
        measureReal_mono (crossing_subset p n) (measure_ne_top _ _)
    _ ≤ ∑ y ∈ Finset.Icc (0 : ℤ) n, marks.real (bigClusterAt p n (0, y)) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _y ∈ Finset.Icc (0 : ℤ) n, clusterTail n p :=
        Finset.sum_le_sum fun y _ ↦ bigClusterAt_le p n (0, y)
    _ = (n + 1) * clusterTail n p := by
        rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
        congr 1
        push_cast [show ((n : ℤ) + 1 - 0).toNat = n + 1 by omega]
        ring

theorem crossProb_nonneg (p : unitInterval) (n : ℕ) : 0 ≤ crossProb p n := measureReal_nonneg

/-- Subcritical tail decay implies subcritical crossing decay. -/
theorem crossProb_tendsto_zero
    (hsub : ∀ p < criticalProbability, Tendsto (fun n : ℕ ↦ (n : ℝ) * clusterTail n p) atTop (𝓝 0))
    (p : unitInterval) (hp : p < criticalProbability) : Tendsto (crossProb p) atTop (𝓝 0) := by
  have h2 : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) * clusterTail n p)) atTop (𝓝 0) := by
    simpa using (hsub p hp).const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun n ↦ crossProb_nonneg p n) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have ht : 0 ≤ clusterTail n p := by rw [clusterTail_eq_measure]; exact measureReal_nonneg
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc crossProb p n ≤ (n + 1) * clusterTail n p := crossProb_le_tail p n
    _ ≤ 2 * ((n : ℝ) * clusterTail n p) := by nlinarith

/-- **`p_c + p_c* ≤ 1` from the site subcritical tail estimate `hsub` and subcritical
crossing decay for the matching graph.** (`hsub` is proved unconditionally on the sharpness
branch `pc/astra-sharpness` as `subcritical_tail_decay`.) -/
theorem critical_add_matching_le_one_of_tail
    (hsub : ∀ p < criticalProbability, Tendsto (fun n : ℕ ↦ (n : ℝ) * clusterTail n p) atTop (𝓝 0))
    (hstar : ∀ q : unitInterval, q < matchingCritical → Tendsto (starCrossProb q) atTop (𝓝 0)) :
    (criticalProbability : ℝ) + (matchingCritical : ℝ) ≤ 1 :=
  critical_add_matching_le_one (crossProb_tendsto_zero hsub) hstar

end SquareSite.Duality
