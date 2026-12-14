module

public import SquareSite.Duality.SubcriticalCrossing

/-! An eight-neighbour bottom-to-top crossing visits all rows. Translating the
starting point to zero yields an ordinary matching-cluster tail bound. -/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace SquareSite.Duality

open SquareSite.Comparison

private theorem matching_path_rows {R : Site → Site → Prop}
    (hR : ∀ u v, R u v → matchingAdjacent u v) {a b : Site}
    (h : Relation.ReflTransGen R a b) :
    ∀ y, a.2 ≤ y → y ≤ b.2 → ∃ w, Relation.ReflTransGen R a w ∧ w.2 = y := by
  induction h with
  | refl => exact fun _ h₁ h₂ ↦ ⟨a, .refl, le_antisymm h₁ h₂⟩
  | @tail u v hau huv ih =>
    intro y h₁ h₂
    by_cases hy : y ≤ u.2
    · exact ih y h₁ hy
    · have hstep := (hR u v huv).2.2.2.2
      exact ⟨v, hau.tail huv, by omega⟩

private theorem matching_translate {a b : Site} (t : Site) (h : matchingAdjacent a b) :
    matchingAdjacent (a - t) (b - t) := by
  unfold matchingAdjacent
  simp only [Prod.fst_sub, Prod.snd_sub, ne_eq, sub_left_inj]
  obtain ⟨hne, h₁, h₂, h₃, h₄⟩ := h
  exact ⟨hne, by omega, by omega, by omega, by omega⟩

private theorem translated_matching_size (p : unitInterval) (n : ℕ) (t : Site) :
    marks.real ((fun (u : Ranks) z ↦ u (z + t)) ⁻¹' matchingSizeEvent p n)
      ≤ marks.real (matchingSizeEvent p n) := by
  have h := Measure.le_map_apply (μ := marks) (shift_preserving t).measurable.aemeasurable
    (matchingSizeEvent p n)
  rw [(shift_preserving t).map_eq] at h
  exact ENNReal.toReal_mono (measure_ne_top _ _) h

private theorem star_crossing_subset (p : unitInterval) (n : ℕ) :
    {u : Ranks | closedStarCrossingBT (fun z ↦ !decide (u z ≤ p)) n n} ⊆
      ⋃ x ∈ Finset.Icc (0 : ℤ) n,
        (fun (u : Ranks) z ↦ u (z + (x, 0))) ⁻¹' matchingSizeEvent p n := by
  classical
  rintro u ⟨a, b, ha, ha₀, hac, hb, hab⟩
  let R := closedStarStep (fun z ↦ !decide (u z ≤ p)) n n
  have hrows := matching_path_rows (fun _ _ h ↦ h.1) hab
  have pick : ∀ y : ℤ, ∃ w, 0 ≤ y → y ≤ n → Relation.ReflTransGen R a w ∧ w.2 = y := by
    intro y
    by_cases h : 0 ≤ y ∧ y ≤ n
    · obtain ⟨w, hw⟩ := hrows y (ha₀ ▸ h.1) (by rw [hb]; exact h.2)
      exact ⟨w, fun _ _ ↦ hw⟩
    · exact ⟨a, fun h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ h⟩
  choose W hW using pick
  simp only [mem_iUnion, Finset.mem_Icc]
  refine ⟨a.1, ⟨ha.1, ha.2.1⟩, ?_⟩
  rw [show (a.1, (0 : ℤ)) = a by rw [← ha₀]]
  refine ⟨(Finset.Icc (0 : ℤ) n).image (fun y ↦ W y - a), ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, Int.card_Icc]
    · omega
    · intro x hx y hy hxy
      simp only [Finset.coe_Icc, mem_Icc] at hx hy
      have e : W x = W y := sub_left_injective hxy
      rw [← (hW x hx.1 hx.2).2, ← (hW y hy.1 hy.2).2, e]
  · intro w hw
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hy
    refine ⟨?_, ?_⟩
    · simpa [show ((0, 0) : Site) + a = a from zero_add a] using hac
    · have path := Relation.ReflTransGen.lift
        (r := R) (p := fun x z ↦ matchingAdjacent x z ∧ u (z + a) ≤ p)
        (fun z : Site ↦ z - a)
        (fun x z h ↦ ⟨matching_translate a h.1, by simpa using h.2.2⟩)
        a (W y) (hW y hlo hhi).1
      simp only [Function.onFun] at path
      rw [show a - a = ((0, 0) : Site) from sub_self a] at path
      exact path

/-- The matching crossing has at most n+1 possible starting sites. -/
theorem starCrossProb_le_matching_tail (p : unitInterval) (n : ℕ) :
    starCrossProb p n ≤ (n + 1) * marks.real (matchingSizeEvent p n) := by
  unfold starCrossProb
  refine (measureReal_mono (star_crossing_subset p n) (measure_ne_top _ _)).trans ?_
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun x _ ↦ translated_matching_size p n (x, 0))).trans ?_
  rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
  push_cast [show ((n : ℤ) + 1 - 0).toNat = n + 1 by omega]
  exact le_rfl

theorem starCrossProb_tendsto_zero (p : unitInterval)
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ) * marks.real (matchingSizeEvent p n))
      atTop (𝓝 0)) : Tendsto (starCrossProb p) atTop (𝓝 0) := by
  have h₂ : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) * marks.real (matchingSizeEvent p n)))
      atTop (𝓝 0) := by simpa using h.const_mul 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₂
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [← mul_assoc]
  exact (starCrossProb_le_matching_tail p n).trans
    (mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg)

end SquareSite.Duality
