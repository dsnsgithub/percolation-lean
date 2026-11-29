module

public import SquareSite.Moments

/-! A straight open ray segment gives an explicit obstruction to reversing the two limits. -/

public section

open MeasureTheory Set Filter
open scoped BigOperators Topology unitInterval

namespace SquareSite

private def raySite (j : ℕ) : Site := (j, 0)

private def segment (n : ℕ) : Finset Site := (Finset.range (n+1)).image raySite

private theorem segment_card (n : ℕ) : (segment n).card = n+1 := by
  have hinj : Function.Injective raySite := fun i j h ↦ by
    exact Int.ofNat.inj (congrArg Prod.fst h)
  simp [segment, Finset.card_image_of_injective _ hinj]

private theorem rightmost {o : Site → Bool} {n : ℕ} {z : Site} (hz : z ∈ reached o n) :
    z.1 ≤ (n : ℤ) := by
  induction n generalizing z with
  | zero =>
    by_cases ho : o (0,0) = true
    · simp [reached, ho] at hz
      simp [hz]
    · simp [reached, ho] at hz
  | succ n ih =>
    simp only [reached, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion] at hz
    rcases hz with hz | ⟨⟨u, hu, edge⟩, _⟩
    · exact (ih hz).trans (by omega)
    · have hu' := ih hu
      simp only [neighbors, Finset.mem_insert, Finset.mem_singleton] at edge
      rcases edge with rfl | rfl | rfl | rfl <;> simp only [Nat.cast_succ] <;> omega

private theorem reach_segment (o : Site → Bool) (n : ℕ)
    (h : ∀ j ≤ n, o (raySite j) = true) : raySite n ∈ reached o n := by
  induction n with
  | zero => simp [reached, raySite, show o (0,0) = true from h 0 (by omega)]
  | succ n ih =>
    apply Finset.mem_union_right
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
      ⟨raySite n, ih (fun j hj ↦ h j (by omega)), by simp [raySite, neighbors]⟩,
      h _ le_rfl⟩

/-- If the n+2 sites on the positive horizontal segment starting at the origin are all
open, its endpoint is reached at step n+1 and could not have been reached at step n. -/
theorem stoppedProbability_ray_bound (n : ℕ) (p : unitInterval) :
    stoppedProbability n p ≤ 1 - (p : ℝ)^(n+2) := by
  let ray : Set Ranks := ((segment (n+1)) : Set Site).pi fun _ ↦ Iic p
  have hm : MeasurableSet ray :=
    MeasurableSet.pi (segment _).countable_toSet fun _ _ ↦ measurableSet_Iic
  have mass : marks.real ray = (p : ℝ)^(n+2) := by
    rw [measureReal_def, marks, Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_Iic)]
    simp [segment_card, ENNReal.toReal_ofReal p.2.1]
  have sep : stoppedEvent p n ⊆ rayᶜ := by
    intro u hs hr
    have hopen (j : ℕ) (hj : j ≤ n+1) : occupiedAt p u (raySite j) = true := by
      apply decide_eq_true
      exact hr _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩)
    have hnew := reach_segment _ _ hopen
    rw [show reached (occupiedAt p u) (n+1) = reached (occupiedAt p u) n from hs] at hnew
    have hx := rightmost hnew
    simp [raySite] at hx
  rw [stoppedProbability_eq_measure, ← mass, ← probReal_compl_eq_one_sub hm]
  exact measureReal_mono sep

/-- At each fixed exploration depth, sending the number of copies to infinity gives zero. -/
theorem fixed_depth_limit (n : ℕ) :
    Tendsto (fun k ↦ (moment k n : ℝ)) atTop (𝓝 0) := by
  have hlim : ∀ᵐ p : unitInterval, Tendsto (fun k : ℕ ↦ stoppedProbability n p ^ k)
      atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [volume.ae_ne (0 : unitInterval)] with p hp
    have hp' : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 (fun h ↦ hp (Subtype.ext h.symm))
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (stoppedProbability_mem n p).1
      ((stoppedProbability_ray_bound n p).trans_lt (sub_lt_self 1 (pow_pos hp' _)))
  have lim := tendsto_integral_of_dominated_convergence (fun _ : unitInterval ↦ (1 : ℝ))
    (fun k ↦ ((stoppedProbability_continuous n).pow k).aestronglyMeasurable)
    (integrable_const (μ := (volume : Measure unitInterval)) 1) (fun k ↦ ?_) hlim
  · simpa only [moment_eq_integral, Pi.pow_apply, integral_zero] using lim
  · apply ae_of_all
    intro p
    obtain ⟨h0, h1⟩ := stoppedProbability_mem n p
    exact (abs_of_nonneg (pow_nonneg h0 k)).le.trans (pow_le_one₀ h0 h1)

end SquareSite
