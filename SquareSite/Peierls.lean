module

public import SquareSite.ClusterTail
public import SquareSite.PeierlsModel

/-! A Peierls argument for an upper bound on the critical probability.

The probabilistic and counting halves are proved here. The planar input — that a finite open
cluster of the origin is surrounded by a closed *-circuit — is isolated as the purely
deterministic proposition `PlanarDuality`. Every result that uses it carries it as an explicit
hypothesis. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators Topology unitInterval ENNReal

namespace SquareSite

/-- Positivity of the percolation probability at p is an upper test for the threshold. -/
theorem critical_le_of_theta_pos {p : unitInterval} (h : 0 < theta p) : criticalProbability ≤ p :=
  sInf_le h

def starDirs : Fin 8 → Site :=
  ![(1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1), (1, -1)]

theorem exists_starDir {z w : Site} (h : starAdj z w) : ∃ d, w = z + starDirs d := by
  obtain ⟨a, b⟩ := z
  obtain ⟨x, y⟩ := w
  obtain ⟨hne, h1, h1', h2, h2'⟩ := h
  simp only at h1 h1' h2 h2'
  obtain ⟨u, rfl⟩ : ∃ u, x = a + u := ⟨x - a, by ring⟩
  obtain ⟨v, rfl⟩ : ∃ v, y = b + v := ⟨y - b, by ring⟩
  simp only [add_sub_cancel_left] at h1 h1' h2 h2'
  interval_cases u <;> interval_cases v <;> first
    | (refine ⟨0, ?_⟩; simp [starDirs]; done)
    | (refine ⟨1, ?_⟩; simp [starDirs]; done)
    | (refine ⟨2, ?_⟩; simp [starDirs]; done)
    | (refine ⟨3, ?_⟩; simp [starDirs]; done)
    | (refine ⟨4, ?_⟩; simp [starDirs]; done)
    | (refine ⟨5, ?_⟩; simp [starDirs]; done)
    | (refine ⟨6, ?_⟩; simp [starDirs]; done)
    | (refine ⟨7, ?_⟩; simp [starDirs]; done)
    | (exfalso; simp at hne)

/-- The walk with prescribed king moves. -/
def starWalk (z : Site) {ℓ : ℕ} (s : Fin ℓ → Fin 8) : ℕ → Site
  | 0 => z
  | n + 1 => starWalk z s n + (if h : n < ℓ then starDirs (s ⟨n, h⟩) else 0)

def walkSet (z : Site) {ℓ : ℕ} (s : Fin ℓ → Fin 8) : Finset Site :=
  (Finset.range (ℓ + 1)).image (starWalk z s)

def closedPathEventFrom (p : unitInterval) (ℓ : ℕ) (z : Site) : Set Ranks :=
  {u | ClosedStarPathFrom (occupiedAt p u) ℓ z}

def closedPathEvent (p : unitInterval) (ℓ : ℕ) (k : ℤ) : Set Ranks :=
  closedPathEventFrom p ℓ (k, 0)

theorem closedPathEventFrom_subset (p : unitInterval) (ℓ : ℕ) (z : Site) :
    closedPathEventFrom p ℓ z ⊆ ⋃ s ∈ (Finset.univ : Finset (Fin ℓ → Fin 8)).filter
      (fun s ↦ (walkSet z s).card = ℓ + 1), pattern p (walkSet z s) ∅ := by
  rintro u ⟨c, hinj, h0, hadj, hcl⟩
  have hd (i : Fin ℓ) := exists_starDir (hadj i)
  let s : Fin ℓ → Fin 8 := fun i ↦ (hd i).choose
  have hw : ∀ n (hn : n < ℓ + 1), starWalk z s n = c ⟨n, hn⟩ := by
    intro n
    induction n with
    | zero => intro _; simpa [starWalk] using h0.symm
    | succ n ih =>
      intro hn
      have hn' : n < ℓ := by omega
      have := (hd ⟨n, hn'⟩).choose_spec
      simp only [starWalk, hn', dite_true, ih (by omega)]
      exact this.symm
  simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨s, ?_, ?_⟩
  · rw [walkSet, Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    simp only [Finset.coe_range, mem_Iio] at ha hb
    rw [hw a ha, hw b hb] at hab
    simpa using hinj hab
  · apply pattern_mem.mpr
    intro w hz
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
    rw [hw n (Finset.mem_range.mp hn)]
    simpa using hcl _

theorem closedPathEventFrom_measure_le (p : unitInterval) (ℓ : ℕ) (z : Site) :
    marks (closedPathEventFrom p ℓ z) ≤ ENNReal.ofReal (8 ^ ℓ * (1 - p : ℝ) ^ (ℓ + 1)) := by
  refine (measure_mono (closedPathEventFrom_subset p ℓ z)).trans
    ((measure_biUnion_finset_le _ _).trans ?_)
  have hq : (0 : ℝ) ≤ 1 - p := sub_nonneg.mpr p.2.2
  calc ∑ s ∈ (Finset.univ : Finset (Fin ℓ → Fin 8)).filter (fun s ↦ (walkSet z s).card = ℓ + 1),
        marks (pattern p (walkSet z s) ∅)
      = ∑ s ∈ (Finset.univ : Finset (Fin ℓ → Fin 8)).filter (fun s ↦ (walkSet z s).card = ℓ + 1),
        ENNReal.ofReal ((1 - p : ℝ) ^ (ℓ + 1)) := by
        apply Finset.sum_congr rfl
        intro s hs
        rw [← ofReal_measureReal (measure_ne_top _ _), pattern_mass p (Finset.empty_subset _)]
        simp [(Finset.mem_filter.mp hs).2]
    _ ≤ ∑ _s : Fin ℓ → Fin 8, ENNReal.ofReal ((1 - p : ℝ) ^ (ℓ + 1)) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = ENNReal.ofReal (8 ^ ℓ * (1 - p : ℝ) ^ (ℓ + 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
        simp

theorem closedPathEvent_measure_le (p : unitInterval) (ℓ : ℕ) (k : ℤ) :
    marks (closedPathEvent p ℓ k) ≤ ENNReal.ofReal (8 ^ ℓ * (1 - p : ℝ) ^ (ℓ + 1)) :=
  closedPathEventFrom_measure_le p ℓ (k, 0)

theorem complement_subset (hD : PlanarDuality) (p : unitInterval) :
    (percolates p)ᶜ ⊆ pattern p {(0, 0)} ∅ ∪
      ⋃ ℓ : ℕ, ⋃ k ∈ Finset.Icc 1 ℓ, closedPathEvent p ℓ (k : ℤ) := by
  intro u hu
  simp only [percolates, mem_compl_iff, mem_ofPred_eq, Set.not_infinite] at hu
  by_cases h0 : occupiedAt p u (0, 0) = true
  · right
    obtain ⟨ℓ, k, hk1, hkl, hpath⟩ := hD _ h0 hu
    simp only [mem_iUnion]
    exact ⟨ℓ, k, Finset.mem_Icc.mpr ⟨hk1, hkl⟩, hpath⟩
  · left
    apply pattern_mem.mpr
    intro z hz
    rw [Finset.mem_singleton.mp hz]
    simpa using h0

theorem peierls_sum (q : ℝ) (h0 : 0 ≤ q) (h1 : 8 * q < 1) :
    HasSum (fun ℓ : ℕ ↦ (ℓ : ℝ) * 8 ^ ℓ * q ^ (ℓ + 1)) (q * (8 * q / (1 - 8 * q) ^ 2)) := by
  have hr : ‖8 * q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact h1
  have := (hasSum_coe_mul_geometric_of_norm_lt_one hr).mul_left q
  convert this using 1
  funext ℓ
  ring

/-- Conditional Peierls bound, stated as an explicit lower bound for the percolation
probability. With q = 1 - p and 8q < 1, θ(p) ≥ 1 - q - q·8q/(1-8q)². -/
theorem theta_lower_of_duality (hD : PlanarDuality) (p : unitInterval)
    (hp : 8 * (1 - (p : ℝ)) < 1) :
    1 - (1 - (p : ℝ)) - (1 - p) * (8 * (1 - p) / (1 - 8 * (1 - p)) ^ 2) ≤ theta p := by
  set q : ℝ := 1 - p with hqdef
  have hq0 : 0 ≤ q := sub_nonneg.mpr p.2.2
  have hS := peierls_sum q hq0 hp
  have hU : marks (⋃ ℓ : ℕ, ⋃ k ∈ Finset.Icc 1 ℓ, closedPathEvent p ℓ (k : ℤ)) ≤
      ENNReal.ofReal (q * (8 * q / (1 - 8 * q) ^ 2)) := by
    calc _ ≤ ∑' ℓ : ℕ, marks (⋃ k ∈ Finset.Icc 1 ℓ, closedPathEvent p ℓ (k : ℤ)) :=
          measure_iUnion_le _
      _ ≤ ∑' ℓ : ℕ, ENNReal.ofReal ((ℓ : ℝ) * 8 ^ ℓ * q ^ (ℓ + 1)) := by
          refine ENNReal.tsum_le_tsum fun ℓ ↦ (measure_biUnion_finset_le _ _).trans ?_
          calc _ ≤ ∑ k ∈ Finset.Icc 1 ℓ, ENNReal.ofReal (8 ^ ℓ * q ^ (ℓ + 1)) :=
                Finset.sum_le_sum fun k _ ↦ closedPathEvent_measure_le p ℓ k
            _ = _ := by
                rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show ℓ + 1 - 1 = ℓ by omega,
                  ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
                congr 1
                ring
      _ = _ := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun ℓ ↦ by positivity) hS.summable, hS.tsum_eq]
  have hO : marks.real (pattern p {(0, 0)} ∅) = q := by
    rw [pattern_mass p (Finset.empty_subset _)]
    simp [hqdef]
  have hc : marks.real (percolates p)ᶜ ≤ q + q * (8 * q / (1 - 8 * q) ^ 2) := by
    calc _ ≤ marks.real (pattern p {(0, 0)} ∅ ∪
            ⋃ ℓ : ℕ, ⋃ k ∈ Finset.Icc 1 ℓ, closedPathEvent p ℓ (k : ℤ)) :=
          measureReal_mono (complement_subset hD p)
      _ ≤ marks.real (pattern p {(0, 0)} ∅) +
            marks.real (⋃ ℓ : ℕ, ⋃ k ∈ Finset.Icc 1 ℓ, closedPathEvent p ℓ (k : ℤ)) :=
          measureReal_union_le _ _
      _ ≤ _ := by
          rw [hO]
          gcongr
          exact ENNReal.toReal_le_of_le_ofReal (by positivity) hU
  rw [probReal_compl_eq_one_sub (percolates_measurable p)] at hc
  unfold theta
  linarith

/-- Conditional explicit upper bound: under `PlanarDuality`, p_c ≤ 10/11, and θ ≥ 2/99
throughout [10/11, 1]. -/
theorem critical_le_ten_elevenths (hD : PlanarDuality) :
    (criticalProbability : ℝ) ≤ 10 / 11 ∧
      ∀ p : unitInterval, (10 / 11 : ℝ) ≤ p → (2 / 99 : ℝ) ≤ theta p := by
  let p0 : unitInterval := ⟨10 / 11, by norm_num, by norm_num⟩
  have h0 : (2 / 99 : ℝ) ≤ theta p0 := by
    have := theta_lower_of_duality hD p0 (by norm_num [p0])
    norm_num [p0] at this
    linarith
  refine ⟨?_, fun p hp ↦ h0.trans (theta_mono (show p0 ≤ p from hp))⟩
  have := critical_le_of_theta_pos (p := p0) (by linarith)
  exact this

end SquareSite
