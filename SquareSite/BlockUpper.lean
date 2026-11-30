module

public import SquareSite.BlockGeometry
public import SquareSite.FiniteClusters
public import Mathlib.Probability.Independence.InfinitePi

/-! # An unconditional upper bound on the critical probability

Probability estimates for the hierarchical 3×3 block scheme of `SquareSite.BlockGeometry`.
A level-(k+1) block is bad only if two of its nine (independent, disjoint) sub-blocks are bad,
so `P(bad_{k+1}) ≤ 36 P(bad_k)^2`. With `q = 1 - p` this gives `P(bad_k) ≤ q (36 q)^k`, and a
union bound over all levels shows that the origin percolates with positive probability as
soon as `37 q < 1`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval ENNReal

namespace SquareSite.Blocks

variable (p : unitInterval)

/-- The event that the level-k block with index `c` is bad. -/
def badEvent (k : ℕ) (c : ℤ × ℤ) : Set Ranks := {u | ¬ Good (occupiedAt p u) k c}

/-- Restriction of the marks to a finite set of sites. -/
def restr (s : Finset Site) (u : Ranks) : s → unitInterval := fun z => u z

/-- Occupation pattern on `Site`, read from a pattern on `s` and closed outside `s`. -/
noncomputable def extend (s : Finset Site) (w : s → Bool) : Site → Bool := fun z =>
  if h : z ∈ s then w ⟨z, h⟩ else false

noncomputable def occR (s : Finset Site) (v : s → unitInterval) : s → Bool :=
  fun z => decide (v z ≤ p)

theorem badEvent_eq (k : ℕ) (c : ℤ × ℤ) : badEvent p k c =
    restr (region k c) ⁻¹' (occR p (region k c) ⁻¹'
      {w | ¬ Good (extend (region k c) w) k c}) := by
  ext u
  simp only [badEvent, mem_setOf_eq, mem_preimage]
  rw [good_congr k c (o' := extend (region k c) (occR p (region k c) (restr (region k c) u)))]
  intro z hz
  simp only [extend, hz, occR, restr, occupiedAt, dite_true]
  exact decide_eq_decide.mpr Iff.rfl

theorem measurable_restr (s : Finset Site) : Measurable (restr s) := by
  unfold restr
  fun_prop

theorem measurable_occR (s : Finset Site) : Measurable (occR p s) := by
  apply measurable_pi_lambda
  intro z
  apply measurable_to_bool
  have : (fun v : s → unitInterval => occR p s v z) ⁻¹' {true} =
      (fun v : s → unitInterval => v z) ⁻¹' Iic p := by
    ext v
    simp [occR]
  rw [this]
  exact measurable_pi_apply z measurableSet_Iic

theorem measurableSet_bool (s : Finset Site) (T : Set (s → Bool)) : MeasurableSet T :=
  (Set.to_countable T).measurableSet

theorem measurableSet_bad_pre (k : ℕ) (c : ℤ × ℤ) :
    MeasurableSet (occR p (region k c) ⁻¹' {w | ¬ Good (extend (region k c) w) k c}) :=
  measurable_occR p _ (measurableSet_bool _ _)

theorem indep_restr {s t : Finset Site} (hst : Disjoint s t) :
    IndepFun (restr s) (restr t) marks := by
  have h := (iIndepFun_infinitePi (P := fun _ : Site => (volume : Measure unitInterval))
    (X := fun _ => id) (fun _ => measurable_id)).indepFun_finset s t hst
    (fun i => measurable_pi_apply i)
  exact h

theorem measure_bad_inter (k : ℕ) {c c' : ℤ × ℤ} (h : c ≠ c') :
    marks (badEvent p k c ∩ badEvent p k c') =
      marks (badEvent p k c) * marks (badEvent p k c') := by
  rw [badEvent_eq, badEvent_eq]
  exact (indep_restr (region_disjoint h)).measure_inter_preimage_eq_mul _ _
    (measurableSet_bad_pre p k c) (measurableSet_bad_pre p k c')

theorem measure_bad_zero (c : ℤ × ℤ) : marks (badEvent p 0 c) = ENNReal.ofReal (1 - p) := by
  have e : badEvent p 0 c = pattern p {c} ∅ := by
    ext u
    simp [badEvent, Good, pattern_mem]
  have hr := pattern_mass p (s := {c}) (a := ∅) (Finset.empty_subset _)
  rw [e, ← ofReal_measureReal, hr]
  simp

/-- Order the nine offsets by `3 d.1 + d.2`; the 36 increasing pairs. -/
def key (d : ℤ × ℤ) : ℤ := 3 * d.1 + d.2

def pairs : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := (offs ×ˢ offs).filter fun x => key x.1 < key x.2

theorem card_pairs : pairs.card = 36 := by decide

theorem bad_succ_subset (k : ℕ) (c : ℤ × ℤ) :
    badEvent p (k + 1) c ⊆ ⋃ x ∈ pairs, badEvent p k (sub c x.1) ∩ badEvent p k (sub c x.2) := by
  intro u hu
  simp only [badEvent, mem_setOf_eq, Good] at hu
  push_neg at hu
  obtain ⟨d₁, h₁, d₂, h₂, n₁, n₂, hne⟩ := hu
  simp only [mem_iUnion, mem_inter_iff, badEvent, mem_setOf_eq, exists_prop]
  have hk : key d₁ ≠ key d₂ := by
    intro he
    apply hne
    obtain ⟨a1, a2, a3, a4⟩ := mem_offs.mp h₁
    obtain ⟨b1, b2, b3, b4⟩ := mem_offs.mp h₂
    simp only [key] at he
    ext <;> omega
  rcases lt_or_gt_of_ne hk with l | l
  · exact ⟨(d₁, d₂), by simp [pairs, h₁, h₂, l], n₁, n₂⟩
  · exact ⟨(d₂, d₁), by simp [pairs, h₁, h₂, l], n₂, n₁⟩

theorem pair_ne {x : (ℤ × ℤ) × (ℤ × ℤ)} (hx : x ∈ pairs) (c : ℤ × ℤ) :
    sub c x.1 ≠ sub c x.2 := by
  intro h
  have hx' := (Finset.mem_filter.mp hx).2
  simp only [key] at hx'
  simp only [sub, Prod.mk.injEq] at h
  omega

/-- The renormalisation inequality, iterated. -/
theorem measure_bad_le (hq : 36 * (1 - (p : ℝ)) ≤ 1) : ∀ (k : ℕ) (c : ℤ × ℤ),
    marks (badEvent p k c) ≤ ENNReal.ofReal ((1 - (p : ℝ)) * (36 * (1 - (p : ℝ))) ^ k)
  | 0, c => by simp [measure_bad_zero]
  | k + 1, c => by
    have q0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
    set δ : ℝ := (1 - (p : ℝ)) * (36 * (1 - (p : ℝ))) ^ k with hδ
    have δ0 : 0 ≤ δ := by positivity
    calc marks (badEvent p (k + 1) c)
        ≤ marks (⋃ x ∈ pairs, badEvent p k (sub c x.1) ∩ badEvent p k (sub c x.2)) :=
          measure_mono (bad_succ_subset p k c)
      _ ≤ ∑ x ∈ pairs, marks (badEvent p k (sub c x.1) ∩ badEvent p k (sub c x.2)) :=
          measure_biUnion_finset_le _ _
      _ = ∑ x ∈ pairs, marks (badEvent p k (sub c x.1)) * marks (badEvent p k (sub c x.2)) :=
          Finset.sum_congr rfl fun x hx => measure_bad_inter p k (pair_ne hx c)
      _ ≤ ∑ _x ∈ pairs, ENNReal.ofReal δ * ENNReal.ofReal δ :=
          Finset.sum_le_sum fun x _ =>
            mul_le_mul' (measure_bad_le hq k _) (measure_bad_le hq k _)
      _ = ENNReal.ofReal (36 * δ ^ 2) := by
          rw [Finset.sum_const, card_pairs, ← ENNReal.ofReal_mul δ0, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          push_cast
          ring
      _ ≤ ENNReal.ofReal ((1 - (p : ℝ)) * (36 * (1 - (p : ℝ))) ^ (k + 1)) := by
          apply ENNReal.ofReal_le_ofReal
          have r0 : 0 ≤ 36 * (1 - (p : ℝ)) := by positivity
          have hpow : (36 * (1 - (p : ℝ))) ^ (2 * k + 1) ≤ (36 * (1 - (p : ℝ))) ^ (k + 1) :=
            pow_le_pow_of_le_one r0 hq (by omega)
          calc 36 * δ ^ 2 = (1 - (p : ℝ)) * (36 * (1 - (p : ℝ))) ^ (2 * k + 1) := by
                rw [hδ]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hpow q0

/-- If `37 (1 - p) < 1` the origin percolates with positive probability. -/
theorem theta_pos (hq : 37 * (1 - (p : ℝ)) < 1) : 0 < theta p := by
  have q0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hq36 : 36 * (1 - (p : ℝ)) ≤ 1 := by linarith
  have r0 : 0 ≤ 36 * (1 - (p : ℝ)) := by positivity
  have r1 : 36 * (1 - (p : ℝ)) < 1 := by linarith
  set A := ⋃ k, badEvent p k (0, 0) with hA
  have hAle : marks A ≤ ENNReal.ofReal ((1 - (p : ℝ)) * (1 - 36 * (1 - (p : ℝ)))⁻¹) := by
    calc marks A ≤ ∑' k, marks (badEvent p k (0, 0)) := measure_iUnion_le _
      _ ≤ ∑' k, ENNReal.ofReal ((1 - (p : ℝ)) * (36 * (1 - (p : ℝ))) ^ k) :=
          ENNReal.tsum_le_tsum fun k => measure_bad_le p hq36 k _
      _ = ENNReal.ofReal (∑' k, (1 - (p : ℝ)) * (36 * (1 - (p : ℝ))) ^ k) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
            ((summable_geometric_of_lt_one r0 r1).mul_left _)).symm
      _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one r0 r1]
  have hlt : (1 - (p : ℝ)) * (1 - 36 * (1 - (p : ℝ)))⁻¹ < 1 := by
    have hpos : 0 < 1 - 36 * (1 - (p : ℝ)) := by linarith
    rw [← div_eq_mul_inv, div_lt_one hpos]
    linarith
  have hA1 : marks A < 1 := lt_of_le_of_lt hAle (by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hlt)
  have hsub : Aᶜ ⊆ percolates p := by
    intro u hu
    simp only [hA, mem_compl_iff, mem_iUnion, badEvent, mem_setOf_eq, not_exists,
      not_not] at hu
    exact infinite_of_good hu
  have hcompl : marks Aᶜ ≠ 0 := by
    intro h0
    have h1 : marks (univ : Set Ranks) ≤ marks A + marks Aᶜ := by
      rw [← union_compl_self A]
      exact measure_union_le _ _
    rw [measure_univ, h0, add_zero] at h1
    exact absurd hA1 (not_lt.mpr h1)
  have hperc : marks (percolates p) ≠ 0 := fun h => hcompl (measure_mono_null hsub h)
  unfold theta
  rw [measureReal_def]
  exact ENNReal.toReal_pos hperc (measure_ne_top _ _)

theorem criticalProbability_le (hq : 37 * (1 - (p : ℝ)) < 1) : criticalProbability ≤ p :=
  sInf_le (theta_pos p hq)

/-- The first unconditional upper bound: `p_c ≤ 0.973`. -/
theorem criticalProbability_le_973 : (criticalProbability : ℝ) ≤ 973 / 1000 := by
  have h := criticalProbability_le (⟨973 / 1000, by norm_num, by norm_num⟩ : unitInterval)
    (by norm_num)
  exact h

end SquareSite.Blocks
