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

/-- An event is `s`-local if it is determined by the marks on the finite set `s`. -/
def Local (s : Finset Site) (E : Set Ranks) : Prop :=
  ∃ T : Set (s → unitInterval), MeasurableSet T ∧ E = restr s ⁻¹' T

theorem badEvent_local (k : ℕ) (c : ℤ × ℤ) {s : Finset Site} (hs : region k c ⊆ s) :
    Local s (badEvent p k c) := by
  refine ⟨occR p s ⁻¹' {w | ¬ Good (extend s w) k c}, measurable_occR p s
    (measurableSet_bool _ _), ?_⟩
  ext u
  simp only [badEvent, mem_setOf_eq, mem_preimage]
  rw [good_congr k c (o' := extend s (occR p s (restr s u)))]
  intro z hz
  simp only [extend, hs hz, occR, restr, occupiedAt, dite_true]
  exact decide_eq_decide.mpr Iff.rfl

theorem Local.inter {s : Finset Site} {E F : Set Ranks} (hE : Local s E) (hF : Local s F) :
    Local s (E ∩ F) := by
  obtain ⟨T, hT, rfl⟩ := hE
  obtain ⟨T', hT', rfl⟩ := hF
  exact ⟨T ∩ T', hT.inter hT', rfl⟩

theorem measure_inter_local {s t : Finset Site} (hst : Disjoint s t) {E F : Set Ranks}
    (hE : Local s E) (hF : Local t F) : marks (E ∩ F) = marks E * marks F := by
  obtain ⟨T, hT, rfl⟩ := hE
  obtain ⟨T', hT', rfl⟩ := hF
  exact (indep_restr hst).measure_inter_preimage_eq_mul _ _ hT hT'

/-- Order the nine offsets by `3 d.1 + d.2`; the 36 increasing pairs. -/
def key (d : ℤ × ℤ) : ℤ := 3 * d.1 + d.2

def pairs : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := (offs ×ˢ offs).filter fun x => key x.1 < key x.2

/-- Increasing pairs on a common side: 12. -/
def sidePairs : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := pairs.filter fun x => SameSide x.1 x.2

/-- Pairs cutting off a corner: 4. -/
def cornerPairs : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  {((1, 0), (0, 1)), ((1, 0), (0, -1)), ((-1, 0), (0, 1)), ((-1, 0), (0, -1))}

/-- Increasing pairs of non-central cells: 28. -/
def ringPairs : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  pairs.filter fun x => x.1 ≠ (0, 0) ∧ x.2 ≠ (0, 0)

theorem card_sidePairs : sidePairs.card = 12 := by decide
theorem card_cornerPairs : cornerPairs.card = 4 := by decide
theorem card_ringPairs : ringPairs.card = 28 := by decide

theorem order_pair {d₁ d₂ : ℤ × ℤ} (h₁ : d₁ ∈ offs) (h₂ : d₂ ∈ offs) (hne : d₁ ≠ d₂) :
    key d₁ < key d₂ ∨ key d₂ < key d₁ := by
  have hk : key d₁ ≠ key d₂ := by
    intro he
    apply hne
    obtain ⟨a1, a2, a3, a4⟩ := mem_offs.mp h₁
    obtain ⟨b1, b2, b3, b4⟩ := mem_offs.mp h₂
    simp only [key] at he
    ext <;> omega
  exact lt_or_gt_of_ne hk

theorem sameSide_symm {d₁ d₂ : ℤ × ℤ} (h : SameSide d₁ d₂) : SameSide d₂ d₁ := by
  unfold SameSide at h ⊢
  tauto

/-- A bad level-(k+1) block contains a forbidden pattern of bad sub-blocks. -/
theorem bad_succ_subset (k : ℕ) (c : ℤ × ℤ) :
    badEvent p (k + 1) c ⊆
      ((⋃ x ∈ sidePairs, badEvent p k (sub c x.1) ∩ badEvent p k (sub c x.2)) ∪
        ⋃ x ∈ cornerPairs, badEvent p k (sub c x.1) ∩ badEvent p k (sub c x.2)) ∪
      ⋃ x ∈ ringPairs, badEvent p k (sub c (0, 0)) ∩
        (badEvent p k (sub c x.1) ∩ badEvent p k (sub c x.2)) := by
  intro u hu
  simp only [badEvent, mem_setOf_eq, Good, Admissible] at hu
  simp only [mem_union, mem_iUnion, mem_inter_iff, badEvent, mem_setOf_eq, exists_prop]
  by_cases A1 : ∀ d₁ ∈ offs, ∀ d₂ ∈ offs, SameSide d₁ d₂ →
      ¬ Good (occupiedAt p u) k (sub c d₁) → ¬ Good (occupiedAt p u) k (sub c d₂) → d₁ = d₂
  · by_cases A2 : ∀ s t : ℤ, (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) →
        ¬ (¬ Good (occupiedAt p u) k (sub c (s, 0)) ∧ ¬ Good (occupiedAt p u) k (sub c (0, t)))
    · -- the centre clause fails
      have A3 : ¬ (¬ Good (occupiedAt p u) k (sub c (0, 0)) → ∀ d₁ ∈ offs, ∀ d₂ ∈ offs,
          d₁ ≠ (0, 0) → d₂ ≠ (0, 0) → ¬ Good (occupiedAt p u) k (sub c d₁) →
          ¬ Good (occupiedAt p u) k (sub c d₂) → d₁ = d₂) := fun h => hu ⟨A1, A2, h⟩
      push_neg at A3
      obtain ⟨n0, d₁, h₁, d₂, h₂, z₁, z₂, n₁, n₂, hne⟩ := A3
      right
      rcases order_pair h₁ h₂ hne with l | l
      · exact ⟨(d₁, d₂), by simp [ringPairs, pairs, h₁, h₂, l, z₁, z₂], n0, n₁, n₂⟩
      · exact ⟨(d₂, d₁), by simp [ringPairs, pairs, h₁, h₂, l, z₁, z₂], n0, n₂, n₁⟩
    · push_neg at A2
      obtain ⟨s, t, hs, ht, n₁, n₂⟩ := A2
      left; right
      refine ⟨((s, 0), (0, t)), ?_, n₁, n₂⟩
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp [cornerPairs]
  · push_neg at A1
    obtain ⟨d₁, h₁, d₂, h₂, hs, n₁, n₂, hne⟩ := A1
    left; left
    rcases order_pair h₁ h₂ hne with l | l
    · exact ⟨(d₁, d₂), by simp [sidePairs, pairs, h₁, h₂, l, hs], n₁, n₂⟩
    · exact ⟨(d₂, d₁), by simp [sidePairs, pairs, h₁, h₂, l, sameSide_symm hs], n₂, n₁⟩

theorem pair_ne {x : (ℤ × ℤ) × (ℤ × ℤ)} (hx : x ∈ pairs) (c : ℤ × ℤ) :
    sub c x.1 ≠ sub c x.2 := by
  intro h
  have hx' := (Finset.mem_filter.mp hx).2
  simp only [key] at hx'
  simp only [sub, Prod.mk.injEq] at h
  omega

theorem measure_pair (k : ℕ) (c : ℤ × ℤ) {x : (ℤ × ℤ) × (ℤ × ℤ)} (hx : x ∈ pairs) :
    marks (badEvent p k (sub c x.1) ∩ badEvent p k (sub c x.2)) =
      marks (badEvent p k (sub c x.1)) * marks (badEvent p k (sub c x.2)) :=
  measure_bad_inter p k (pair_ne hx c)

theorem measure_triple (k : ℕ) (c : ℤ × ℤ) {x : (ℤ × ℤ) × (ℤ × ℤ)} (hx : x ∈ ringPairs) :
    marks (badEvent p k (sub c (0, 0)) ∩
        (badEvent p k (sub c x.1) ∩ badEvent p k (sub c x.2))) =
      marks (badEvent p k (sub c (0, 0))) *
        (marks (badEvent p k (sub c x.1)) * marks (badEvent p k (sub c x.2))) := by
  have hx' := Finset.mem_filter.mp hx
  have hne1 : sub c (0, 0) ≠ sub c x.1 := by
    intro h; apply hx'.2.1; simp only [sub, Prod.mk.injEq] at h; ext <;> simp <;> omega
  have hne2 : sub c (0, 0) ≠ sub c x.2 := by
    intro h; apply hx'.2.2; simp only [sub, Prod.mk.injEq] at h; ext <;> simp <;> omega
  have hdisj : Disjoint (region k (sub c (0, 0))) (region k (sub c x.1) ∪ region k (sub c x.2)) :=
    Finset.disjoint_union_right.mpr ⟨region_disjoint hne1, region_disjoint hne2⟩
  rw [measure_inter_local hdisj (badEvent_local p k _ subset_rfl)
    ((badEvent_local p k _ Finset.subset_union_left).inter
      (badEvent_local p k _ Finset.subset_union_right)), measure_pair p k c hx'.1]

/-- The renormalisation inequality `P(bad_{k+1}) ≤ 16 ε² + 28 ε³`, iterated:
with `q = 1 - p` and `ρ = 16 q + 28 q²`, `P(bad_k) ≤ q ρ^k`. -/
theorem measure_bad_le (hq : 16 * (1 - (p : ℝ)) + 28 * (1 - (p : ℝ)) ^ 2 ≤ 1) :
    ∀ (k : ℕ) (c : ℤ × ℤ), marks (badEvent p k c) ≤
      ENNReal.ofReal ((1 - (p : ℝ)) * (16 * (1 - (p : ℝ)) + 28 * (1 - (p : ℝ)) ^ 2) ^ k)
  | 0, c => by simp [measure_bad_zero]
  | k + 1, c => by
    have q0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
    set q : ℝ := 1 - (p : ℝ) with hqdef
    set ρ : ℝ := 16 * q + 28 * q ^ 2 with hρ
    have ρ0 : 0 ≤ ρ := by positivity
    set δ : ℝ := q * ρ ^ k with hδ
    have δ0 : 0 ≤ δ := by positivity
    have δq : δ ≤ q := by
      have : ρ ^ k ≤ 1 := pow_le_one₀ ρ0 hq
      calc δ = q * ρ ^ k := rfl
        _ ≤ q * 1 := mul_le_mul_of_nonneg_left this q0
        _ = q := mul_one q
    have IH := measure_bad_le hq k
    calc marks (badEvent p (k + 1) c)
        ≤ marks (((⋃ x ∈ sidePairs, badEvent p k (sub c x.1) ∩ badEvent p k (sub c x.2)) ∪
            ⋃ x ∈ cornerPairs, badEvent p k (sub c x.1) ∩ badEvent p k (sub c x.2)) ∪
          ⋃ x ∈ ringPairs, badEvent p k (sub c (0, 0)) ∩
            (badEvent p k (sub c x.1) ∩ badEvent p k (sub c x.2))) :=
          measure_mono (bad_succ_subset p k c)
      _ ≤ (∑ x ∈ sidePairs, marks (badEvent p k (sub c x.1) ∩ badEvent p k (sub c x.2)) +
            ∑ x ∈ cornerPairs, marks (badEvent p k (sub c x.1) ∩ badEvent p k (sub c x.2))) +
          ∑ x ∈ ringPairs, marks (badEvent p k (sub c (0, 0)) ∩
            (badEvent p k (sub c x.1) ∩ badEvent p k (sub c x.2))) := by
          refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
            (add_le_add (measure_biUnion_finset_le _ _) (measure_biUnion_finset_le _ _)))
            (measure_biUnion_finset_le _ _))
      _ ≤ (∑ _x ∈ sidePairs, ENNReal.ofReal δ * ENNReal.ofReal δ +
            ∑ _x ∈ cornerPairs, ENNReal.ofReal δ * ENNReal.ofReal δ) +
          ∑ _x ∈ ringPairs, ENNReal.ofReal δ * (ENNReal.ofReal δ * ENNReal.ofReal δ) := by
          gcongr with x hx x hx x hx
          · rw [measure_pair p k c (Finset.mem_filter.mp hx).1]
            exact mul_le_mul' (IH _) (IH _)
          · have hxp : sub c x.1 ≠ sub c x.2 := by
              simp only [cornerPairs, Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl | rfl <;> simp [sub]
            rw [measure_bad_inter p k hxp]
            exact mul_le_mul' (IH _) (IH _)
          · rw [measure_triple p k c hx]
            exact mul_le_mul' (IH _) (mul_le_mul' (IH _) (IH _))
      _ = ENNReal.ofReal (16 * δ ^ 2 + 28 * δ ^ 3) := by
          simp only [Finset.sum_const, card_sidePairs, card_cornerPairs, card_ringPairs,
            nsmul_eq_mul]
          have hn : ∀ (n : ℕ) (x : ℝ), (n : ℝ≥0∞) * ENNReal.ofReal x =
              ENNReal.ofReal (n * x) := fun n x => by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
          rw [← ENNReal.ofReal_mul δ0, ← ENNReal.ofReal_mul δ0,
            hn, hn, hn, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          push_cast
          ring
      _ ≤ ENNReal.ofReal (q * ρ ^ (k + 1)) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : 16 * δ + 28 * δ ^ 2 ≤ ρ := by
            rw [hρ]; nlinarith
          calc 16 * δ ^ 2 + 28 * δ ^ 3 = δ * (16 * δ + 28 * δ ^ 2) := by ring
            _ ≤ δ * ρ := mul_le_mul_of_nonneg_left h1 δ0
            _ = q * ρ ^ (k + 1) := by rw [hδ]; ring

/-- If `q + 16 q + 28 q² < 1` with `q = 1 - p`, the origin percolates with positive
probability. -/
theorem theta_pos (hq : 17 * (1 - (p : ℝ)) + 28 * (1 - (p : ℝ)) ^ 2 < 1) : 0 < theta p := by
  have q0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  set q : ℝ := 1 - (p : ℝ) with hqdef
  set ρ : ℝ := 16 * q + 28 * q ^ 2 with hρ
  have r0 : 0 ≤ ρ := by positivity
  have r1 : ρ < 1 := by rw [hρ]; nlinarith
  have hq' : 16 * q + 28 * q ^ 2 ≤ 1 := r1.le
  set A := ⋃ k, badEvent p k (0, 0) with hA
  have hAle : marks A ≤ ENNReal.ofReal (q * (1 - ρ)⁻¹) := by
    calc marks A ≤ ∑' k, marks (badEvent p k (0, 0)) := measure_iUnion_le _
      _ ≤ ∑' k, ENNReal.ofReal (q * ρ ^ k) :=
          ENNReal.tsum_le_tsum fun k => measure_bad_le p hq' k _
      _ = ENNReal.ofReal (∑' k, q * ρ ^ k) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
            ((summable_geometric_of_lt_one r0 r1).mul_left _)).symm
      _ = _ := by rw [tsum_mul_left, tsum_geometric_of_lt_one r0 r1]
  have hlt : q * (1 - ρ)⁻¹ < 1 := by
    have hpos : 0 < 1 - ρ := by linarith
    rw [← div_eq_mul_inv, div_lt_one hpos, hρ]
    nlinarith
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

theorem criticalProbability_le (hq : 17 * (1 - (p : ℝ)) + 28 * (1 - (p : ℝ)) ^ 2 < 1) :
    criticalProbability ≤ p :=
  sInf_le (theta_pos p hq)

/-- Unconditional upper bound: `p_c ≤ 0.946`. -/
theorem criticalProbability_le_946 : (criticalProbability : ℝ) ≤ 946 / 1000 := by
  have h := criticalProbability_le (⟨946 / 1000, by norm_num, by norm_num⟩ : unitInterval)
    (by norm_num)
  exact h

end SquareSite.Blocks
