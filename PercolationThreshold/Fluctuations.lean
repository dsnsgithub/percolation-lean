import PercolationThreshold.Combinatorics
import PercolationThreshold.CorrelationLength
import PercolationThreshold.LLN

/-!
# Order of Fluctuations (Section 3: Propositions 3.1 & 3.2, Theorem 1.7)

Formalizes Section 3 of Berlyand & Wehr (1997):
- **Layer-cake identity (Eqs. 3.2–3.3)** for moments of finite-space random variables.
- **Harris-condition scaling lemma**: under `ν > 2/d`, `L^d * δ_-(L)^2 → ∞`.
- **Proposition 3.1 (Eq. 3.1)**: Lower bound `E[(p_c^{(L)} - p_c)^2] ≥ c δ_0(L)^2`
  (and separate one-sided lower bounds `I_1 ≥ c δ_-(L)^2`, `I_2 ≥ c δ_+(L)^2`, Remark 3.1).
- **Proposition 3.2 (Eq. 3.15)**: Upper bound `E[(p_c^{(L)} - p_c)^2] ≤ C δ_0(L)^2`
  in two dimensions (and general `m`-th moment bound `E[|p_c^{(L)} - p_c|^m] ≤ C_m δ_0(L)^m`
  needed in Section 4).
- **Theorem 1.7 (Eq. 1.24)**: Two-sided fluctuation estimate in `d = 2`.
-/

open scoped BigOperators Topology
open Filter Finset MeasureTheory Set

namespace PercolationThreshold

/-! ### Layer-cake moment identities (Equations 3.2–3.3) -/

/-- For `0 ≤ x ≤ B` and `m ≥ 1`,
`x ^ m = ∫ δ in (0 : ℝ)..B, if δ < x then (m : ℝ) * δ ^ (m - 1) else 0`. -/
lemma pow_eq_intervalIntegral_indicator {x B : ℝ} (hx0 : 0 ≤ x) (hxB : x ≤ B)
    {m : ℕ} (hm : 1 ≤ m) :
    x ^ m = ∫ δ in (0 : ℝ)..B, if δ < x then (m : ℝ) * δ ^ (m - 1) else 0 := by
  have hcont : ContinuousOn (fun δ : ℝ => (m : ℝ) * δ ^ (m - 1)) (Set.uIcc 0 x) :=
    (continuousOn_const.mul (continuousOn_pow (m - 1)))
  have hint1 : IntervalIntegrable (fun δ : ℝ => if δ < x then (m : ℝ) * δ ^ (m - 1) else 0)
      volume 0 x := by
    have hbase : IntervalIntegrable (fun δ : ℝ => (m : ℝ) * δ ^ (m - 1)) volume 0 x :=
      hcont.intervalIntegrable
    refine hbase.congr_ae ?_
    have hne : ∀ᵐ δ ∂volume, δ ≠ x := by
      rw [ae_iff]; simp
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_uIoc] with δ hne hmem
    rw [Set.uIoc_of_le hx0] at hmem
    have hlt : δ < x := lt_of_le_of_ne hmem.2 hne
    simp [hlt]
  have hint2 : IntervalIntegrable (fun δ : ℝ => if δ < x then (m : ℝ) * δ ^ (m - 1) else 0)
      volume x B := by
    have hbase : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume x B := intervalIntegrable_const
    refine hbase.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with δ hmem
    rw [Set.uIoc_of_le hxB] at hmem
    have hge : ¬ δ < x := not_lt.mpr hmem.1.le
    simp [hge]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hzero : ∫ δ in x..B, (if δ < x then (m : ℝ) * δ ^ (m - 1) else 0) = 0 := by
    rw [← intervalIntegral.integral_zero (a := x) (b := B)]
    apply intervalIntegral.integral_congr_ae
    filter_upwards with δ hmem
    rw [Set.uIoc_of_le hxB] at hmem
    have hge : ¬ δ < x := not_lt.mpr hmem.1.le
    simp [hge]
  have hval : ∫ δ in (0 : ℝ)..x, (if δ < x then (m : ℝ) * δ ^ (m - 1) else 0) = x ^ m := by
    have hcongr : ∫ δ in (0 : ℝ)..x, (if δ < x then (m : ℝ) * δ ^ (m - 1) else 0) =
        ∫ δ in (0 : ℝ)..x, (m : ℝ) * δ ^ (m - 1) := by
      apply intervalIntegral.integral_congr_ae
      have hne : ∀ᵐ δ ∂volume, δ ≠ x := by rw [ae_iff]; simp
      filter_upwards [hne] with δ hne hmem
      rw [Set.uIoc_of_le hx0] at hmem
      have hlt : δ < x := lt_of_le_of_ne hmem.2 hne
      simp [hlt]
    rw [hcongr]
    have hderiv : ∀ δ ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt (fun t : ℝ => t ^ m) ((m : ℝ) * δ ^ (m - 1)) δ := fun δ _ => hasDerivAt_pow m δ
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    rw [zero_pow (by omega : m ≠ 0), sub_zero]
  rw [hval, hzero, add_zero]

/-- **Layer-cake identity for negative part**:
If `X ω ≥ -B` for all `ω`, then
`E[(max 0 (-X))^m] = ∫ δ in (0 : ℝ)..B, m * δ^(m-1) * P[X < -δ]`. -/
theorem expUnif_negPart_pow_eq_integral {n m : ℕ} (hm : 1 ≤ m) {B : ℝ} (hB : 0 ≤ B)
    (X : Equiv.Perm (Fin n) → ℝ) (hX : ∀ ω, -B ≤ X ω) :
    expUnif (fun ω => (max 0 (-X ω)) ^ m) =
      ∫ δ in (0 : ℝ)..B, (m : ℝ) * δ ^ (m - 1) * probUnif (fun ω => X ω < -δ) := by
  have hint_each : ∀ ω : Equiv.Perm (Fin n),
      IntervalIntegrable (fun δ : ℝ => if δ < max 0 (-X ω) then (m : ℝ) * δ ^ (m - 1) else 0)
        volume 0 B := by
    intro ω
    have hx0 : 0 ≤ max 0 (-X ω) := le_max_left _ _
    have hxB : max 0 (-X ω) ≤ B := max_le hB (by linarith [hX ω])
    have h1 : IntervalIntegrable (fun δ : ℝ => if δ < max 0 (-X ω) then (m : ℝ) * δ ^ (m - 1) else 0)
        volume 0 (max 0 (-X ω)) := by
      have hbase : IntervalIntegrable (fun δ : ℝ => (m : ℝ) * δ ^ (m - 1)) volume 0 (max 0 (-X ω)) :=
        (continuousOn_const.mul (continuousOn_pow (m - 1))).intervalIntegrable
      refine hbase.congr_ae ?_
      have hne : ∀ᵐ δ ∂volume, δ ≠ max 0 (-X ω) := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_uIoc] with δ hne hmem
      rw [Set.uIoc_of_le hx0] at hmem
      simp [lt_of_le_of_ne hmem.2 hne]
    have h2 : IntervalIntegrable (fun δ : ℝ => if δ < max 0 (-X ω) then (m : ℝ) * δ ^ (m - 1) else 0)
        volume (max 0 (-X ω)) B := by
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with δ hmem
      rw [Set.uIoc_of_le hxB] at hmem
      simp [not_lt.mpr hmem.1.le]
    exact h1.trans h2
  have hsum_int : ∀ (S : Finset (Equiv.Perm (Fin n))),
      ∫ δ in (0 : ℝ)..B, ∑ ω ∈ S, (if δ < max 0 (-X ω) then (m : ℝ) * δ ^ (m - 1) else 0) =
      ∑ ω ∈ S, ∫ δ in (0 : ℝ)..B, (if δ < max 0 (-X ω) then (m : ℝ) * δ ^ (m - 1) else 0) := by
    intro S
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      simp_rw [Finset.sum_cons]
      rw [← ih]
      have hsum_i : IntervalIntegrable (fun δ => ∑ ω ∈ s, if δ < max 0 (-X ω) then (m : ℝ) * δ ^ (m - 1) else 0) volume 0 B := by
        have h := IntervalIntegrable.sum s (fun ω _ => hint_each ω)
        convert h using 1; ext δ; simp
      exact intervalIntegral.integral_add (hint_each a) hsum_i
  have hsum_eq : ∑ ω : Equiv.Perm (Fin n), (max 0 (-X ω)) ^ m =
      ∫ δ in (0 : ℝ)..B, ∑ ω : Equiv.Perm (Fin n),
        if δ < max 0 (-X ω) then (m : ℝ) * δ ^ (m - 1) else 0 := by
    rw [hsum_int Finset.univ]
    apply Finset.sum_congr rfl
    intro ω _
    exact pow_eq_intervalIntegral_indicator (le_max_left _ _) (max_le hB (by linarith [hX ω])) hm
  unfold expUnif
  rw [hsum_eq, ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr_ae
  filter_upwards with δ hδ
  rw [Set.uIoc_of_le hB] at hδ
  have hδ_pos : 0 < δ := hδ.1
  unfold probUnif
  have hflt : (∑ ω : Equiv.Perm (Fin n), if δ < max 0 (-X ω) then (m : ℝ) * δ ^ (m - 1) else 0) =
      ((@Finset.filter _ (fun ω => X ω < -δ) (Classical.decPred _) Finset.univ).card : ℝ) *
      ((m : ℝ) * δ ^ (m - 1)) := by
    have hiff : ∀ ω : Equiv.Perm (Fin n), (δ < max 0 (-X ω)) ↔ (X ω < -δ) := by
      intro ω
      rw [lt_max_iff]
      constructor
      · rintro (h | h) <;> linarith
      · intro h; right; linarith
    have hcongr : (∑ ω : Equiv.Perm (Fin n), if δ < max 0 (-X ω) then (m : ℝ) * δ ^ (m - 1) else 0) =
        ∑ ω ∈ @Finset.filter _ (fun ω => X ω < -δ) (Classical.decPred _) Finset.univ,
          ((m : ℝ) * δ ^ (m - 1)) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro ω _
      by_cases h : X ω < -δ
      · simp [h, (hiff ω).mpr h]
      · simp [h, mt (hiff ω).mp h]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hflt]
  ring

/-- **Layer-cake identity for positive part**:
If `X ω ≤ B` for all `ω`, then
`E[(max 0 X)^m] = ∫ δ in (0 : ℝ)..B, m * δ^(m-1) * P[δ < X]`. -/
theorem expUnif_posPart_pow_eq_integral {n m : ℕ} (hm : 1 ≤ m) {B : ℝ} (hB : 0 ≤ B)
    (X : Equiv.Perm (Fin n) → ℝ) (hX : ∀ ω, X ω ≤ B) :
    expUnif (fun ω => (max 0 (X ω)) ^ m) =
      ∫ δ in (0 : ℝ)..B, (m : ℝ) * δ ^ (m - 1) * probUnif (fun ω => δ < X ω) := by
  have h := expUnif_negPart_pow_eq_integral hm hB (fun ω => -X ω) (fun ω => by linarith [hX ω])
  simpa only [neg_neg, neg_lt_neg_iff] using h

/-- Splitting `|X|^m` into negative and positive parts:
`|X ω|^m = (max 0 (-X ω))^m + (max 0 (X ω))^m` for `m ≥ 1`. -/
lemma abs_pow_eq_negPart_add_posPart (x : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    |x| ^ m = (max 0 (-x)) ^ m + (max 0 x) ^ m := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx, max_eq_right hx, max_eq_left (by linarith), zero_pow (by omega), zero_add]
  · rw [abs_of_neg hx, max_eq_right (by linarith : 0 ≤ -x), max_eq_left hx.le,
        zero_pow (by omega), add_zero]

/-- **Equations (3.2)–(3.3)**: Moment decomposition for `p_c^{(L)} - p_c`. -/
theorem moment_eq_I1_add_I2 {n m : ℕ} (hm : 1 ≤ m) (Γ : IncreasingEvent n)
    {pc : ℝ} (hpc0 : 0 < pc) (hpc1 : pc < 1) :
    expUnif (fun ω => |pcL Γ ω - pc| ^ m) =
      (∫ δ in (0 : ℝ)..pc, (m : ℝ) * δ ^ (m - 1) * probUnif (fun ω => pcL Γ ω < pc - δ)) +
      (∫ δ in (0 : ℝ)..(1 - pc), (m : ℝ) * δ ^ (m - 1) * probUnif (fun ω => pc + δ < pcL Γ ω)) := by
  have hsplit : expUnif (fun ω => |pcL Γ ω - pc| ^ m) =
      expUnif (fun ω => (max 0 (-(pcL Γ ω - pc))) ^ m) +
      expUnif (fun ω => (max 0 (pcL Γ ω - pc)) ^ m) := by
    unfold expUnif
    rw [← add_div, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro ω _
    exact abs_pow_eq_negPart_add_posPart _ hm
  rw [hsplit]
  have h1 := expUnif_negPart_pow_eq_integral hm hpc0.le (fun ω => pcL Γ ω - pc)
    (fun ω => by linarith [pcL_nonneg Γ ω])
  have h2 := expUnif_posPart_pow_eq_integral hm (by linarith : 0 ≤ 1 - pc) (fun ω => pcL Γ ω - pc)
    (fun ω => by linarith [pcL_le_one Γ ω])
  rw [h1, h2]
  congr 1
  · apply intervalIntegral.integral_congr
    intro δ _
    dsimp only
    have hp : (fun ω => pcL Γ ω - pc < -δ) = (fun ω => pcL Γ ω < pc - δ) := by
      ext ω; constructor <;> intro h <;> linarith
    rw [hp]
  · apply intervalIntegral.integral_congr
    intro δ _
    dsimp only
    have hp : (fun ω => δ < pcL Γ ω - pc) = (fun ω => pc + δ < pcL Γ ω) := by
      ext ω; constructor <;> intro h <;> linarith
    rw [hp]

/-! ### Harris Condition Scaling Lemma: `L^d * δ_-(L)^2 → ∞` -/

/-- Under the Harris condition `ν_- > 2 / d`, we have `L^d * δ_-(L)^2 → +∞` as `L → ∞`. -/
theorem harris_scaling_minus (M : ScalingPercolationModel)
    (harris : (2 : ℝ) / (M.d : ℝ) < M.ν_minus) :
    Tendsto (fun L : ℕ => (L : ℝ) ^ M.d * (deltaMinus M.L0_fn M.pc L) ^ 2) atTop atTop := by
  have hd_pos : (0 : ℝ) < (M.d : ℝ) := by
    have : 0 < M.d := lt_of_lt_of_le (by norm_num) M.d_ge_two
    exact_mod_cast this
  let μ : ℝ := (M.ν_minus - 2 / (M.d : ℝ)) / 2
  have hμ_pos : 0 < μ := by dsimp [μ]; linarith
  have hνμ_gt : 2 / (M.d : ℝ) < M.ν_minus - μ := by dsimp [μ]; linarith
  have hνμ_pos : 0 < M.ν_minus - μ := lt_trans (by positivity) hνμ_gt
  have hK := M.S_minus_karamata
  have hε_ev := (Metric.tendsto_nhdsWithin_nhds.mp hK.ε_tendsto) μ hμ_pos
  rcases hε_ev with ⟨δ₁, hδ₁, hε_small⟩
  have ha_ev := (Metric.tendsto_nhdsWithin_nhds.mp hK.a_tendsto) (hK.c / 2) (by linarith [hK.c_pos])
  rcases ha_ev with ⟨δ₂, hδ₂, ha_small⟩
  let x₀ : ℝ := min 1 (min (δ₁ / 2) (δ₂ / 2))
  have hx₀_pos : 0 < x₀ := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hx₀_le_one : x₀ ≤ 1 := min_le_left _ _
  let C_S : ℝ := (hK.c / 2) * Real.exp (∫ u in x₀..1, hK.ε u / u) * x₀ ^ (-μ)
  have hCS_pos : 0 < C_S :=
    mul_pos (mul_pos (by linarith [hK.c_pos]) (Real.exp_pos _)) (Real.rpow_pos_of_pos hx₀_pos _)
  have hSt_lower : ∀ t, 0 < t → t ≤ x₀ → C_S * t ^ μ ≤ M.S_minus t := by
    intro t ht0 htx
    rw [hK.rep t ht0 (htx.trans hx₀_le_one)]
    have hsplit : ∫ u in t..1, hK.ε u / u =
        (∫ u in t..x₀, hK.ε u / u) + (∫ u in x₀..1, hK.ε u / u) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hK.ε_integrable t x₀ ht0 htx hx₀_le_one)
        (hK.ε_integrable x₀ 1 hx₀_pos hx₀_le_one le_rfl)).symm
    have hint_ge : (-μ) * Real.log (x₀ / t) ≤ ∫ u in t..x₀, hK.ε u / u := by
      have hlog_eq : ∫ u in t..x₀, (-μ) * (1 / u) = (-μ) * Real.log (x₀ / t) := by
        rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos ht0 hx₀_pos]
      rw [← hlog_eq]
      apply intervalIntegral.integral_mono_on htx
      · exact (continuousOn_const.mul (continuousOn_const.div continuousOn_id
          (fun u hu => (lt_of_lt_of_le ht0 (Set.mem_Icc.mp hu).1).ne'))).intervalIntegrable_of_Icc htx
      · exact hK.ε_integrable t x₀ ht0 htx hx₀_le_one
      · intro u hu
        have hu0 : 0 < u := lt_of_lt_of_le ht0 hu.1
        have hdist : dist u 0 < δ₁ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hu0]
          have : x₀ ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
          linarith [hu.2]
        have h3 := hε_small hu0 hdist
        rw [Real.dist_eq, sub_zero, abs_lt] at h3
        have h1 : (-μ) * (1 / u) = (-μ) / u := by ring
        rw [h1]
        exact div_le_div_of_nonneg_right h3.1.le hu0.le
    have hexp_ge : x₀ ^ (-μ) * t ^ μ ≤ Real.exp (∫ u in t..x₀, hK.ε u / u) := by
      have h1 : x₀ ^ (-μ) * t ^ μ = Real.exp ((-μ) * Real.log (x₀ / t)) := by
        rw [Real.log_div hx₀_pos.ne' ht0.ne',
            Real.rpow_def_of_pos hx₀_pos, Real.rpow_def_of_pos ht0, ← Real.exp_add]
        congr 1; ring
      rw [h1]
      exact Real.exp_le_exp.mpr hint_ge
    have ha_t : hK.c / 2 ≤ hK.a t := by
      have hdist : dist t 0 < δ₂ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
        have : x₀ ≤ δ₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
        linarith
      have h3 := ha_small ht0 hdist
      rw [Real.dist_eq, abs_lt] at h3
      linarith
    rw [hsplit, Real.exp_add]
    dsimp [C_S]
    have hmul1 : (hK.c / 2) * (x₀ ^ (-μ) * t ^ μ * Real.exp (∫ u in x₀..1, hK.ε u / u)) ≤
        hK.a t * (Real.exp (∫ u in t..x₀, hK.ε u / u) * Real.exp (∫ u in x₀..1, hK.ε u / u)) := by
      apply mul_le_mul ha_t _ (by positivity) (by linarith [hK.c_pos])
      exact mul_le_mul_of_nonneg_right hexp_ge (Real.exp_pos _).le
    linarith
  let γ : ℝ := (M.d : ℝ) - 2 / (M.ν_minus - μ)
  have hγ_pos : 0 < γ := by
    dsimp [γ]
    have h1 : 2 < (M.ν_minus - μ) * (M.d : ℝ) := (div_lt_iff₀ hd_pos).mp hνμ_gt
    have h2 : 2 / (M.ν_minus - μ) < (M.d : ℝ) := (div_lt_iff₀ hνμ_pos).mpr (by linarith)
    linarith
  let K : ℝ := C_S ^ (2 / (M.ν_minus - μ))
  have hK_pos : 0 < K := Real.rpow_pos_of_pos hCS_pos _
  have hlim : Tendsto (fun L : ℕ => K * (L : ℝ) ^ γ) atTop atTop :=
    ((tendsto_rpow_atTop hγ_pos).comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop hK_pos
  refine tendsto_atTop_mono' atTop ?_ hlim
  have hsmall : ∀ᶠ L : ℕ in atTop, deltaMinus M.L0_fn M.pc L ≤ x₀ :=
    (deltaMinus_tendsto_zero M).eventually (eventually_le_nhds hx₀_pos)
  filter_upwards [eventually_ge_atTop 1, hsmall] with L hL hδx
  have hδ := M.delta_minus_pos L hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hL0_le : (M.L0_fn (pcMinus M.L0_fn M.pc L) : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast proposition_1_2_le M L hL
  have hpc_eq : pcMinus M.L0_fn M.pc L = M.pc - deltaMinus M.L0_fn M.pc L := by
    unfold deltaMinus; ring
  have hrep := M.L0_rep_minus (deltaMinus M.L0_fn M.pc L) hδ.1 hδ.2
  have hC_bound : C_S * (deltaMinus M.L0_fn M.pc L) ^ (-(M.ν_minus - μ)) ≤ (L : ℝ) := by
    have h1 := hSt_lower (deltaMinus M.L0_fn M.pc L) hδ.1 hδx
    have hpow : (deltaMinus M.L0_fn M.pc L) ^ (-(M.ν_minus - μ)) =
        (deltaMinus M.L0_fn M.pc L) ^ (-M.ν_minus) * (deltaMinus M.L0_fn M.pc L) ^ μ := by
      rw [← Real.rpow_add hδ.1]; congr 1; ring
    rw [hpc_eq] at hL0_le
    rw [hrep] at hL0_le
    calc C_S * (deltaMinus M.L0_fn M.pc L) ^ (-(M.ν_minus - μ))
        = (deltaMinus M.L0_fn M.pc L) ^ (-M.ν_minus) * (C_S * (deltaMinus M.L0_fn M.pc L) ^ μ) := by
          rw [hpow]; ring
      _ ≤ (deltaMinus M.L0_fn M.pc L) ^ (-M.ν_minus) * M.S_minus (deltaMinus M.L0_fn M.pc L) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hδ.1 _).le
      _ ≤ (L : ℝ) := hL0_le
  have hinv_bound : C_S / (L : ℝ) ≤ (deltaMinus M.L0_fn M.pc L) ^ (M.ν_minus - μ) := by
    rw [div_le_iff₀ hL_pos]
    have h1 : C_S ≤ (L : ℝ) * (deltaMinus M.L0_fn M.pc L) ^ (M.ν_minus - μ) := by
      have hpos := Real.rpow_pos_of_pos hδ.1 (M.ν_minus - μ)
      have h2 := mul_le_mul_of_nonneg_right hC_bound hpos.le
      rw [mul_assoc, ← Real.rpow_add hδ.1, neg_add_cancel, Real.rpow_zero, mul_one] at h2
      exact h2
    linarith
  have hsq_bound : K * (L : ℝ) ^ (-(2 / (M.ν_minus - μ))) ≤ (deltaMinus M.L0_fn M.pc L) ^ 2 := by
    have hr := Real.rpow_le_rpow (by positivity) hinv_bound (by positivity : 0 ≤ 2 / (M.ν_minus - μ))
    rw [Real.div_rpow hCS_pos.le hL_pos.le, ← Real.rpow_mul hδ.1.le] at hr
    have hexp : (M.ν_minus - μ) * (2 / (M.ν_minus - μ)) = 2 := by field_simp [hνμ_pos.ne']
    rw [hexp, Real.rpow_two] at hr
    have hrew : K * (L : ℝ) ^ (-(2 / (M.ν_minus - μ))) =
        C_S ^ (2 / (M.ν_minus - μ)) / (L : ℝ) ^ (2 / (M.ν_minus - μ)) := by
      dsimp [K]; rw [Real.rpow_neg hL_pos.le, ← div_eq_mul_inv]
    rw [hrew]
    exact hr
  calc K * (L : ℝ) ^ γ
      = (L : ℝ) ^ M.d * (K * (L : ℝ) ^ (-(2 / (M.ν_minus - μ)))) := by
        dsimp [γ]
        rw [← Real.rpow_natCast (L : ℝ) M.d, mul_left_comm, ← Real.rpow_add hL_pos]
        ring_nf
    _ ≤ (L : ℝ) ^ M.d * (deltaMinus M.L0_fn M.pc L) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq_bound (by positivity)

/-! ### Proposition 3.1: Lower Bound on Fluctuations (Equations 3.1–3.14) -/

/-- Fast helper: product of a continuous function and an antitone function on `[u, v]`
is interval integrable (avoids unfolding `probUnif` during typeclass/whnf synthesis). -/
lemma intervalIntegrable_mul_antitone {u v : ℝ} (huv : u ≤ v) {g f : ℝ → ℝ}
    (hg : ContinuousOn g (Set.uIcc u v)) (hf : AntitoneOn f (Set.Icc u v)) :
    IntervalIntegrable (fun x => g x * f x) volume u v := by
  have h1 : IntervalIntegrable f volume u v := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le huv]
    exact hf.integrableOn_isCompact isCompact_Icc
  exact h1.continuousOn_mul hg

/-- **Proposition 3.1 (Lower bound on `I₁`, Eq. 3.12)**:
Under the Harris condition `ν_- > 2 / d`, there exist `c > 0` and `L₀` such that for all `L ≥ L₀`,
`c * δ_-(L)^2 ≤ E[(max 0 (p_c - p_c^{(L)}))^2]`. -/
theorem proposition_3_1_I1 (M : ScalingPercolationModel)
    (harris : (2 : ℝ) / (M.d : ℝ) < M.ν_minus) :
    ∃ c > 0, ∃ L₀ : ℕ, ∀ L ≥ L₀,
      c * (deltaMinus M.L0_fn M.pc L) ^ 2 ≤
        expUnif (fun ω => (max 0 (M.pc - pcL (M.Γ L) ω)) ^ 2) := by
  have hscale := harris_scaling_minus M harris
  have hn_scale : Tendsto (fun L : ℕ => (M.n L : ℝ) * (deltaMinus M.L0_fn M.pc L) ^ 2) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hscale.const_mul_atTop M.cn_lo_pos)
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hnb := (M.n_bounds L hL).1
    nlinarith [sq_nonneg (deltaMinus M.L0_fn M.pc L)]
  have hnd_scale : Tendsto (fun L : ℕ => (M.n L : ℝ) * deltaMinus M.L0_fn M.pc L) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hn_scale
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hδ := M.delta_minus_pos L hL
    have hlt1 : deltaMinus M.L0_fn M.pc L ≤ 1 := hδ.2.le.trans M.pc_lt_one.le
    have hsq : (deltaMinus M.L0_fn M.pc L) ^ 2 ≤ deltaMinus M.L0_fn M.pc L := by nlinarith [hδ.1]
    exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
  have hev1 : ∀ᶠ L : ℕ in atTop, (32 : ℝ) ≤ (M.n L : ℝ) * deltaMinus M.L0_fn M.pc L :=
    hnd_scale.eventually (eventually_ge_atTop 32)
  have hev2 : ∀ᶠ L : ℕ in atTop,
      128 * Real.log (2 / M.ε) ≤ (M.n L : ℝ) * (deltaMinus M.L0_fn M.pc L) ^ 2 :=
    hn_scale.eventually (eventually_ge_atTop _)
  rcases Filter.eventually_atTop.mp (hev1.and (hev2.and (eventually_ge_atTop 1))) with ⟨L₀, hL₀⟩
  refine ⟨3 * M.ε / 32, by linarith [M.ε_pos], L₀, fun L hL => ?_⟩
  rcases hL₀ L hL with ⟨h32, hlog, hL1⟩
  have hδ := M.delta_minus_pos L hL1
  have hn_pos : (0 : ℝ) < (M.n L : ℝ) := by exact_mod_cast M.n_pos L
  have hcake : expUnif (fun ω => (max 0 (M.pc - pcL (M.Γ L) ω)) ^ 2) =
      ∫ δ in (0 : ℝ)..M.pc, 2 * δ * probUnif (fun ω => pcL (M.Γ L) ω < M.pc - δ) := by
    have h := expUnif_negPart_pow_eq_integral (m := 2) (by norm_num) M.pc_pos.le
      (fun ω => pcL (M.Γ L) ω - M.pc) (fun ω => by linarith [pcL_nonneg (M.Γ L) ω])
    have heq1 : (fun ω => (max 0 (M.pc - pcL (M.Γ L) ω)) ^ 2) =
        (fun ω => (max 0 (-(pcL (M.Γ L) ω - M.pc))) ^ 2) := by
      ext ω; congr 2; ring
    rw [heq1, h]
    apply intervalIntegral.integral_congr
    intro δ _
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    have hp : (fun ω => pcL (M.Γ L) ω - M.pc < -δ) = (fun ω => pcL (M.Γ L) ω < M.pc - δ) := by
      ext ω; constructor <;> intro h <;> linarith
    rw [hp]
  rw [hcake]
  let a : ℝ := deltaMinus M.L0_fn M.pc L / 4
  let b : ℝ := deltaMinus M.L0_fn M.pc L / 2
  have ha_pos : 0 < a := by dsimp [a]; linarith [hδ.1]
  have hab : a ≤ b := by dsimp [a, b]; linarith [hδ.1]
  have hb_le : b ≤ M.pc := by dsimp [b]; linarith [hδ.2]
  have hpt : ∀ δ ∈ Set.Icc a b, M.ε / 2 ≤ probUnif (fun ω => pcL (M.Γ L) ω < M.pc - δ) := by
    intro δ hδ_mem
    have hδ_ge : a ≤ δ := hδ_mem.1
    have hδ_le : δ ≤ b := hδ_mem.2
    have hδ_pos : 0 < δ := lt_of_lt_of_le ha_pos hδ_ge
    have hgap : (1 : ℝ) / (M.n L : ℝ) < (M.pc - δ) - (M.pc - 5 * δ / 4) := by
      have : 1 / (M.n L : ℝ) ≤ a / 8 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num)]
        dsimp [a]; linarith
      linarith
    have ha' : 0 ≤ M.pc - 5 * δ / 4 := by dsimp [b] at hδ_le; linarith [hδ.2]
    have hb' : M.pc - δ ≤ 1 := by linarith [M.pc_lt_one]
    obtain ⟨m, hm_le, hm_ge, hm_lt⟩ := exists_nat_div_mem_Ico (M.n_pos L) ha' hb' hgap
    let p : ℝ := M.pc - 3 * δ / 2
    have hp0 : 0 < p := by dsimp [p, b] at *; linarith [hδ.2]
    have hp1 : p < 1 := by dsimp [p]; linarith [M.pc_lt_one]
    have hp_gt_pcMinus : pcMinus M.L0_fn M.pc L < p := by
      dsimp [p, b] at *; unfold deltaMinus at hδ_le; linarith [hδ.1]
    have hp_lt_pc : p < M.pc := by dsimp [p]; linarith
    have hπ_ge : M.ε ≤ crossingProb (M.Γ L) p :=
      M.crossing_ge_eps_below L hL1 p hp_gt_pcMinus hp_lt_pc
    have hmn : (M.n L : ℝ) * (p + δ / 4) ≤ (m : ℝ) := by
      have : p + δ / 4 ≤ (m : ℝ) / (M.n L : ℝ) := by dsimp [p]; linarith
      linarith [(le_div_iff₀ hn_pos).mp this]
    have htlb := tail_lower_lower_bound (M.n_pos L) hm_le (M.Γ L) hp0 hp1 (by positivity : 0 < δ / 4) hmn
    have hexp_le : Real.exp (-2 * (M.n L : ℝ) * (δ / 4) ^ 2) ≤ M.ε / 2 := by
      have hsq : a ^ 2 ≤ δ ^ 2 := by nlinarith
      have h1 : Real.log (2 / M.ε) ≤ 2 * (M.n L : ℝ) * (δ / 4) ^ 2 := by
        have ha2 : a ^ 2 = (deltaMinus M.L0_fn M.pc L) ^ 2 / 16 := by dsimp [a]; ring
        nlinarith
      calc Real.exp (-2 * (M.n L : ℝ) * (δ / 4) ^ 2)
          ≤ Real.exp (-Real.log (2 / M.ε)) := Real.exp_le_exp.mpr (by linarith)
        _ = M.ε / 2 := by
            rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) M.ε_pos), inv_div]
    have hmono : probUnif (fun ω => pcL (M.Γ L) ω ≤ (m : ℝ) / (M.n L : ℝ)) ≤
        probUnif (fun ω => pcL (M.Γ L) ω < M.pc - δ) :=
      probUnif_mono fun ω hω => lt_of_le_of_lt hω hm_lt
    linarith
  have hint_f : ∀ u v, 0 ≤ u → u ≤ v → v ≤ M.pc →
      IntervalIntegrable (fun δ : ℝ => 2 * δ * probUnif (fun ω => pcL (M.Γ L) ω < M.pc - δ))
        volume u v := by
    intro u v _ huv _
    exact intervalIntegrable_mul_antitone huv (continuousOn_const.mul continuousOn_id)
      (fun x _ y _ hxy => probUnif_mono fun ω hω => by linarith)
  have hsplit1 : ∫ δ in (0 : ℝ)..M.pc, 2 * δ * probUnif (fun ω => pcL (M.Γ L) ω < M.pc - δ) =
      (∫ δ in (0 : ℝ)..a, 2 * δ * probUnif (fun ω => pcL (M.Γ L) ω < M.pc - δ)) +
      (∫ δ in a..b, 2 * δ * probUnif (fun ω => pcL (M.Γ L) ω < M.pc - δ)) +
      (∫ δ in b..M.pc, 2 * δ * probUnif (fun ω => pcL (M.Γ L) ω < M.pc - δ)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
          (hint_f 0 a le_rfl ha_pos.le (hab.trans hb_le))
          (hint_f a b ha_pos.le hab hb_le),
        intervalIntegral.integral_add_adjacent_intervals
          (hint_f 0 b le_rfl (ha_pos.le.trans hab) hb_le)
          (hint_f b M.pc (ha_pos.le.trans hab) hb_le le_rfl)]
  have hnn1 : 0 ≤ ∫ δ in (0 : ℝ)..a, 2 * δ * probUnif (fun ω => pcL (M.Γ L) ω < M.pc - δ) :=
    intervalIntegral.integral_nonneg ha_pos.le fun δ hδ =>
      mul_nonneg (by linarith [hδ.1]) (probUnif_nonneg _)
  have hnn3 : 0 ≤ ∫ δ in b..M.pc, 2 * δ * probUnif (fun ω => pcL (M.Γ L) ω < M.pc - δ) :=
    intervalIntegral.integral_nonneg hb_le fun δ hδ =>
      mul_nonneg (by linarith [hδ.1, ha_pos, hab]) (probUnif_nonneg _)
  have hmid : ∫ δ in a..b, 2 * δ * (M.ε / 2) ≤
      ∫ δ in a..b, 2 * δ * probUnif (fun ω => pcL (M.Γ L) ω < M.pc - δ) := by
    apply intervalIntegral.integral_mono_on hab
    · exact ((continuousOn_const.mul continuousOn_id).mul continuousOn_const).intervalIntegrable
    · exact hint_f a b ha_pos.le hab hb_le
    · intro δ hδ_m
      exact mul_le_mul_of_nonneg_left (hpt δ hδ_m) (by linarith [hδ_m.1, ha_pos])
  have heval : ∫ δ in a..b, 2 * δ * (M.ε / 2) = 3 * M.ε / 32 * (deltaMinus M.L0_fn M.pc L) ^ 2 := by
    have hcongr : (fun δ : ℝ => 2 * δ * (M.ε / 2)) = (fun δ : ℝ => M.ε * δ) := by ext δ; ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_id]
    dsimp [a, b]; ring
  linarith

/-- **Proposition 3.1 (Lower bound on `I₂`, Eq. 3.13)** (symmetric to `I₁`). -/
theorem proposition_3_1_I2 (M : ScalingPercolationModel)
    (hscale_plus : Tendsto (fun L : ℕ => (L : ℝ) ^ M.d * (deltaPlus M.L0_fn M.pc L) ^ 2) atTop atTop) :
    ∃ c > 0, ∃ L₀ : ℕ, ∀ L ≥ L₀,
      c * (deltaPlus M.L0_fn M.pc L) ^ 2 ≤
        expUnif (fun ω => (max 0 (pcL (M.Γ L) ω - M.pc)) ^ 2) := by
  have hn_scale : Tendsto (fun L : ℕ => (M.n L : ℝ) * (deltaPlus M.L0_fn M.pc L) ^ 2) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hscale_plus.const_mul_atTop M.cn_lo_pos)
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hnb := (M.n_bounds L hL).1
    nlinarith [sq_nonneg (deltaPlus M.L0_fn M.pc L)]
  have hnd_scale : Tendsto (fun L : ℕ => (M.n L : ℝ) * deltaPlus M.L0_fn M.pc L) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hn_scale
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hδ := M.delta_plus_pos L hL
    have hlt1 : deltaPlus M.L0_fn M.pc L ≤ 1 := by linarith [hδ.2, M.pc_pos]
    have hsq : (deltaPlus M.L0_fn M.pc L) ^ 2 ≤ deltaPlus M.L0_fn M.pc L := by nlinarith [hδ.1]
    exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
  have hev1 : ∀ᶠ L : ℕ in atTop, (32 : ℝ) ≤ (M.n L : ℝ) * deltaPlus M.L0_fn M.pc L :=
    hnd_scale.eventually (eventually_ge_atTop 32)
  have hev2 : ∀ᶠ L : ℕ in atTop,
      128 * Real.log (2 / M.ε) ≤ (M.n L : ℝ) * (deltaPlus M.L0_fn M.pc L) ^ 2 :=
    hn_scale.eventually (eventually_ge_atTop _)
  rcases Filter.eventually_atTop.mp (hev1.and (hev2.and (eventually_ge_atTop 1))) with ⟨L₀, hL₀⟩
  refine ⟨3 * M.ε / 32, by linarith [M.ε_pos], L₀, fun L hL => ?_⟩
  rcases hL₀ L hL with ⟨h32, hlog, hL1⟩
  have hδ := M.delta_plus_pos L hL1
  have hn_pos : (0 : ℝ) < (M.n L : ℝ) := by exact_mod_cast M.n_pos L
  have hcake : expUnif (fun ω => (max 0 (pcL (M.Γ L) ω - M.pc)) ^ 2) =
      ∫ δ in (0 : ℝ)..(1 - M.pc), 2 * δ * probUnif (fun ω => M.pc + δ < pcL (M.Γ L) ω) := by
    have h := expUnif_posPart_pow_eq_integral (m := 2) (B := 1 - M.pc) (by norm_num) (by linarith [M.pc_lt_one])
      (fun ω => pcL (M.Γ L) ω - M.pc) (fun ω => by linarith [pcL_le_one (M.Γ L) ω])
    rw [h]
    apply intervalIntegral.integral_congr
    intro δ _
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    have hp : (fun ω => δ < pcL (M.Γ L) ω - M.pc) = (fun ω => M.pc + δ < pcL (M.Γ L) ω) := by
      ext ω; constructor <;> intro h <;> linarith
    rw [hp]
  rw [hcake]
  let a : ℝ := deltaPlus M.L0_fn M.pc L / 4
  let b : ℝ := deltaPlus M.L0_fn M.pc L / 2
  have ha_pos : 0 < a := by dsimp [a]; linarith [hδ.1]
  have hab : a ≤ b := by dsimp [a, b]; linarith [hδ.1]
  have hb_le : b ≤ 1 - M.pc := by dsimp [b]; linarith [hδ.2]
  have hpt : ∀ δ ∈ Set.Icc a b, M.ε / 2 ≤ probUnif (fun ω => M.pc + δ < pcL (M.Γ L) ω) := by
    intro δ hδ_mem
    have hδ_ge : a ≤ δ := hδ_mem.1
    have hδ_le : δ ≤ b := hδ_mem.2
    have hδ_pos : 0 < δ := lt_of_lt_of_le ha_pos hδ_ge
    have hgap : (1 : ℝ) / (M.n L : ℝ) < (M.pc + 5 * δ / 4) - (M.pc + δ) := by
      have : 1 / (M.n L : ℝ) ≤ a / 8 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num)]
        dsimp [a]; linarith
      linarith
    have ha' : 0 ≤ M.pc + δ := by linarith [M.pc_pos]
    have hb' : M.pc + 5 * δ / 4 ≤ 1 := by dsimp [b] at hδ_le; linarith [hδ.2]
    obtain ⟨m, hm_le, hm_ge, hm_lt⟩ := exists_nat_div_mem_Ico (M.n_pos L) ha' hb' hgap
    let p : ℝ := M.pc + 3 * δ / 2
    have hp0 : 0 < p := by dsimp [p]; linarith [M.pc_pos]
    have hp1 : p < 1 := by dsimp [p, b] at *; linarith [hδ.2]
    have hp_lt_pcPlus : p < pcPlus M.L0_fn M.pc L := by
      dsimp [p, b] at *; unfold deltaPlus at hδ_le; linarith [hδ.1]
    have hp_gt_pc : M.pc < p := by dsimp [p]; linarith
    have hπ_ge : M.ε ≤ 1 - crossingProb (M.Γ L) p :=
      M.crossing_ge_eps_above L hL1 p hp_gt_pc hp_lt_pcPlus
    have hmn : (m : ℝ) ≤ (M.n L : ℝ) * (p - δ / 4) := by
      have : (m : ℝ) / (M.n L : ℝ) ≤ p - δ / 4 := by dsimp [p]; linarith
      linarith [(div_le_iff₀ hn_pos).mp this]
    have htlb := tail_upper_lower_bound (M.n_pos L) hm_le (M.Γ L) hp0 hp1 (by positivity : 0 < δ / 4) hmn
    have hexp_le : Real.exp (-2 * (M.n L : ℝ) * (δ / 4) ^ 2) ≤ M.ε / 2 := by
      have hsq : a ^ 2 ≤ δ ^ 2 := by nlinarith
      have h1 : Real.log (2 / M.ε) ≤ 2 * (M.n L : ℝ) * (δ / 4) ^ 2 := by
        have ha2 : a ^ 2 = (deltaPlus M.L0_fn M.pc L) ^ 2 / 16 := by dsimp [a]; ring
        nlinarith
      calc Real.exp (-2 * (M.n L : ℝ) * (δ / 4) ^ 2)
          ≤ Real.exp (-Real.log (2 / M.ε)) := Real.exp_le_exp.mpr (by linarith)
        _ = M.ε / 2 := by
            rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) M.ε_pos), inv_div]
    have hmono : probUnif (fun ω => (m : ℝ) / (M.n L : ℝ) < pcL (M.Γ L) ω) ≤
        probUnif (fun ω => M.pc + δ < pcL (M.Γ L) ω) :=
      probUnif_mono fun ω hω => lt_of_le_of_lt hm_ge hω
    linarith
  have hint_f : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 - M.pc →
      IntervalIntegrable (fun δ : ℝ => 2 * δ * probUnif (fun ω => M.pc + δ < pcL (M.Γ L) ω))
        volume u v := by
    intro u v _ huv _
    exact intervalIntegrable_mul_antitone huv (continuousOn_const.mul continuousOn_id)
      (fun x _ y _ hxy => probUnif_mono fun ω hω => by linarith)
  have hsplit1 : ∫ δ in (0 : ℝ)..(1 - M.pc), 2 * δ * probUnif (fun ω => M.pc + δ < pcL (M.Γ L) ω) =
      (∫ δ in (0 : ℝ)..a, 2 * δ * probUnif (fun ω => M.pc + δ < pcL (M.Γ L) ω)) +
      (∫ δ in a..b, 2 * δ * probUnif (fun ω => M.pc + δ < pcL (M.Γ L) ω)) +
      (∫ δ in b..(1 - M.pc), 2 * δ * probUnif (fun ω => M.pc + δ < pcL (M.Γ L) ω)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals
          (hint_f 0 a le_rfl ha_pos.le (hab.trans hb_le))
          (hint_f a b ha_pos.le hab hb_le),
        intervalIntegral.integral_add_adjacent_intervals
          (hint_f 0 b le_rfl (ha_pos.le.trans hab) hb_le)
          (hint_f b (1 - M.pc) (ha_pos.le.trans hab) hb_le le_rfl)]
  have hnn1 : 0 ≤ ∫ δ in (0 : ℝ)..a, 2 * δ * probUnif (fun ω => M.pc + δ < pcL (M.Γ L) ω) :=
    intervalIntegral.integral_nonneg ha_pos.le fun δ hδ =>
      mul_nonneg (by linarith [hδ.1]) (probUnif_nonneg _)
  have hnn3 : 0 ≤ ∫ δ in b..(1 - M.pc), 2 * δ * probUnif (fun ω => M.pc + δ < pcL (M.Γ L) ω) :=
    intervalIntegral.integral_nonneg hb_le fun δ hδ =>
      mul_nonneg (by linarith [hδ.1, ha_pos, hab]) (probUnif_nonneg _)
  have hmid : ∫ δ in a..b, 2 * δ * (M.ε / 2) ≤
      ∫ δ in a..b, 2 * δ * probUnif (fun ω => M.pc + δ < pcL (M.Γ L) ω) := by
    apply intervalIntegral.integral_mono_on hab
    · exact ((continuousOn_const.mul continuousOn_id).mul continuousOn_const).intervalIntegrable
    · exact hint_f a b ha_pos.le hab hb_le
    · intro δ hδ_m
      exact mul_le_mul_of_nonneg_left (hpt δ hδ_m) (by linarith [hδ_m.1, ha_pos])
  have heval : ∫ δ in a..b, 2 * δ * (M.ε / 2) = 3 * M.ε / 32 * (deltaPlus M.L0_fn M.pc L) ^ 2 := by
    have hcongr : (fun δ : ℝ => 2 * δ * (M.ε / 2)) = (fun δ : ℝ => M.ε * δ) := by ext δ; ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_id]
    dsimp [a, b]; ring
  linarith

/-- **Proposition 3.1 (Eq. 3.1)**: Lower bound `E[(p_c^{(L)} - p_c)^2] ≥ c * δ_0(L)^2`
for all sufficiently large `L`. -/
theorem proposition_3_1 (M : TwoDScalingModel) :
    ∃ c > 0, ∃ L₀ : ℕ, ∀ L ≥ L₀,
      c * (delta0 M.L0_fn M.pc L) ^ 2 ≤
        expUnif (fun ω => (pcL (M.Γ L) ω - M.pc) ^ 2) := by
  have harris : (2 : ℝ) / (M.d : ℝ) < M.ν_minus := by
    rw [M.d_eq_two]; norm_num; exact M.ν_gt_one
  obtain ⟨c₁, hc₁, L₁, hI1⟩ := proposition_3_1_I1 M.toScalingPercolationModel harris
  rcases M.delta_equiv with ⟨a_eq, ha_eq, _, _, L₂, hL₂⟩
  refine ⟨c₁ / (1 + 1 / a_eq) ^ 2, by positivity, max (max L₁ L₂) 1, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have h1 := hI1 L ((le_max_left _ _).trans ((le_max_left _ _).trans hL))
  have h2 := (hL₂ L ((le_max_right _ _).trans ((le_max_left _ _).trans hL))).1
  have hδ0_le : delta0 M.L0_fn M.pc L ≤ (1 + 1 / a_eq) * deltaMinus M.L0_fn M.pc L := by
    unfold delta0
    have hdp_le : deltaPlus M.L0_fn M.pc L ≤ (1 / a_eq) * deltaMinus M.L0_fn M.pc L := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ ha_eq]; linarith
    linarith
  have hle_exp : expUnif (fun ω => (max 0 (M.pc - pcL (M.Γ L) ω)) ^ 2) ≤
      expUnif (fun ω => (pcL (M.Γ L) ω - M.pc) ^ 2) := by
    unfold expUnif
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro ω _
    rcases le_or_gt (M.pc - pcL (M.Γ L) ω) 0 with h | h
    · rw [max_eq_left h]; nlinarith
    · rw [max_eq_right h.le]; nlinarith
  have hsq : (delta0 M.L0_fn M.pc L) ^ 2 / (1 + 1 / a_eq) ^ 2 ≤ (deltaMinus M.L0_fn M.pc L) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hnn : 0 ≤ delta0 M.L0_fn M.pc L := by
      unfold delta0
      linarith [(M.delta_minus_pos L hL1).1, (M.delta_plus_pos L hL1).1]
    nlinarith
  calc c₁ / (1 + 1 / a_eq) ^ 2 * (delta0 M.L0_fn M.pc L) ^ 2
      = c₁ * ((delta0 M.L0_fn M.pc L) ^ 2 / (1 + 1 / a_eq) ^ 2) := by ring
    _ ≤ c₁ * (deltaMinus M.L0_fn M.pc L) ^ 2 := mul_le_mul_of_nonneg_left hsq hc₁.le
    _ ≤ expUnif (fun ω => (max 0 (M.pc - pcL (M.Γ L) ω)) ^ 2) := h1
    _ ≤ expUnif (fun ω => (pcL (M.Γ L) ω - M.pc) ^ 2) := hle_exp

/-! ### Proposition 3.2: Upper Bound on All Moments in 2D (Equations 3.15–3.19) -/

/-- Helper: bound an interval integral `∫_{cm}^R m δ^{m-1} (2 exp(-K (δ/cm)^p)) dδ`
by `2 * m * cm^m * ∫_{z > 1} z^(m-1) exp(-K z^p) dz`. -/
lemma integral_exp_tail_bound {cm R K p : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hcm : 0 < cm) (hcmR : cm ≤ R) (hK : 0 < K) (hp : 0 < p) :
    ∫ δ in cm..R, (m : ℝ) * δ ^ (m - 1) * (2 * Real.exp (-K * (δ / cm) ^ p)) ≤
      2 * (m : ℝ) * cm ^ m * ∫ z in Set.Ioi (1 : ℝ), z ^ (m - 1) * Real.exp (-K * z ^ p) := by
  have hcomp := intervalIntegral.integral_comp_mul_left (a := (1 : ℝ)) (b := R / cm) (c := cm)
    (f := fun δ => (m : ℝ) * δ ^ (m - 1) * (2 * Real.exp (-K * (δ / cm) ^ p))) hcm.ne'
  rw [mul_one, mul_div_cancel₀ _ hcm.ne', smul_eq_mul] at hcomp
  have hsubst : ∫ δ in cm..R, (m : ℝ) * δ ^ (m - 1) * (2 * Real.exp (-K * (δ / cm) ^ p)) =
      2 * (m : ℝ) * cm ^ m * ∫ z in (1 : ℝ)..(R / cm), z ^ (m - 1) * Real.exp (-K * z ^ p) := by
    have hmul_eq : ∫ δ in cm..R, (m : ℝ) * δ ^ (m - 1) * (2 * Real.exp (-K * (δ / cm) ^ p)) =
        cm * ∫ z in (1 : ℝ)..(R / cm), (m : ℝ) * (cm * z) ^ (m - 1) * (2 * Real.exp (-K * (cm * z / cm) ^ p)) := by
      have := congrArg (cm * ·) hcomp
      rw [← mul_assoc, mul_inv_cancel₀ hcm.ne', one_mul] at this
      exact this.symm
    rw [hmul_eq]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro z _
    dsimp only
    rw [mul_div_cancel_left₀ z hcm.ne', mul_pow]
    have hpow_m : cm ^ m = cm * cm ^ (m - 1) := by
      cases m with
      | zero => omega
      | succ k => simp [pow_succ']
    rw [hpow_m]; ring
  rw [hsubst]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [intervalIntegral.integral_of_le ((one_le_div hcm).mpr hcmR)]
  exact setIntegral_mono_set (integrableOn_pow_mul_exp_neg_rpow hK hp (m - 1))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun z hz =>
      mul_nonneg (pow_nonneg (lt_trans zero_lt_one hz).le _) (Real.exp_pos _).le)
    (Eventually.of_forall fun z hz => hz.1)

set_option maxHeartbeats 800000 in
/-- **General `m`-th moment upper bound in 2D** (proves Proposition 3.2 for `m = 2` and the
4th-moment bound for Proposition 4.2 when `m = 4`):
`E[|p_c^{(L)} - p_c|^m] ≤ C * δ_0(L)^m` for all sufficiently large `L`. -/
theorem moment_upper_bound_2d (M : TwoDScalingModel) (m : ℕ) (hm : 1 ≤ m) :
    ∃ C > 0, ∃ L₀ : ℕ, ∀ L ≥ L₀,
      expUnif (fun ω => |pcL (M.Γ L) ω - M.pc| ^ m) ≤ C * (delta0 M.L0_fn M.pc L) ^ m := by
  have harris : (2 : ℝ) / (M.d : ℝ) < M.ν_minus := by
    rw [M.d_eq_two]; norm_num; exact M.ν_gt_one
  have hscale_m := harris_scaling_minus M.toScalingPercolationModel harris
  -- Pointwise Karamata bounds for `S_minus` and `S_plus`
  obtain ⟨t₁, ht₁, K₁, hK₁, hkar₁⟩ := karamata_pointwise_bound M.S_minus M.S_minus_sv.1
    M.S_minus_karamata M.S_minus_bdd M.exp_c2 M.ν_minus M.exp_c2_pos M.ν_minus_pos
  obtain ⟨t₂, ht₂, K₂, hK₂, hkar₂⟩ := karamata_pointwise_bound M.S_plus M.S_plus_sv.1
    M.S_plus_karamata M.S_plus_bdd M.exp_c2 M.ν_plus M.exp_c2_pos M.ν_plus_pos
  let B₁ : ℝ := ∫ z in Set.Ioi (1 : ℝ), z ^ (m - 1) * Real.exp (-K₁ * z ^ (M.ν_minus / 2))
  let B₂ : ℝ := ∫ z in Set.Ioi (1 : ℝ), z ^ (m - 1) * Real.exp (-K₂ * z ^ (M.ν_plus / 2))
  have hB₁_nn : 0 ≤ B₁ := setIntegral_nonneg measurableSet_Ioi fun z hz =>
    mul_nonneg (pow_nonneg (lt_trans zero_lt_one hz).le _) (Real.exp_pos _).le
  have hB₂_nn : 0 ≤ B₂ := setIntegral_nonneg measurableSet_Ioi fun z hz =>
    mul_nonneg (pow_nonneg (lt_trans zero_lt_one hz).le _) (Real.exp_pos _).le
  -- Equivalence `δ_-(L) ≍ δ_+(L)` gives `L^d * δ_+(L)^2 → ∞` and `δ_+(L) → 0`
  rcases M.delta_equiv with ⟨a_eq, ha_eq, A_eq, hA_eq, L_eq, hL_eq⟩
  have hscale_p : Tendsto (fun L : ℕ => (L : ℝ) ^ M.d * (deltaPlus M.L0_fn M.pc L) ^ 2) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hscale_m.const_mul_atTop (by positivity : 0 < 1 / A_eq ^ 2))
    filter_upwards [eventually_ge_atTop (max L_eq 1)] with L hL
    have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
    have hLeq := (hL_eq L ((le_max_left _ _).trans hL)).2
    have hdp_pos := (M.delta_plus_pos L hL1).1
    have hdm_pos := (M.delta_minus_pos L hL1).1
    have hsq : (deltaMinus M.L0_fn M.pc L) ^ 2 / A_eq ^ 2 ≤ (deltaPlus M.L0_fn M.pc L) ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hA_eq)]; nlinarith
    calc 1 / A_eq ^ 2 * ((L : ℝ) ^ M.d * (deltaMinus M.L0_fn M.pc L) ^ 2)
        = (L : ℝ) ^ M.d * ((deltaMinus M.L0_fn M.pc L) ^ 2 / A_eq ^ 2) := by ring
      _ ≤ (L : ℝ) ^ M.d * (deltaPlus M.L0_fn M.pc L) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
  have hdp_zero : Tendsto (fun L : ℕ => deltaPlus M.L0_fn M.pc L) atTop (𝓝 0) := by
    apply squeeze_zero'
    · filter_upwards [eventually_ge_atTop 1] with L hL; exact (M.delta_plus_pos L hL).1.le
    · filter_upwards [eventually_ge_atTop L_eq] with L hL
      have h1 := (hL_eq L hL).1
      have : deltaPlus M.L0_fn M.pc L ≤ (1 / a_eq) * deltaMinus M.L0_fn M.pc L := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ ha_eq]; linarith
      exact this
    · simpa only [mul_zero] using (deltaMinus_tendsto_zero M.toScalingPercolationModel).const_mul (1 / a_eq)
  have hn_m : Tendsto (fun L : ℕ => (M.n L : ℝ) * (deltaMinus M.L0_fn M.pc L) ^ 2) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hscale_m.const_mul_atTop M.cn_lo_pos)
    filter_upwards [eventually_ge_atTop 1] with L hL
    nlinarith [(M.n_bounds L hL).1, sq_nonneg (deltaMinus M.L0_fn M.pc L)]
  have hn_p : Tendsto (fun L : ℕ => (M.n L : ℝ) * (deltaPlus M.L0_fn M.pc L) ^ 2) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hscale_p.const_mul_atTop M.cn_lo_pos)
    filter_upwards [eventually_ge_atTop 1] with L hL
    nlinarith [(M.n_bounds L hL).1, sq_nonneg (deltaPlus M.L0_fn M.pc L)]
  have hnd_m : Tendsto (fun L : ℕ => (M.n L : ℝ) * deltaMinus M.L0_fn M.pc L) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hn_m
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hδ := M.delta_minus_pos L hL
    have hsq : (deltaMinus M.L0_fn M.pc L) ^ 2 ≤ deltaMinus M.L0_fn M.pc L := by nlinarith [hδ.1, hδ.2, M.pc_lt_one]
    exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
  have hnd_p : Tendsto (fun L : ℕ => (M.n L : ℝ) * deltaPlus M.L0_fn M.pc L) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hn_p
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hδ := M.delta_plus_pos L hL
    have hsq : (deltaPlus M.L0_fn M.pc L) ^ 2 ≤ deltaPlus M.L0_fn M.pc L := by nlinarith [hδ.1, hδ.2, M.pc_pos]
    exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
  have hev_m : ∀ᶠ L : ℕ in atTop,
      (16 : ℝ) ≤ (M.n L : ℝ) * deltaMinus M.L0_fn M.pc L ∧
      16 * Real.log 2 ≤ (M.n L : ℝ) * (deltaMinus M.L0_fn M.pc L) ^ 2 ∧
      2 * deltaMinus M.L0_fn M.pc L ≤ min t₁ (M.pc / 2) := by
    have h1 := hnd_m.eventually (eventually_ge_atTop 16)
    have h2 := hn_m.eventually (eventually_ge_atTop (16 * Real.log 2))
    have h3 := ((deltaMinus_tendsto_zero M.toScalingPercolationModel).const_mul 2).eventually
      (by rw [mul_zero]; exact eventually_le_nhds (lt_min ht₁ (by linarith [M.pc_pos] : 0 < M.pc / 2)))
    filter_upwards [h1, h2, h3] with L h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hev_p : ∀ᶠ L : ℕ in atTop,
      (16 : ℝ) ≤ (M.n L : ℝ) * deltaPlus M.L0_fn M.pc L ∧
      16 * Real.log 2 ≤ (M.n L : ℝ) * (deltaPlus M.L0_fn M.pc L) ^ 2 ∧
      2 * deltaPlus M.L0_fn M.pc L ≤ min t₂ ((1 - M.pc) / 2) := by
    have h1 := hnd_p.eventually (eventually_ge_atTop 16)
    have h2 := hn_p.eventually (eventually_ge_atTop (16 * Real.log 2))
    have h3 := (hdp_zero.const_mul 2).eventually
      (by rw [mul_zero]; exact eventually_le_nhds (lt_min ht₂ (by linarith [M.pc_lt_one] : 0 < (1 - M.pc) / 2)))
    filter_upwards [h1, h2, h3] with L h1 h2 h3
    exact ⟨h1, h2, h3⟩
  rcases Filter.eventually_atTop.mp (hev_m.and (hev_p.and (eventually_ge_atTop 1))) with ⟨L₀, hL₀⟩
  let C : ℝ := 4 ^ m * (2 + 2 * (m : ℝ) * (B₁ + B₂))
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, L₀, fun L hL => ?_⟩
  rcases hL₀ L hL with ⟨⟨h16m, hlogm, h2m_le⟩, ⟨h16p, hlogp, h2p_le⟩, hL1⟩
  have hδm := M.delta_minus_pos L hL1
  have hδp := M.delta_plus_pos L hL1
  have hn_pos : (0 : ℝ) < (M.n L : ℝ) := by exact_mod_cast M.n_pos L
  rw [moment_eq_I1_add_I2 hm (M.Γ L) M.pc_pos M.pc_lt_one]
  -- === Bound I₁ ===
  let cm : ℝ := 4 * deltaMinus M.L0_fn M.pc L
  have hcm_pos : 0 < cm := by dsimp [cm]; linarith [hδm.1]
  have hcm_le : cm ≤ M.pc := by
    have : 2 * deltaMinus M.L0_fn M.pc L ≤ M.pc / 2 := h2m_le.trans (min_le_right _ _)
    dsimp [cm]; linarith
  have hint_I1 : ∀ u v, 0 ≤ u → u ≤ v → v ≤ M.pc →
      IntervalIntegrable (fun δ : ℝ => (m : ℝ) * δ ^ (m - 1) * probUnif (fun ω => pcL (M.Γ L) ω < M.pc - δ))
        volume u v := by
    intro u v _ huv _
    exact intervalIntegrable_mul_antitone huv (continuousOn_const.mul (continuousOn_pow (m - 1)))
      (fun x _ y _ hxy => probUnif_mono fun ω hω => by linarith)
  have hI1_bound : ∫ δ in (0 : ℝ)..M.pc, (m : ℝ) * δ ^ (m - 1) * probUnif (fun ω => pcL (M.Γ L) ω < M.pc - δ) ≤
      cm ^ m + 2 * (m : ℝ) * cm ^ m * B₁ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hint_I1 0 cm le_rfl hcm_pos.le hcm_le) (hint_I1 cm M.pc hcm_pos.le hcm_le le_rfl)]
    have hpart1 : ∫ δ in (0 : ℝ)..cm, (m : ℝ) * δ ^ (m - 1) * probUnif (fun ω => pcL (M.Γ L) ω < M.pc - δ) ≤
        cm ^ m := by
      calc ∫ δ in (0 : ℝ)..cm, (m : ℝ) * δ ^ (m - 1) * probUnif (fun ω => pcL (M.Γ L) ω < M.pc - δ)
          ≤ ∫ δ in (0 : ℝ)..cm, (m : ℝ) * δ ^ (m - 1) := by
            apply intervalIntegral.integral_mono_on hcm_pos.le (hint_I1 0 cm le_rfl hcm_pos.le hcm_le)
              (continuousOn_const.mul (continuousOn_pow (m - 1))).intervalIntegrable
            intro δ hδ
            have hnn : 0 ≤ (m : ℝ) * δ ^ (m - 1) := mul_nonneg (Nat.cast_nonneg m) (pow_nonneg hδ.1 _)
            change _ ≤ (m : ℝ) * δ ^ (m - 1); nlinarith [probUnif_le_one (fun ω => pcL (M.Γ L) ω < M.pc - δ)]
        _ = cm ^ m := by
            have hderiv : ∀ δ ∈ Set.uIcc (0 : ℝ) cm,
                HasDerivAt (fun t : ℝ => t ^ m) ((m : ℝ) * δ ^ (m - 1)) δ := fun δ _ => hasDerivAt_pow m δ
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
                (continuousOn_const.mul (continuousOn_pow (m - 1))).intervalIntegrable,
                zero_pow (by omega : m ≠ 0), sub_zero]
    let t_m : ℝ := 2 * deltaMinus M.L0_fn M.pc L
    have htm_pos : 0 < t_m := by dsimp [t_m]; linarith [hδm.1]
    have htm_le_t1 : t_m ≤ t₁ := h2m_le.trans (min_le_left _ _)
    have htm_lt_pc : t_m < M.pc := by
      have : t_m ≤ M.pc / 2 := h2m_le.trans (min_le_right _ _)
      linarith [M.pc_pos]
    have hL0_tm_le : (M.L0_fn (M.pc - t_m) : ℝ) ≤ (L : ℝ) := by
      by_contra hgt
      push Not at hgt
      have hmem : M.pc - t_m ∈ {p : ℝ | 0 < p ∧ p < M.pc ∧ (L : ℝ) < (M.L0_fn p : ℝ)} :=
        ⟨by linarith, by linarith, hgt⟩
      have hbdd : BddBelow {p : ℝ | 0 < p ∧ p < M.pc ∧ (L : ℝ) < (M.L0_fn p : ℝ)} := ⟨0, fun p hp => hp.1.le⟩
      have hle : pcMinus M.L0_fn M.pc L ≤ M.pc - t_m := csInf_le hbdd hmem
      dsimp [t_m] at hle; unfold deltaMinus at hle hδm; linarith [hδm.1]
    have hpt_m : ∀ δ ∈ Set.Icc cm M.pc,
        probUnif (fun ω => pcL (M.Γ L) ω < M.pc - δ) ≤
        2 * Real.exp (-K₁ * (δ / cm) ^ (M.ν_minus / 2)) := by
      intro δ hδ_mem
      have hδ_ge : cm ≤ δ := hδ_mem.1
      have hδ_le : δ ≤ M.pc := hδ_mem.2
      have hδ_pos : 0 < δ := lt_of_lt_of_le hcm_pos hδ_ge
      by_cases hδ_eq : δ = M.pc
      · subst hδ_eq
        have hzero : probUnif (fun ω => pcL (M.Γ L) ω < M.pc - M.pc) = 0 := by
          unfold probUnif
          have hempty : @Finset.filter _ (fun ω => pcL (M.Γ L) ω < M.pc - M.pc)
              (Classical.decPred _) Finset.univ = ∅ := by
            ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_lt, sub_self]
            exact pcL_nonneg (M.Γ L) ω
          rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
        rw [hzero]; positivity
      · have hδ_lt_pc : δ < M.pc := lt_of_le_of_ne hδ_le hδ_eq
        have hgap : (1 : ℝ) / (M.n L : ℝ) < (M.pc - 3 * δ / 4) - (M.pc - δ) := by
          have h1 : 1 / (M.n L : ℝ) ≤ deltaMinus M.L0_fn M.pc L / 16 := by
            rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
          dsimp [cm] at hδ_ge; linarith
        obtain ⟨m₀, hm₀_le, hm₀_ge, _⟩ := exists_nat_div_mem_Ico (M.n_pos L) (by linarith) (by linarith [M.pc_lt_one]) hgap
        let p : ℝ := M.pc - δ / 2
        have hp0 : 0 < p := by dsimp [p]; linarith
        have hp_lt_pc : p < M.pc := by dsimp [p]; linarith
        have hp1 : p < 1 := hp_lt_pc.trans M.pc_lt_one
        have hmn : (m₀ : ℝ) ≤ (M.n L : ℝ) * (p - δ / 4) := by
          have : (m₀ : ℝ) / (M.n L : ℝ) ≤ p - δ / 4 := by dsimp [p]; linarith
          linarith [(div_le_iff₀ hn_pos).mp this]
        have hexp_half : Real.exp (-2 * (M.n L : ℝ) * (δ / 4) ^ 2) ≤ 1 / 2 := by
          have hsq : (deltaMinus M.L0_fn M.pc L) ^ 2 ≤ (δ / 4) ^ 2 := by
            dsimp [cm] at hδ_ge; nlinarith [hδm.1]
          have h1 : Real.log 2 ≤ 2 * (M.n L : ℝ) * (δ / 4) ^ 2 := by nlinarith
          calc Real.exp (-2 * (M.n L : ℝ) * (δ / 4) ^ 2)
              ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
            _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; ring
        have htub := tail_lower_upper_bound (M.n_pos L) hm₀_le (M.Γ L) hp0 hp1
          (by positivity : 0 < δ / 4) hmn (by linarith)
        have hmono : probUnif (fun ω => pcL (M.Γ L) ω < M.pc - δ) ≤
            probUnif (fun ω => pcL (M.Γ L) ω ≤ (m₀ : ℝ) / (M.n L : ℝ)) :=
          probUnif_mono fun ω hω => le_trans hω.le hm₀_ge
        have hcp_le := (M.crossing_exp_below L hL1 p hp0 hp_lt_pc).2
        have hcp_nn : 0 ≤ crossingProb (M.Γ L) p := probBernoulli_nonneg hp0.le hp1.le _
        have hratio_ge : (δ / cm) ^ M.ν_minus * (M.S_minus t_m / M.S_minus ((δ / cm) * t_m)) ≤
            (L : ℝ) / (M.L0_fn p : ℝ) := by
          have hp_eq : (δ / cm) * t_m = δ / 2 := by dsimp [cm, t_m]; field_simp [hδm.1.ne']; ring
          have hL0p_eq : (M.L0_fn p : ℝ) = (δ / 2) ^ (-M.ν_minus) * M.S_minus (δ / 2) :=
            M.L0_rep_minus (δ / 2) (by positivity) (by linarith)
          have hL0tm_eq : (M.L0_fn (M.pc - t_m) : ℝ) = t_m ^ (-M.ν_minus) * M.S_minus t_m :=
            M.L0_rep_minus t_m htm_pos htm_lt_pc
          have hL0p_pos : (0 : ℝ) < (M.L0_fn p : ℝ) := by
            rw [hL0p_eq]
            exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (M.S_minus_sv.1 _ (by positivity))
          have hquot : (M.L0_fn (M.pc - t_m) : ℝ) / (M.L0_fn p : ℝ) =
              (δ / cm) ^ M.ν_minus * (M.S_minus t_m / M.S_minus ((δ / cm) * t_m)) := by
            rw [hp_eq, hL0tm_eq, hL0p_eq]
            have htm_div : δ / cm = (δ / 2) / t_m := by dsimp [cm, t_m]; field_simp [hδm.1.ne']; ring
            rw [htm_div, Real.div_rpow (by positivity) htm_pos.le,
                Real.rpow_neg htm_pos.le, Real.rpow_neg (by positivity)]
            have h1 : t_m ^ M.ν_minus ≠ 0 := (Real.rpow_pos_of_pos htm_pos _).ne'
            have h2 : (δ / 2) ^ M.ν_minus ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
            have h3 : M.S_minus (δ / 2) ≠ 0 := (M.S_minus_sv.1 _ (by positivity)).ne'
            field_simp [h1, h2, h3]
          rw [← hquot]
          exact div_le_div_of_nonneg_right hL0_tm_le hL0p_pos.le
        have hkar := hkar₁ t_m htm_pos htm_le_t1 (δ / cm) ((one_le_div hcm_pos).mpr hδ_ge)
        calc probUnif (fun ω => pcL (M.Γ L) ω < M.pc - δ)
            ≤ probUnif (fun ω => pcL (M.Γ L) ω ≤ (m₀ : ℝ) / (M.n L : ℝ)) := hmono
          _ ≤ crossingProb (M.Γ L) p / (1 - Real.exp (-2 * (M.n L : ℝ) * (δ / 4) ^ 2)) := htub
          _ ≤ crossingProb (M.Γ L) p / (1 / 2) := div_le_div_of_nonneg_left hcp_nn (by norm_num) (by linarith)
          _ = 2 * crossingProb (M.Γ L) p := by ring
          _ ≤ 2 * Real.exp (-M.exp_c2 * (L : ℝ) / (M.L0_fn p : ℝ)) := by linarith
          _ ≤ 2 * Real.exp (-K₁ * (δ / cm) ^ (M.ν_minus / 2)) := by
              apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
              have h1 : M.exp_c2 * ((δ / cm) ^ M.ν_minus * (M.S_minus t_m / M.S_minus ((δ / cm) * t_m))) ≤
                  M.exp_c2 * ((L : ℝ) / (M.L0_fn p : ℝ)) :=
                mul_le_mul_of_nonneg_left hratio_ge M.exp_c2_pos.le
              have h2 : -M.exp_c2 * (L : ℝ) / (M.L0_fn p : ℝ) = -(M.exp_c2 * ((L : ℝ) / (M.L0_fn p : ℝ))) := by ring
              have h3 : M.exp_c2 * (δ / cm) ^ M.ν_minus * (M.S_minus t_m / M.S_minus ((δ / cm) * t_m)) =
                  M.exp_c2 * ((δ / cm) ^ M.ν_minus * (M.S_minus t_m / M.S_minus ((δ / cm) * t_m))) := by ring
              have h4 : -K₁ * (δ / cm) ^ (M.ν_minus / 2) = -(K₁ * (δ / cm) ^ (M.ν_minus / 2)) := by ring
              linarith
    have hcont_env : ContinuousOn (fun δ : ℝ =>
        (m : ℝ) * δ ^ (m - 1) * (2 * Real.exp (-K₁ * (δ / cm) ^ (M.ν_minus / 2)))) (Set.uIcc cm M.pc) := by
      refine (continuousOn_const.mul (continuousOn_pow (m - 1))).mul
        (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn ?_))
      refine continuousOn_const.mul (ContinuousOn.rpow (continuousOn_id.div_const cm) continuousOn_const ?_)
      intro δ hδ
      rw [Set.uIcc_of_le hcm_le] at hδ
      exact Or.inl (div_pos (lt_of_lt_of_le hcm_pos hδ.1) hcm_pos).ne'
    have hpart2 : ∫ δ in cm..M.pc, (m : ℝ) * δ ^ (m - 1) * probUnif (fun ω => pcL (M.Γ L) ω < M.pc - δ) ≤
        2 * (m : ℝ) * cm ^ m * B₁ := by
      calc ∫ δ in cm..M.pc, (m : ℝ) * δ ^ (m - 1) * probUnif (fun ω => pcL (M.Γ L) ω < M.pc - δ)
          ≤ ∫ δ in cm..M.pc, (m : ℝ) * δ ^ (m - 1) * (2 * Real.exp (-K₁ * (δ / cm) ^ (M.ν_minus / 2))) :=
            intervalIntegral.integral_mono_on hcm_le (hint_I1 cm M.pc hcm_pos.le hcm_le le_rfl)
              hcont_env.intervalIntegrable fun δ hδ =>
                mul_le_mul_of_nonneg_left (hpt_m δ hδ)
                  (mul_nonneg (Nat.cast_nonneg m) (pow_nonneg (le_trans hcm_pos.le hδ.1) _))
        _ ≤ 2 * (m : ℝ) * cm ^ m * B₁ :=
            integral_exp_tail_bound hm hcm_pos hcm_le hK₁ (by linarith [M.ν_minus_pos])
    linarith
  -- === Bound I₂ (symmetric) ===
  let cp : ℝ := 4 * deltaPlus M.L0_fn M.pc L
  have hcp_pos : 0 < cp := by dsimp [cp]; linarith [hδp.1]
  have hcp_le : cp ≤ 1 - M.pc := by
    have : 2 * deltaPlus M.L0_fn M.pc L ≤ (1 - M.pc) / 2 := h2p_le.trans (min_le_right _ _)
    dsimp [cp]; linarith
  have hint_I2 : ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 - M.pc →
      IntervalIntegrable (fun δ : ℝ => (m : ℝ) * δ ^ (m - 1) * probUnif (fun ω => M.pc + δ < pcL (M.Γ L) ω))
        volume u v := by
    intro u v _ huv _
    exact intervalIntegrable_mul_antitone huv (continuousOn_const.mul (continuousOn_pow (m - 1)))
      (fun x _ y _ hxy => probUnif_mono fun ω hω => by linarith)
  have hI2_bound : ∫ δ in (0 : ℝ)..(1 - M.pc), (m : ℝ) * δ ^ (m - 1) * probUnif (fun ω => M.pc + δ < pcL (M.Γ L) ω) ≤
      cp ^ m + 2 * (m : ℝ) * cp ^ m * B₂ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hint_I2 0 cp le_rfl hcp_pos.le hcp_le) (hint_I2 cp (1 - M.pc) hcp_pos.le hcp_le le_rfl)]
    have hpart1 : ∫ δ in (0 : ℝ)..cp, (m : ℝ) * δ ^ (m - 1) * probUnif (fun ω => M.pc + δ < pcL (M.Γ L) ω) ≤
        cp ^ m := by
      calc ∫ δ in (0 : ℝ)..cp, (m : ℝ) * δ ^ (m - 1) * probUnif (fun ω => M.pc + δ < pcL (M.Γ L) ω)
          ≤ ∫ δ in (0 : ℝ)..cp, (m : ℝ) * δ ^ (m - 1) := by
            apply intervalIntegral.integral_mono_on hcp_pos.le (hint_I2 0 cp le_rfl hcp_pos.le hcp_le)
              (continuousOn_const.mul (continuousOn_pow (m - 1))).intervalIntegrable
            intro δ hδ
            have hnn : 0 ≤ (m : ℝ) * δ ^ (m - 1) := mul_nonneg (Nat.cast_nonneg m) (pow_nonneg hδ.1 _)
            change _ ≤ (m : ℝ) * δ ^ (m - 1); nlinarith [probUnif_le_one (fun ω => M.pc + δ < pcL (M.Γ L) ω)]
        _ = cp ^ m := by
            have hderiv : ∀ δ ∈ Set.uIcc (0 : ℝ) cp,
                HasDerivAt (fun t : ℝ => t ^ m) ((m : ℝ) * δ ^ (m - 1)) δ := fun δ _ => hasDerivAt_pow m δ
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
                (continuousOn_const.mul (continuousOn_pow (m - 1))).intervalIntegrable,
                zero_pow (by omega : m ≠ 0), sub_zero]
    let t_p : ℝ := 2 * deltaPlus M.L0_fn M.pc L
    have htp_pos : 0 < t_p := by dsimp [t_p]; linarith [hδp.1]
    have htp_le_t2 : t_p ≤ t₂ := h2p_le.trans (min_le_left _ _)
    have htp_lt : t_p < 1 - M.pc := by
      have : t_p ≤ (1 - M.pc) / 2 := h2p_le.trans (min_le_right _ _)
      linarith [M.pc_lt_one]
    have hL0_tp_le : (M.L0_fn (M.pc + t_p) : ℝ) ≤ (L : ℝ) := by
      by_contra hgt
      push Not at hgt
      have hmem : M.pc + t_p ∈ {p : ℝ | M.pc < p ∧ p < 1 ∧ (L : ℝ) < (M.L0_fn p : ℝ)} :=
        ⟨by linarith, by linarith, hgt⟩
      have hbdd : BddAbove {p : ℝ | M.pc < p ∧ p < 1 ∧ (L : ℝ) < (M.L0_fn p : ℝ)} := ⟨1, fun p hp => hp.2.1.le⟩
      have hge : M.pc + t_p ≤ pcPlus M.L0_fn M.pc L := le_csSup hbdd hmem
      dsimp [t_p] at hge; unfold deltaPlus at hge hδp; linarith [hδp.1]
    have hpt_p : ∀ δ ∈ Set.Icc cp (1 - M.pc),
        probUnif (fun ω => M.pc + δ < pcL (M.Γ L) ω) ≤
        2 * Real.exp (-K₂ * (δ / cp) ^ (M.ν_plus / 2)) := by
      intro δ hδ_mem
      have hδ_ge : cp ≤ δ := hδ_mem.1
      have hδ_le : δ ≤ 1 - M.pc := hδ_mem.2
      have hδ_pos : 0 < δ := lt_of_lt_of_le hcp_pos hδ_ge
      by_cases hδ_eq : δ = 1 - M.pc
      · subst hδ_eq
        have hzero : probUnif (fun ω => M.pc + (1 - M.pc) < pcL (M.Γ L) ω) = 0 := by
          unfold probUnif
          have hempty : @Finset.filter _ (fun ω => M.pc + (1 - M.pc) < pcL (M.Γ L) ω)
              (Classical.decPred _) Finset.univ = ∅ := by
            ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_lt, add_sub_cancel]
            exact pcL_le_one (M.Γ L) ω
          rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
        rw [hzero]; positivity
      · have hδ_lt : δ < 1 - M.pc := lt_of_le_of_ne hδ_le hδ_eq
        have hgap : (1 : ℝ) / (M.n L : ℝ) < (M.pc + δ) - (M.pc + 3 * δ / 4) := by
          have h1 : 1 / (M.n L : ℝ) ≤ deltaPlus M.L0_fn M.pc L / 16 := by
            rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
          dsimp [cp] at hδ_ge; linarith
        obtain ⟨m₀, hm₀_le, hm₀_ge, hm₀_lt⟩ := exists_nat_div_mem_Ico (M.n_pos L) (by linarith [M.pc_pos]) (by linarith) hgap
        let p : ℝ := M.pc + δ / 2
        have hp_gt : M.pc < p := by dsimp [p]; linarith
        have hp0 : 0 < p := M.pc_pos.trans hp_gt
        have hp1 : p < 1 := by dsimp [p]; linarith
        have hmn : (M.n L : ℝ) * (p + δ / 4) ≤ (m₀ : ℝ) := by
          have : p + δ / 4 ≤ (m₀ : ℝ) / (M.n L : ℝ) := by dsimp [p]; linarith
          linarith [(le_div_iff₀ hn_pos).mp this]
        have hexp_half : Real.exp (-2 * (M.n L : ℝ) * (δ / 4) ^ 2) ≤ 1 / 2 := by
          have hsq : (deltaPlus M.L0_fn M.pc L) ^ 2 ≤ (δ / 4) ^ 2 := by
            dsimp [cp] at hδ_ge; nlinarith [hδp.1]
          have h1 : Real.log 2 ≤ 2 * (M.n L : ℝ) * (δ / 4) ^ 2 := by nlinarith
          calc Real.exp (-2 * (M.n L : ℝ) * (δ / 4) ^ 2)
              ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
            _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; ring
        have htub := tail_upper_upper_bound (M.n_pos L) hm₀_le (M.Γ L) hp0 hp1
          (by positivity : 0 < δ / 4) hmn (by linarith)
        have hmono : probUnif (fun ω => M.pc + δ < pcL (M.Γ L) ω) ≤
            probUnif (fun ω => (m₀ : ℝ) / (M.n L : ℝ) < pcL (M.Γ L) ω) :=
          probUnif_mono fun ω hω => lt_trans hm₀_lt hω
        have hcp_le' := (M.crossing_exp_above L hL1 p hp_gt hp1).2
        have hcp_nn : 0 ≤ 1 - crossingProb (M.Γ L) p := by
          unfold crossingProb; rw [← probBernoulli_compl]; exact probBernoulli_nonneg hp0.le hp1.le _
        have hratio_ge : (δ / cp) ^ M.ν_plus * (M.S_plus t_p / M.S_plus ((δ / cp) * t_p)) ≤
            (L : ℝ) / (M.L0_fn p : ℝ) := by
          have hp_eq : (δ / cp) * t_p = δ / 2 := by dsimp [cp, t_p]; field_simp [hδp.1.ne']; ring
          have hL0p_eq : (M.L0_fn p : ℝ) = (δ / 2) ^ (-M.ν_plus) * M.S_plus (δ / 2) :=
            M.L0_rep_plus (δ / 2) (by positivity) (by linarith)
          have hL0tp_eq : (M.L0_fn (M.pc + t_p) : ℝ) = t_p ^ (-M.ν_plus) * M.S_plus t_p :=
            M.L0_rep_plus t_p htp_pos htp_lt
          have hL0p_pos : (0 : ℝ) < (M.L0_fn p : ℝ) := by
            rw [hL0p_eq]
            exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (M.S_plus_sv.1 _ (by positivity))
          have hquot : (M.L0_fn (M.pc + t_p) : ℝ) / (M.L0_fn p : ℝ) =
              (δ / cp) ^ M.ν_plus * (M.S_plus t_p / M.S_plus ((δ / cp) * t_p)) := by
            rw [hp_eq, hL0tp_eq, hL0p_eq]
            have htp_div : δ / cp = (δ / 2) / t_p := by dsimp [cp, t_p]; field_simp [hδp.1.ne']; ring
            rw [htp_div, Real.div_rpow (by positivity) htp_pos.le,
                Real.rpow_neg htp_pos.le, Real.rpow_neg (by positivity)]
            have h1 : t_p ^ M.ν_plus ≠ 0 := (Real.rpow_pos_of_pos htp_pos _).ne'
            have h2 : (δ / 2) ^ M.ν_plus ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
            have h3 : M.S_plus (δ / 2) ≠ 0 := (M.S_plus_sv.1 _ (by positivity)).ne'
            field_simp [h1, h2, h3]
          rw [← hquot]
          exact div_le_div_of_nonneg_right hL0_tp_le hL0p_pos.le
        have hkar := hkar₂ t_p htp_pos htp_le_t2 (δ / cp) ((one_le_div hcp_pos).mpr hδ_ge)
        calc probUnif (fun ω => M.pc + δ < pcL (M.Γ L) ω)
            ≤ probUnif (fun ω => (m₀ : ℝ) / (M.n L : ℝ) < pcL (M.Γ L) ω) := hmono
          _ ≤ (1 - crossingProb (M.Γ L) p) / (1 - Real.exp (-2 * (M.n L : ℝ) * (δ / 4) ^ 2)) := htub
          _ ≤ (1 - crossingProb (M.Γ L) p) / (1 / 2) := div_le_div_of_nonneg_left hcp_nn (by norm_num) (by linarith)
          _ = 2 * (1 - crossingProb (M.Γ L) p) := by ring
          _ ≤ 2 * Real.exp (-M.exp_c2 * (L : ℝ) / (M.L0_fn p : ℝ)) := by linarith
          _ ≤ 2 * Real.exp (-K₂ * (δ / cp) ^ (M.ν_plus / 2)) := by
              apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
              have h1 : M.exp_c2 * ((δ / cp) ^ M.ν_plus * (M.S_plus t_p / M.S_plus ((δ / cp) * t_p))) ≤
                  M.exp_c2 * ((L : ℝ) / (M.L0_fn p : ℝ)) :=
                mul_le_mul_of_nonneg_left hratio_ge M.exp_c2_pos.le
              have h2 : -M.exp_c2 * (L : ℝ) / (M.L0_fn p : ℝ) = -(M.exp_c2 * ((L : ℝ) / (M.L0_fn p : ℝ))) := by ring
              have h3 : M.exp_c2 * (δ / cp) ^ M.ν_plus * (M.S_plus t_p / M.S_plus ((δ / cp) * t_p)) =
                  M.exp_c2 * ((δ / cp) ^ M.ν_plus * (M.S_plus t_p / M.S_plus ((δ / cp) * t_p))) := by ring
              have h4 : -K₂ * (δ / cp) ^ (M.ν_plus / 2) = -(K₂ * (δ / cp) ^ (M.ν_plus / 2)) := by ring
              linarith
    have hcont_env : ContinuousOn (fun δ : ℝ =>
        (m : ℝ) * δ ^ (m - 1) * (2 * Real.exp (-K₂ * (δ / cp) ^ (M.ν_plus / 2)))) (Set.uIcc cp (1 - M.pc)) := by
      refine (continuousOn_const.mul (continuousOn_pow (m - 1))).mul
        (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn ?_))
      refine continuousOn_const.mul (ContinuousOn.rpow (continuousOn_id.div_const cp) continuousOn_const ?_)
      intro δ hδ
      rw [Set.uIcc_of_le hcp_le] at hδ
      exact Or.inl (div_pos (lt_of_lt_of_le hcp_pos hδ.1) hcp_pos).ne'
    have hpart2 : ∫ δ in cp..(1 - M.pc), (m : ℝ) * δ ^ (m - 1) * probUnif (fun ω => M.pc + δ < pcL (M.Γ L) ω) ≤
        2 * (m : ℝ) * cp ^ m * B₂ := by
      calc ∫ δ in cp..(1 - M.pc), (m : ℝ) * δ ^ (m - 1) * probUnif (fun ω => M.pc + δ < pcL (M.Γ L) ω)
          ≤ ∫ δ in cp..(1 - M.pc), (m : ℝ) * δ ^ (m - 1) * (2 * Real.exp (-K₂ * (δ / cp) ^ (M.ν_plus / 2))) :=
            intervalIntegral.integral_mono_on hcp_le (hint_I2 cp (1 - M.pc) hcp_pos.le hcp_le le_rfl)
              hcont_env.intervalIntegrable fun δ hδ =>
                mul_le_mul_of_nonneg_left (hpt_p δ hδ)
                  (mul_nonneg (Nat.cast_nonneg m) (pow_nonneg (le_trans hcp_pos.le hδ.1) _))
        _ ≤ 2 * (m : ℝ) * cp ^ m * B₂ :=
            integral_exp_tail_bound hm hcp_pos hcp_le hK₂ (by linarith [M.ν_plus_pos])
    linarith
  -- Combine `I₁ + I₂` using `δ_-(L) ≤ δ_0(L)` and `δ_+(L) ≤ δ_0(L)`
  have hcm_le_δ0 : cm ^ m ≤ (4 * delta0 M.L0_fn M.pc L) ^ m := by
    apply pow_le_pow_left₀ hcm_pos.le
    dsimp [cm]; unfold delta0; linarith [hδp.1]
  have hcp_le_δ0 : cp ^ m ≤ (4 * delta0 M.L0_fn M.pc L) ^ m := by
    apply pow_le_pow_left₀ hcp_pos.le
    dsimp [cp]; unfold delta0; linarith [hδm.1]
  have h4pow : (4 * delta0 M.L0_fn M.pc L) ^ m = 4 ^ m * (delta0 M.L0_fn M.pc L) ^ m := mul_pow _ _ _
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have h1 : cm ^ m + 2 * (m : ℝ) * cm ^ m * B₁ ≤
      (4 * delta0 M.L0_fn M.pc L) ^ m * (1 + 2 * (m : ℝ) * B₁) := by
    have : 0 ≤ 1 + 2 * (m : ℝ) * B₁ := by positivity
    nlinarith
  have h2 : cp ^ m + 2 * (m : ℝ) * cp ^ m * B₂ ≤
      (4 * delta0 M.L0_fn M.pc L) ^ m * (1 + 2 * (m : ℝ) * B₂) := by
    have : 0 ≤ 1 + 2 * (m : ℝ) * B₂ := by positivity
    nlinarith
  rw [h4pow] at h1 h2
  dsimp [C]
  have hsum_rhs : 4 ^ m * (delta0 M.L0_fn M.pc L) ^ m * (1 + 2 * (m : ℝ) * B₁) +
      4 ^ m * (delta0 M.L0_fn M.pc L) ^ m * (1 + 2 * (m : ℝ) * B₂) =
      4 ^ m * (2 + 2 * (m : ℝ) * (B₁ + B₂)) * (delta0 M.L0_fn M.pc L) ^ m := by ring
  linarith [hI1_bound, hI2_bound, h1, h2, hsum_rhs]

/-- **Proposition 3.2 (Eq. 3.15)**: Upper bound `E[(p_c^{(L)} - p_c)^2] ≤ C * δ_0(L)^2`
in two dimensions for all sufficiently large `L`. -/
theorem proposition_3_2 (M : TwoDScalingModel) :
    ∃ C > 0, ∃ L₀ : ℕ, ∀ L ≥ L₀,
      expUnif (fun ω => (pcL (M.Γ L) ω - M.pc) ^ 2) ≤ C * (delta0 M.L0_fn M.pc L) ^ 2 := by
  obtain ⟨C, hC, L₀, hbound⟩ := moment_upper_bound_2d M 2 (by norm_num)
  refine ⟨C, hC, L₀, fun L hL => ?_⟩
  simpa only [sq_abs] using hbound L hL

/-- **Theorem 1.7 (Eq. 1.24)**: In two dimensions under Assumption 1.1, there exist
`c, C > 0` such that for all sufficiently large `L`,
`c * δ_0(L)^2 ≤ E[(p_c^{(L)} - p_c)^2] ≤ C * δ_0(L)^2`. -/
theorem theorem_1_7 (M : TwoDScalingModel) :
    ∃ c > 0, ∃ C > 0, ∃ L₀ : ℕ, ∀ L ≥ L₀,
      c * (delta0 M.L0_fn M.pc L) ^ 2 ≤ expUnif (fun ω => (pcL (M.Γ L) ω - M.pc) ^ 2) ∧
      expUnif (fun ω => (pcL (M.Γ L) ω - M.pc) ^ 2) ≤ C * (delta0 M.L0_fn M.pc L) ^ 2 := by
  obtain ⟨c, hc, L₁, hlo⟩ := proposition_3_1 M
  obtain ⟨C, hC, L₂, hhi⟩ := proposition_3_2 M
  exact ⟨c, hc, C, hC, max L₁ L₂, fun L hL =>
    ⟨hlo L ((le_max_left _ _).trans hL), hhi L ((le_max_right _ _).trans hL)⟩⟩

end PercolationThreshold
