import PercolationThreshold.Fluctuations
import Mathlib.Data.Rat.Denumerable
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Non-Gaussian Limiting Behavior (Section 4: Propositions 4.1–4.3, Theorems 4.1 & 1.8)

Formalizes Section 4 of Berlyand & Wehr (1997):
- **Proposition 4.1**: Relative compactness (Helly's selection theorem + tightness from
  bounded second moments): `η_L = (p_c^{(L)} - p_c) / δ_0(L)` has a subsequence converging
  in distribution to a valid CDF `F`.
- **Proposition 4.2**: No subsequence of `η_L` converges in distribution to a degenerate
  (constant) random variable.
- **Proposition 4.3**: Under Assumption 1.2 (`ν < 2`), no subsequence of `η_L` converges
  in distribution to a nondegenerate Gaussian distribution.
- **Theorem 4.1**: For arbitrary sequences `a_L ∈ ℝ` and `b_L > 0`, no subsequence of
  `(p_c^{(L)} - a_L) / b_L` converges in distribution to a nondegenerate Gaussian (via
  the Convergence of Types Theorem).
- **Theorem 1.8**: In `d = 2` under Assumptions 1.1 and 1.2, the standardized sequence
  `(p_c^{(L)} - E[p_c^{(L)}]) / σ_L` has no subsequence converging in distribution to
  a nondegenerate Gaussian.
-/

open scoped BigOperators Topology
open Filter Finset MeasureTheory Set

namespace PercolationThreshold

/-! ### Part 1: Helly's Selection Theorem & Proposition 4.1 -/

/-- Nested subsequence extraction on `ℕ → ℕ → ℝ` bounded in `[0, 1]` (Cantor diagonalization):
given a sequence of functions `f : ℕ → ℕ → ℝ` taking values in `[0, 1]`, there exists a strictly
increasing `φ : ℕ → ℕ` such that for every `m : ℕ`, `k ↦ f (φ k) m` converges in `[0, 1]`. -/
lemma cantor_diagonal_Icc (f : ℕ → ℕ → ℝ) (hf : ∀ n m, f n m ∈ Set.Icc (0 : ℝ) 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m : ℕ, ∃ l ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun k => f (φ k) m) atTop (𝓝 l) := by
  -- Step function: given a strictly increasing sequence `ψ` and index `m`, extract a further
  -- subsequence `ψ ∘ χ` along which `f (ψ (χ k)) m` converges in `[0, 1]`.
  have hstep : ∀ (m : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∃ l ∈ Set.Icc (0 : ℝ) 1,
        Tendsto (fun k => f (ψ (χ k)) m) atTop (𝓝 l) := by
    intro m ψ _
    obtain ⟨l, hl, χ, hχ, hlim⟩ :=
      isCompact_Icc.tendsto_subseq (x := fun k => f (ψ k) m) (fun k => hf (ψ k) m)
    exact ⟨χ, hχ, l, hl, hlim⟩
  -- Build a tower of subsequences `seq : ℕ → (ℕ → ℕ)` where `seq (m + 1)` is a subsequence of `seq m`
  let nextSub (m : ℕ) (ψ : {p : ℕ → ℕ // StrictMono p}) : {p : ℕ → ℕ // StrictMono p} :=
    let h := hstep m ψ.1 ψ.2
    ⟨ψ.1 ∘ h.choose, ψ.2.comp h.choose_spec.1⟩
  let seq : ℕ → {p : ℕ → ℕ // StrictMono p} :=
    Nat.rec ⟨id, strictMono_id⟩ (fun m prev => nextSub m prev)
  -- Each `seq (m + 1)` is `seq m ∘ χ_m` for a strictly increasing `χ_m`, so `seq (m + 1) k ≥ seq m k`
  have hseq_sub : ∀ m, ∃ χ : ℕ → ℕ, StrictMono χ ∧ (seq (m + 1)).1 = (seq m).1 ∘ χ := by
    intro m
    let h := hstep m (seq m).1 (seq m).2
    exact ⟨h.choose, h.choose_spec.1, rfl⟩
  -- By induction on `d`, `seq (m + d)` is a subsequence of `seq m`
  have hseq_sub_ge : ∀ m d, ∃ χ : ℕ → ℕ, StrictMono χ ∧ (seq (m + d)).1 = (seq m).1 ∘ χ := by
    intro m d
    induction d with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ d ih =>
      rcases ih with ⟨χ₁, hχ₁, heq₁⟩
      rcases hseq_sub (m + d) with ⟨χ₂, hχ₂, heq₂⟩
      refine ⟨χ₁ ∘ χ₂, hχ₁.comp hχ₂, ?_⟩
      change (seq (m + d + 1)).1 = _
      rw [heq₂, heq₁]; rfl
  -- Define diagonal `φ k = (seq k).1 k`
  let φ : ℕ → ℕ := fun k => (seq k).1 k
  have hφ_strict : StrictMono φ := by
    apply strictMono_nat_of_lt_succ
    intro k
    rcases hseq_sub k with ⟨χ, hχ, heq⟩
    change (seq k).1 k < (seq (k + 1)).1 (k + 1)
    rw [heq, Function.comp_apply]
    have hge : k + 1 ≤ χ (k + 1) := hχ.id_le (k + 1)
    exact (seq k).2 (by omega : k < χ (k + 1))
  refine ⟨φ, hφ_strict, fun m => ?_⟩
  -- For `m`, `(seq (m + 1)).1` converges at `m`
  have hconv_m : ∃ l ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun k => f ((seq (m + 1)).1 k) m) atTop (𝓝 l) := by
    let h := hstep m (seq m).1 (seq m).2
    exact h.choose_spec.2
  rcases hconv_m with ⟨l, hl, hlim⟩
  refine ⟨l, hl, ?_⟩
  -- For `k ≥ m + 1`, `φ k = (seq k).1 k = (seq (m + 1)).1 (χ_k k)` with `χ_k k ≥ k`
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨max (m + 1) N, fun k hk => ?_⟩
  have hkm : m + 1 ≤ k := (le_max_left _ _).trans hk
  have hkN : N ≤ k := (le_max_right _ _).trans hk
  obtain ⟨χ, hχ, heq⟩ := hseq_sub_ge (m + 1) (k - (m + 1))
  have hadd : m + 1 + (k - (m + 1)) = k := by omega
  rw [hadd] at heq
  have hφk : φ k = (seq (m + 1)).1 (χ k) := by
    dsimp [φ]; rw [heq]; rfl
  rw [hφk]
  exact hN (χ k) (hkN.trans (hχ.id_le k))

/-- **Helly's Selection Theorem with tightness**:
Any tight sequence of monotone functions `F_n : ℝ → [0, 1]` contains a subsequence converging
at every continuity point of a valid CDF `F`. -/
theorem helly_selection_tight (Fseq : ℕ → ℝ → ℝ)
    (hmono : ∀ n, Monotone (Fseq n))
    (hbounds : ∀ n x, Fseq n x ∈ Set.Icc (0 : ℝ) 1)
    (htight : ∀ ε > 0, ∃ M > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      Fseq n (-M) ≤ ε ∧ 1 - Fseq n M ≤ ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : ℝ → ℝ,
      IsCDF F ∧ ∀ y : ℝ, ContinuousAt F y →
        Tendsto (fun k => Fseq (φ k) y) atTop (𝓝 (F y)) := by
  let e : ℕ ≃ ℚ := (Denumerable.eqv ℚ).symm
  obtain ⟨φ, hφ, hconv⟩ := cantor_diagonal_Icc (fun n m => Fseq n (e m : ℝ))
    (fun n m => hbounds n (e m : ℝ))
  -- Limit function `g : ℚ → ℝ`
  let g : ℚ → ℝ := fun q => (hconv (e.symm q)).choose
  have hg_mem : ∀ q : ℚ, g q ∈ Set.Icc (0 : ℝ) 1 := fun q => (hconv (e.symm q)).choose_spec.1
  have hg_lim : ∀ q : ℚ, Tendsto (fun k => Fseq (φ k) (q : ℝ)) atTop (𝓝 (g q)) := by
    intro q
    simpa [g, Equiv.apply_symm_apply] using (hconv (e.symm q)).choose_spec.2
  have hg_mono : Monotone g := by
    intro q₁ q₂ hq
    exact le_of_tendsto_of_tendsto (hg_lim q₁) (hg_lim q₂)
      (Eventually.of_forall fun k => hmono (φ k) (by exact_mod_cast hq))
  -- Right-continuous regularization `F x = sInf {g q | q : ℚ, x < (q : ℝ)}`
  let F : ℝ → ℝ := fun x => sInf ((fun q : ℚ => g q) '' {q : ℚ | x < (q : ℝ)})
  have hset_ne : ∀ x : ℝ, ((fun q : ℚ => g q) '' {q : ℚ | x < (q : ℝ)}).Nonempty := by
    intro x
    obtain ⟨q, hq⟩ := exists_rat_gt x
    exact ⟨g q, q, hq, rfl⟩
  have hset_bdd : ∀ x : ℝ, BddBelow ((fun q : ℚ => g q) '' {q : ℚ | x < (q : ℝ)}) := by
    intro x
    exact ⟨0, by rintro _ ⟨q, _, rfl⟩; exact (hg_mem q).1⟩
  have hF_le_g : ∀ (x : ℝ) (q : ℚ), x < (q : ℝ) → F x ≤ g q := by
    intro x q hq
    exact csInf_le (hset_bdd x) ⟨q, hq, rfl⟩
  have hg_le_F : ∀ (q : ℚ) (x : ℝ), (q : ℝ) ≤ x → g q ≤ F x := by
    intro q x hqx
    apply le_csInf (hset_ne x)
    rintro _ ⟨r, hr, rfl⟩
    exact hg_mono (Rat.cast_le.mp (hqx.trans_lt hr).le)
  have hF_mono : Monotone F := by
    intro x y hxy
    apply csInf_le_csInf (hset_bdd x) (hset_ne y)
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, hxy.trans_lt hq, rfl⟩
  have hF_mem : ∀ x : ℝ, F x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    constructor
    · apply le_csInf (hset_ne x)
      rintro _ ⟨q, _, rfl⟩; exact (hg_mem q).1
    · obtain ⟨q, hq⟩ := exists_rat_gt x
      exact (hF_le_g x q hq).trans (hg_mem q).2
  -- Right-continuity of `F`
  have hF_rc : ∀ x : ℝ, ContinuousWithinAt F (Set.Ici x) x := by
    intro x
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨y_val, ⟨q, hq_gt, rfl⟩, hq_lt⟩ := exists_lt_of_csInf_lt (hset_ne x) (by linarith : F x < F x + ε)
    have hq_gt' : x < (q : ℝ) := hq_gt
    refine ⟨(q : ℝ) - x, by linarith, fun y hy hdist => ?_⟩
    have hy_ge : x ≤ y := Set.mem_Ici.mp hy
    have hy_lt_q : y < (q : ℝ) := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith)] at hdist
      linarith
    have h1 : F x ≤ F y := hF_mono hy_ge
    have h2 : F y ≤ g q := hF_le_g y q hy_lt_q
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  -- Limits at `-∞` and `+∞` from tightness
  have hF_bot : Tendsto F atBot (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨M, hM, N₀, hN₀⟩ := htight (ε / 2) (by positivity)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : -M - 1 < -M)
    rw [Filter.eventually_atBot]
    refine ⟨(q : ℝ) - 1, fun x hx => ?_⟩
    have h1 : F x ≤ g q := hF_le_g x q (by linarith)
    have h2 : g q ≤ ε / 2 := by
      apply le_of_tendsto (hg_lim q)
      filter_upwards [eventually_ge_atTop N₀] with k hk
      have hφk : N₀ ≤ φ k := hk.trans (hφ.id_le k)
      exact (hmono (φ k) hq2.le).trans (hN₀ (φ k) hφk).1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hF_mem x).1]
    linarith
  have hF_top : Tendsto F atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM, N₀, hN₀⟩ := htight (ε / 2) (by positivity)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (by linarith : M < M + 1)
    refine ⟨(q : ℝ) + 1, fun x hx => ?_⟩
    have h1 : g q ≤ F x := hg_le_F q x (by linarith)
    have h2 : 1 - ε / 2 ≤ g q := by
      apply ge_of_tendsto (hg_lim q)
      filter_upwards [eventually_ge_atTop N₀] with k hk
      have hφk : N₀ ≤ φ k := hk.trans (hφ.id_le k)
      have h3 := (hN₀ (φ k) hφk).2
      have h4 := hmono (φ k) hq1.le
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [(hF_mem x).2]
  -- Convergence at every continuity point of `F`
  refine ⟨φ, hφ, F, ⟨hF_mono, hF_rc, hF_bot, hF_top⟩, fun y hy => ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp hy (ε / 2) (by positivity)
  obtain ⟨q₁, hq₁_gt, hq₁_lt⟩ := exists_rat_btwn (by linarith : y - δ < y)
  obtain ⟨q₂, hq₂_gt, hq₂_lt⟩ := exists_rat_btwn (by linarith : y < y + δ)
  have hFq₁ : F y - ε / 2 < F (q₁ : ℝ) := by
    have h := hcont (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith : dist (q₁ : ℝ) y < δ)
    rw [Real.dist_eq, abs_lt] at h; linarith
  have hFq₂ : F (q₂ : ℝ) < F y + ε / 2 := by
    have h := hcont (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith : dist (q₂ : ℝ) y < δ)
    rw [Real.dist_eq, abs_lt] at h; linarith
  -- Choose `q₁' ∈ (q₁, y)` so `F q₁ ≤ g q₁' ≤ F y`, and `g q₂ ≤ F (q₂ + ...)` -> pick `q₂' ∈ (q₂, y + δ)` so `g q₂ ≤ F q₂'`
  obtain ⟨q₁', hq₁'_gt, hq₁'_lt⟩ := exists_rat_btwn hq₁_lt
  obtain ⟨q₂', hq₂'_gt, hq₂'_lt⟩ := exists_rat_btwn hq₂_lt
  have hFq₂' : F (q₂' : ℝ) < F y + ε / 2 := by
    have h := hcont (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith : dist (q₂' : ℝ) y < δ)
    rw [Real.dist_eq, abs_lt] at h; linarith
  have hg1_ge : F y - ε / 2 < g q₁' := hFq₁.trans_le (hF_le_g (q₁ : ℝ) q₁' hq₁'_gt)
  have hg2_le : g q₂ < F y + ε / 2 := (hg_le_F q₂ (q₂' : ℝ) hq₂'_gt.le).trans_lt hFq₂'
  have hev1 := (hg_lim q₁').eventually (eventually_gt_nhds (by linarith : F y - ε < g q₁'))
  have hev2 := (hg_lim q₂).eventually (eventually_lt_nhds (by linarith : g q₂ < F y + ε))
  rcases Filter.eventually_atTop.mp (hev1.and hev2) with ⟨N, hN⟩
  refine ⟨N, fun k hk => ?_⟩
  rcases hN k hk with ⟨h1, h2⟩
  have hlo : Fseq (φ k) (q₁' : ℝ) ≤ Fseq (φ k) y := hmono (φ k) hq₁'_lt.le
  have hhi : Fseq (φ k) y ≤ Fseq (φ k) (q₂ : ℝ) := hmono (φ k) hq₂_gt.le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Markov's inequality for second moments under `probUnif`. -/
lemma markov_sq_probUnif {n : ℕ} (X : Equiv.Perm (Fin n) → ℝ) {t : ℝ} (ht : 0 < t) :
    probUnif (fun ω => t ≤ |X ω|) ≤ expUnif (fun ω => (X ω) ^ 2) / t ^ 2 := by
  unfold probUnif expUnif
  rw [div_div, mul_comm _ (t ^ 2), ← div_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [le_div_iff₀ (sq_pos_of_pos ht)]
  let S := @Finset.filter _ (fun ω => t ≤ |X ω|) (Classical.decPred _) Finset.univ
  calc (S.card : ℝ) * t ^ 2
      = ∑ _ω ∈ S, t ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ ω ∈ S, (X ω) ^ 2 := by
        apply Finset.sum_le_sum
        intro ω hω
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hω
        have : t ^ 2 ≤ |X ω| ^ 2 := pow_le_pow_left₀ ht.le hω 2
        simpa [sq_abs] using this
    _ ≤ ∑ ω : Equiv.Perm (Fin n), (X ω) ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun ω => sq_nonneg _

/-- Tightness of any subsequence of `η_L` in 2D (from Proposition 3.2). -/
lemma etaL_subseq_convergent (M : TwoDScalingModel) (ψ : ℕ → ℕ) (hψ : StrictMono ψ) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∃ F : ℝ → ℝ,
      ConvergesInDist (fun k => etaL M.toPercolationFamily (fun L => delta0 M.L0_fn M.pc L) (ψ (χ k))) F := by
  obtain ⟨C, hC, L₀, hbound⟩ := proposition_3_2 M
  let Fseq : ℕ → ℝ → ℝ := fun k y =>
    probUnif (fun ω => etaL M.toPercolationFamily (fun L => delta0 M.L0_fn M.pc L) (ψ k) ω ≤ y)
  have hmono : ∀ k, Monotone (Fseq k) := fun k x y hxy =>
    probUnif_mono fun ω hω => hω.trans hxy
  have hbounds : ∀ k y, Fseq k y ∈ Set.Icc (0 : ℝ) 1 := fun k y =>
    ⟨probUnif_nonneg _, probUnif_le_one _⟩
  have htight : ∀ ε > 0, ∃ B > 0, ∃ N₀ : ℕ, ∀ k ≥ N₀,
      Fseq k (-B) ≤ ε ∧ 1 - Fseq k B ≤ ε := by
    intro ε hε
    let B : ℝ := Real.sqrt (C / ε) + 1
    have hB_pos : 0 < B := by positivity
    have hB_sq : C / ε ≤ B ^ 2 := by
      have h1 : Real.sqrt (C / ε) ≤ B := by dsimp [B]; linarith
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at h2
    refine ⟨B, hB_pos, max L₀ 1, fun k hk => ?_⟩
    have hkL : L₀ ≤ ψ k := ((le_max_left _ _).trans hk).trans (hψ.id_le k)
    have hk1 : 1 ≤ ψ k := ((le_max_right _ _).trans hk).trans (hψ.id_le k)
    have hδ0_pos : 0 < delta0 M.L0_fn M.pc (ψ k) := by
      unfold delta0; linarith [(M.delta_minus_pos (ψ k) hk1).1, (M.delta_plus_pos (ψ k) hk1).1]
    have h2nd : expUnif (fun ω => (etaL M.toPercolationFamily (fun L => delta0 M.L0_fn M.pc L) (ψ k) ω) ^ 2) ≤ C := by
      have h1 := hbound (ψ k) hkL
      unfold etaL expUnif at h1 ⊢
      have heq : (∑ ω : Equiv.Perm (Fin (M.n (ψ k))), ((pcL (M.Γ (ψ k)) ω - M.pc) / delta0 M.L0_fn M.pc (ψ k)) ^ 2) =
          (∑ ω : Equiv.Perm (Fin (M.n (ψ k))), (pcL (M.Γ (ψ k)) ω - M.pc) ^ 2) / (delta0 M.L0_fn M.pc (ψ k)) ^ 2 := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl; intro ω _; rw [div_pow]
      rw [heq, div_right_comm]
      exact (div_le_iff₀ (sq_pos_of_pos hδ0_pos)).mpr h1
    have hmarkov := markov_sq_probUnif
      (etaL M.toPercolationFamily (fun L => delta0 M.L0_fn M.pc L) (ψ k)) hB_pos
    have hle_eps : expUnif (fun ω => (etaL M.toPercolationFamily (fun L => delta0 M.L0_fn M.pc L) (ψ k) ω) ^ 2) / B ^ 2 ≤ ε := by
      calc _ ≤ C / B ^ 2 := div_le_div_of_nonneg_right h2nd (sq_nonneg B)
        _ ≤ ε := by
            rw [div_le_iff₀ (sq_pos_of_pos hB_pos)]
            have := (div_le_iff₀ hε).mp hB_sq
            linarith
    constructor
    · refine (probUnif_mono fun ω hω => ?_).trans (hmarkov.trans hle_eps)
      have : B ≤ -etaL M.toPercolationFamily (fun L => delta0 M.L0_fn M.pc L) (ψ k) ω := by linarith
      exact this.trans (neg_le_abs _)
    · have hcompl : 1 - Fseq k B =
          probUnif (fun ω => B < etaL M.toPercolationFamily (fun L => delta0 M.L0_fn M.pc L) (ψ k) ω) := by
        dsimp [Fseq]
        rw [← probUnif_compl]
        congr 1; ext ω; simp
      rw [hcompl]
      refine (probUnif_mono fun ω hω => ?_).trans (hmarkov.trans hle_eps)
      exact hω.le.trans (le_abs_self _)
  obtain ⟨χ, hχ, F, hF_cdf, hF_lim⟩ := helly_selection_tight Fseq hmono hbounds htight
  exact ⟨χ, hχ, F, hF_cdf, hF_lim⟩

/-- **Proposition 4.1**: The sequence `η_L = (p_c^{(L)} - p_c) / δ_0(L)` contains a
subsequence convergent in distribution. -/
theorem proposition_4_1 (M : TwoDScalingModel) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : ℝ → ℝ,
      ConvergesInDist (fun k => etaL M.toPercolationFamily (fun L => delta0 M.L0_fn M.pc L) (φ k)) F :=
  etaL_subseq_convergent M id strictMono_id

/-! ### Part 2: Proposition 4.2 (No Degenerate Subsequential Limit) -/

/-- Cauchy-Schwarz inequality for finite-space expectations:
`E[X^2 * 1_E] ≤ √(E[X^4] * P[E])`. -/
lemma expUnif_sq_indicator_le {n : ℕ} (X : Equiv.Perm (Fin n) → ℝ)
    (E : Equiv.Perm (Fin n) → Prop) :
    haveI := Classical.decPred E
    expUnif (fun ω => if E ω then (X ω) ^ 2 else 0) ≤
      Real.sqrt (expUnif (fun ω => (X ω) ^ 4) * probUnif E) := by
  classical
  have hden_pos : (0 : ℝ) < ((Fintype.card (Equiv.Perm (Fin n)) : ℕ) : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact_mod_cast Nat.factorial_pos n
  have hnn : 0 ≤ expUnif (fun ω => if E ω then (X ω) ^ 2 else 0) := by
    unfold expUnif
    apply div_nonneg (Finset.sum_nonneg fun ω _ => by split_ifs; exact sq_nonneg _; exact le_rfl) hden_pos.le
  rw [Real.le_sqrt hnn (mul_nonneg (by unfold expUnif; exact div_nonneg (Finset.sum_nonneg fun ω _ => by positivity) hden_pos.le) (probUnif_nonneg _))]
  -- Cauchy-Schwarz on `Finset.univ`: `(∑ a_ω * b_ω)^2 ≤ (∑ a_ω^2) * (∑ b_ω^2)`
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Equiv.Perm (Fin n)))
    (fun ω => (X ω) ^ 2) (fun ω => if E ω then (1 : ℝ) else 0)
  have h1 : ∑ ω : Equiv.Perm (Fin n), (X ω) ^ 2 * (if E ω then (1 : ℝ) else 0) =
      ∑ ω : Equiv.Perm (Fin n), if E ω then (X ω) ^ 2 else 0 := by
    apply Finset.sum_congr rfl; intro ω _; split_ifs <;> ring
  have h2 : ∑ ω : Equiv.Perm (Fin n), ((X ω) ^ 2) ^ 2 =
      ∑ ω : Equiv.Perm (Fin n), (X ω) ^ 4 := by
    apply Finset.sum_congr rfl; intro ω _; ring
  have h3 : ∑ ω : Equiv.Perm (Fin n), (if E ω then (1 : ℝ) else 0) ^ 2 =
      ((@Finset.filter _ E (Classical.decPred E) Finset.univ).card : ℝ) := by
    have hcongr : ∑ ω : Equiv.Perm (Fin n), (if E ω then (1 : ℝ) else 0) ^ 2 =
        ∑ ω ∈ @Finset.filter _ E (Classical.decPred E) Finset.univ, (1 : ℝ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro ω _
      by_cases h : E ω <;> simp [h]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h1, h2, h3] at hcs
  unfold expUnif probUnif
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right hcs (sq_nonneg _)

/-- **Proposition 4.2**: No subsequence of `η_L` converges in distribution to a constant
(degenerate) random variable. -/
theorem proposition_4_2 (M : TwoDScalingModel) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (F : ℝ → ℝ)
    (hconv : ConvergesInDist (fun k => etaL M.toPercolationFamily (fun L => delta0 M.L0_fn M.pc L) (φ k)) F) :
    ¬ IsDegenerateCDF F := by
  -- 1. Uniform 4th moment bound `E[η_L^4] ≤ C₄`
  obtain ⟨C₄, hC₄, L₄, h4th⟩ := moment_upper_bound_2d M 4 (by norm_num)
  -- 2. Strictly positive lower bounds on both positive and negative second moments of `η_L`
  have harris : (2 : ℝ) / (M.d : ℝ) < M.ν_minus := by
    rw [M.d_eq_two]; norm_num; exact M.ν_gt_one
  obtain ⟨c₁, hc₁, L₁, hI1⟩ := proposition_3_1_I1 M.toScalingPercolationModel harris
  rcases M.delta_equiv with ⟨a_eq, ha_eq, A_eq, hA_eq, L_eq, hL_eq⟩
  have hscale_m := harris_scaling_minus M.toScalingPercolationModel harris
  have hscale_p : Tendsto (fun L : ℕ => (L : ℝ) ^ M.d * (deltaPlus M.L0_fn M.pc L) ^ 2) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hscale_m.const_mul_atTop (by positivity : 0 < 1 / A_eq ^ 2))
    filter_upwards [eventually_ge_atTop (max L_eq 1)] with L hL
    have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
    have hLeq := (hL_eq L ((le_max_left _ _).trans hL)).2
    have hdm_pos := (M.delta_minus_pos L hL1).1
    have hdp_pos := (M.delta_plus_pos L hL1).1
    have hsq : (deltaMinus M.L0_fn M.pc L) ^ 2 / A_eq ^ 2 ≤ (deltaPlus M.L0_fn M.pc L) ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hA_eq)]; nlinarith
    calc 1 / A_eq ^ 2 * ((L : ℝ) ^ M.d * (deltaMinus M.L0_fn M.pc L) ^ 2)
        = (L : ℝ) ^ M.d * ((deltaMinus M.L0_fn M.pc L) ^ 2 / A_eq ^ 2) := by ring
      _ ≤ (L : ℝ) ^ M.d * (deltaPlus M.L0_fn M.pc L) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
  obtain ⟨c₂, hc₂, L₂, hI2⟩ := proposition_3_1_I2 M.toScalingPercolationModel hscale_p
  let L_all : ℕ := max (max L₄ (max L₁ L₂)) (max L_eq 1)
  let c_lo1 : ℝ := c₁ / (1 + 1 / a_eq) ^ 2
  let c_lo2 : ℝ := c₂ / (1 + A_eq) ^ 2
  have hc_lo1 : 0 < c_lo1 := by dsimp [c_lo1]; positivity
  have hc_lo2 : 0 < c_lo2 := by dsimp [c_lo2]; positivity
  -- Helper: for all `L ≥ L_all`, `E[(max 0 (-η_L))^2] ≥ c_lo1`, `E[(max 0 (η_L))^2] ≥ c_lo2`, `E[η_L^4] ≤ C₄`
  have hmoments : ∀ L ≥ L_all,
      c_lo1 ≤ expUnif (fun ω => (max 0 (-etaL M.toPercolationFamily (fun l => delta0 M.L0_fn M.pc l) L ω)) ^ 2) ∧
      c_lo2 ≤ expUnif (fun ω => (max 0 (etaL M.toPercolationFamily (fun l => delta0 M.L0_fn M.pc l) L ω)) ^ 2) ∧
      expUnif (fun ω => (etaL M.toPercolationFamily (fun l => delta0 M.L0_fn M.pc l) L ω) ^ 4) ≤ C₄ := by
    intro L hL
    have hL1 : 1 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
    have hL4 : L₄ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
    have hL_I1 : L₁ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hL))
    have hL_I2 : L₂ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hL))
    have hL_e : L_eq ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
    have hδm := M.delta_minus_pos L hL1
    have hδp := M.delta_plus_pos L hL1
    have hδ0_pos : 0 < delta0 M.L0_fn M.pc L := by unfold delta0; linarith [hδm.1, hδp.1]
    have heq_L := hL_eq L hL_e
    refine ⟨?_, ?_, ?_⟩
    · -- Lower bound on negative part
      have h1 := hI1 L hL_I1
      have hδ0_le : delta0 M.L0_fn M.pc L ≤ (1 + 1 / a_eq) * deltaMinus M.L0_fn M.pc L := by
        unfold delta0
        have : deltaPlus M.L0_fn M.pc L ≤ (1 / a_eq) * deltaMinus M.L0_fn M.pc L := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ ha_eq]; linarith [heq_L.1]
        linarith
      have hscale_eq : expUnif (fun ω => (max 0 (-etaL M.toPercolationFamily (fun l => delta0 M.L0_fn M.pc l) L ω)) ^ 2) =
          expUnif (fun ω => (max 0 (M.pc - pcL (M.Γ L) ω)) ^ 2) / (delta0 M.L0_fn M.pc L) ^ 2 := by
        unfold etaL expUnif
        rw [div_right_comm]
        congr 1
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl; intro ω _
        dsimp only
        rw [← div_pow]
        rcases le_or_gt (pcL (M.Γ L) ω) M.pc with h | h
        · have h1 : 0 ≤ M.pc - pcL (M.Γ L) ω := by linarith
          have h2 : 0 ≤ -((pcL (M.Γ L) ω - M.pc) / delta0 M.L0_fn M.pc L) := by
            rw [neg_div']; exact div_nonneg (by linarith) hδ0_pos.le
          rw [max_eq_right h1, max_eq_right h2]; ring
        · have h1 : M.pc - pcL (M.Γ L) ω ≤ 0 := by linarith
          have h2 : -((pcL (M.Γ L) ω - M.pc) / delta0 M.L0_fn M.pc L) ≤ 0 := by
            rw [neg_div']; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0_pos.le
          rw [max_eq_left h1, max_eq_left h2, zero_div]
      rw [hscale_eq, le_div_iff₀ (sq_pos_of_pos hδ0_pos)]
      have hsq : (delta0 M.L0_fn M.pc L) ^ 2 / (1 + 1 / a_eq) ^ 2 ≤ (deltaMinus M.L0_fn M.pc L) ^ 2 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      calc c_lo1 * (delta0 M.L0_fn M.pc L) ^ 2
          = c₁ * ((delta0 M.L0_fn M.pc L) ^ 2 / (1 + 1 / a_eq) ^ 2) := by dsimp [c_lo1]; ring
        _ ≤ c₁ * (deltaMinus M.L0_fn M.pc L) ^ 2 := mul_le_mul_of_nonneg_left hsq hc₁.le
        _ ≤ _ := h1
    · -- Lower bound on positive part
      have h2 := hI2 L hL_I2
      have hδ0_le : delta0 M.L0_fn M.pc L ≤ (1 + A_eq) * deltaPlus M.L0_fn M.pc L := by
        unfold delta0; linarith [heq_L.2]
      have hscale_eq : expUnif (fun ω => (max 0 (etaL M.toPercolationFamily (fun l => delta0 M.L0_fn M.pc l) L ω)) ^ 2) =
          expUnif (fun ω => (max 0 (pcL (M.Γ L) ω - M.pc)) ^ 2) / (delta0 M.L0_fn M.pc L) ^ 2 := by
        unfold etaL expUnif
        rw [div_right_comm]
        congr 1
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl; intro ω _
        dsimp only
        rw [← div_pow]
        rcases le_or_gt M.pc (pcL (M.Γ L) ω) with h | h
        · have h1 : 0 ≤ pcL (M.Γ L) ω - M.pc := by linarith
          have h2 : 0 ≤ (pcL (M.Γ L) ω - M.pc) / delta0 M.L0_fn M.pc L := div_nonneg h1 hδ0_pos.le
          rw [max_eq_right h1, max_eq_right h2]
        · have h1 : pcL (M.Γ L) ω - M.pc ≤ 0 := by linarith
          have h2 : (pcL (M.Γ L) ω - M.pc) / delta0 M.L0_fn M.pc L ≤ 0 := div_nonpos_of_nonpos_of_nonneg h1 hδ0_pos.le
          rw [max_eq_left h1, max_eq_left h2, zero_div]
      rw [hscale_eq, le_div_iff₀ (sq_pos_of_pos hδ0_pos)]
      have hsq : (delta0 M.L0_fn M.pc L) ^ 2 / (1 + A_eq) ^ 2 ≤ (deltaPlus M.L0_fn M.pc L) ^ 2 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      calc c_lo2 * (delta0 M.L0_fn M.pc L) ^ 2
          = c₂ * ((delta0 M.L0_fn M.pc L) ^ 2 / (1 + A_eq) ^ 2) := by dsimp [c_lo2]; ring
        _ ≤ c₂ * (deltaPlus M.L0_fn M.pc L) ^ 2 := mul_le_mul_of_nonneg_left hsq hc₂.le
        _ ≤ _ := h2
    · -- 4th moment upper bound
      have h4 := h4th L hL4
      have h4_eq : expUnif (fun ω => (etaL M.toPercolationFamily (fun l => delta0 M.L0_fn M.pc l) L ω) ^ 4) =
          expUnif (fun ω => |pcL (M.Γ L) ω - M.pc| ^ 4) / (delta0 M.L0_fn M.pc L) ^ 4 := by
        unfold etaL expUnif
        rw [div_right_comm]
        congr 1
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl; intro ω _
        dsimp only
        rw [div_pow]
        have habs4 : |pcL (M.Γ L) ω - M.pc| ^ 4 = (pcL (M.Γ L) ω - M.pc) ^ 4 := by
          have : (4 : ℕ) = 2 * 2 := rfl
          rw [this, pow_mul, pow_mul, sq_abs]
        rw [habs4]
      rw [h4_eq, div_le_iff₀ (pow_pos hδ0_pos 4)]
      exact h4
  -- Now assume `F` is degenerate at some `a : ℝ` and derive a contradiction
  rintro ⟨a, ha_lt, ha_gt⟩
  rcases le_or_gt a 0 with ha | ha
  · -- Case `a ≤ 0`: `P[η_{φ k} > ε] → 0`, contradicting `E[(max 0 η)^2] ≥ c_lo2`
    let ε : ℝ := Real.sqrt (c_lo2 / 4)
    have hε_pos : 0 < ε := Real.sqrt_pos.mpr (by positivity)
    have hε_sq : ε ^ 2 = c_lo2 / 4 := Real.sq_sqrt (by positivity)
    have hcont_ε : ContinuousAt F ε := by
      have h1 : ∀ᶠ y in 𝓝 ε, F y = 1 := by
        filter_upwards [eventually_gt_nhds (by linarith : a < ε)] with y hy
        exact ha_gt y hy
      exact tendsto_const_nhds.congr' (by rw [ha_gt ε (by linarith)]; exact h1.mono fun _ hy => hy.symm)
    have hlim_ε := hconv.2 ε hcont_ε
    rw [ha_gt ε (by linarith)] at hlim_ε
    have htail_zero : Tendsto (fun k => probUnif (fun ω =>
        ε < etaL M.toPercolationFamily (fun l => delta0 M.L0_fn M.pc l) (φ k) ω)) atTop (𝓝 0) := by
      have hsub : Tendsto (fun k => 1 - probUnif (fun ω =>
          etaL M.toPercolationFamily (fun l => delta0 M.L0_fn M.pc l) (φ k) ω ≤ ε)) atTop (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub hlim_ε
      rw [sub_self] at hsub
      refine hsub.congr fun k => ?_
      rw [← probUnif_compl]
      congr 1; ext ω; simp
    -- Eventually `√(C₄ * P[η_{φ k} > ε]) < c_lo2 / 2`
    have hsmall : ∀ᶠ k in atTop,
        probUnif (fun ω => ε < etaL M.toPercolationFamily (fun l => delta0 M.L0_fn M.pc l) (φ k) ω) <
        (c_lo2 / 2) ^ 2 / C₄ :=
      htail_zero.eventually (eventually_lt_nhds (by positivity))
    obtain ⟨k, hk_sm, hk_ge⟩ := (hsmall.and (eventually_ge_atTop L_all)).exists
    have hφk : L_all ≤ φ k := hk_ge.trans (hφ.id_le k)
    obtain ⟨_, hpos_ge, h4_le⟩ := hmoments (φ k) hφk
    let X := etaL M.toPercolationFamily (fun l => delta0 M.L0_fn M.pc l) (φ k)
    have hsplit : expUnif (fun ω => (max 0 (X ω)) ^ 2) ≤
        ε ^ 2 + expUnif (fun ω => if ε < X ω then (X ω) ^ 2 else 0) := by
      have hpt : ∀ ω, (max 0 (X ω)) ^ 2 ≤ ε ^ 2 + (if ε < X ω then (X ω) ^ 2 else 0) := by
        intro ω
        by_cases h : ε < X ω
        · simp only [h, ↓reduceIte]
          rw [max_eq_right (hε_pos.le.trans h.le)]; linarith [sq_nonneg ε]
        · simp only [h, ↓reduceIte, add_zero]
          rcases le_or_gt (X ω) 0 with hx | hx
          · rw [max_eq_left hx]; simp [sq_nonneg]
          · rw [max_eq_right hx.le]; exact pow_le_pow_left₀ hx.le (not_lt.mp h) 2
      rw [← expUnif_const (n := M.n (φ k)) (ε ^ 2)]
      unfold expUnif
      rw [← add_div, ← Finset.sum_add_distrib]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => hpt ω) (Nat.cast_nonneg _)
    have hcs := expUnif_sq_indicator_le X (fun ω => ε < X ω)
    have hsqrt_lt : Real.sqrt (expUnif (fun ω => (X ω) ^ 4) * probUnif (fun ω => ε < X ω)) < c_lo2 / 2 := by
      rw [Real.sqrt_lt' (by positivity)]
      calc expUnif (fun ω => (X ω) ^ 4) * probUnif (fun ω => ε < X ω)
          ≤ C₄ * probUnif (fun ω => ε < X ω) := mul_le_mul_of_nonneg_right h4_le (probUnif_nonneg _)
        _ < C₄ * ((c_lo2 / 2) ^ 2 / C₄) := mul_lt_mul_of_pos_left hk_sm hC₄
        _ = (c_lo2 / 2) ^ 2 := mul_div_cancel₀ _ hC₄.ne'
    linarith
  · -- Case `a > 0`: `P[η_{φ k} ≤ -ε] → 0`, contradicting `E[(max 0 (-η))^2] ≥ c_lo1`
    let ε : ℝ := Real.sqrt (c_lo1 / 4)
    have hε_pos : 0 < ε := Real.sqrt_pos.mpr (by positivity)
    have hε_sq : ε ^ 2 = c_lo1 / 4 := Real.sq_sqrt (by positivity)
    have hcont_ε : ContinuousAt F (-ε) := by
      have h1 : ∀ᶠ y in 𝓝 (-ε), F y = 0 := by
        filter_upwards [eventually_lt_nhds (by linarith : -ε < a)] with y hy
        exact ha_lt y hy
      exact tendsto_const_nhds.congr' (by rw [ha_lt (-ε) (by linarith)]; exact h1.mono fun _ hy => hy.symm)
    have htail_zero := hconv.2 (-ε) hcont_ε
    rw [ha_lt (-ε) (by linarith)] at htail_zero
    have hsmall : ∀ᶠ k in atTop,
        probUnif (fun ω => etaL M.toPercolationFamily (fun l => delta0 M.L0_fn M.pc l) (φ k) ω ≤ -ε) <
        (c_lo1 / 2) ^ 2 / C₄ :=
      htail_zero.eventually (eventually_lt_nhds (by positivity))
    obtain ⟨k, hk_sm, hk_ge⟩ := (hsmall.and (eventually_ge_atTop L_all)).exists
    have hφk : L_all ≤ φ k := hk_ge.trans (hφ.id_le k)
    obtain ⟨hneg_ge, _, h4_le⟩ := hmoments (φ k) hφk
    let X := etaL M.toPercolationFamily (fun l => delta0 M.L0_fn M.pc l) (φ k)
    have hsplit : expUnif (fun ω => (max 0 (-X ω)) ^ 2) ≤
        ε ^ 2 + expUnif (fun ω => if X ω ≤ -ε then (X ω) ^ 2 else 0) := by
      have hpt : ∀ ω, (max 0 (-X ω)) ^ 2 ≤ ε ^ 2 + (if X ω ≤ -ε then (X ω) ^ 2 else 0) := by
        intro ω
        by_cases h : X ω ≤ -ε
        · simp only [h, ↓reduceIte]
          rw [max_eq_right (by linarith : 0 ≤ -X ω)]; nlinarith [sq_nonneg ε]
        · simp only [h, ↓reduceIte, add_zero]
          rcases le_or_gt (-X ω) 0 with hx | hx
          · rw [max_eq_left hx]; simp [sq_nonneg]
          · rw [max_eq_right hx.le]; exact pow_le_pow_left₀ hx.le (by linarith [not_le.mp h]) 2
      rw [← expUnif_const (n := M.n (φ k)) (ε ^ 2)]
      unfold expUnif
      rw [← add_div, ← Finset.sum_add_distrib]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => hpt ω) (Nat.cast_nonneg _)
    have hcs := expUnif_sq_indicator_le X (fun ω => X ω ≤ -ε)
    have hsqrt_lt : Real.sqrt (expUnif (fun ω => (X ω) ^ 4) * probUnif (fun ω => X ω ≤ -ε)) < c_lo1 / 2 := by
      rw [Real.sqrt_lt' (by positivity)]
      calc expUnif (fun ω => (X ω) ^ 4) * probUnif (fun ω => X ω ≤ -ε)
          ≤ C₄ * probUnif (fun ω => X ω ≤ -ε) := mul_le_mul_of_nonneg_right h4_le (probUnif_nonneg _)
        _ < C₄ * ((c_lo1 / 2) ^ 2 / C₄) := mul_lt_mul_of_pos_left hk_sm hC₄
        _ = (c_lo1 / 2) ^ 2 := mul_div_cancel₀ _ hC₄.ne'
    linarith

/-! ### Part 3: Gaussian Tail Bounds & Proposition 4.3 -/

/-- Integrability of the unnormalized Gaussian density `t ↦ exp(-(t - μ)^2 / (2 σ^2))`. -/
lemma integrable_gaussian_density (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun t : ℝ => Real.exp (-(t - μ) ^ 2 / (2 * σ ^ 2))) volume := by
  have h1 : Integrable (fun t : ℝ => Real.exp (-(1 / (2 * σ ^ 2)) * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by positivity)
  have h2 := h1.comp_sub_right μ
  have heq : (fun t : ℝ => Real.exp (-(1 / (2 * σ ^ 2)) * (t - μ) ^ 2)) =
      (fun t : ℝ => Real.exp (-(t - μ) ^ 2 / (2 * σ ^ 2))) := by
    ext t; congr 1; ring
  rwa [← heq]

/-- Continuity of `gaussianCDF μ σ` for `σ > 0`. -/
lemma continuous_gaussianCDF (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Continuous (gaussianCDF μ σ) := by
  unfold gaussianCDF
  apply continuous_const.mul
  have hint := integrable_gaussian_density μ hσ
  rw [continuous_iff_continuousAt]
  intro y
  have hdiff : ∀ x : ℝ, (∫ t in Set.Iic x, Real.exp (-(t - μ) ^ 2 / (2 * σ ^ 2))) =
      (∫ t in Set.Iic y, Real.exp (-(t - μ) ^ 2 / (2 * σ ^ 2))) +
      ∫ t in y..x, Real.exp (-(t - μ) ^ 2 / (2 * σ ^ 2)) := by
    intro x
    rcases le_or_gt y x with hyx | hxy
    · rw [intervalIntegral.integral_of_le hyx, ← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          hint.integrableOn hint.integrableOn, Set.Iic_union_Ioc_eq_Iic hyx]
    · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hxy.le]
      have hu : ∫ t in Set.Iic y, Real.exp (-(t - μ) ^ 2 / (2 * σ ^ 2)) =
          (∫ t in Set.Iic x, Real.exp (-(t - μ) ^ 2 / (2 * σ ^ 2))) +
          ∫ t in Set.Ioc x y, Real.exp (-(t - μ) ^ 2 / (2 * σ ^ 2)) := by
        rw [← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
            hint.integrableOn hint.integrableOn, Set.Iic_union_Ioc_eq_Iic hxy.le]
      linarith
  have hcont_int : Continuous (fun x : ℝ => ∫ t in y..x, Real.exp (-(t - μ) ^ 2 / (2 * σ ^ 2))) :=
    intervalIntegral.continuous_primitive (fun a b => hint.intervalIntegrable) y
  have hlim : Tendsto (fun x : ℝ =>
      (∫ t in Set.Iic y, Real.exp (-(t - μ) ^ 2 / (2 * σ ^ 2))) +
      ∫ t in y..x, Real.exp (-(t - μ) ^ 2 / (2 * σ ^ 2))) (𝓝 y)
      (𝓝 ((∫ t in Set.Iic y, Real.exp (-(t - μ) ^ 2 / (2 * σ ^ 2))) + 0)) :=
    tendsto_const_nhds.add (by simpa using hcont_int.tendsto y)
  rw [add_zero] at hlim
  exact hlim.congr (fun x => (hdiff x).symm)

/-- Mill's ratio upper bound on the left tail of `gaussianCDF μ σ`:
for `y ≤ μ - 1`, `gaussianCDF μ σ y ≤ (σ / √(2 π)) * exp(-(y - μ)^2 / (2 σ^2))`. -/
lemma gaussianCDF_le_exp {μ σ : ℝ} (hσ : 0 < σ) {y : ℝ} (hy : y ≤ μ - 1) :
    gaussianCDF μ σ y ≤ (σ / Real.sqrt (2 * Real.pi)) * Real.exp (-(y - μ) ^ 2 / (2 * σ ^ 2)) := by
  unfold gaussianCDF
  have hnorm : 0 < 1 / (σ * Real.sqrt (2 * Real.pi)) := by
    have : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    positivity
  let F : ℝ → ℝ := fun t => σ ^ 2 * Real.exp (-(t - μ) ^ 2 / (2 * σ ^ 2))
  let f : ℝ → ℝ := fun t => (μ - t) * Real.exp (-(t - μ) ^ 2 / (2 * σ ^ 2))
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (f t) t := by
    intro t
    have h1 : HasDerivAt (fun x => -(x - μ) ^ 2 / (2 * σ ^ 2)) (-(t - μ) / σ ^ 2) t := by
      have ha : HasDerivAt (fun x => x - μ) 1 t := (hasDerivAt_id t).sub_const μ
      have hb := ((ha.pow 2).neg).div_const (2 * σ ^ 2)
      convert hb using 1; ring
    have h2 := (h1.exp).const_mul (σ ^ 2)
    convert h2 using 1
    dsimp [f]; field_simp [hσ.ne']; ring
  have hg_int := (integrable_gaussian_density μ hσ).integrableOn (s := Set.Iic y)
  -- For every `a ≤ y`, `∫ t in a..y, exp(...) ≤ ∫ t in a..y, f t = F y - F a ≤ F y`
  have hfin_bound : ∀ a ≤ y, ∫ t in a..y, Real.exp (-(t - μ) ^ 2 / (2 * σ ^ 2)) ≤ F y := by
    intro a hay
    have hcont_g : Continuous (fun t : ℝ => Real.exp (-(t - μ) ^ 2 / (2 * σ ^ 2))) := by fun_prop
    have hcont_f : Continuous f := by dsimp [f]; fun_prop
    have hmono : ∫ t in a..y, Real.exp (-(t - μ) ^ 2 / (2 * σ ^ 2)) ≤ ∫ t in a..y, f t := by
      apply intervalIntegral.integral_mono_on hay (hcont_g.intervalIntegrable a y) (hcont_f.intervalIntegrable a y)
      intro t ht
      dsimp [f]
      have hge1 : 1 ≤ μ - t := by linarith [ht.2]
      nlinarith [Real.exp_pos (-(t - μ) ^ 2 / (2 * σ ^ 2))]
    have hftc : ∫ t in a..y, f t = F y - F a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF_deriv t) (hcont_f.intervalIntegrable a y)
    have hFa_nn : 0 ≤ F a := by dsimp [F]; positivity
    linarith
  have htend : Tendsto (fun a : ℝ => ∫ t in a..y, Real.exp (-(t - μ) ^ 2 / (2 * σ ^ 2)))
      atBot (𝓝 (∫ t in Set.Iic y, Real.exp (-(t - μ) ^ 2 / (2 * σ ^ 2)))) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Iic y hg_int tendsto_id
  have hint_le : ∫ t in Set.Iic y, Real.exp (-(t - μ) ^ 2 / (2 * σ ^ 2)) ≤ F y :=
    le_of_tendsto htend (eventually_le_atBot y |>.mono hfin_bound)
  calc 1 / (σ * Real.sqrt (2 * Real.pi)) * ∫ t in Set.Iic y, Real.exp (-(t - μ) ^ 2 / (2 * σ ^ 2))
      ≤ 1 / (σ * Real.sqrt (2 * Real.pi)) * F y := mul_le_mul_of_nonneg_left hint_le hnorm.le
    _ = (σ / Real.sqrt (2 * Real.pi)) * Real.exp (-(y - μ) ^ 2 / (2 * σ ^ 2)) := by
        dsimp [F]; field_simp [hσ.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']

set_option maxHeartbeats 600000 in
/-- **Proposition 4.3**: Under Assumption 1.2 (`ν < 2`), no subsequence of `η_L`
converges in distribution to a nondegenerate normal random variable. -/
theorem proposition_4_3 (M : TwoDScalingModel) (hν2 : M.ν_minus < 2)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (F : ℝ → ℝ)
    (hconv : ConvergesInDist (fun k => etaL M.toPercolationFamily (fun L => delta0 M.L0_fn M.pc L) (φ k)) F) :
    ¬ IsNonDegenerateGaussianCDF F := by
  rintro ⟨μ, σ, hσ, hF_eq⟩
  have harris : (2 : ℝ) / (M.d : ℝ) < M.ν_minus := by
    rw [M.d_eq_two]; norm_num; exact M.ν_gt_one
  have hscale_m := harris_scaling_minus M.toScalingPercolationModel harris
  rcases M.delta_equiv with ⟨a_eq, ha_eq, _, _, L_eq, hL_eq⟩
  let C₀ : ℝ := 1 + 1 / a_eq
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; positivity
  -- Constant `C₁ = 2 * M.exp_c1 * (3 / 2 * C₀) ^ ν_minus` for the stretched-exponential lower bound
  let C₁ : ℝ := 2 * M.exp_c1 * (3 / 2 * C₀) ^ M.ν_minus
  have hC₁_pos : 0 < C₁ := mul_pos (mul_pos (by norm_num) M.exp_c1_pos) (Real.rpow_pos_of_pos (by positivity) _)
  -- Step 1: Prove `∀ y < 0, M.exp_k * exp(-C₁ * (-y)^ν_minus) ≤ F y` (Eq. 4.9)
  have htail_lower : ∀ y : ℝ, y < 0 → M.exp_k * Real.exp (-C₁ * (-y) ^ M.ν_minus) ≤ F y := by
    intro y hy
    let Y : ℝ := -y
    have hY_pos : 0 < Y := by dsimp [Y]; linarith
    have hcont_y : ContinuousAt F y := by
      have : F = gaussianCDF μ σ := funext hF_eq
      rw [this]
      exact (continuous_gaussianCDF μ hσ).continuousAt
    have hlim_y := hconv.2 y hcont_y
    -- Show `P[η_{φ k} ≤ y] ≥ M.exp_k * exp(-C₁ * Y^ν) - o(1)` eventually
    -- First, `L_0(pc - (3/2) C₀ Y δ_-(L)) / L → ((3/2) C₀ Y)^(-ν)`
    let cY : ℝ := 3 / 2 * C₀ * Y
    have hcY_pos : 0 < cY := by dsimp [cY]; positivity
    have hL0_ratio_lim : Tendsto (fun L : ℕ =>
        (M.L0_fn (M.pc - cY * deltaMinus M.L0_fn M.pc L) : ℝ) / (L : ℝ))
        atTop (𝓝 (cY ^ (-M.ν_minus))) := by
      have h1 := proposition_1_2_ratio M.toScalingPercolationModel
      have hδ_pos_ev : ∀ᶠ L : ℕ in atTop, 0 < deltaMinus M.L0_fn M.pc L := by
        filter_upwards [eventually_ge_atTop 1] with L hL; exact (M.delta_minus_pos L hL).1
      have hδ_nhds : Tendsto (fun L : ℕ => deltaMinus M.L0_fn M.pc L) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (deltaMinus_tendsto_zero M.toScalingPercolationModel) hδ_pos_ev
      have hsv_seq : Tendsto (fun L : ℕ =>
          M.S_minus (deltaMinus M.L0_fn M.pc L * cY) / M.S_minus (deltaMinus M.L0_fn M.pc L))
          atTop (𝓝 1) := (M.S_minus_sv.2 cY hcY_pos).comp hδ_nhds
      have hprod : Tendsto (fun L : ℕ =>
          cY ^ (-M.ν_minus) * (M.S_minus (deltaMinus M.L0_fn M.pc L * cY) / M.S_minus (deltaMinus M.L0_fn M.pc L)) *
          ((M.L0_fn (pcMinus M.L0_fn M.pc L) : ℝ) / (L : ℝ))) atTop (𝓝 (cY ^ (-M.ν_minus) * 1 * 1)) :=
        ((hsv_seq.const_mul (cY ^ (-M.ν_minus))).mul h1)
      simp only [mul_one] at hprod
      refine hprod.congr' ?_
      have hsm := ((deltaMinus_tendsto_zero M.toScalingPercolationModel).const_mul cY).eventually
        (by rw [mul_zero]; exact eventually_lt_nhds M.pc_pos)
      filter_upwards [eventually_ge_atTop 1, hsm] with L hL hsm
      have hδ := M.delta_minus_pos L hL
      have hpc_eq : pcMinus M.L0_fn M.pc L = M.pc - deltaMinus M.L0_fn M.pc L := by unfold deltaMinus; ring
      rw [hpc_eq, M.L0_rep_minus (cY * deltaMinus M.L0_fn M.pc L) (mul_pos hcY_pos hδ.1) hsm,
          M.L0_rep_minus (deltaMinus M.L0_fn M.pc L) hδ.1 hδ.2,
          Real.mul_rpow hcY_pos.le hδ.1.le, mul_comm cY (deltaMinus M.L0_fn M.pc L)]
      have hS1 : M.S_minus (deltaMinus M.L0_fn M.pc L) ≠ 0 := (M.S_minus_sv.1 _ hδ.1).ne'
      field_simp [hS1]
    have hL0_ev : ∀ᶠ L : ℕ in atTop,
        cY ^ (-M.ν_minus) / 2 ≤ (M.L0_fn (M.pc - cY * deltaMinus M.L0_fn M.pc L) : ℝ) / (L : ℝ) :=
      hL0_ratio_lim.eventually (eventually_ge_nhds (by
        have : 0 < cY ^ (-M.ν_minus) := Real.rpow_pos_of_pos hcY_pos _
        linarith))
    have hn_scale : Tendsto (fun L : ℕ => (M.n L : ℝ) * (deltaMinus M.L0_fn M.pc L) ^ 2) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ (hscale_m.const_mul_atTop M.cn_lo_pos)
      filter_upwards [eventually_ge_atTop 1] with L hL
      nlinarith [(M.n_bounds L hL).1, sq_nonneg (deltaMinus M.L0_fn M.pc L)]
    have hnd_scale : Tendsto (fun L : ℕ => (M.n L : ℝ) * deltaMinus M.L0_fn M.pc L) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ hn_scale
      filter_upwards [eventually_ge_atTop 1] with L hL
      have hδ := M.delta_minus_pos L hL
      have hsq : (deltaMinus M.L0_fn M.pc L) ^ 2 ≤ deltaMinus M.L0_fn M.pc L := by nlinarith [hδ.1, hδ.2, M.pc_lt_one]
      exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)
    have hsm_ev : ∀ᶠ L : ℕ in atTop,
        cY * deltaMinus M.L0_fn M.pc L < M.pc ∧
        8 / Y ≤ (M.n L : ℝ) * deltaMinus M.L0_fn M.pc L := by
      have h1 := ((deltaMinus_tendsto_zero M.toScalingPercolationModel).const_mul cY).eventually
        (by rw [mul_zero]; exact eventually_lt_nhds M.pc_pos)
      have h2 := hnd_scale.eventually (eventually_ge_atTop (8 / Y))
      filter_upwards [h1, h2] with L h1 h2; exact ⟨h1, h2⟩
    -- Exponential error term `exp(-2 * n(L) * (Y * δ_-(L) / 4)^2) → 0`
    have herr_lim : Tendsto (fun L : ℕ =>
        M.exp_k * Real.exp (-C₁ * Y ^ M.ν_minus) -
        Real.exp (-2 * (M.n L : ℝ) * (Y * deltaMinus M.L0_fn M.pc L / 4) ^ 2))
        atTop (𝓝 (M.exp_k * Real.exp (-C₁ * Y ^ M.ν_minus))) := by
      have hzero : Tendsto (fun L : ℕ =>
          Real.exp (-2 * (M.n L : ℝ) * (Y * deltaMinus M.L0_fn M.pc L / 4) ^ 2)) atTop (𝓝 0) := by
        have harg : Tendsto (fun L : ℕ =>
            -2 * (M.n L : ℝ) * (Y * deltaMinus M.L0_fn M.pc L / 4) ^ 2) atTop atBot := by
          have h1 : Tendsto (fun L : ℕ =>
              (Y ^ 2 / 8) * ((M.n L : ℝ) * (deltaMinus M.L0_fn M.pc L) ^ 2)) atTop atTop :=
            hn_scale.const_mul_atTop (by positivity)
          have h2 := tendsto_neg_atTop_atBot.comp h1
          refine h2.congr fun L => by simp only [Function.comp_apply]; ring
        exact Real.tendsto_exp_atBot.comp harg
      simpa using tendsto_const_nhds.sub hzero
    -- Compare eventually along `φ k`
    apply le_of_tendsto_of_tendsto (herr_lim.comp hφ.tendsto_atTop) hlim_y
    have hev_all : ∀ᶠ L : ℕ in atTop,
        cY ^ (-M.ν_minus) / 2 ≤ (M.L0_fn (M.pc - cY * deltaMinus M.L0_fn M.pc L) : ℝ) / (L : ℝ) ∧
        (cY * deltaMinus M.L0_fn M.pc L < M.pc ∧ 8 / Y ≤ (M.n L : ℝ) * deltaMinus M.L0_fn M.pc L) ∧
        L_eq ≤ L ∧ 1 ≤ L := by
      filter_upwards [hL0_ev, hsm_ev, eventually_ge_atTop L_eq, eventually_ge_atTop 1] with L h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    filter_upwards [hφ.tendsto_atTop.eventually hev_all] with k hk
    rcases hk with ⟨hL0_lo, ⟨hsm_pc, h8Y⟩, hLeq, hL1⟩
    let L := φ k
    have hδm := M.delta_minus_pos L hL1
    have hδp := M.delta_plus_pos L hL1
    have hδ0_pos : 0 < delta0 M.L0_fn M.pc L := by unfold delta0; linarith [hδm.1, hδp.1]
    have hδ0_ge_m : deltaMinus M.L0_fn M.pc L ≤ delta0 M.L0_fn M.pc L := by
      unfold delta0; linarith [hδp.1]
    have hδ0_le_C0 : delta0 M.L0_fn M.pc L ≤ C₀ * deltaMinus M.L0_fn M.pc L := by
      have h1 := (hL_eq L hLeq).1
      have hdp : deltaPlus M.L0_fn M.pc L ≤ (1 / a_eq) * deltaMinus M.L0_fn M.pc L := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ ha_eq]; linarith
      unfold delta0; dsimp [C₀]; linarith
    let δ : ℝ := Y * delta0 M.L0_fn M.pc L
    have hδ_pos : 0 < δ := mul_pos hY_pos hδ0_pos
    have h32δ_le : 3 / 2 * δ ≤ cY * deltaMinus M.L0_fn M.pc L := by
      dsimp [δ, cY]; nlinarith [hY_pos]
    have hgap : (1 : ℝ) / (M.n L : ℝ) < (M.pc - δ) - (M.pc - 5 * δ / 4) := by
      have hn_pos : (0 : ℝ) < (M.n L : ℝ) := by exact_mod_cast M.n_pos L
      have h1 : 8 ≤ (M.n L : ℝ) * δ := by
        have : 8 ≤ (M.n L : ℝ) * (Y * deltaMinus M.L0_fn M.pc L) := by
          have := (div_le_iff₀ hY_pos).mp h8Y; linarith
        have : Y * deltaMinus M.L0_fn M.pc L ≤ δ := mul_le_mul_of_nonneg_left hδ0_ge_m hY_pos.le
        nlinarith
      rw [div_lt_iff₀ hn_pos]; linarith
    obtain ⟨m, hm_le, hm_ge, hm_lt⟩ := exists_nat_div_mem_Ico (M.n_pos L)
      (by linarith : 0 ≤ M.pc - 5 * δ / 4) (by linarith [M.pc_lt_one] : M.pc - δ ≤ 1) hgap
    let p : ℝ := M.pc - 3 / 2 * δ
    have hp0 : 0 < p := by dsimp [p]; linarith
    have hp_lt_pc : p < M.pc := by dsimp [p]; linarith
    have hp1 : p < 1 := hp_lt_pc.trans M.pc_lt_one
    have hn_pos : (0 : ℝ) < (M.n L : ℝ) := by exact_mod_cast M.n_pos L
    have hmn : (M.n L : ℝ) * (p + δ / 4) ≤ (m : ℝ) := by
      have : p + δ / 4 ≤ (m : ℝ) / (M.n L : ℝ) := by dsimp [p]; linarith
      linarith [(le_div_iff₀ hn_pos).mp this]
    have htlb := tail_lower_lower_bound (M.n_pos L) hm_le (M.Γ L) hp0 hp1 (by positivity : 0 < δ / 4) hmn
    have hmono_prob : probUnif (fun ω => pcL (M.Γ L) ω ≤ (m : ℝ) / (M.n L : ℝ)) ≤
        probUnif (fun ω => etaL M.toPercolationFamily (fun l => delta0 M.L0_fn M.pc l) L ω ≤ y) := by
      apply probUnif_mono
      intro ω hω
      unfold etaL
      rw [div_le_iff₀ hδ0_pos]
      have : pcL (M.Γ L) ω ≤ M.pc - δ := hω.trans hm_lt.le
      dsimp [δ, Y] at this; linarith
    -- Bound `crossingProb (M.Γ L) p ≥ M.exp_k * exp(-C₁ * Y^ν_minus)`
    have hcp_ge := (M.crossing_exp_below L hL1 p hp0 hp_lt_pc).1
    have hL0_mono := L0_mono_below M.toScalingPercolationModel
      (by linarith : 0 < M.pc - cY * deltaMinus M.L0_fn M.pc L)
      (by dsimp [p]; linarith : M.pc - cY * deltaMinus M.L0_fn M.pc L ≤ p) hp_lt_pc
    have hL0_pos : (0 : ℝ) < (M.L0_fn (M.pc - cY * deltaMinus M.L0_fn M.pc L) : ℝ) := by
      rw [M.L0_rep_minus (cY * deltaMinus M.L0_fn M.pc L) (mul_pos hcY_pos hδm.1) hsm_pc]
      exact mul_pos (Real.rpow_pos_of_pos (mul_pos hcY_pos hδm.1) _) (M.S_minus_sv.1 _ (mul_pos hcY_pos hδm.1))
    have hL_div_le : (L : ℝ) / (M.L0_fn p : ℝ) ≤ 2 * cY ^ M.ν_minus := by
      have h1 : (L : ℝ) / (M.L0_fn p : ℝ) ≤ (L : ℝ) / (M.L0_fn (M.pc - cY * deltaMinus M.L0_fn M.pc L) : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg L) hL0_pos (by exact_mod_cast hL0_mono)
      have h2 : (L : ℝ) / (M.L0_fn (M.pc - cY * deltaMinus M.L0_fn M.pc L) : ℝ) ≤ 2 * cY ^ M.ν_minus := by
        have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
        rw [div_le_iff₀ hL0_pos]
        have h3 := (le_div_iff₀ hL_pos).mp hL0_lo
        have h4 : cY ^ (-M.ν_minus) * cY ^ M.ν_minus = 1 := by
          rw [← Real.rpow_add hcY_pos, neg_add_cancel, Real.rpow_zero]
        have h5 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 2 * cY ^ M.ν_minus by positivity)
        have h6 : cY ^ (-M.ν_minus) / 2 * (L : ℝ) * (2 * cY ^ M.ν_minus) = (L : ℝ) := by
          calc cY ^ (-M.ν_minus) / 2 * (L : ℝ) * (2 * cY ^ M.ν_minus)
              = (cY ^ (-M.ν_minus) * cY ^ M.ν_minus) * (L : ℝ) := by ring
            _ = (L : ℝ) := by rw [h4, one_mul]
        linarith
      exact h1.trans h2
    have hC1_eq : M.exp_c1 * (2 * cY ^ M.ν_minus) = C₁ * Y ^ M.ν_minus := by
      dsimp [C₁, cY]
      rw [Real.mul_rpow (by positivity) hY_pos.le]
      ring
    have hexp_main : M.exp_k * Real.exp (-C₁ * Y ^ M.ν_minus) ≤ crossingProb (M.Γ L) p := by
      refine le_trans ?_ hcp_ge
      apply mul_le_mul_of_nonneg_left _ M.exp_k_pos.le
      apply Real.exp_le_exp.mpr
      have h1 : M.exp_c1 * ((L : ℝ) / (M.L0_fn p : ℝ)) ≤ C₁ * Y ^ M.ν_minus := by
        rw [← hC1_eq]; exact mul_le_mul_of_nonneg_left hL_div_le M.exp_c1_pos.le
      have h2 : -M.exp_c1 * (L : ℝ) / (M.L0_fn p : ℝ) = -(M.exp_c1 * ((L : ℝ) / (M.L0_fn p : ℝ))) := by ring
      linarith
    have hexp_err : Real.exp (-2 * (M.n L : ℝ) * (δ / 4) ^ 2) ≤
        Real.exp (-2 * (M.n L : ℝ) * (Y * deltaMinus M.L0_fn M.pc L / 4) ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hsq : (Y * deltaMinus M.L0_fn M.pc L / 4) ^ 2 ≤ (δ / 4) ^ 2 := by
        apply pow_le_pow_left₀ (div_nonneg (mul_nonneg hY_pos.le hδm.1.le) (by norm_num))
        dsimp [δ]; nlinarith [hY_pos, hδ0_ge_m]
      nlinarith [hn_pos]
    dsimp only [Function.comp_apply]
    linarith
  -- Step 2: Contradict `gaussianCDF_le_exp` as `Y = -y → +∞` since `ν_minus < 2`
  have hdiff_top : Tendsto (fun Y : ℝ => (Y + μ) ^ 2 / (2 * σ ^ 2) - C₁ * Y ^ M.ν_minus) atTop atTop := by
    -- Factor out `Y^2`: `(Y + μ)^2 / (2 σ^2) - C₁ * Y^ν = Y^2 * ((1 + μ/Y)^2 / (2 σ^2) - C₁ * Y^(ν - 2))`
    have hpow_zero : Tendsto (fun Y : ℝ => Y ^ (M.ν_minus - 2)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by linarith : 0 < 2 - M.ν_minus) |>.congr (fun Y => by congr 1; ring)
    have hmu_zero : Tendsto (fun Y : ℝ => 1 + μ / Y) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at hmu_zero
    have hfac : Tendsto (fun Y : ℝ => (1 + μ / Y) ^ 2 / (2 * σ ^ 2) - C₁ * Y ^ (M.ν_minus - 2))
        atTop (𝓝 (1 / (2 * σ ^ 2))) := by
      have h1 : Tendsto (fun Y : ℝ => (1 + μ / Y) ^ 2 / (2 * σ ^ 2)) atTop (𝓝 (1 ^ 2 / (2 * σ ^ 2))) :=
        (hmu_zero.pow 2).div_const (2 * σ ^ 2)
      have h2 : Tendsto (fun Y : ℝ => C₁ * Y ^ (M.ν_minus - 2)) atTop (𝓝 (C₁ * 0)) :=
        hpow_zero.const_mul C₁
      simpa using h1.sub h2
    have hfac_ge : ∀ᶠ Y : ℝ in atTop, 1 / (4 * σ ^ 2) ≤ (1 + μ / Y) ^ 2 / (2 * σ ^ 2) - C₁ * Y ^ (M.ν_minus - 2) :=
      hfac.eventually (eventually_ge_nhds (by
        have h1 : 0 < 1 / (4 * σ ^ 2) := by positivity
        have h2 : 1 / (2 * σ ^ 2) = 2 * (1 / (4 * σ ^ 2)) := by ring
        linarith))
    have hquad : Tendsto (fun Y : ℝ => (1 / (4 * σ ^ 2)) * Y ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by positivity)
    refine tendsto_atTop_mono' atTop ?_ hquad
    filter_upwards [hfac_ge, eventually_gt_atTop (0 : ℝ)] with Y hY hY0
    have hEq : (Y + μ) ^ 2 / (2 * σ ^ 2) - C₁ * Y ^ M.ν_minus =
        Y ^ 2 * ((1 + μ / Y) ^ 2 / (2 * σ ^ 2) - C₁ * Y ^ (M.ν_minus - 2)) := by
      have h1 : Y ^ 2 * Y ^ (M.ν_minus - 2) = Y ^ M.ν_minus := by
        rw [← Real.rpow_natCast Y 2, ← Real.rpow_add hY0]; congr 1; ring
      have h2 : Y ^ 2 * ((1 + μ / Y) ^ 2 / (2 * σ ^ 2)) = (Y + μ) ^ 2 / (2 * σ ^ 2) := by
        field_simp [hY0.ne']
      rw [mul_sub, h2, mul_left_comm, h1]
    rw [hEq]
    nlinarith [sq_nonneg Y]
  -- Pick `Y > max 1 (1 - μ)` so large that `exp((Y+μ)^2/(2σ^2) - C₁ Y^ν) > (σ / √(2 π)) / M.exp_k`
  let thresh : ℝ := Real.log ((σ / Real.sqrt (2 * Real.pi)) / M.exp_k + 1) + 1
  have hev := (hdiff_top.eventually (eventually_gt_atTop thresh)).and (eventually_gt_atTop (max 1 (1 - μ)))
  obtain ⟨Y, hY_diff, hY_large⟩ := hev.exists
  have hY_pos : 0 < Y := lt_of_le_of_lt (le_max_left _ _) hY_large |> lt_trans zero_lt_one
  have hy_le : -Y ≤ μ - 1 := by linarith [lt_of_le_of_lt (le_max_right 1 (1 - μ)) hY_large]
  have hlo := htail_lower (-Y) (by linarith)
  rw [neg_neg, hF_eq (-Y)] at hlo
  have hhi := gaussianCDF_le_exp hσ hy_le
  have hsq_eq : (-Y - μ) ^ 2 = (Y + μ) ^ 2 := by ring
  rw [hsq_eq] at hhi
  have hcomb : M.exp_k * Real.exp (-C₁ * Y ^ M.ν_minus) ≤
      (σ / Real.sqrt (2 * Real.pi)) * Real.exp (-(Y + μ) ^ 2 / (2 * σ ^ 2)) := hlo.trans hhi
  -- Rearrange: `exp((Y+μ)^2 / (2 σ^2) - C₁ Y^ν) ≤ (σ / √(2 π)) / M.exp_k`
  have hratio_le : Real.exp ((Y + μ) ^ 2 / (2 * σ ^ 2) - C₁ * Y ^ M.ν_minus) ≤
      (σ / Real.sqrt (2 * Real.pi)) / M.exp_k := by
    rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos _)]
    have hmul : Real.exp ((Y + μ) ^ 2 / (2 * σ ^ 2)) * Real.exp (-(Y + μ) ^ 2 / (2 * σ ^ 2)) = 1 := by
      rw [← Real.exp_add]; convert Real.exp_zero; ring
    have h1 := mul_le_mul_of_nonneg_left hcomb (Real.exp_pos ((Y + μ) ^ 2 / (2 * σ ^ 2))).le
    have h2 : Real.exp ((Y + μ) ^ 2 / (2 * σ ^ 2)) * (M.exp_k * Real.exp (-C₁ * Y ^ M.ν_minus)) =
        Real.exp ((Y + μ) ^ 2 / (2 * σ ^ 2)) * M.exp_k / Real.exp (C₁ * Y ^ M.ν_minus) := by
      rw [neg_mul, Real.exp_neg]; ring
    have h3 : Real.exp ((Y + μ) ^ 2 / (2 * σ ^ 2)) *
        ((σ / Real.sqrt (2 * Real.pi)) * Real.exp (-(Y + μ) ^ 2 / (2 * σ ^ 2))) =
        σ / Real.sqrt (2 * Real.pi) := by
      calc _ = (σ / Real.sqrt (2 * Real.pi)) *
              (Real.exp ((Y + μ) ^ 2 / (2 * σ ^ 2)) * Real.exp (-(Y + μ) ^ 2 / (2 * σ ^ 2))) := by ring
        _ = σ / Real.sqrt (2 * Real.pi) := by rw [hmul, mul_one]
    rw [h2, h3] at h1
    have h4 : Real.exp ((Y + μ) ^ 2 / (2 * σ ^ 2)) * M.exp_k ≤
        (σ / Real.sqrt (2 * Real.pi)) * Real.exp (C₁ * Y ^ M.ν_minus) :=
      (div_le_iff₀ (Real.exp_pos (C₁ * Y ^ M.ν_minus))).mp h1
    have h5 : Real.exp ((Y + μ) ^ 2 / (2 * σ ^ 2)) ≤
        ((σ / Real.sqrt (2 * Real.pi)) * Real.exp (C₁ * Y ^ M.ν_minus)) / M.exp_k :=
      (le_div_iff₀ M.exp_k_pos).mpr h4
    linarith [mul_div_right_comm (σ / Real.sqrt (2 * Real.pi)) (Real.exp (C₁ * Y ^ M.ν_minus)) M.exp_k]
  have hratio_gt : (σ / Real.sqrt (2 * Real.pi)) / M.exp_k <
      Real.exp ((Y + μ) ^ 2 / (2 * σ ^ 2) - C₁ * Y ^ M.ν_minus) := by
    have hpos_arg : 0 < (σ / Real.sqrt (2 * Real.pi)) / M.exp_k + 1 := by
      have hsqpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
      have hdiv : 0 < (σ / Real.sqrt (2 * Real.pi)) / M.exp_k := div_pos (div_pos hσ hsqpi) M.exp_k_pos
      linarith
    calc (σ / Real.sqrt (2 * Real.pi)) / M.exp_k
        < (σ / Real.sqrt (2 * Real.pi)) / M.exp_k + 1 := by linarith
      _ = Real.exp (Real.log ((σ / Real.sqrt (2 * Real.pi)) / M.exp_k + 1)) := (Real.exp_log hpos_arg).symm
      _ < Real.exp ((Y + μ) ^ 2 / (2 * σ ^ 2) - C₁ * Y ^ M.ν_minus) :=
          Real.exp_lt_exp.mpr (by dsimp [thresh] at hY_diff; linarith)
  linarith

/-! ### Part 4: Convergence of Types, Theorem 4.1, and Theorem 1.8 -/

set_option maxHeartbeats 600000 in
/-- Affine change of variables for `gaussianCDF`:
for `α > 0`, `gaussianCDF μ σ (α * y + β) = gaussianCDF ((μ - β) / α) (σ / α) y`. -/
lemma gaussianCDF_affine {μ σ α β : ℝ} (hσ : 0 < σ) (hα : 0 < α) (y : ℝ) :
    gaussianCDF μ σ (α * y + β) = gaussianCDF ((μ - β) / α) (σ / α) y := by
  unfold gaussianCDF
  have hsubst : ∫ t in Set.Iic (α * y + β), Real.exp (-(t - μ) ^ 2 / (2 * σ ^ 2)) =
      α * ∫ u in Set.Iic y, Real.exp (-(u - (μ - β) / α) ^ 2 / (2 * (σ / α) ^ 2)) := by
    have hint1 := (integrable_gaussian_density μ hσ).integrableOn (s := Set.Iic (α * y + β))
    have hint2 := (integrable_gaussian_density ((μ - β) / α) (div_pos hσ hα)).integrableOn (s := Set.Iic y)
    have hbot_aff : Tendsto (fun a : ℝ => α * a + β) atBot atBot := by
      rw [Filter.tendsto_atBot_atBot]
      intro b
      refine ⟨(b - β) / α, fun a ha => ?_⟩
      have := (le_div_iff₀' hα).mp ha
      linarith
    have hlim1 : Tendsto (fun a : ℝ => ∫ t in (α * a + β)..(α * y + β), Real.exp (-(t - μ) ^ 2 / (2 * σ ^ 2)))
        atBot (𝓝 (∫ t in Set.Iic (α * y + β), Real.exp (-(t - μ) ^ 2 / (2 * σ ^ 2)))) :=
      MeasureTheory.intervalIntegral_tendsto_integral_Iic (α * y + β) hint1 hbot_aff
    have hlim2 : Tendsto (fun a : ℝ => α * ∫ u in a..y, Real.exp (-(u - (μ - β) / α) ^ 2 / (2 * (σ / α) ^ 2)))
        atBot (𝓝 (α * ∫ u in Set.Iic y, Real.exp (-(u - (μ - β) / α) ^ 2 / (2 * (σ / α) ^ 2)))) :=
      (MeasureTheory.intervalIntegral_tendsto_integral_Iic y hint2 tendsto_id).const_mul α
    have hcongr : ∀ a : ℝ,
        (∫ t in (α * a + β)..(α * y + β), Real.exp (-(t - μ) ^ 2 / (2 * σ ^ 2))) =
        α * ∫ u in a..y, Real.exp (-(u - (μ - β) / α) ^ 2 / (2 * (σ / α) ^ 2)) := by
      intro a
      let g : ℝ → ℝ := fun t => Real.exp (-(t - μ) ^ 2 / (2 * σ ^ 2))
      have hadd : ∫ x in (α * a)..(α * y), g (x + β) = ∫ x in (α * a + β)..(α * y + β), g x :=
        intervalIntegral.integral_comp_add_right g β
      have hmul : ∫ u in a..y, g (α * u + β) = α⁻¹ * ∫ x in (α * a)..(α * y), g (x + β) := by
        simpa [smul_eq_mul] using intervalIntegral.integral_comp_mul_left (a := a) (b := y) (c := α)
          (f := fun x => g (x + β)) hα.ne'
      have h2 : ∫ t in (α * a + β)..(α * y + β), g t = α * ∫ u in a..y, g (α * u + β) := by
        rw [← hadd]
        have := congrArg (α * ·) hmul
        rw [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul] at this
        exact this.symm
      refine h2.trans (congrArg (α * ·) (intervalIntegral.integral_congr fun u _ => ?_))
      dsimp only [g]
      have hexp : -((α * u + β) - μ) ^ 2 / (2 * σ ^ 2) = -(u - (μ - β) / α) ^ 2 / (2 * (σ / α) ^ 2) := by
        field_simp [hα.ne', hσ.ne']; ring
      rw [hexp]
    exact tendsto_nhds_unique hlim1 (hlim2.congr fun a => (hcongr a).symm)
  rw [hsubst]
  have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hα.ne', hσ.ne', hpi]

/-- Every nonempty open interval `(a, b)` contains a continuity point of any monotone function `F`. -/
lemma exists_continuousAt_Ioo {F : ℝ → ℝ} (hF : Monotone F) {a b : ℝ} (hab : a < b) :
    ∃ x ∈ Set.Ioo a b, ContinuousAt F x := by
  by_contra hall
  push Not at hall
  have hsub : Set.Ioo a b ⊆ {x : ℝ | ¬ ContinuousAt F x} := fun x hx => hall x hx
  have hzero : volume (Set.Ioo a b) = 0 :=
    measure_mono_null hsub (hF.countable_not_continuousAt.measure_zero volume)
  rw [Real.volume_Ioo] at hzero
  have hpos : (0 : ENNReal) < ENNReal.ofReal (b - a) := ENNReal.ofReal_pos.mpr (by linarith)
  exact hpos.ne' hzero

/-- A nondegenerate CDF `F` has two points `x₁ < x₂` with `0 < F x₁` and `F x₂ < 1`,
in fact `0 < F x₁ ≤ F x₂ < 1` at continuity points of `F`. -/
lemma nondegenerate_cdf_two_points {F : ℝ → ℝ} (hF : IsCDF F) (hnd : ¬ IsDegenerateCDF F) :
    ∃ x₁ x₂ : ℝ, x₁ < x₂ ∧ ContinuousAt F x₁ ∧ ContinuousAt F x₂ ∧ 0 < F x₁ ∧ F x₂ < 1 := by
  -- Every monotone function has at most countably many discontinuities, so every non-empty
  -- open interval `(a, b)` contains a continuity point of `F`.
  have hex_cont : ∀ a b : ℝ, a < b → ∃ x ∈ Set.Ioo a b, ContinuousAt F x := fun a b hab => exists_continuousAt_Ioo hF.mono hab
  have hF_nn : ∀ x : ℝ, 0 ≤ F x := fun x =>
    le_of_tendsto hF.tendsto_bot (eventually_le_atBot x |>.mono fun y hy => hF.mono hy)
  have hF_le1 : ∀ x : ℝ, F x ≤ 1 := fun x =>
    ge_of_tendsto hF.tendsto_top (eventually_ge_atTop x |>.mono fun y hy => hF.mono hy)
  have hex_ab : ∃ a b : ℝ, a < b ∧ 0 < F a ∧ F b < 1 := by
    by_contra hall
    push Not at hall
    have hpos_ne : {x : ℝ | 0 < F x}.Nonempty := by
      obtain ⟨x, hx⟩ := (hF.tendsto_top.eventually (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1))).exists
      exact ⟨x, hx⟩
    have hlt1_ne : {x : ℝ | F x < 1}.Nonempty := by
      obtain ⟨x, hx⟩ := (hF.tendsto_bot.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))).exists
      exact ⟨x, hx⟩
    rcases hlt1_ne with ⟨b₀, hb₀⟩
    have hpos_bdd : BddBelow {x : ℝ | 0 < F x} := by
      refine ⟨b₀, fun a ha => ?_⟩
      by_contra hlt
      have h1 := hall a b₀ (lt_of_not_ge hlt) ha
      have hb₀' : F b₀ < 1 := hb₀
      linarith
    let c : ℝ := sInf {x : ℝ | 0 < F x}
    apply hnd
    refine ⟨c, fun y hy => ?_, fun y hy => ?_⟩
    · have hnot : ¬ (0 < F y) := fun hpos => not_le_of_gt hy (csInf_le hpos_bdd hpos)
      exact le_antisymm (not_lt.mp hnot) (hF_nn y)
    · obtain ⟨a, ha_pos, hay⟩ := exists_lt_of_csInf_lt hpos_ne hy
      have hge1 := hall a y hay ha_pos
      exact le_antisymm (hF_le1 y) hge1
  rcases hex_ab with ⟨a, b, hab, hFa, hFb⟩
  obtain ⟨x₁, hx₁_mem, hx₁_cont⟩ := hex_cont a ((a + b) / 2) (by linarith)
  obtain ⟨x₂, hx₂_mem, hx₂_cont⟩ := hex_cont ((a + b) / 2) b (by linarith)
  exact ⟨x₁, x₂, by linarith [hx₁_mem.2, hx₂_mem.1], hx₁_cont, hx₂_cont,
    lt_of_lt_of_le hFa (hF.mono hx₁_mem.1.le), lt_of_le_of_lt (hF.mono hx₂_mem.2.le) hFb⟩

set_option maxHeartbeats 600000 in
/-- **Convergence of Types (for Gaussian limits)**:
If `X_k → F` (nondegenerate CDF), `Y_k → G_{μ, σ}` (nondegenerate Gaussian CDF),
and `Y_k = α_k * X_k + β_k` with `α_k > 0`, then `F` is also a nondegenerate Gaussian CDF. -/
theorem convergence_of_types_gaussian
    {n : ℕ → ℕ} (X Y : ∀ k, Equiv.Perm (Fin (n k)) → ℝ)
    (α β : ℕ → ℝ) (hα_pos : ∀ k, 0 < α k)
    (hrel : ∀ k ω, Y k ω = α k * X k ω + β k)
    {F : ℝ → ℝ} (hX : ConvergesInDist X F) (hF_nd : ¬ IsDegenerateCDF F)
    {μ σ : ℝ} (hσ : 0 < σ) (hY : ConvergesInDist Y (gaussianCDF μ σ)) :
    IsNonDegenerateGaussianCDF F := by
  -- Extract `x₁ < x₂` continuity points of `F` with `0 < F x₁` and `F x₂ < 1`
  obtain ⟨x₁, x₂, hx₁₂, hc₁, hc₂, hFx₁, hFx₂⟩ := nondegenerate_cdf_two_points hX.1 hF_nd
  -- Step 1: `α_k` is bounded above by some `A > 0`
  -- Since `G_{μ, σ}` is a CDF, pick `M > 0` such that `G(-M) < F(x₁)/2` and `G(M) > (1 + F(x₂))/2`
  have hG_cdf := hY.1
  have hG_cont : Continuous (gaussianCDF μ σ) := continuous_gaussianCDF μ hσ
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atBot.mp
    (hG_cdf.tendsto_bot.eventually (eventually_lt_nhds (by positivity : 0 < F x₁ / 2)))
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp
    (hG_cdf.tendsto_top.eventually (eventually_gt_nhds (by linarith : (1 + F x₂) / 2 < 1)))
  let M : ℝ := max (max (-M₁) M₂) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hGM_lo : gaussianCDF μ σ (-M) < F x₁ / 2 :=
    hM₁ (-M) (by linarith [le_max_left (-M₁) M₂, le_max_left (max (-M₁) M₂) 1])
  have hGM_hi : (1 + F x₂) / 2 < gaussianCDF μ σ M :=
    hM₂ M (by linarith [le_max_right (-M₁) M₂, le_max_left (max (-M₁) M₂) 1])
  -- Eventually `P[X_k ≤ x₁] > F x₁ / 2`, `P[X_k ≤ x₂] < (1 + F x₂) / 2`,
  -- `P[Y_k ≤ -M] < F x₁ / 2`, `P[Y_k ≤ M] > (1 + F x₂) / 2`
  have hev1 := (hX.2 x₁ hc₁).eventually (eventually_gt_nhds (by linarith : F x₁ / 2 < F x₁))
  have hev2 := (hX.2 x₂ hc₂).eventually (eventually_lt_nhds (by linarith : F x₂ < (1 + F x₂) / 2))
  have hev3 := (hY.2 (-M) (hG_cont.continuousAt)).eventually (eventually_lt_nhds hGM_lo)
  have hev4 := (hY.2 M (hG_cont.continuousAt)).eventually (eventually_gt_nhds hGM_hi)
  rcases Filter.eventually_atTop.mp (hev1.and (hev2.and (hev3.and hev4))) with ⟨N₁, hN₁⟩
  -- For `k ≥ N₁`:
  -- `α_k * x₁ + β_k > -M` (otherwise `P[X_k ≤ x₁] = P[Y_k ≤ α_k x₁ + β_k] ≤ P[Y_k ≤ -M] < F x₁ / 2`, contradiction!)
  -- `α_k * x₂ + β_k < M` (otherwise `P[X_k ≤ x₂] = P[Y_k ≤ α_k x₂ + β_k] ≥ P[Y_k ≤ M] > (1 + F x₂) / 2`, contradiction!)
  have hbox : ∀ k ≥ N₁, -M < α k * x₁ + β k ∧ α k * x₂ + β k < M := by
    intro k hk
    rcases hN₁ k hk with ⟨h1, h2, h3, h4⟩
    have hprob_eq : ∀ x : ℝ, probUnif (fun ω => X k ω ≤ x) =
        probUnif (fun ω => Y k ω ≤ α k * x + β k) := by
      intro x; congr 1; ext ω; rw [hrel k ω]
      constructor
      · intro h; nlinarith [hα_pos k]
      · intro h; nlinarith [hα_pos k]
    constructor
    · by_contra hle
      push Not at hle
      have : probUnif (fun ω => X k ω ≤ x₁) ≤ probUnif (fun ω => Y k ω ≤ -M) := by
        rw [hprob_eq x₁]; exact probUnif_mono fun ω hω => hω.trans hle
      linarith
    · by_contra hge
      push Not at hge
      have : probUnif (fun ω => Y k ω ≤ M) ≤ probUnif (fun ω => X k ω ≤ x₂) := by
        rw [hprob_eq x₂]; exact probUnif_mono fun ω hω => hω.trans hge
      linarith
  -- From `-M < α_k x₁ + β_k` and `α_k x₂ + β_k < M`: `α_k (x₂ - x₁) < 2 M`, so `α_k ≤ 2 M / (x₂ - x₁)`!
  -- And `|β_k| ≤ M + (2 M / (x₂ - x₁)) * (|x₁| + |x₂|)`!
  let A_hi : ℝ := 2 * M / (x₂ - x₁)
  let B_hi : ℝ := M + A_hi * (|x₁| + |x₂|)
  have hα_bdd : ∀ k ≥ N₁, α k ∈ Set.Icc (0 : ℝ) A_hi := by
    intro k hk
    obtain ⟨hlo, hhi⟩ := hbox k hk
    refine ⟨(hα_pos k).le, ?_⟩
    dsimp [A_hi]; rw [le_div_iff₀ (by linarith)]; linarith
  have hβ_bdd : ∀ k ≥ N₁, β k ∈ Set.Icc (-B_hi) B_hi := by
    intro k hk
    obtain ⟨hlo, hhi⟩ := hbox k hk
    have hα_le : α k ≤ A_hi := (hα_bdd k hk).2
    have hα_nn : 0 ≤ α k := (hα_pos k).le
    have h1 : |α k * x₁| ≤ A_hi * |x₁| := by
      rw [abs_mul, abs_of_nonneg hα_nn]
      exact mul_le_mul_of_nonneg_right hα_le (abs_nonneg _)
    have h2 : |α k * x₂| ≤ A_hi * |x₂| := by
      rw [abs_mul, abs_of_nonneg hα_nn]
      exact mul_le_mul_of_nonneg_right hα_le (abs_nonneg _)
    rw [abs_le] at h1 h2
    constructor <;> dsimp [B_hi] <;> linarith [abs_nonneg x₁, abs_nonneg x₂]
  -- Extract a subsequence along which `α (ψ k) → α₀ ∈ [0, A_hi]` and `β (ψ k) → β₀ ∈ [-B_hi, B_hi]`
  obtain ⟨α₀, hα₀_mem, ψ₁, hψ₁, hα_lim⟩ :=
    isCompact_Icc.tendsto_subseq (x := fun k => α (k + N₁)) (fun k => hα_bdd (k + N₁) (by omega))
  obtain ⟨β₀, hβ₀_mem, ψ₂, hψ₂, hβ_lim⟩ :=
    isCompact_Icc.tendsto_subseq (x := fun k => β (ψ₁ k + N₁)) (fun k => hβ_bdd (ψ₁ k + N₁) (by omega))
  let ψ : ℕ → ℕ := fun k => ψ₁ (ψ₂ k) + N₁
  have hψ_strict : StrictMono ψ := (hψ₁.comp hψ₂).add_const N₁
  have hα_lim' : Tendsto (fun k => α (ψ k)) atTop (𝓝 α₀) := hα_lim.comp hψ₂.tendsto_atTop
  have hβ_lim' : Tendsto (fun k => β (ψ k)) atTop (𝓝 β₀) := hβ_lim
  -- Show `α₀ > 0` (otherwise `α₀ = 0`, so `Y (ψ k) → δ_{β₀}` which contradicts `G_{μ, σ}` being nondegenerate!)
  have hα₀_pos : 0 < α₀ := by
    by_contra hle
    have hα₀_zero : α₀ = 0 := le_antisymm (not_lt.mp hle) hα₀_mem.1
    rw [hα₀_zero] at hα_lim'
    -- Pick `y₁ = β₀ - 1 < β₀ < β₀ + 1 = y₂`. Then `G_{μ, σ} y₁ > 0` and `G_{μ, σ} y₂ < 1`?
    -- Better: `G_{μ, σ} y₁ > 0`, while for any `R > 0`, `α (ψ k) * (-R) + β (ψ k) → β₀ > y₁`,
    -- so `P[Y (ψ k) ≤ y₁] ≤ P[X (ψ k) ≤ -R] → F(-R) → 0`, forcing `G_{μ, σ}(y₁) = 0`!
    -- Contradiction since `gaussianCDF μ σ y₁ > 0` for ALL `y₁ : ℝ`!
    have hG_pos : 0 < gaussianCDF μ σ (β₀ - 1) := by
      unfold gaussianCDF
      have hnorm : 0 < 1 / (σ * Real.sqrt (2 * Real.pi)) := by
        have : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
        positivity
      apply mul_pos hnorm
      -- `∫ t in Iic (β₀ - 1), exp(...) ≥ ∫ t in Icc (β₀ - 2) (β₀ - 1), exp(...) > 0`
      have hint_all := integrable_gaussian_density μ hσ
      have hsub : ∫ t in Set.Icc (β₀ - 2) (β₀ - 1), Real.exp (-(t - μ) ^ 2 / (2 * σ ^ 2)) ≤
          ∫ t in Set.Iic (β₀ - 1), Real.exp (-(t - μ) ^ 2 / (2 * σ ^ 2)) :=
        setIntegral_mono_set hint_all.integrableOn
          (ae_restrict_of_forall_mem measurableSet_Iic fun t _ => (Real.exp_pos _).le)
          (Eventually.of_forall fun t ht => ht.2)
      -- Lower bound on `[β₀ - 2, β₀ - 1]`
      let m_val : ℝ := Real.exp (-((|β₀ - 2 - μ| + |β₀ - 1 - μ| + 1) ^ 2) / (2 * σ ^ 2))
      have hm_pos : 0 < m_val := Real.exp_pos _
      have hge_m : m_val ≤ ∫ t in Set.Icc (β₀ - 2) (β₀ - 1), Real.exp (-(t - μ) ^ 2 / (2 * σ ^ 2)) := by
        have hconst : ∫ _t in Set.Icc (β₀ - 2) (β₀ - 1), m_val = m_val := by
          rw [setIntegral_const]; simp [Measure.real, Real.volume_Icc]; ring
        rw [← hconst]
        apply setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
          hint_all.integrableOn measurableSet_Icc
        intro t ht
        apply Real.exp_le_exp.mpr
        have habs : |t - μ| ≤ |β₀ - 2 - μ| + |β₀ - 1 - μ| + 1 := by
          rw [abs_le]; constructor <;> linarith [ht.1, ht.2, le_abs_self (β₀ - 2 - μ), neg_le_abs (β₀ - 2 - μ),
            le_abs_self (β₀ - 1 - μ), neg_le_abs (β₀ - 1 - μ)]
        have hsq : (t - μ) ^ 2 ≤ (|β₀ - 2 - μ| + |β₀ - 1 - μ| + 1) ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg _) habs 2
          rwa [sq_abs] at this
        have hden : 0 < 2 * σ ^ 2 := by positivity
        rw [div_le_div_iff_of_pos_right hden]
        linarith
      linarith
    -- On the other hand, pick continuity point `r` of `F` with `F r < G(β₀ - 1) / 2`
    obtain ⟨R, hR⟩ := Filter.eventually_atBot.mp
      (hX.1.tendsto_bot.eventually (eventually_lt_nhds (by positivity : 0 < gaussianCDF μ σ (β₀ - 1) / 2)))
    -- Pick a continuity point `r ≤ R` of `F`
    have hex_r : ∃ r ≤ R, ContinuousAt F r := by
      obtain ⟨r, hr_mem, hrc⟩ := exists_continuousAt_Ioo hX.1.mono (by linarith : R - 1 < R)
      exact ⟨r, hr_mem.2.le, hrc⟩
    rcases hex_r with ⟨r, hrR, hrc⟩
    have hFr : F r < gaussianCDF μ σ (β₀ - 1) / 2 := hR r hrR
    -- Eventually `α (ψ k) * r + β (ψ k) > β₀ - 1`, so `P[Y (ψ k) ≤ β₀ - 1] ≤ P[X (ψ k) ≤ r]`
    have haff_lim : Tendsto (fun k => α (ψ k) * r + β (ψ k)) atTop (𝓝 (0 * r + β₀)) :=
      (hα_lim'.mul_const r).add hβ_lim'
    rw [zero_mul, zero_add] at haff_lim
    have hev_aff := haff_lim.eventually (eventually_gt_nhds (by linarith : β₀ - 1 < β₀))
    have hle_lim : gaussianCDF μ σ (β₀ - 1) ≤ F r := by
      apply le_of_tendsto_of_tendsto ((hY.2 (β₀ - 1) hG_cont.continuousAt).comp hψ_strict.tendsto_atTop)
        ((hX.2 r hrc).comp hψ_strict.tendsto_atTop)
      filter_upwards [hev_aff] with k hk
      apply probUnif_mono
      intro ω hω
      rw [hrel (ψ k) ω] at hω
      have : α (ψ k) * X (ψ k) ω < α (ψ k) * r := by linarith
      exact (lt_of_mul_lt_mul_left this (hα_pos (ψ k)).le).le
    linarith
  -- Step 2: For every continuity point `y` of `F`, `F y = gaussianCDF μ σ (α₀ * y + β₀)`
  have hagree_cont : ∀ y : ℝ, ContinuousAt F y → F y = gaussianCDF μ σ (α₀ * y + β₀) := by
    intro y hy
    -- For any `ε > 0`, eventually `α₀ * y + β₀ - ε < α (ψ k) * y + β (ψ k) < α₀ * y + β₀ + ε`
    have haff : Tendsto (fun k => α (ψ k) * y + β (ψ k)) atTop (𝓝 (α₀ * y + β₀)) :=
      (hα_lim'.mul_const y).add hβ_lim'
    have hle : ∀ ε > 0, F y ≤ gaussianCDF μ σ (α₀ * y + β₀ + ε) := by
      intro ε hε
      apply le_of_tendsto_of_tendsto ((hX.2 y hy).comp hψ_strict.tendsto_atTop)
        ((hY.2 (α₀ * y + β₀ + ε) hG_cont.continuousAt).comp hψ_strict.tendsto_atTop)
      filter_upwards [haff.eventually (eventually_lt_nhds (by linarith : α₀ * y + β₀ < α₀ * y + β₀ + ε))] with k hk
      apply probUnif_mono
      intro ω hω
      rw [hrel (ψ k) ω]
      have : α (ψ k) * X (ψ k) ω ≤ α (ψ k) * y := mul_le_mul_of_nonneg_left hω (hα_pos (ψ k)).le
      linarith
    have hge : ∀ ε > 0, gaussianCDF μ σ (α₀ * y + β₀ - ε) ≤ F y := by
      intro ε hε
      apply le_of_tendsto_of_tendsto ((hY.2 (α₀ * y + β₀ - ε) hG_cont.continuousAt).comp hψ_strict.tendsto_atTop)
        ((hX.2 y hy).comp hψ_strict.tendsto_atTop)
      filter_upwards [haff.eventually (eventually_gt_nhds (by linarith : α₀ * y + β₀ - ε < α₀ * y + β₀))] with k hk
      apply probUnif_mono
      intro ω hω
      rw [hrel (ψ k) ω] at hω
      have : α (ψ k) * X (ψ k) ω ≤ α (ψ k) * y := by linarith
      exact le_of_mul_le_mul_left this (hα_pos (ψ k))
    have h1 : F y ≤ gaussianCDF μ σ (α₀ * y + β₀) := by
      have hlim : Tendsto (fun n : ℕ => gaussianCDF μ σ (α₀ * y + β₀ + 1 / ((n : ℝ) + 1)))
          atTop (𝓝 (gaussianCDF μ σ (α₀ * y + β₀))) := by
        have harg : Tendsto (fun n : ℕ => α₀ * y + β₀ + 1 / ((n : ℝ) + 1)) atTop (𝓝 (α₀ * y + β₀ + 0)) :=
          tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        rw [add_zero] at harg
        exact (hG_cont.tendsto _).comp harg
      exact ge_of_tendsto hlim (Eventually.of_forall fun n => hle _ (by positivity))
    have h2 : gaussianCDF μ σ (α₀ * y + β₀) ≤ F y := by
      have hlim : Tendsto (fun n : ℕ => gaussianCDF μ σ (α₀ * y + β₀ - 1 / ((n : ℝ) + 1)))
          atTop (𝓝 (gaussianCDF μ σ (α₀ * y + β₀))) := by
        have harg : Tendsto (fun n : ℕ => α₀ * y + β₀ - 1 / ((n : ℝ) + 1)) atTop (𝓝 (α₀ * y + β₀ - 0)) :=
          tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        rw [sub_zero] at harg
        exact (hG_cont.tendsto _).comp harg
      exact le_of_tendsto hlim (Eventually.of_forall fun n => hge _ (by positivity))
    exact le_antisymm h1 h2
  -- Step 3: Extend from continuity points to ALL `y : ℝ` by right-continuity of `F` and continuity of `G`
  refine ⟨(μ - β₀) / α₀, σ / α₀, div_pos hσ hα₀_pos, fun y => ?_⟩
  rw [← gaussianCDF_affine hσ hα₀_pos y]
  -- Pick a sequence of continuity points `y_n ↓ y` (with `y_n ∈ (y, y + 1/(n+1))`)
  have hex_seq : ∀ n : ℕ, ∃ z ∈ Set.Ioo y (y + 1 / ((n : ℝ) + 1)), ContinuousAt F z := fun n =>
    exists_continuousAt_Ioo hX.1.mono (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
  choose z hz_mem hz_cont using hex_seq
  have hz_tendsto : Tendsto z atTop (𝓝[≥] y) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n => (hz_mem n).1.le)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) ε hε
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1
    rw [Real.dist_eq, abs_of_pos (by linarith [(hz_mem n).1])]
    linarith [(hz_mem n).2]
  have hF_lim : Tendsto (fun n => F (z n)) atTop (𝓝 (F y)) := (hX.1.right_cont y).tendsto.comp hz_tendsto
  have hG_lim : Tendsto (fun n => gaussianCDF μ σ (α₀ * z n + β₀)) atTop (𝓝 (gaussianCDF μ σ (α₀ * y + β₀))) := by
    have hz' : Tendsto z atTop (𝓝 y) := hz_tendsto.mono_right nhdsWithin_le_nhds
    exact (hG_cont.tendsto _).comp ((hz'.const_mul α₀).add_const β₀)
  have hG_lim' : Tendsto (fun n => F (z n)) atTop (𝓝 (gaussianCDF μ σ (α₀ * y + β₀))) :=
    hG_lim.congr fun n => (hagree_cont (z n) (hz_cont n)).symm
  exact tendsto_nhds_unique hF_lim hG_lim'

/-- **Theorem 4.1**: Let `a_L` and `b_L > 0` be arbitrary sequences of real numbers.
In `d = 2` under Assumptions 1.1 and 1.2 (`ν < 2`), no subsequence of
`(p_c^{(L)} - a_L) / b_L` converges in distribution to a nondegenerate normal random variable. -/
theorem theorem_4_1 (M : TwoDScalingModel) (hν2 : M.ν_minus < 2)
    (a b : ℕ → ℝ) (hb : ∀ L, 0 < b L)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (F : ℝ → ℝ)
    (hconv : ConvergesInDist (fun k ω => (pcL (M.Γ (φ k)) ω - a (φ k)) / b (φ k)) F) :
    ¬ IsNonDegenerateGaussianCDF F := by
  rintro ⟨μ, σ, hσ, hF_eq⟩
  -- Extract a further subsequence `φ ∘ χ` along which `η_{φ (χ k)}` converges in distribution to `G`
  obtain ⟨χ, hχ, G, hG_conv⟩ := etaL_subseq_convergent M φ hφ
  have hG_nd : ¬ IsDegenerateCDF G := proposition_4_2 M (φ ∘ χ) (hφ.comp hχ) G hG_conv
  -- Drop finitely many terms so `φ (χ (k + 1)) ≥ 1` and `δ_0(φ (χ (k + 1))) > 0`
  let ψ : ℕ → ℕ := fun k => φ (χ (k + 1))
  have hψ_strict : StrictMono ψ := (hφ.comp hχ).comp (strictMono_nat_of_lt_succ fun k => by omega)
  have hψ_ge1 : ∀ k, 1 ≤ ψ k := fun k => by
    have : 1 ≤ k + 1 := by omega
    exact this.trans ((hφ.comp hχ).id_le (k + 1))
  have hG_conv' : ConvergesInDist
      (fun k => etaL M.toPercolationFamily (fun l => delta0 M.L0_fn M.pc l) (ψ k)) G :=
    ⟨hG_conv.1, fun y hy => (hG_conv.2 y hy).comp (tendsto_add_atTop_nat 1)⟩
  have hY_conv' : ConvergesInDist
      (fun k ω => (pcL (M.Γ (ψ k)) ω - a (ψ k)) / b (ψ k)) (gaussianCDF μ σ) := by
    have hEq : F = gaussianCDF μ σ := funext hF_eq
    rw [hEq] at hconv
    exact ⟨hconv.1, fun y hy => (hconv.2 y hy).comp (hχ.tendsto_atTop.comp (tendsto_add_atTop_nat 1))⟩
  -- Affine relation Eq. (4.10)
  let α : ℕ → ℝ := fun k => delta0 M.L0_fn M.pc (ψ k) / b (ψ k)
  let β : ℕ → ℝ := fun k => (M.pc - a (ψ k)) / b (ψ k)
  have hα_pos : ∀ k, 0 < α k := by
    intro k
    have hδ0_pos : 0 < delta0 M.L0_fn M.pc (ψ k) := by
      unfold delta0
      linarith [(M.delta_minus_pos (ψ k) (hψ_ge1 k)).1, (M.delta_plus_pos (ψ k) (hψ_ge1 k)).1]
    exact div_pos hδ0_pos (hb (ψ k))
  have hrel : ∀ k ω, (pcL (M.Γ (ψ k)) ω - a (ψ k)) / b (ψ k) =
      α k * etaL M.toPercolationFamily (fun l => delta0 M.L0_fn M.pc l) (ψ k) ω + β k := by
    intro k ω
    have hδ0_pos : 0 < delta0 M.L0_fn M.pc (ψ k) := by
      unfold delta0
      linarith [(M.delta_minus_pos (ψ k) (hψ_ge1 k)).1, (M.delta_plus_pos (ψ k) (hψ_ge1 k)).1]
    dsimp [α, β, etaL]
    field_simp [hδ0_pos.ne', (hb (ψ k)).ne']
    ring
  have hG_gauss : IsNonDegenerateGaussianCDF G :=
    convergence_of_types_gaussian _ _ α β hα_pos hrel hG_conv' hG_nd hσ hY_conv'
  exact proposition_4_3 M hν2 ψ hψ_strict G hG_conv' hG_gauss

/-- Positive variance for large `L`: for all sufficiently large `L`, `0 < stdUnif (pcL (M.Γ L))`. -/
lemma stdUnif_pcL_pos_eventually (M : TwoDScalingModel) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, 0 < stdUnif (pcL (M.Γ L)) := by
  have harris : (2 : ℝ) / (M.d : ℝ) < M.ν_minus := by
    rw [M.d_eq_two]; norm_num; exact M.ν_gt_one
  obtain ⟨c₁, hc₁, L₁, hI1⟩ := proposition_3_1_I1 M.toScalingPercolationModel harris
  rcases M.delta_equiv with ⟨_, _, A_eq, hA_eq, L_eq, hL_eq⟩
  have hscale_m := harris_scaling_minus M.toScalingPercolationModel harris
  have hscale_p : Tendsto (fun L : ℕ => (L : ℝ) ^ M.d * (deltaPlus M.L0_fn M.pc L) ^ 2) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hscale_m.const_mul_atTop (by positivity : 0 < 1 / A_eq ^ 2))
    filter_upwards [eventually_ge_atTop (max L_eq 1)] with L hL
    have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
    have hLeq := (hL_eq L ((le_max_left _ _).trans hL)).2
    have hdm_pos := (M.delta_minus_pos L hL1).1
    have hdp_pos := (M.delta_plus_pos L hL1).1
    have hsq : (deltaMinus M.L0_fn M.pc L) ^ 2 / A_eq ^ 2 ≤ (deltaPlus M.L0_fn M.pc L) ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hA_eq)]; nlinarith
    calc 1 / A_eq ^ 2 * ((L : ℝ) ^ M.d * (deltaMinus M.L0_fn M.pc L) ^ 2)
        = (L : ℝ) ^ M.d * ((deltaMinus M.L0_fn M.pc L) ^ 2 / A_eq ^ 2) := by ring
      _ ≤ (L : ℝ) ^ M.d * (deltaPlus M.L0_fn M.pc L) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
  obtain ⟨c₂, hc₂, L₂, hI2⟩ := proposition_3_1_I2 M.toScalingPercolationModel hscale_p
  refine ⟨max (max L₁ L₂) 1, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have h1 := hI1 L ((le_max_left _ _).trans ((le_max_left _ _).trans hL))
  have h2 := hI2 L ((le_max_right _ _).trans ((le_max_left _ _).trans hL))
  have hI1_pos : 0 < expUnif (fun ω => (max 0 (M.pc - pcL (M.Γ L) ω)) ^ 2) :=
    lt_of_lt_of_le (mul_pos hc₁ (sq_pos_of_pos (M.delta_minus_pos L hL1).1)) h1
  have hI2_pos : 0 < expUnif (fun ω => (max 0 (pcL (M.Γ L) ω - M.pc)) ^ 2) :=
    lt_of_lt_of_le (mul_pos hc₂ (sq_pos_of_pos (M.delta_plus_pos L hL1).1)) h2
  -- Therefore `∃ ω₁, pcL ω₁ < pc` and `∃ ω₂, pc < pcL ω₂`, so `pcL` is non-constant, hence `varUnif > 0`!
  unfold stdUnif
  apply Real.sqrt_pos.mpr
  unfold varUnif expUnif
  have hden_pos : (0 : ℝ) < ((Fintype.card (Equiv.Perm (Fin (M.n L))) : ℕ) : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact_mod_cast Nat.factorial_pos (M.n L)
  apply div_pos _ hden_pos
  -- If `∑ (X ω - μ)^2 ≤ 0`, then every `X ω = μ`, impossible since `∃ ω₁ < pc < ω₂`
  by_contra hle
  push Not at hle
  have hall_zero : ∀ ω : Equiv.Perm (Fin (M.n L)), pcL (M.Γ L) ω = expUnif (pcL (M.Γ L)) := by
    intro ω
    have hnn : ∀ ω' ∈ (Finset.univ : Finset (Equiv.Perm (Fin (M.n L)))),
        0 ≤ (pcL (M.Γ L) ω' - expUnif (pcL (M.Γ L))) ^ 2 := fun _ _ => sq_nonneg _
    have hsum0 : ∑ ω' : Equiv.Perm (Fin (M.n L)), (pcL (M.Γ L) ω' - expUnif (pcL (M.Γ L))) ^ 2 = 0 :=
      le_antisymm hle (Finset.sum_nonneg hnn)
    have hsq0 : (pcL (M.Γ L) ω - expUnif (pcL (M.Γ L))) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 ω (Finset.mem_univ ω)
    linarith [sq_eq_zero_iff.mp hsq0]
  rcases le_or_gt (expUnif (pcL (M.Γ L))) M.pc with hμ | hμ
  · have hzero : expUnif (fun ω => (max 0 (pcL (M.Γ L) ω - M.pc)) ^ 2) = 0 := by
      unfold expUnif
      rw [Finset.sum_eq_zero (fun ω _ => by rw [hall_zero ω, max_eq_left (by linarith), zero_pow (by norm_num)]),
          zero_div]
    linarith
  · have hzero : expUnif (fun ω => (max 0 (M.pc - pcL (M.Γ L) ω)) ^ 2) = 0 := by
      unfold expUnif
      rw [Finset.sum_eq_zero (fun ω _ => by rw [hall_zero ω, max_eq_left (by linarith), zero_pow (by norm_num)]),
          zero_div]
    linarith

/-- **Theorem 1.8**: Under Assumptions 1.1 and 1.2 (`ν < 2`), in `d = 2`, the sequence
`(p_c^{(L)} - E[p_c^{(L)}]) / σ_L` does not converge in distribution to a nondegenerate
Gaussian variable (nor does it have a subsequence convergent in distribution to such a variable). -/
theorem theorem_1_8 (M : TwoDScalingModel) (hν2 : M.ν_minus < 2)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (F : ℝ → ℝ)
    (hconv : ConvergesInDist
      (fun k ω => (pcL (M.Γ (φ k)) ω - expUnif (pcL (M.Γ (φ k)))) / stdUnif (pcL (M.Γ (φ k)))) F) :
    ¬ IsNonDegenerateGaussianCDF F := by
  obtain ⟨L₀, hσ_pos⟩ := stdUnif_pcL_pos_eventually M
  -- Define `b L = if L ≥ L₀ then stdUnif (pcL (M.Γ L)) else 1 > 0`
  let b : ℕ → ℝ := fun L => if L₀ ≤ L then stdUnif (pcL (M.Γ L)) else 1
  have hb_pos : ∀ L, 0 < b L := fun L => by
    dsimp [b]; split_ifs with hL; exact hσ_pos L hL; exact one_pos
  -- Shift `φ` by `L₀` so `φ (k + L₀) ≥ L₀`
  let φ' : ℕ → ℕ := fun k => φ (k + L₀)
  have hφ' : StrictMono φ' := hφ.comp (strictMono_nat_of_lt_succ fun k => by omega)
  have hconv' : ConvergesInDist
      (fun k ω => (pcL (M.Γ (φ' k)) ω - expUnif (pcL (M.Γ (φ' k)))) / b (φ' k)) F := by
    refine ⟨hconv.1, fun y hy => ?_⟩
    have hlim := (hconv.2 y hy).comp (tendsto_add_atTop_nat L₀)
    refine hlim.congr fun k => ?_
    have hkL : L₀ ≤ φ' k := (Nat.le_add_left L₀ k).trans (hφ.id_le (k + L₀))
    dsimp only [Function.comp_apply, φ']
    have hb_eq : b (φ (k + L₀)) = stdUnif (pcL (M.Γ (φ (k + L₀)))) := by
      have hkL' : L₀ ≤ φ (k + L₀) := hkL
      dsimp [b]; simp only [hkL', ↓reduceIte]
    rw [hb_eq]
  exact theorem_4_1 M hν2 (fun L => expUnif (pcL (M.Γ L))) b hb_pos φ' hφ' F hconv'

end PercolationThreshold
