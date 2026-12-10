module

public import SquareSite.Core.Model
import SquareSite.Core.Base
import SquareSite.Core.Bernoulli
import SquareSite.Core.ClusterTail
import SquareSite.Core.FiniteClusters
import SquareSite.Duality.Probability
import SquareSite.Duality.SubcriticalCrossing
import SquareSite.Upper.Susceptibility
import SquareSite.Upper.TwoStepCert
import SquareSite.Upper.TwoStepBridge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

/-! ### Purely analytical 2-step Fresh-A-Site exploration upper bound: `p_c(S) ≤ 6198/10000 = 0.6198`

Proves `criticalProbability ≤ 6198 / 10000` using:
1. The checkerboard–matching isomorphism `ψ(i, j) = (i - j, i + j)` embedding `S*` onto `B`.
2. The Fresh-A-Site Lemma (`freshA_disjoint`) and 5-Site Containment Lemma (`freshF_subset_S5`).
3. 1-step stochastic domination on all proper subsets `F ⊊ S₅` (via the 3 symmetry classes of
   4-element subsets, all valid down to the golden ratio `0.618034`).
4. 4-way 2-step Fresh-A-Site exploration on full `F = S₅`, mutually exclusively expanding
   `{o₁, o₃, d₀, d₄}` with dead-end collapse on `N₂(v) = ∅` (certified in `TwoStepCert` +
   `TwoStepBridge` at `u₀ = 6198 / 10000 = 0.6198`).
5. Finite-box exploration induction (`starReachProb_le_siteReachProb`) and planar duality
   contradiction (`crossProb_add_starCrossProb`, `crossProb_tendsto_zero`, `subcritical_scaled_tail`). -/


open MeasureTheory Filter Topology Set
open scoped BigOperators unitInterval

namespace SquareSite.Upper.FreshAExploration

open SquareSite.Comparison SquareSite.Duality SquareSite.Upper.TwoStepCert SquareSite.Upper.TwoStepBridge

/-! ### Part 1: `maskMean` utilities and `Fin k` bitmask bridges -/

theorem maskMean_union {d₁ d₂ : Finset Site} (hd : Disjoint d₁ d₂) (p : ℝ)
    (f : Finset Site → ℝ) :
    maskMean (d₁ ∪ d₂) p f =
      maskMean d₁ p (fun a₁ ↦ maskMean d₂ p (fun a₂ ↦ f (a₁ ∪ a₂))) := by
  induction d₁ using Finset.induction_on generalizing f with
  | empty => simp
  | @insert x s hx ih =>
    have hxs : x ∉ s ∪ d₂ := by
      simp [Finset.mem_union, hx, Finset.disjoint_left.mp hd (Finset.mem_insert_self x s)]
    have hd' : Disjoint s d₂ :=
      Finset.disjoint_left.mpr fun z hz ↦ Finset.disjoint_left.mp hd (Finset.mem_insert_of_mem hz)
    rw [Finset.insert_union, maskMean_insert hxs, maskMean_insert hx, ih hd', ih hd']
    congr 1; congr 1
    apply maskMean_congr; intro a₁ _
    apply maskMean_congr; intro a₂ _
    rw [Finset.insert_union]

theorem maskMean_sub_embed {F S : Finset Site} (hFS : F ⊆ S) (p : ℝ) (f : Finset Site → ℝ) :
    maskMean F p f = maskMean S p (fun aS ↦ f (aS ∩ F)) := by
  have hsp : S = F ∪ (S \ F) := (Finset.union_sdiff_of_subset hFS).symm
  have hdj : Disjoint F (S \ F) := Finset.disjoint_sdiff
  conv_rhs => rw [hsp, maskMean_union hdj]
  apply maskMean_congr; intro aF haF
  have hc : ∀ aR ⊆ S \ F, f ((aF ∪ aR) ∩ F) = f aF := by
    intro aR haR
    congr 1; ext z; simp only [Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨h, hz⟩ ↦ h.elim id (fun hR ↦ absurd hz (Finset.mem_sdiff.mp (haR hR)).2),
           fun hz ↦ ⟨Or.inl hz, haF hz⟩⟩
  rw [maskMean_congr hc, maskMean_const]

theorem maskMean_mono_param (d : Finset Site) {q p : ℝ} (hq0 : 0 ≤ q) (hqp : q ≤ p) (hp1 : p ≤ 1)
    {f : Finset Site → ℝ} (hf : ∀ a b, a ⊆ b → b ⊆ d → f a ≤ f b) :
    maskMean d q f ≤ maskMean d p f := by
  induction d using Finset.induction_on generalizing f with
  | empty => simp
  | @insert x s hx ih =>
    rw [maskMean_insert hx, maskMean_insert hx]
    have hle1 : maskMean s q (fun a ↦ f a) ≤ maskMean s p (fun a ↦ f a) :=
      ih fun a b hab hb ↦ hf a b hab (hb.trans (Finset.subset_insert x s))
    have hle2 : maskMean s q (fun a ↦ f (insert x a)) ≤ maskMean s p (fun a ↦ f (insert x a)) :=
      ih fun a b hab hb ↦ hf (insert x a) (insert x b) (Finset.insert_subset_insert x hab)
        (Finset.insert_subset_insert x hb)
    have hstep : maskMean s p (fun a ↦ f a) ≤ maskMean s p (fun a ↦ f (insert x a)) := by
      let pI : unitInterval := ⟨p, hq0.trans hqp, hp1⟩
      exact maskMean_mono s pI fun a ha ↦
        hf a (insert x a) (Finset.subset_insert x a) (Finset.insert_subset_insert x ha)
    have h1q : 0 ≤ 1 - q := by linarith
    have hq_nn : 0 ≤ q := hq0
    nlinarith

theorem maskMean_image_inj {d : Finset Site} {φ : Site → Site} (hφ : Function.Injective φ)
    (p : ℝ) (f : Finset Site → ℝ) :
    maskMean (d.image φ) p f = maskMean d p (fun a ↦ f (a.image φ)) := by
  induction d using Finset.induction_on generalizing f with
  | empty => simp
  | @insert x s hx ih =>
    have hx' : φ x ∉ s.image φ := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro y hy h; exact hx (hφ h ▸ hy)
    rw [Finset.image_insert, maskMean_insert hx', maskMean_insert hx, ih]
    congr 1; congr 1
    rw [ih]
    apply maskMean_congr; intro a _
    rw [Finset.image_insert]

/-- Bit `j` of bitmask `m : Fin (2 ^ k)`. -/
def bitK {k : ℕ} (m : Fin (2 ^ k)) (j : Fin k) : Bool :=
  (m.1 >>> j.1) &&& 1 == 1

/-- Decode bitmask `m : Fin (2 ^ k)` to a subset of `Finset.univ.image s`. -/
def decodeK {k : ℕ} (s : Fin k → Site) (m : Fin (2 ^ k)) : Finset Site :=
  (Finset.univ.filter (fun j : Fin k ↦ bitK m j = true)).image s

private theorem sum_pow2_lt (n : ℕ) : (∑ i ∈ Finset.range n, 2 ^ i) < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

/-- Encode a subset `a` to a bitmask in `Fin (2 ^ k)` via `s : Fin k → Site`. -/
def encodeK {k : ℕ} (s : Fin k → Site) (a : Finset Site) : Fin (2 ^ k) :=
  ⟨∑ j : Fin k, if s j ∈ a then 2 ^ j.1 else 0, by
    calc ∑ j : Fin k, (if s j ∈ a then 2 ^ j.1 else 0)
        ≤ ∑ j : Fin k, 2 ^ j.1 := Finset.sum_le_sum fun j _ ↦ by split_ifs; exact le_rfl; exact Nat.zero_le _
      _ = ∑ j ∈ Finset.range k, 2 ^ j := Fin.sum_univ_eq_sum_range (fun j ↦ 2 ^ j) k
      _ < 2 ^ k := sum_pow2_lt k⟩

private theorem bitK_encodeK_aux (k : ℕ) (P : Fin k → Bool) (j : Fin k) :
    ((∑ i : Fin k, if P i = true then 2 ^ i.1 else 0) >>> j.1) &&& 1 =
      if P j = true then 1 else 0 := by
  have h1 : ∀ n : ℕ, ∀ f : ℕ → Bool, ∀ t < n,
      ((∑ i ∈ Finset.range n, if f i = true then 2 ^ i else 0) / 2 ^ t) % 2 =
        if f t = true then 1 else 0 := by
    intro n; induction n with
    | zero => intro _ _ ht; omega
    | succ n ih =>
      intro f t ht
      rw [Finset.sum_range_succ]
      by_cases htn : t < n
      · have hdiv : (if f n = true then 2 ^ n else 0) = 2 ^ t * (2 * (if f n = true then 2 ^ (n - t - 1) else 0)) := by
          split_ifs
          · rw [← mul_assoc, ← pow_succ, ← pow_add]; congr 1; omega
          · simp
        rw [hdiv, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
        exact ih f t htn
      · have hteq : t = n := by omega
        subst hteq
        have hlt : (∑ i ∈ Finset.range t, if f i = true then 2 ^ i else 0) < 2 ^ t :=
          lt_of_le_of_lt (Finset.sum_le_sum fun i _ ↦ by split_ifs; exact le_rfl; exact Nat.zero_le _)
            (sum_pow2_lt t)
        rw [Nat.add_div_of_dvd_left (by split_ifs <;> simp), Nat.div_eq_of_lt hlt, zero_add]
        split_ifs
        · rw [Nat.div_self (by positivity)]
        · simp
  have hsum : (∑ i : Fin k, if P i = true then 2 ^ i.1 else 0) =
      ∑ i ∈ Finset.range k, if (if h : i < k then P ⟨i, h⟩ else false) = true then 2 ^ i else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ if (if h : i < k then P ⟨i, h⟩ else false) = true then 2 ^ i else 0) k]
    apply Finset.sum_congr rfl; intro i _; simp [i.2]
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, hsum]
  simpa [j.2] using h1 k (fun i ↦ if h : i < k then P ⟨i, h⟩ else false) j.1 j.2

theorem bitK_encodeK {k : ℕ} (s : Fin k → Site) (a : Finset Site) (j : Fin k) :
    bitK (encodeK s a) j = decide (s j ∈ a) := by
  unfold bitK encodeK
  have h := bitK_encodeK_aux k (fun i ↦ decide (s i ∈ a)) j
  simp only [decide_eq_true_eq] at h
  rw [h]
  by_cases hj : s j ∈ a <;> simp [hj]

theorem decodeK_encodeK {k : ℕ} {s : Fin k → Site} {a : Finset Site}
    (ha : a ⊆ Finset.univ.image s) : decodeK s (encodeK s a) = a := by
  ext z; simp only [decodeK, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    bitK_encodeK, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact hj
  · intro hz; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (ha hz); exact ⟨j, hz, rfl⟩

theorem encodeK_decodeK {k : ℕ} {s : Fin k → Site} (hs : Function.Injective s)
    (m : Fin (2 ^ k)) : encodeK s (decodeK s m) = m := by
  have hsum : ∀ n : ℕ, ∀ x < 2 ^ n,
      (∑ i ∈ Finset.range n, if (x / 2 ^ i) % 2 = 1 then 2 ^ i else 0) = x := by
    intro n; induction n with
    | zero => intro x hx; simp at hx ⊢; omega
    | succ n ih =>
      intro x hx
      rw [Finset.sum_range_succ]
      have hx1 : x % 2 ^ n < 2 ^ n := Nat.mod_lt x (by positivity)
      have hdiv : ∀ i ∈ Finset.range n, (x / 2 ^ i) % 2 = ((x % 2 ^ n) / 2 ^ i) % 2 := by
        intro i hi
        rw [Finset.mem_range] at hi
        have hdecomp : x = x % 2 ^ n + 2 ^ n * (x / 2 ^ n) := (Nat.mod_add_div x (2 ^ n)).symm
        have hpow : 2 ^ n = 2 ^ i * (2 * 2 ^ (n - i - 1)) := by
          rw [← mul_assoc, ← pow_succ, ← pow_add]; congr 1; omega
        have h1 : x / 2 ^ i = x % 2 ^ n / 2 ^ i + 2 * (2 ^ (n - i - 1) * (x / 2 ^ n)) := by
          have h2 : x = x % 2 ^ n + 2 ^ i * (2 * (2 ^ (n - i - 1) * (x / 2 ^ n))) := by
            calc x = x % 2 ^ n + 2 ^ n * (x / 2 ^ n) := hdecomp
              _ = x % 2 ^ n + (2 ^ i * (2 * 2 ^ (n - i - 1))) * (x / 2 ^ n) := by rw [hpow]
              _ = x % 2 ^ n + 2 ^ i * (2 * (2 ^ (n - i - 1) * (x / 2 ^ n))) := by ring
          conv_lhs => rw [h2]
          rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
        rw [h1, Nat.add_mul_mod_self_left]
      have heq : (∑ i ∈ Finset.range n, if (x / 2 ^ i) % 2 = 1 then 2 ^ i else 0) =
          ∑ i ∈ Finset.range n, if ((x % 2 ^ n) / 2 ^ i) % 2 = 1 then 2 ^ i else 0 := by
        apply Finset.sum_congr rfl; intro i hi; rw [hdiv i hi]
      rw [heq, ih (x % 2 ^ n) hx1]
      have htop_lt : x / 2 ^ n < 2 := by
        have hlt2 : x < 2 ^ n * 2 := by rw [← pow_succ]; exact hx
        exact Nat.div_lt_of_lt_mul (by linarith)
      have htop : x / 2 ^ n = 0 ∨ x / 2 ^ n = 1 := by
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ htop_lt) with h1 | h0
        · exact Or.inr h1
        · exact Or.inl (Nat.lt_one_iff.mp h0)
      rcases htop with h0 | h1
      · have hlt : x < 2 ^ n := (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos n)).mp h0
        simp [h0, Nat.mod_eq_of_lt hlt]
      · have hmod : x % 2 ^ n + 2 ^ n = x := by
          have := Nat.mod_add_div x (2 ^ n); rw [h1, mul_one] at this; exact this
        simp [h1, hmod]
  apply Fin.ext
  change (∑ j : Fin k, if s j ∈ decodeK s m then 2 ^ j.1 else 0) = m.1
  have hmem : ∀ j : Fin k, s j ∈ decodeK s m ↔ (m.1 / 2 ^ j.1) % 2 = 1 := by
    intro j
    simp only [decodeK, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      hs.eq_iff, exists_eq_right, bitK, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, beq_iff_eq]
  simp_rw [hmem]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if (m.1 / 2 ^ i) % 2 = 1 then 2 ^ i else 0) k]
  exact hsum k m.1 m.2

theorem pop5_eq_pop6 {n : ℕ} (hn : n < 32) : pop5 n = pop6 n := by
  unfold pop6
  have : n >>> 5 = 0 := by rw [Nat.shiftRight_eq_div_pow]; omega
  simp [this]

theorem card_decodeK {k : ℕ} {s : Fin k → Site} (hs : Function.Injective s)
    (hk : k ≤ 6) (m : Fin (2 ^ k)) : (decodeK s m).card = pop6 m.1 := by
  unfold decodeK
  rw [Finset.card_image_of_injective _ hs]
  revert m
  interval_cases k <;> decide

theorem decodeK_subset_iff {k : ℕ} {s : Fin k → Site} (hs : Function.Injective s)
    (m₁ m₂ : Fin (2 ^ k)) : decodeK s m₁ ⊆ decodeK s m₂ ↔ bitSub m₁ m₂ = true := by
  have hbit : ∀ j : Fin k, bitK m₁ j = true → bitK m₂ j = true ↔
      (m₁.1 / 2 ^ j.1) % 2 = 1 → (m₂.1 / 2 ^ j.1) % 2 = 1 := by
    intro j; simp [bitK, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  constructor
  · intro hsub
    have hall : ∀ j : Fin k, bitK m₁ j = true → bitK m₂ j = true := by
      intro j hj
      have := hsub (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩)
      obtain ⟨j', hj', heq⟩ := Finset.mem_image.mp this
      rw [← hs heq]; exact (Finset.mem_filter.mp hj').2
    unfold bitSub
    rw [beq_iff_eq]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    by_cases hi : i < k
    · have h1 := hall ⟨i, hi⟩
      simp only [bitK, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, beq_iff_eq] at h1
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      by_cases h1i : m₁.1 / 2 ^ i % 2 = 1
      · simp [h1i, h1 h1i]
      · simp [h1i]
    · have hm1 : m₁.1 < 2 ^ i := lt_of_lt_of_le m₁.2 (Nat.pow_le_pow_right (by norm_num) (by omega))
      simp [Nat.testBit_lt_two_pow hm1]
  · intro hle z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    have hj1 : bitK m₁ j = true := (Finset.mem_filter.mp hj).2
    refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    unfold bitSub at hle; rw [beq_iff_eq] at hle
    have htb := congrArg (fun n ↦ Nat.testBit n j.1) hle
    rw [Nat.testBit_and] at htb
    simp only [bitK, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, beq_iff_eq] at hj1 ⊢
    have h1 : m₁.1.testBit j.1 = true := by rw [Nat.testBit_eq_decide_div_mod_eq]; simp [hj1]
    rw [h1, Bool.true_and] at htb
    rw [Nat.testBit_eq_decide_div_mod_eq] at htb
    simpa using htb.symm

theorem maskMean_finK_eq_sum {k : ℕ} {s : Fin k → Site} (hs : Function.Injective s)
    (hk : k ≤ 6) (p : ℝ) (f : Finset Site → ℝ) :
    maskMean (Finset.univ.image s) p f =
      ∑ m : Fin (2 ^ k), p ^ (pop6 m.1) * (1 - p) ^ (k - pop6 m.1) * f (decodeK s m) := by
  unfold maskMean
  have hbij : ∑ a ∈ (Finset.univ.image s).powerset,
        p ^ a.card * (1 - p) ^ ((Finset.univ.image s) \ a).card * f a =
      ∑ m : Fin (2 ^ k),
        p ^ (decodeK s m).card * (1 - p) ^ ((Finset.univ.image s) \ decodeK s m).card *
          f (decodeK s m) := by
    symm
    refine Finset.sum_bij (fun m _ ↦ decodeK s m) ?_ ?_ ?_ ?_
    · intro m _; rw [Finset.mem_powerset]
      intro z hz; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    · intro m₁ _ m₂ _ h
      have := congrArg (encodeK s) h
      rwa [encodeK_decodeK hs, encodeK_decodeK hs] at this
    · intro a ha
      exact ⟨encodeK s a, Finset.mem_univ _, decodeK_encodeK (Finset.mem_powerset.mp ha)⟩
    · intro _ _; rfl
  rw [hbij]
  apply Finset.sum_congr rfl; intro m _
  have hsub : decodeK s m ⊆ Finset.univ.image s := by
    intro z hz; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have hcard : (Finset.univ.image s).card = k := by
    rw [Finset.card_image_of_injective _ hs, Finset.card_univ, Fintype.card_fin]
  rw [Finset.card_sdiff_of_subset hsub, hcard, card_decodeK hs hk]

theorem maskMean_finK_targetQ {k : ℕ} {s : Fin k → Site} (hs : Function.Injective s)
    (hk : k ≤ 6) (f : Finset Site → ℝ) :
    maskMean (Finset.univ.image s) (1 - u0) f =
      ∑ y : Fin (2 ^ k), (targetQ k y : ℝ) * f (decodeK s y) := by
  rw [maskMean_finK_eq_sum hs hk]
  apply Finset.sum_congr rfl; intro y _
  have hq : (targetQ k y : ℝ) = (1 - u0) ^ (pop6 y.1) * (1 - (1 - u0)) ^ (k - pop6 y.1) := by
    unfold targetQ; push_cast; rw [q0Q_cast]; unfold u0; ring
  rw [hq]

theorem maskMean_finK_reach {nA nB : ℕ} {sA : Fin nA → Site} {sB : Fin nB → Site}
    (hsA : Function.Injective sA) (hsB : Function.Injective sB)
    (hnA : nA ≤ 6) (hnB : nB ≤ 6)
    (avail : Fin (2 ^ nA) → Fin (2 ^ nB))
    (havail : ∀ mA j, bitK (avail mA) j = true ↔
      ∃ a ∈ decodeK sA mA, a ∈ neighbors (sB j))
    (h : Fin (2 ^ nB) → ℝ) :
    maskMean (Finset.univ.image sA) u0 (fun aA ↦
      maskMean (Finset.univ.image sB) u0 (fun aB ↦
        h (encodeK sB ((Finset.univ.image sB).filter (fun b' ↦ b' ∈ aB ∧ ∃ a ∈ aA, a ∈ neighbors b'))))) =
    ∑ x : Fin (2 ^ nB),
      (∑ a : Fin (2 ^ nA), (u0 ^ (pop6 a.1) * (1 - u0) ^ (nA - pop6 a.1)) *
        ∑ b : Fin (2 ^ nB), (u0 ^ (pop6 b.1) * (1 - u0) ^ (nB - pop6 b.1)) *
          (if (b.1 &&& (avail a).1) = x.1 then (1 : ℝ) else 0)) * h x := by
  rw [maskMean_finK_eq_sum hsA hnA]
  have hinner : ∀ mA : Fin (2 ^ nA),
      maskMean (Finset.univ.image sB) u0 (fun aB ↦
        h (encodeK sB ((Finset.univ.image sB).filter
          (fun b' ↦ b' ∈ aB ∧ ∃ a ∈ decodeK sA mA, a ∈ neighbors b')))) =
      ∑ mB : Fin (2 ^ nB), u0 ^ (pop6 mB.1) * (1 - u0) ^ (nB - pop6 mB.1) *
        ∑ x : Fin (2 ^ nB), (if (mB.1 &&& (avail mA).1) = x.1 then (1 : ℝ) else 0) * h x := by
    intro mA
    rw [maskMean_finK_eq_sum hsB hnB]
    apply Finset.sum_congr rfl; intro mB _
    congr 1
    have hflt : encodeK sB ((Finset.univ.image sB).filter
        (fun b' ↦ b' ∈ decodeK sB mB ∧ ∃ a ∈ decodeK sA mA, a ∈ neighbors b')) =
        ⟨mB.1 &&& (avail mA).1, lt_of_le_of_lt Nat.and_le_left mB.2⟩ := by
      have heq_set : (Finset.univ.image sB).filter
          (fun b' ↦ b' ∈ decodeK sB mB ∧ ∃ a ∈ decodeK sA mA, a ∈ neighbors b') =
          decodeK sB ⟨mB.1 &&& (avail mA).1, lt_of_le_of_lt Nat.and_le_left mB.2⟩ := by
        ext z
        constructor
        · intro hz
          obtain ⟨hzImg, h1, h2⟩ := Finset.mem_filter.mp hz
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hzImg
          obtain ⟨j', hj', heq⟩ := Finset.mem_image.mp h1
          rw [hsB heq] at hj'
          have hb1 : bitK mB j = true := (Finset.mem_filter.mp hj').2
          have hb2 : bitK (avail mA) j = true := (havail mA j).mpr h2
          refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          simp only [bitK, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, beq_iff_eq] at hb1 hb2 ⊢
          have ht : (mB.1 &&& (avail mA).1).testBit j.1 = true := by
            rw [Nat.testBit_and, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
            simp [hb1, hb2]
          rw [Nat.testBit_eq_decide_div_mod_eq] at ht; simpa using ht
        · intro hz
          obtain ⟨j, hjf, rfl⟩ := Finset.mem_image.mp hz
          have hj : bitK ⟨mB.1 &&& (avail mA).1, lt_of_le_of_lt Nat.and_le_left mB.2⟩ j = true :=
            (Finset.mem_filter.mp hjf).2
          simp only [bitK, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, beq_iff_eq] at hj
          have ht : (mB.1 &&& (avail mA).1).testBit j.1 = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq]; simpa using hj
          rw [Nat.testBit_and, Bool.and_eq_true,
              Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq] at ht
          have hb1 : bitK mB j = true := by
            simp only [bitK, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, beq_iff_eq]
            simpa using ht.1
          have hb2 : bitK (avail mA) j = true := by
            simp only [bitK, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, beq_iff_eq]
            simpa using ht.2
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩,
            Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb1⟩, rfl⟩,
            (havail mA j).mp hb2⟩
      rw [heq_set, encodeK_decodeK hsB]
    rw [hflt]
    symm
    have hsum1 : ∑ x : Fin (2 ^ nB),
        (if (mB.1 &&& (avail mA).1) = x.1 then (1 : ℝ) else 0) * h x =
        h ⟨mB.1 &&& (avail mA).1, lt_of_le_of_lt Nat.and_le_left mB.2⟩ := by
      have hite : ∀ x : Fin (2 ^ nB),
          (if (mB.1 &&& (avail mA).1) = x.1 then (1 : ℝ) else 0) * h x =
          if x = ⟨mB.1 &&& (avail mA).1, lt_of_le_of_lt Nat.and_le_left mB.2⟩ then h x else 0 := by
        intro x
        by_cases hx : x = ⟨mB.1 &&& (avail mA).1, lt_of_le_of_lt Nat.and_le_left mB.2⟩
        · subst hx; simp
        · have hne : (mB.1 &&& (avail mA).1) ≠ x.1 := fun h ↦ hx (Fin.ext h.symm)
          simp [hx, hne]
      simp_rw [hite]; simp
    exact hsum1
  simp_rw [hinner]
  calc ∑ mA : Fin (2 ^ nA), u0 ^ (pop6 mA.1) * (1 - u0) ^ (nA - pop6 mA.1) *
        ∑ mB : Fin (2 ^ nB), u0 ^ (pop6 mB.1) * (1 - u0) ^ (nB - pop6 mB.1) *
          ∑ x : Fin (2 ^ nB), (if (mB.1 &&& (avail mA).1) = x.1 then (1 : ℝ) else 0) * h x
      = ∑ mA : Fin (2 ^ nA), ∑ mB : Fin (2 ^ nB), ∑ x : Fin (2 ^ nB),
          (u0 ^ (pop6 mA.1) * (1 - u0) ^ (nA - pop6 mA.1)) *
          ((u0 ^ (pop6 mB.1) * (1 - u0) ^ (nB - pop6 mB.1)) *
            (if (mB.1 &&& (avail mA).1) = x.1 then (1 : ℝ) else 0)) * h x := by
        apply Finset.sum_congr rfl; intro mA _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro mB _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _; ring
    _ = ∑ mA : Fin (2 ^ nA), ∑ x : Fin (2 ^ nB), ∑ mB : Fin (2 ^ nB),
          (u0 ^ (pop6 mA.1) * (1 - u0) ^ (nA - pop6 mA.1)) *
          ((u0 ^ (pop6 mB.1) * (1 - u0) ^ (nB - pop6 mB.1)) *
            (if (mB.1 &&& (avail mA).1) = x.1 then (1 : ℝ) else 0)) * h x := by
        apply Finset.sum_congr rfl; intro mA _; rw [Finset.sum_comm]
    _ = ∑ x : Fin (2 ^ nB), ∑ mA : Fin (2 ^ nA), ∑ mB : Fin (2 ^ nB),
          (u0 ^ (pop6 mA.1) * (1 - u0) ^ (nA - pop6 mA.1)) *
          ((u0 ^ (pop6 mB.1) * (1 - u0) ^ (nB - pop6 mB.1)) *
            (if (mB.1 &&& (avail mA).1) = x.1 then (1 : ℝ) else 0)) * h x := by
        rw [Finset.sum_comm]
    _ = _ := by
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro mA _
        rw [Finset.mul_sum, Finset.sum_mul]

/-! ### Part 2: Checkerboard isomorphism, Fresh-A-Site Lemma, and 2-step templates -/

theorem neighbors_symm' {a b : Site} : b ∈ neighbors a ↔ a ∈ neighbors b := by
  obtain ⟨x, y⟩ := a; obtain ⟨z, w⟩ := b
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

/-- Checkerboard–matching isomorphism `ψ(i, j) = (i - j, i + j) : ℤ² → B`. -/
def psi (z : Site) : Site := (z.1 - z.2, z.1 + z.2)

theorem psi_inj : Function.Injective psi := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  simp only [psi, Prod.mk.injEq] at h
  ext <;> omega

/-- Matching-lattice neighborhood of `b ∈ B` inside `B`: all `b' ≠ b` sharing an `A`-neighbor with `b`. -/
def starNbrs (b : Site) : Finset Site :=
  ((neighbors b).biUnion neighbors).erase b

theorem mem_starNbrs_iff {b b' : Site} :
    b' ∈ starNbrs b ↔ b' ≠ b ∧ ∃ a ∈ neighbors b, b' ∈ neighbors a := by
  simp only [starNbrs, Finset.mem_erase, Finset.mem_biUnion]

theorem starNbrs_symm {b b' : Site} (h : b' ∈ starNbrs b) : b ∈ starNbrs b' := by
  obtain ⟨hne, a, hab, hab'⟩ := mem_starNbrs_iff.mp h
  exact mem_starNbrs_iff.mpr ⟨hne.symm, a, neighbors_symm'.mp hab', neighbors_symm'.mp hab⟩

theorem psi_matchingAdjacent {u v : Site} :
    matchingAdjacent u v ↔ psi v ∈ starNbrs (psi u) := by
  obtain ⟨i₁, j₁⟩ := u; obtain ⟨i₂, j₂⟩ := v
  rw [mem_starNbrs_iff]
  unfold matchingAdjacent psi
  simp only [ne_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨hne, h1a, h1b, h2a, h2b⟩
    refine ⟨by omega, ?_⟩
    have hcases : (i₂ = i₁ + 1 ∧ j₂ = j₁ + 1) ∨ (i₂ = i₁ + 1 ∧ j₂ = j₁) ∨
                  (i₂ = i₁ + 1 ∧ j₂ = j₁ - 1) ∨ (i₂ = i₁ ∧ j₂ = j₁ + 1) ∨
                  (i₂ = i₁ ∧ j₂ = j₁ - 1) ∨ (i₂ = i₁ - 1 ∧ j₂ = j₁ + 1) ∨
                  (i₂ = i₁ - 1 ∧ j₂ = j₁) ∨ (i₂ = i₁ - 1 ∧ j₂ = j₁ - 1) := by omega
    rcases hcases with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ |
                        ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact ⟨(i₁ - j₁, i₁ + j₁ + 1), by simp [neighbors], by simp [neighbors]; omega⟩
    · exact ⟨(i₁ - j₁ + 1, i₁ + j₁), by simp [neighbors], by simp [neighbors]; omega⟩
    · exact ⟨(i₁ - j₁ + 1, i₁ + j₁), by simp [neighbors], by simp [neighbors]; omega⟩
    · exact ⟨(i₁ - j₁ - 1, i₁ + j₁), by simp [neighbors], by simp [neighbors]; omega⟩
    · exact ⟨(i₁ - j₁ + 1, i₁ + j₁), by simp [neighbors], by simp [neighbors]; omega⟩
    · exact ⟨(i₁ - j₁ - 1, i₁ + j₁), by simp [neighbors], by simp [neighbors]; omega⟩
    · exact ⟨(i₁ - j₁ - 1, i₁ + j₁), by simp [neighbors], by simp [neighbors]; omega⟩
    · exact ⟨(i₁ - j₁, i₁ + j₁ - 1), by simp [neighbors], by simp [neighbors]; omega⟩
  · rintro ⟨hne, ⟨ax, ay⟩, ha, hb⟩
    simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hne ha hb ⊢
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩ <;>
    · rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hb with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega

/-- **The Fresh-A-Site Lemma**: every `A`-neighbor of `b` connecting to a fresh `B`-neighbor
`b' ∈ (starNbrs b ∩ W_B) \ V` is disjoint from `A_insp ⊆ U.biUnion neighbors`. -/
theorem freshA_disjoint {W_B U V A_insp : Finset Site} {b : Site}
    (hUV : U ⊆ V) (hV : ∀ w ∈ U, starNbrs w ∩ W_B ⊆ V) (hA : A_insp ⊆ U.biUnion neighbors) :
    Disjoint ((neighbors b).filter (fun a ↦ ∃ b' ∈ (starNbrs b ∩ W_B) \ V, a ∈ neighbors b'))
      A_insp := by
  rw [Finset.disjoint_left]
  intro a ha haA
  obtain ⟨_, b', hb', hab'⟩ := Finset.mem_filter.mp ha
  have hb'W : b' ∈ W_B := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hb').1).2
  have hb'nV : b' ∉ V := (Finset.mem_sdiff.mp hb').2
  obtain ⟨w, hwU, haw⟩ := Finset.mem_biUnion.mp (hA haA)
  have hne : b' ≠ w := fun h ↦ hb'nV (h ▸ hUV hwU)
  have hb'star : b' ∈ starNbrs w := mem_starNbrs_iff.mpr ⟨hne, a, haw, neighbors_symm'.mp hab'⟩
  exact hb'nV (hV w hwU (Finset.mem_inter.mpr ⟨hb'star, hb'W⟩))

def rot90 (k : Fin 4) (z : Site) : Site :=
  match k.val with
  | 0 => (z.1, z.2)
  | 1 => (-z.2, z.1)
  | 2 => (-z.1, -z.2)
  | _ => (z.2, -z.1)

def shiftRot (b : Site) (k : Fin 4) (off : Site) : Site :=
  let r := rot90 k off
  (b.1 + r.1, b.2 + r.2)

def S5_rot (b : Site) (k : Fin 4) (j : Fin 5) : Site :=
  shiftRot b k (match j.val with
    | 0 => (0, 2) | 1 => (1, 1) | 2 => (2, 0) | 3 => (1, -1) | _ => (0, -2))

def A3_rot (b : Site) (k : Fin 4) (i : Fin 3) : Site :=
  shiftRot b k (match i.val with
    | 0 => (0, 1) | 1 => (1, 0) | _ => (0, -1))

/-- Second-step `A` and `B` templates for `o₁, o₃, d₀, d₄`. -/
def A2_o1_rot (b : Site) (k : Fin 4) (i : Fin 2) : Site :=
  shiftRot b k (match i.val with | 0 => (1, 2) | _ => (2, 1))

def N2_o1_rot (b : Site) (k : Fin 4) (j : Fin 3) : Site :=
  shiftRot b k (match j.val with | 0 => (1, 3) | 1 => (2, 2) | _ => (3, 1))

def A2_o3_rot (b : Site) (k : Fin 4) (i : Fin 2) : Site :=
  shiftRot b k (match i.val with | 0 => (1, -2) | _ => (2, -1))

def N2_o3_rot (b : Site) (k : Fin 4) (j : Fin 3) : Site :=
  shiftRot b k (match j.val with | 0 => (1, -3) | 1 => (2, -2) | _ => (3, -1))

def A2_d0_rot (b : Site) (k : Fin 4) (i : Fin 3) : Site :=
  shiftRot b k (match i.val with | 0 => (-1, 2) | 1 => (0, 3) | _ => (1, 2))

def N2_d0_rot (b : Site) (k : Fin 4) (j : Fin 4) : Site :=
  shiftRot b k (match j.val with | 0 => (-1, 3) | 1 => (0, 4) | 2 => (1, 3) | _ => (2, 2))

def A2_d4_rot (b : Site) (k : Fin 4) (i : Fin 3) : Site :=
  shiftRot b k (match i.val with | 0 => (-1, -2) | 1 => (0, -3) | _ => (1, -2))

def N2_d4_rot (b : Site) (k : Fin 4) (j : Fin 4) : Site :=
  shiftRot b k (match j.val with | 0 => (-1, -3) | 1 => (0, -4) | 2 => (1, -3) | _ => (2, -2))

def A2_d0o1_rot (b : Site) (k : Fin 4) (i : Fin 4) : Site :=
  shiftRot b k (match i.val with | 0 => (-1, 2) | 1 => (0, 3) | 2 => (1, 2) | _ => (2, 1))

def N2_d0o1_rot (b : Site) (k : Fin 4) (j : Fin 5) : Site :=
  shiftRot b k (match j.val with | 0 => (-1, 3) | 1 => (0, 4) | 2 => (1, 3) | 3 => (2, 2) | _ => (3, 1))

def A2_o3d4_rot (b : Site) (k : Fin 4) (i : Fin 4) : Site :=
  shiftRot b k (match i.val with | 0 => (-1, -2) | 1 => (0, -3) | 2 => (1, -2) | _ => (2, -1))

def N2_o3d4_rot (b : Site) (k : Fin 4) (j : Fin 5) : Site :=
  shiftRot b k (match j.val with | 0 => (-1, -3) | 1 => (0, -4) | 2 => (1, -3) | 3 => (2, -2) | _ => (3, -1))

def A2_o1o2_rot (b : Site) (k : Fin 4) (i : Fin 4) : Site :=
  shiftRot b k (match i.val with | 0 => (1, 2) | 1 => (2, 1) | 2 => (3, 0) | _ => (2, -1))

def N2_o1o2_rot (b : Site) (k : Fin 4) (j : Fin 6) : Site :=
  shiftRot b k (match j.val with | 0 => (1, 3) | 1 => (2, 2) | 2 => (3, 1) | 3 => (4, 0) | 4 => (3, -1) | _ => (2, -2))

def A2_o2o3_rot (b : Site) (k : Fin 4) (i : Fin 4) : Site :=
  shiftRot b k (match i.val with | 0 => (1, -2) | 1 => (2, -1) | 2 => (3, 0) | _ => (2, 1))

def N2_o2o3_rot (b : Site) (k : Fin 4) (j : Fin 6) : Site :=
  shiftRot b k (match j.val with | 0 => (1, -3) | 1 => (2, -2) | 2 => (3, -1) | 3 => (4, 0) | 4 => (3, 1) | _ => (2, 2))

private theorem shiftRot_inj (b : Site) (k : Fin 4) : Function.Injective (shiftRot b k) := by
  intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  fin_cases k <;> simp [shiftRot, rot90, Prod.mk.injEq] at h ⊢ <;> omega

private theorem shiftRot_mem_neighbors (b : Site) (k : Fin 4) (p q : Site) :
    shiftRot b k p ∈ neighbors (shiftRot b k q) ↔ shiftRot (0, 0) k p ∈ neighbors (shiftRot (0, 0) k q) := by
  simp only [shiftRot, neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

theorem A2_d0o1_rot_inj (b : Site) (k : Fin 4) : Function.Injective (A2_d0o1_rot b k) := by
  intro i j h; unfold A2_d0o1_rot at h; have h0 := shiftRot_inj b k h
  fin_cases i <;> fin_cases j <;> simp at h0 ⊢

theorem N2_d0o1_rot_inj (b : Site) (k : Fin 4) : Function.Injective (N2_d0o1_rot b k) := by
  intro i j h; unfold N2_d0o1_rot at h; have h0 := shiftRot_inj b k h
  fin_cases i <;> fin_cases j <;> simp at h0 ⊢

theorem A2_o3d4_rot_inj (b : Site) (k : Fin 4) : Function.Injective (A2_o3d4_rot b k) := by
  intro i j h; unfold A2_o3d4_rot at h; have h0 := shiftRot_inj b k h
  fin_cases i <;> fin_cases j <;> simp at h0 ⊢

theorem N2_o3d4_rot_inj (b : Site) (k : Fin 4) : Function.Injective (N2_o3d4_rot b k) := by
  intro i j h; unfold N2_o3d4_rot at h; have h0 := shiftRot_inj b k h
  fin_cases i <;> fin_cases j <;> simp at h0 ⊢

theorem A2_d0o1_mem_neighbors (b : Site) (k : Fin 4) (i : Fin 4) :
    A2_d0o1_rot b k i ∈ neighbors (S5_rot b k 0) ∪ neighbors (S5_rot b k 1) := by
  rw [Finset.mem_union]
  unfold A2_d0o1_rot S5_rot
  rw [shiftRot_mem_neighbors b k, shiftRot_mem_neighbors b k]
  clear b; revert k i; decide

theorem A2_o3d4_mem_neighbors (b : Site) (k : Fin 4) (i : Fin 4) :
    A2_o3d4_rot b k i ∈ neighbors (S5_rot b k 4) ∪ neighbors (S5_rot b k 3) := by
  rw [Finset.mem_union]
  unfold A2_o3d4_rot S5_rot
  rw [shiftRot_mem_neighbors b k, shiftRot_mem_neighbors b k]
  clear b; revert k i; decide

theorem A2_o1o2_rot_inj (b : Site) (k : Fin 4) : Function.Injective (A2_o1o2_rot b k) := by
  intro i j h; unfold A2_o1o2_rot at h; have h0 := shiftRot_inj b k h
  fin_cases i <;> fin_cases j <;> simp at h0 ⊢

theorem N2_o1o2_rot_inj (b : Site) (k : Fin 4) : Function.Injective (N2_o1o2_rot b k) := by
  intro i j h; unfold N2_o1o2_rot at h; have h0 := shiftRot_inj b k h
  fin_cases i <;> fin_cases j <;> simp at h0 ⊢

theorem A2_o2o3_rot_inj (b : Site) (k : Fin 4) : Function.Injective (A2_o2o3_rot b k) := by
  intro i j h; unfold A2_o2o3_rot at h; have h0 := shiftRot_inj b k h
  fin_cases i <;> fin_cases j <;> simp at h0 ⊢

theorem N2_o2o3_rot_inj (b : Site) (k : Fin 4) : Function.Injective (N2_o2o3_rot b k) := by
  intro i j h; unfold N2_o2o3_rot at h; have h0 := shiftRot_inj b k h
  fin_cases i <;> fin_cases j <;> simp at h0 ⊢

theorem A2_o1o2_mem_neighbors (b : Site) (k : Fin 4) (i : Fin 4) :
    A2_o1o2_rot b k i ∈ neighbors (S5_rot b k 1) ∪ neighbors (S5_rot b k 2) := by
  rw [Finset.mem_union]
  unfold A2_o1o2_rot S5_rot
  rw [shiftRot_mem_neighbors b k, shiftRot_mem_neighbors b k]
  clear b; revert k i; decide

theorem A2_o2o3_mem_neighbors (b : Site) (k : Fin 4) (i : Fin 4) :
    A2_o2o3_rot b k i ∈ neighbors (S5_rot b k 3) ∪ neighbors (S5_rot b k 2) := by
  rw [Finset.mem_union]
  unfold A2_o2o3_rot S5_rot
  rw [shiftRot_mem_neighbors b k, shiftRot_mem_neighbors b k]
  clear b; revert k i; decide

theorem S5_rot_inj (b : Site) (k : Fin 4) : Function.Injective (S5_rot b k) := by
  intro i j h; unfold S5_rot at h; have h0 := shiftRot_inj b k h
  fin_cases i <;> fin_cases j <;> simp at h0 ⊢

theorem A3_rot_inj (b : Site) (k : Fin 4) : Function.Injective (A3_rot b k) := by
  intro i j h; unfold A3_rot at h; have h0 := shiftRot_inj b k h
  fin_cases i <;> fin_cases j <;> simp at h0 ⊢

theorem A2_o1_rot_inj (b : Site) (k : Fin 4) : Function.Injective (A2_o1_rot b k) := by
  intro i j h; unfold A2_o1_rot at h; have h0 := shiftRot_inj b k h
  fin_cases i <;> fin_cases j <;> simp at h0 ⊢

theorem N2_o1_rot_inj (b : Site) (k : Fin 4) : Function.Injective (N2_o1_rot b k) := by
  intro i j h; unfold N2_o1_rot at h; have h0 := shiftRot_inj b k h
  fin_cases i <;> fin_cases j <;> simp at h0 ⊢

theorem A2_o3_rot_inj (b : Site) (k : Fin 4) : Function.Injective (A2_o3_rot b k) := by
  intro i j h; unfold A2_o3_rot at h; have h0 := shiftRot_inj b k h
  fin_cases i <;> fin_cases j <;> simp at h0 ⊢

theorem N2_o3_rot_inj (b : Site) (k : Fin 4) : Function.Injective (N2_o3_rot b k) := by
  intro i j h; unfold N2_o3_rot at h; have h0 := shiftRot_inj b k h
  fin_cases i <;> fin_cases j <;> simp at h0 ⊢

theorem A2_d0_rot_inj (b : Site) (k : Fin 4) : Function.Injective (A2_d0_rot b k) := by
  intro i j h; unfold A2_d0_rot at h; have h0 := shiftRot_inj b k h
  fin_cases i <;> fin_cases j <;> simp at h0 ⊢

theorem N2_d0_rot_inj (b : Site) (k : Fin 4) : Function.Injective (N2_d0_rot b k) := by
  intro i j h; unfold N2_d0_rot at h; have h0 := shiftRot_inj b k h
  fin_cases i <;> fin_cases j <;> simp at h0 ⊢

theorem A2_d4_rot_inj (b : Site) (k : Fin 4) : Function.Injective (A2_d4_rot b k) := by
  intro i j h; unfold A2_d4_rot at h; have h0 := shiftRot_inj b k h
  fin_cases i <;> fin_cases j <;> simp at h0 ⊢

theorem N2_d4_rot_inj (b : Site) (k : Fin 4) : Function.Injective (N2_d4_rot b k) := by
  intro i j h; unfold N2_d4_rot at h; have h0 := shiftRot_inj b k h
  fin_cases i <;> fin_cases j <;> simp at h0 ⊢

theorem A3_rot_mem_neighbors (b : Site) (k : Fin 4) (i : Fin 3) : A3_rot b k i ∈ neighbors b := by
  fin_cases k <;> fin_cases i <;> simp [A3_rot, shiftRot, rot90, neighbors, Prod.mk.injEq] <;> omega

theorem A2_o1_mem_neighbors (b : Site) (k : Fin 4) (i : Fin 2) :
    A2_o1_rot b k i ∈ neighbors (S5_rot b k 1) := by
  fin_cases k <;> fin_cases i <;> simp [A2_o1_rot, S5_rot, shiftRot, rot90, neighbors] <;> omega

theorem A2_o3_mem_neighbors (b : Site) (k : Fin 4) (i : Fin 2) :
    A2_o3_rot b k i ∈ neighbors (S5_rot b k 3) := by
  fin_cases k <;> fin_cases i <;> simp [A2_o3_rot, S5_rot, shiftRot, rot90, neighbors] <;> omega

theorem A2_d0_mem_neighbors (b : Site) (k : Fin 4) (i : Fin 3) :
    A2_d0_rot b k i ∈ neighbors (S5_rot b k 0) := by
  fin_cases k <;> fin_cases i <;> simp [A2_d0_rot, S5_rot, shiftRot, rot90, neighbors] <;> omega

theorem A2_d4_mem_neighbors (b : Site) (k : Fin 4) (i : Fin 3) :
    A2_d4_rot b k i ∈ neighbors (S5_rot b k 4) := by
  fin_cases k <;> fin_cases i <;> simp [A2_d4_rot, S5_rot, shiftRot, rot90, neighbors] <;> omega

private theorem starNbrs_shift (b z : Site) :
    z ∈ starNbrs b ↔ (z.1 - b.1, z.2 - b.2) ∈ starNbrs (0, 0) := by
  obtain ⟨bx, by_⟩ := b; obtain ⟨zx, zy⟩ := z
  rw [mem_starNbrs_iff, mem_starNbrs_iff]
  simp only [ne_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨hne, ⟨ax, ay⟩, ha, hb⟩
    refine ⟨by omega, (ax - bx, ay - by_), ?_, ?_⟩
    · simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ha ⊢; omega
    · simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hb ⊢; omega
  · rintro ⟨hne, ⟨ax, ay⟩, ha, hb⟩
    refine ⟨by omega, (ax + bx, ay + by_), ?_, ?_⟩
    · simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ha ⊢; omega
    · simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hb ⊢; omega

private theorem freshF_subset_S5_origin :
    ∀ w ∈ starNbrs (0, 0), ∃ k : Fin 4,
      starNbrs (0, 0) \ insert w (starNbrs w) ⊆ Finset.univ.image (S5_rot (0, 0) k) := by
  decide

theorem freshF_subset_S5 {b w : Site} (hw : w ∈ starNbrs b) :
    ∃ k : Fin 4, starNbrs b \ insert w (starNbrs w) ⊆ Finset.univ.image (S5_rot b k) := by
  have hw0 : (w.1 - b.1, w.2 - b.2) ∈ starNbrs (0, 0) := (starNbrs_shift b w).mp hw
  obtain ⟨k, hk⟩ := freshF_subset_S5_origin _ hw0
  refine ⟨k, fun z hz ↦ ?_⟩
  rw [Finset.mem_sdiff] at hz
  have hz0 : (z.1 - b.1, z.2 - b.2) ∈ starNbrs (0, 0) := (starNbrs_shift b z).mp hz.1
  have hzn : (z.1 - b.1, z.2 - b.2) ∉ insert (w.1 - b.1, w.2 - b.2) (starNbrs (w.1 - b.1, w.2 - b.2)) := by
    intro hm
    rcases Finset.mem_insert.mp hm with hEq | hSt
    · apply hz.2; apply Finset.mem_insert.mpr; left
      obtain ⟨bx, by_⟩ := b; obtain ⟨wx, wy⟩ := w; obtain ⟨zx, zy⟩ := z
      simp only [Prod.mk.injEq] at hEq ⊢; omega
    · apply hz.2; apply Finset.mem_insert_of_mem
      rw [starNbrs_shift]
      have hsub : (z.1 - w.1, z.2 - w.2) =
          ((z.1 - b.1) - (w.1 - b.1), (z.2 - b.2) - (w.2 - b.2)) := by ext <;> omega
      rw [hsub]; exact (starNbrs_shift _ _).mp hSt
  have hm := hk (Finset.mem_sdiff.mpr ⟨hz0, hzn⟩)
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
  refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
  obtain ⟨bx, by_⟩ := b; obtain ⟨zx, zy⟩ := z
  simp only [S5_rot, shiftRot, Prod.mk.injEq] at hj ⊢; omega

/-- If all 5 sites of `S5_rot b k` lie outside `insert w (starNbrs w)`, then `w` is the exact
diagonal parent `shiftRot b k (-2, 0)`. -/
private theorem diag_parent_origin :
    ∀ k : Fin 4, ∀ w ∈ starNbrs (0, 0),
      (∀ j : Fin 5, S5_rot (0, 0) k j ∉ insert w (starNbrs w)) →
      w = shiftRot (0, 0) k (-2, 0) := by
  decide

theorem diag_parent_of_full_S5 {b w : Site} {k : Fin 4} (hw : w ∈ starNbrs b)
    (hfull : ∀ j : Fin 5, S5_rot b k j ∉ insert w (starNbrs w)) :
    w = shiftRot b k (-2, 0) := by
  have hw0 : (w.1 - b.1, w.2 - b.2) ∈ starNbrs (0, 0) := (starNbrs_shift b w).mp hw
  have hfull0 : ∀ j : Fin 5, S5_rot (0, 0) k j ∉
      insert (w.1 - b.1, w.2 - b.2) (starNbrs (w.1 - b.1, w.2 - b.2)) := by
    intro j hj
    apply hfull j
    rcases Finset.mem_insert.mp hj with hEq | hSt
    · apply Finset.mem_insert.mpr; left
      obtain ⟨bx, by_⟩ := b; obtain ⟨wx, wy⟩ := w
      simp only [S5_rot, shiftRot, Prod.mk.injEq] at hEq ⊢; omega
    · apply Finset.mem_insert_of_mem
      rw [starNbrs_shift]
      have hsub : ((S5_rot b k j).1 - w.1, (S5_rot b k j).2 - w.2) =
          ((S5_rot (0, 0) k j).1 - (w.1 - b.1), (S5_rot (0, 0) k j).2 - (w.2 - b.2)) := by
        obtain ⟨bx, by_⟩ := b; obtain ⟨wx, wy⟩ := w
        simp [S5_rot, shiftRot]; omega
      rw [hsub]; exact (starNbrs_shift _ _).mp hSt
  have heq0 := diag_parent_origin k _ hw0 hfull0
  obtain ⟨bx, by_⟩ := b; obtain ⟨wx, wy⟩ := w
  simp only [shiftRot, Prod.mk.injEq] at heq0 ⊢; omega

/-- Second-step containment at the origin for all 4 expanded sites `o₁, o₃, d₀, d₄`. -/
private theorem N2_contain_origin :
    ∀ k : Fin 4,
      let w0 := shiftRot (0, 0) k (-2, 0)
      let base := insert (0, 0) (starNbrs (0, 0)) ∪ insert w0 (starNbrs w0)
      (starNbrs (S5_rot (0, 0) k 1) \ base ⊆ Finset.univ.image (N2_o1_rot (0, 0) k)) ∧
      (starNbrs (S5_rot (0, 0) k 3) \ base ⊆ Finset.univ.image (N2_o3_rot (0, 0) k)) ∧
      (starNbrs (S5_rot (0, 0) k 0) \ base ⊆ Finset.univ.image (N2_d0_rot (0, 0) k)) ∧
      (starNbrs (S5_rot (0, 0) k 4) \ base ⊆ Finset.univ.image (N2_d4_rot (0, 0) k)) := by
  decide

private theorem shift_N2_contain {b : Site} {k : Fin 4} {idx : Fin 5} {m : ℕ}
    {N2 : Site → Fin 4 → Fin m → Site}
    (hshift : ∀ j, N2 b k j = (b.1 + (N2 (0, 0) k j).1, b.2 + (N2 (0, 0) k j).2))
    (horig : starNbrs (S5_rot (0, 0) k idx) \
      (insert (0, 0) (starNbrs (0, 0)) ∪
        insert (shiftRot (0, 0) k (-2, 0)) (starNbrs (shiftRot (0, 0) k (-2, 0)))) ⊆
      Finset.univ.image (N2 (0, 0) k)) :
    starNbrs (S5_rot b k idx) \
      (insert b (starNbrs b) ∪ insert (shiftRot b k (-2, 0)) (starNbrs (shiftRot b k (-2, 0)))) ⊆
      Finset.univ.image (N2 b k) := by
  intro z hz
  rw [Finset.mem_sdiff] at hz
  have hz1 : (z.1 - b.1, z.2 - b.2) ∈ starNbrs (S5_rot (0, 0) k idx) := by
    rw [starNbrs_shift]
    have hsub : (z.1 - b.1 - (S5_rot (0, 0) k idx).1, z.2 - b.2 - (S5_rot (0, 0) k idx).2) =
        (z.1 - (S5_rot b k idx).1, z.2 - (S5_rot b k idx).2) := by
      simp [S5_rot, shiftRot]; omega
    rw [hsub]; exact (starNbrs_shift _ _).mp hz.1
  have hz2 : (z.1 - b.1, z.2 - b.2) ∉
      insert (0, 0) (starNbrs (0, 0)) ∪
      insert (shiftRot (0, 0) k (-2, 0)) (starNbrs (shiftRot (0, 0) k (-2, 0))) := by
    intro hm; apply hz.2
    rcases Finset.mem_union.mp hm with h1 | h2
    · apply Finset.mem_union_left
      rcases Finset.mem_insert.mp h1 with hEq | hSt
      · apply Finset.mem_insert.mpr; left
        obtain ⟨bx, by_⟩ := b; obtain ⟨zx, zy⟩ := z
        simp only [Prod.mk.injEq] at hEq ⊢; omega
      · exact Finset.mem_insert_of_mem ((starNbrs_shift b z).mpr hSt)
    · apply Finset.mem_union_right
      rcases Finset.mem_insert.mp h2 with hEq | hSt
      · apply Finset.mem_insert.mpr; left
        obtain ⟨bx, by_⟩ := b; obtain ⟨zx, zy⟩ := z
        simp only [shiftRot, Prod.mk.injEq] at hEq ⊢; omega
      · apply Finset.mem_insert_of_mem
        rw [starNbrs_shift]
        have hsub : (z.1 - (shiftRot b k (-2, 0)).1, z.2 - (shiftRot b k (-2, 0)).2) =
            (z.1 - b.1 - (shiftRot (0, 0) k (-2, 0)).1, z.2 - b.2 - (shiftRot (0, 0) k (-2, 0)).2) := by
          simp [shiftRot]; omega
        rw [hsub]; exact (starNbrs_shift _ _).mp hSt
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (horig (Finset.mem_sdiff.mpr ⟨hz1, hz2⟩))
  refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
  rw [hshift j, hj]
  obtain ⟨bx, by_⟩ := b; obtain ⟨zx, zy⟩ := z
  simp only [Prod.mk.injEq]; omega

/-- Availability bitmask functions matching `TwoStepCert.reachP5`, `reachPo1`, `reachPd0`. -/
def availS5 (a : Fin 8) : Fin 32 :=
  ⟨(if (a.1 &&& 1) != 0 then 3 else 0) |||
   (if (a.1 &&& 2) != 0 then 14 else 0) |||
   (if (a.1 &&& 4) != 0 then 24 else 0), by fin_cases a <;> decide⟩

def availO (a : Fin 4) : Fin 8 :=
  ⟨(if (a.1 &&& 1) != 0 then 3 else 0) |||
   (if (a.1 &&& 2) != 0 then 6 else 0), by fin_cases a <;> decide⟩

def availD (a : Fin 8) : Fin 16 :=
  ⟨(if (a.1 &&& 1) != 0 then 1 else 0) |||
   (if (a.1 &&& 2) != 0 then 7 else 0) |||
   (if (a.1 &&& 4) != 0 then 12 else 0), by fin_cases a <;> decide⟩

def availDO (a : Fin 16) : Fin 32 :=
  ⟨(if (a.1 &&& 1) != 0 then 1 else 0) |||
   (if (a.1 &&& 2) != 0 then 7 else 0) |||
   (if (a.1 &&& 4) != 0 then 12 else 0) |||
   (if (a.1 &&& 8) != 0 then 24 else 0), by fin_cases a <;> decide⟩

def availO12 (a : Fin 16) : Fin 64 :=
  ⟨(if (a.1 &&& 1) != 0 then 3 else 0) |||
   (if (a.1 &&& 2) != 0 then 6 else 0) |||
   (if (a.1 &&& 4) != 0 then 28 else 0) |||
   (if (a.1 &&& 8) != 0 then 48 else 0), by fin_cases a <;> decide⟩

private theorem avail_iff_generic {nA nB : ℕ} {b : Site} {k : Fin 4}
    (sA : Site → Fin 4 → Fin nA → Site) (sB : Site → Fin 4 → Fin nB → Site)
    (avail : Fin (2 ^ nA) → Fin (2 ^ nB))
    (hshift : ∀ i j, sA b k i ∈ neighbors (sB b k j) ↔ sA (0, 0) k i ∈ neighbors (sB (0, 0) k j))
    (horig : ∀ mA j, bitK (avail mA) j = true ↔
      ∃ i : Fin nA, bitK mA i = true ∧ sA (0, 0) k i ∈ neighbors (sB (0, 0) k j))
    (mA : Fin (2 ^ nA)) (j : Fin nB) :
    bitK (avail mA) j = true ↔ ∃ a ∈ decodeK (sA b k) mA, a ∈ neighbors (sB b k j) := by
  rw [horig mA j]
  simp only [decodeK, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, hnbr⟩; exact ⟨sA b k i, ⟨i, hi, rfl⟩, (hshift i j).mpr hnbr⟩
  · rintro ⟨_, ⟨i, hi, rfl⟩, hnbr⟩; exact ⟨i, hi, (hshift i j).mp hnbr⟩

theorem availS5_iff (b : Site) (k : Fin 4) (mA : Fin 8) (j : Fin 5) :
    bitK (availS5 mA) j = true ↔ ∃ a ∈ decodeK (A3_rot b k) mA, a ∈ neighbors (S5_rot b k j) :=
  avail_iff_generic A3_rot S5_rot availS5
    (fun i j ↦ shiftRot_mem_neighbors b k _ _)
    (fun mA j ↦ by clear b; revert k mA j; decide +kernel) mA j

theorem availO1_iff (b : Site) (k : Fin 4) (mA : Fin 4) (j : Fin 3) :
    bitK (availO mA) j = true ↔ ∃ a ∈ decodeK (A2_o1_rot b k) mA, a ∈ neighbors (N2_o1_rot b k j) :=
  avail_iff_generic A2_o1_rot N2_o1_rot availO
    (fun i j ↦ shiftRot_mem_neighbors b k _ _)
    (fun mA j ↦ by clear b; revert k mA j; decide +kernel) mA j

theorem availO3_iff (b : Site) (k : Fin 4) (mA : Fin 4) (j : Fin 3) :
    bitK (availO mA) j = true ↔ ∃ a ∈ decodeK (A2_o3_rot b k) mA, a ∈ neighbors (N2_o3_rot b k j) :=
  avail_iff_generic A2_o3_rot N2_o3_rot availO
    (fun i j ↦ shiftRot_mem_neighbors b k _ _)
    (fun mA j ↦ by clear b; revert k mA j; decide +kernel) mA j

theorem availD0_iff (b : Site) (k : Fin 4) (mA : Fin 8) (j : Fin 4) :
    bitK (availD mA) j = true ↔ ∃ a ∈ decodeK (A2_d0_rot b k) mA, a ∈ neighbors (N2_d0_rot b k j) :=
  avail_iff_generic A2_d0_rot N2_d0_rot availD
    (fun i j ↦ shiftRot_mem_neighbors b k _ _)
    (fun mA j ↦ by clear b; revert k mA j; decide +kernel) mA j

theorem availD4_iff (b : Site) (k : Fin 4) (mA : Fin 8) (j : Fin 4) :
    bitK (availD mA) j = true ↔ ∃ a ∈ decodeK (A2_d4_rot b k) mA, a ∈ neighbors (N2_d4_rot b k j) :=
  avail_iff_generic A2_d4_rot N2_d4_rot availD
    (fun i j ↦ shiftRot_mem_neighbors b k _ _)
    (fun mA j ↦ by clear b; revert k mA j; decide +kernel) mA j

/-! ### Part 3: Cast identities linking `maskMean_finK_reach` to `TwoStepCert.reachP5 / reachPo1 / reachPd0` -/

theorem reachP5_cast (x : Fin 32) :
    (reachP5 x : ℝ) =
      ∑ a : Fin 8, (u0 ^ (pop6 a.1) * (1 - u0) ^ (3 - pop6 a.1)) *
        ∑ b : Fin 32, (u0 ^ (pop6 b.1) * (1 - u0) ^ (5 - pop6 b.1)) *
          (if (b.1 &&& (availS5 a).1) = x.1 then (1 : ℝ) else 0) := by
  unfold reachP5 availS5
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, apply_ite (Rat.cast (K := ℝ)), Rat.cast_zero, q0Q_cast]
  apply Finset.sum_congr rfl; intro a _
  rw [pop5_eq_pop6 (by omega)]
  congr 1
  apply Finset.sum_congr rfl; intro b _
  rw [pop5_eq_pop6 b.2]
  unfold u0; split_ifs <;> ring

theorem reachPo1_cast (x : Fin 8) :
    (reachPo1 x : ℝ) =
      ∑ a : Fin 4, (u0 ^ (pop6 a.1) * (1 - u0) ^ (2 - pop6 a.1)) *
        ∑ b : Fin 8, (u0 ^ (pop6 b.1) * (1 - u0) ^ (3 - pop6 b.1)) *
          (if (b.1 &&& (availO a).1) = x.1 then (1 : ℝ) else 0) := by
  unfold reachPo1 availO
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, apply_ite (Rat.cast (K := ℝ)), Rat.cast_zero, q0Q_cast]
  apply Finset.sum_congr rfl; intro a _
  rw [pop5_eq_pop6 (by omega)]
  congr 1
  apply Finset.sum_congr rfl; intro b _
  rw [pop5_eq_pop6 (by omega)]
  unfold u0; split_ifs <;> ring

theorem availDO_iff (b : Site) (k : Fin 4) (mA : Fin 16) (j : Fin 5) :
    bitK (availDO mA) j = true ↔ ∃ a ∈ decodeK (A2_d0o1_rot b k) mA, a ∈ neighbors (N2_d0o1_rot b k j) :=
  avail_iff_generic A2_d0o1_rot N2_d0o1_rot availDO
    (fun i j ↦ shiftRot_mem_neighbors b k _ _)
    (fun mA j ↦ by clear b; revert k mA j; decide +kernel) mA j

theorem availO3D4_iff (b : Site) (k : Fin 4) (mA : Fin 16) (j : Fin 5) :
    bitK (availDO mA) j = true ↔ ∃ a ∈ decodeK (A2_o3d4_rot b k) mA, a ∈ neighbors (N2_o3d4_rot b k j) :=
  avail_iff_generic A2_o3d4_rot N2_o3d4_rot availDO
    (fun i j ↦ shiftRot_mem_neighbors b k _ _)
    (fun mA j ↦ by clear b; revert k mA j; decide +kernel) mA j

theorem availO12_iff (b : Site) (k : Fin 4) (mA : Fin 16) (j : Fin 6) :
    bitK (availO12 mA) j = true ↔ ∃ a ∈ decodeK (A2_o1o2_rot b k) mA, a ∈ neighbors (N2_o1o2_rot b k j) :=
  avail_iff_generic A2_o1o2_rot N2_o1o2_rot availO12
    (fun i j ↦ shiftRot_mem_neighbors b k _ _)
    (fun mA j ↦ by clear b; revert k mA j; decide +kernel) mA j

theorem availO23_iff (b : Site) (k : Fin 4) (mA : Fin 16) (j : Fin 6) :
    bitK (availO12 mA) j = true ↔ ∃ a ∈ decodeK (A2_o2o3_rot b k) mA, a ∈ neighbors (N2_o2o3_rot b k j) :=
  avail_iff_generic A2_o2o3_rot N2_o2o3_rot availO12
    (fun i j ↦ shiftRot_mem_neighbors b k _ _)
    (fun mA j ↦ by clear b; revert k mA j; decide +kernel) mA j

theorem reachPdo_cast (x : Fin 32) :
    (reachPdo x : ℝ) =
      ∑ a : Fin 16, (u0 ^ (pop6 a.1) * (1 - u0) ^ (4 - pop6 a.1)) *
        ∑ b : Fin 32, (u0 ^ (pop6 b.1) * (1 - u0) ^ (5 - pop6 b.1)) *
          (if (b.1 &&& (availDO a).1) = x.1 then (1 : ℝ) else 0) := by
  unfold reachPdo availDO
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, apply_ite (Rat.cast (K := ℝ)), Rat.cast_zero, q0Q_cast]
  apply Finset.sum_congr rfl; intro a _
  rw [pop5_eq_pop6 (by omega)]
  congr 1
  apply Finset.sum_congr rfl; intro b _
  rw [pop5_eq_pop6 b.2]
  unfold u0; split_ifs <;> ring

theorem reachPo12_cast (x : Fin 64) :
    (reachPo12 x : ℝ) =
      ∑ a : Fin 16, (u0 ^ (pop6 a.1) * (1 - u0) ^ (4 - pop6 a.1)) *
        ∑ b : Fin 64, (u0 ^ (pop6 b.1) * (1 - u0) ^ (6 - pop6 b.1)) *
          (if (b.1 &&& (availO12 a).1) = x.1 then (1 : ℝ) else 0) := by
  unfold reachPo12 availO12
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, apply_ite (Rat.cast (K := ℝ)), Rat.cast_zero, q0Q_cast]
  apply Finset.sum_congr rfl; intro a _
  rw [pop5_eq_pop6 (by omega)]
  congr 1
  apply Finset.sum_congr rfl; intro b _
  unfold u0; split_ifs <;> ring

theorem reachPd0_cast (x : Fin 16) :
    (reachPd0 x : ℝ) =
      ∑ a : Fin 8, (u0 ^ (pop6 a.1) * (1 - u0) ^ (3 - pop6 a.1)) *
        ∑ b : Fin 16, (u0 ^ (pop6 b.1) * (1 - u0) ^ (4 - pop6 b.1)) *
          (if (b.1 &&& (availD a).1) = x.1 then (1 : ℝ) else 0) := by
  unfold reachPd0 availD
  simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, apply_ite (Rat.cast (K := ℝ)), Rat.cast_zero, q0Q_cast]
  apply Finset.sum_congr rfl; intro a _
  rw [pop5_eq_pop6 (by omega)]
  congr 1
  apply Finset.sum_congr rfl; intro b _
  rw [pop5_eq_pop6 (by omega)]
  unfold u0; split_ifs <;> ring

/-! ### Part 4: Finite-box reachability and 2-step exploration induction -/

def starConnected (S O T : Finset Site) : Prop :=
  ∃ o ∈ O, ∃ t ∈ T, Relation.ReflTransGen (fun x y ↦ y ∈ starNbrs x ∧ y ∈ S) o t

def siteConnected (S O T : Finset Site) : Prop :=
  ∃ o ∈ O, ∃ t ∈ T, Relation.ReflTransGen (fun x y ↦ y ∈ neighbors x ∧ y ∈ S) o t

theorem starConnected_mono {S₁ S₂ O₁ O₂ T : Finset Site} (hS : S₁ ⊆ S₂) (hO : O₁ ⊆ O₂)
    (h : starConnected S₁ O₁ T) : starConnected S₂ O₂ T := by
  obtain ⟨o, ho, t, ht, hp⟩ := h
  exact ⟨o, hO ho, t, ht, Relation.ReflTransGen.mono (fun _ _ hs ↦ ⟨hs.1, hS hs.2⟩) _ _ hp⟩

theorem siteConnected_mono {S₁ S₂ O₁ O₂ T : Finset Site} (hS : S₁ ⊆ S₂) (hO : O₁ ⊆ O₂)
    (h : siteConnected S₁ O₁ T) : siteConnected S₂ O₂ T := by
  obtain ⟨o, ho, t, ht, hp⟩ := h
  exact ⟨o, hO ho, t, ht, Relation.ReflTransGen.mono (fun _ _ hs ↦ ⟨hs.1, hS hs.2⟩) _ _ hp⟩

section Exploration
open Classical

noncomputable def starReachProb (W_B : Finset Site) (q : ℝ) (V O T : Finset Site) : ℝ :=
  maskMean (W_B \ V) q (fun aB ↦ if starConnected (O ∪ aB) O T then 1 else 0)

noncomputable def siteReachProb (W_B W_A : Finset Site) (u : ℝ) (V O A_insp T : Finset Site) : ℝ :=
  maskMean (W_A \ A_insp) u (fun aA ↦
    maskMean (W_B \ V) u (fun aB ↦ if siteConnected (O ∪ aB ∪ aA) O T then 1 else 0))

theorem starReachProb_mono_O {W_B V T : Finset Site} {q : unitInterval} {O₁ O₂ : Finset Site}
    (hO : O₁ ⊆ O₂) : starReachProb W_B q V O₁ T ≤ starReachProb W_B q V O₂ T := by
  apply maskMean_mono
  intro aB _
  split_ifs with h1 h2
  · exact le_refl _
  · exact False.elim (h2 (starConnected_mono (Finset.union_subset_union_left hO) hO h1))
  · norm_num
  · exact le_refl _

theorem siteReachProb_mono_O {W_B W_A V A_insp T : Finset Site} {u : unitInterval} {O₁ O₂ : Finset Site}
    (hO : O₁ ⊆ O₂) : siteReachProb W_B W_A u V O₁ A_insp T ≤ siteReachProb W_B W_A u V O₂ A_insp T := by
  apply maskMean_mono; intro aA _
  apply maskMean_mono; intro aB _
  split_ifs with h1 h2
  · exact le_refl _
  · exact False.elim (h2 (siteConnected_mono
      (Finset.union_subset_union_left (Finset.union_subset_union_left hO)) hO h1))
  · norm_num
  · exact le_refl _

theorem starReachProb_le_one (W_B V O T : Finset Site) (q : unitInterval) :
    starReachProb W_B q V O T ≤ 1 := by
  have h1 : (1 : ℝ) = maskMean (W_B \ V) q (fun _ ↦ 1) := by simp
  rw [h1]; apply maskMean_mono; intro _ _; split_ifs <;> norm_num

theorem siteReachProb_nonneg (W_B W_A V O A_insp T : Finset Site) (u : unitInterval) :
    0 ≤ siteReachProb W_B W_A u V O A_insp T := by
  have h0 : (0 : ℝ) = maskMean (W_A \ A_insp) u (fun _ ↦ maskMean (W_B \ V) u (fun _ ↦ 0)) := by
    simp
  rw [h0]; apply maskMean_mono; intro _ _; apply maskMean_mono; intro _ _; split_ifs <;> norm_num

/-- Enlarging the visited set `V ⊆ V'` only decreases `starReachProb`. -/
theorem starReachProb_anti_V {W_B V V' O T : Finset Site} {q : unitInterval} (hVV : V ⊆ V') :
    starReachProb W_B q V' O T ≤ starReachProb W_B q V O T := by
  unfold starReachProb
  have hsp : W_B \ V = (W_B \ V') ∪ ((V' \ V) ∩ W_B) := by
    ext z; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro ⟨hzW, hzV⟩; by_cases hzV' : z ∈ V'
      · exact Or.inr ⟨⟨hzV', hzV⟩, hzW⟩
      · exact Or.inl ⟨hzW, hzV'⟩
    · rintro (⟨hzW, hzV'⟩ | ⟨⟨_, hzV⟩, hzW⟩)
      · exact ⟨hzW, fun h ↦ hzV' (hVV h)⟩
      · exact ⟨hzW, hzV⟩
  have hdj : Disjoint (W_B \ V') ((V' \ V) ∩ W_B) := by
    rw [Finset.disjoint_left]; intro z h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).1
  conv_rhs => rw [hsp, maskMean_union hdj]
  apply maskMean_mono; intro aR _
  have hc : (if starConnected (O ∪ aR) O T then (1 : ℝ) else 0) =
      maskMean ((V' \ V) ∩ W_B) q (fun _ ↦ if starConnected (O ∪ aR) O T then 1 else 0) := by
    simp
  rw [hc]; apply maskMean_mono; intro aE _
  split_ifs with h1 h2
  · exact le_refl _
  · exact False.elim (h2 (starConnected_mono (by
      intro z hz; simp only [Finset.mem_union] at hz ⊢; tauto) Finset.Subset.rfl h1))
  · norm_num
  · exact le_refl _

/-- **Dead-end collapse lemma**: if `v ∈ O`, `v ∉ T`, and all fresh neighbors `F_v = (starNbrs v ∩ W_B) \ V`
are closed (added to `V' = V ∪ F_v`), then removing `v` from `O` preserves `starReachProb` (and
dropping `F_v` from `V'` only increases it). -/
theorem starReachProb_dead_end_collapse {W_B V O T : Finset Site} {v : Site} {q : unitInterval}
    (hvT : v ∉ T) :
    starReachProb W_B q (V ∪ ((starNbrs v ∩ W_B) \ V)) O T ≤
      starReachProb W_B q V (O.erase v) T := by
  refine le_trans ?_ (starReachProb_anti_V (V' := V ∪ ((starNbrs v ∩ W_B) \ V)) Finset.subset_union_left)
  apply maskMean_mono; intro aR haR
  split_ifs with h1 h2
  · exact le_refl _
  · exfalso; apply h2
    obtain ⟨o, ho, t, ht, hp⟩ := h1
    -- Trim the path to start at its last visit to `O`
    have htrim : ∀ x y, Relation.ReflTransGen (fun a b ↦ b ∈ starNbrs a ∧ b ∈ O ∪ aR) x y →
        x ∈ O → y ∈ T → starConnected (O.erase v ∪ aR) (O.erase v) T := by
      intro x y hpath
      induction hpath with
      | refl =>
        intro hxO hxT
        have hxv : x ≠ v := fun h ↦ hvT (h ▸ hxT)
        exact ⟨x, Finset.mem_erase.mpr ⟨hxv, hxO⟩, x, hxT, .refl⟩
      | @tail y z hp_xy hst ih =>
        intro hxO hzT
        by_cases hyO : y ∈ O
        · -- Step from `y ∈ O` to `z ∈ T`
          by_cases hzv : z = v
          · exact False.elim (hvT (hzv ▸ hzT))
          · by_cases hyv : y = v
            · -- `y = v` and `z ∈ starNbrs v ∧ z ∈ O ∪ aR`: `z` cannot be in `aR`!
              subst hyv
              have hz_not_aR : z ∉ aR := by
                intro hzaR
                have hzs := Finset.mem_sdiff.mp (haR hzaR)
                apply hzs.2
                by_cases hzV : z ∈ V
                · exact Finset.mem_union_left _ hzV
                · exact Finset.mem_union_right _
                    (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hst.1, hzs.1⟩, hzV⟩)
              have hzO : z ∈ O := (Finset.mem_union.mp hst.2).elim id (fun h ↦ False.elim (hz_not_aR h))
              exact ⟨z, Finset.mem_erase.mpr ⟨hzv, hzO⟩, z, hzT, .refl⟩
            · have hzS : z ∈ O.erase v ∪ aR := by
                rcases Finset.mem_union.mp hst.2 with hO | ha
                · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hzv, hO⟩)
                · exact Finset.mem_union_right _ ha
              exact ⟨y, Finset.mem_erase.mpr ⟨hyv, hyO⟩, z, hzT,
                Relation.ReflTransGen.single ⟨hst.1, hzS⟩⟩
        · -- `y ∉ O`, so `y ∈ aR`; walk back along `hp_xy` to the last vertex in `O`
          have hwalk : ∀ u w, Relation.ReflTransGen (fun a b ↦ b ∈ starNbrs a ∧ b ∈ O ∪ aR) u w →
              u ∈ O → w ∉ O →
              ∃ o' ∈ O.erase v, Relation.ReflTransGen (fun a b ↦ b ∈ starNbrs a ∧ b ∈ O.erase v ∪ aR) o' w := by
            intro u w hpw
            induction hpw with
            | refl => intro hu hnu; exact False.elim (hnu hu)
            | @tail a c hpa hac iha =>
              intro hu hnc
              have hc_aR : c ∈ aR := (Finset.mem_union.mp hac.2).elim (fun h ↦ False.elim (hnc h)) id
              have hc_S : c ∈ O.erase v ∪ aR := Finset.mem_union_right _ hc_aR
              by_cases haO : a ∈ O
              · have hav : a ≠ v := by
                  intro h; subst h
                  have hcs := Finset.mem_sdiff.mp (haR hc_aR)
                  apply hcs.2
                  by_cases hcV : c ∈ V
                  · exact Finset.mem_union_left _ hcV
                  · exact Finset.mem_union_right _
                      (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hac.1, hcs.1⟩, hcV⟩)
                exact ⟨a, Finset.mem_erase.mpr ⟨hav, haO⟩, Relation.ReflTransGen.single ⟨hac.1, hc_S⟩⟩
              · obtain ⟨o', ho', hp'⟩ := iha hu haO
                exact ⟨o', ho', Relation.ReflTransGen.tail hp' ⟨hac.1, hc_S⟩⟩
          obtain ⟨o', ho', hp'⟩ := hwalk x y hp_xy hxO hyO
          have hzv : z ≠ v := fun h ↦ hvT (h ▸ hzT)
          have hzS : z ∈ O.erase v ∪ aR := by
            rcases Finset.mem_union.mp hst.2 with hO | ha
            · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hzv, hO⟩)
            · exact Finset.mem_union_right _ ha
          exact ⟨o', ho', z, hzT, Relation.ReflTransGen.tail hp' ⟨hst.1, hzS⟩⟩
    exact htrim o t hp ho ht
  · norm_num
  · exact le_refl _

theorem starReachProb_nonneg (W_B : Finset Site) (q : unitInterval) (V O T : Finset Site) :
    0 ≤ starReachProb W_B q V O T := by
  unfold starReachProb
  have h0 : (0 : ℝ) = maskMean (W_B \ V) q (fun _ ↦ 0) := by simp
  rw [h0]
  exact maskMean_mono (W_B \ V) q fun a _ ↦ by split_ifs <;> norm_num

/-- Reusable `starReachProb` two-site peel identity. -/
theorem starReachProb_peel_pair {W_B V O T : Finset Site} {b₁ b₂ : Site}
    (hb₁O : b₁ ∈ O) (hb₂O : b₂ ∈ O) :
    let F := ((starNbrs b₁ ∪ starNbrs b₂) ∩ W_B) \ V
    starReachProb W_B (1 - u0) V O T =
      maskMean F (1 - u0) (fun aF ↦ starReachProb W_B (1 - u0) (V ∪ F) (O ∪ aF) T) := by
  intro F
  have hsp : W_B \ V = F ∪ (W_B \ (V ∪ F)) := by
    ext z; simp only [Finset.mem_union, Finset.mem_sdiff, F, Finset.mem_inter]; tauto
  have hdj : Disjoint F (W_B \ (V ∪ F)) := by
    rw [Finset.disjoint_left]; intro z hzF hzR
    exact (Finset.mem_sdiff.mp hzR).2 (Finset.mem_union_right V hzF)
  unfold starReachProb
  conv_lhs => rw [hsp, maskMean_union hdj]
  apply maskMean_congr; intro aF haF
  apply maskMean_congr; intro aR _
  have hiff : starConnected (O ∪ (aF ∪ aR)) O T ↔ starConnected ((O ∪ aF) ∪ aR) (O ∪ aF) T := by
    rw [Finset.union_assoc]
    constructor
    · exact starConnected_mono (Finset.Subset.refl _) Finset.subset_union_left
    · rintro ⟨o, ho, t, ht, hp⟩
      rcases Finset.mem_union.mp ho with hoO | hoaF
      · exact ⟨o, hoO, t, ht, hp⟩
      · have hob := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (haF hoaF)).1).1
        have hoS : o ∈ O ∪ (aF ∪ aR) := Finset.mem_union_right _ (Finset.mem_union_left _ hoaF)
        rcases Finset.mem_union.mp hob with hob1 | hob2
        · exact ⟨b₁, hb₁O, t, ht, Relation.ReflTransGen.head ⟨hob1, hoS⟩ hp⟩
        · exact ⟨b₂, hb₂O, t, ht, Relation.ReflTransGen.head ⟨hob2, hoS⟩ hp⟩
  exact if_congr hiff rfl rfl

/-- Reusable `siteReachProb` two-site peel lower bound. -/
theorem siteReachProb_peel_pair {W_B W_A V O A_insp T F A_used : Finset Site} {b₁ b₂ : Site}
    (hb₁O : b₁ ∈ O) (hb₂O : b₂ ∈ O) (hF_sub : F ⊆ W_B \ V) (hA_sub : A_used ⊆ W_A \ A_insp)
    (hA_nbr : A_used ⊆ neighbors b₁ ∪ neighbors b₂) :
    maskMean A_used u0 (fun aA ↦ maskMean F u0 (fun aF ↦
      siteReachProb W_B W_A u0 (V ∪ F)
        (O ∪ F.filter (fun b' ↦ b' ∈ aF ∧ ∃ a ∈ A_used, a ∈ aA ∧ a ∈ neighbors b'))
        (A_insp ∪ A_used) T)) ≤
    siteReachProb W_B W_A u0 V O A_insp T := by
  have hWV_split : W_B \ V = F ∪ (W_B \ (V ∪ F)) := by
    ext z; simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hzW, hzV⟩; by_cases hzF : z ∈ F
      · exact Or.inl hzF
      · exact Or.inr ⟨hzW, by simp [hzV, hzF]⟩
    · rintro (hzF | ⟨hzW, hzVF⟩)
      · exact Finset.mem_sdiff.mp (hF_sub hzF)
      · exact ⟨hzW, fun h ↦ hzVF (Or.inl h)⟩
  have hWV_disj : Disjoint F (W_B \ (V ∪ F)) := by
    rw [Finset.disjoint_left]; intro z hzF hzR
    exact (Finset.mem_sdiff.mp hzR).2 (Finset.mem_union_right V hzF)
  have hWA_split : W_A \ A_insp = A_used ∪ (W_A \ (A_insp ∪ A_used)) := by
    ext a; simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨haW, haI⟩; by_cases haU : a ∈ A_used
      · exact Or.inl haU
      · exact Or.inr ⟨haW, by simp [haI, haU]⟩
    · rintro (haU | ⟨haW, haIU⟩)
      · exact Finset.mem_sdiff.mp (hA_sub haU)
      · exact ⟨haW, fun h ↦ haIU (Or.inl h)⟩
  have hWA_disj : Disjoint A_used (W_A \ (A_insp ∪ A_used)) := by
    rw [Finset.disjoint_left]; intro a haU haR
    exact (Finset.mem_sdiff.mp haR).2 (Finset.mem_union_right A_insp haU)
  unfold siteReachProb
  conv_rhs => rw [hWA_split, maskMean_union hWA_disj]
  apply maskMean_mono (p := u0I); intro aA haA
  have hswap :
      maskMean (W_A \ (A_insp ∪ A_used)) u0 (fun aAR ↦
        maskMean (W_B \ V) u0 (fun aB ↦
          if siteConnected (O ∪ aB ∪ (aA ∪ aAR)) O T then (1 : ℝ) else 0)) =
      maskMean F u0 (fun aF ↦
        maskMean (W_A \ (A_insp ∪ A_used)) u0 (fun aAR ↦
          maskMean (W_B \ (V ∪ F)) u0 (fun aBR ↦
            if siteConnected (O ∪ (aF ∪ aBR) ∪ (aA ∪ aAR)) O T then (1 : ℝ) else 0))) := by
    have h1 : ∀ aAR ⊆ W_A \ (A_insp ∪ A_used),
        maskMean (W_B \ V) u0 (fun aB ↦
          if siteConnected (O ∪ aB ∪ (aA ∪ aAR)) O T then (1 : ℝ) else 0) =
        maskMean F u0 (fun aF ↦ maskMean (W_B \ (V ∪ F)) u0 (fun aBR ↦
          if siteConnected (O ∪ (aF ∪ aBR) ∪ (aA ∪ aAR)) O T then (1 : ℝ) else 0)) := by
      intro aAR _; rw [hWV_split, maskMean_union hWV_disj]
    rw [maskMean_congr h1]
    set g : Finset Site → Finset Site → ℝ := fun aAR aF ↦
      maskMean (W_B \ (V ∪ F)) u0 (fun aBR ↦
        if siteConnected (O ∪ (aF ∪ aBR) ∪ (aA ∪ aAR)) O T then (1 : ℝ) else 0)
    change maskMean (W_A \ (A_insp ∪ A_used)) u0 (fun aAR ↦ maskMean F u0 (fun aF ↦ g aAR aF)) =
      maskMean F u0 (fun aF ↦ maskMean (W_A \ (A_insp ∪ A_used)) u0 (fun aAR ↦ g aAR aF))
    unfold maskMean; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro aF _
    apply Finset.sum_congr rfl; intro aAR _; ring
  rw [hswap]
  apply maskMean_mono (p := u0I); intro aF haF
  apply maskMean_mono (p := u0I); intro aAR _
  apply maskMean_mono (p := u0I); intro aBR _
  set X := F.filter (fun b' ↦ b' ∈ aF ∧ ∃ a ∈ A_used, a ∈ aA ∧ a ∈ neighbors b')
  have himp : siteConnected (O ∪ X ∪ aBR ∪ aAR) (O ∪ X) T →
      siteConnected (O ∪ (aF ∪ aBR) ∪ (aA ∪ aAR)) O T := by
    rintro ⟨o, ho, t, ht, hp⟩
    have hS : O ∪ X ∪ aBR ∪ aAR ⊆ O ∪ (aF ∪ aBR) ∪ (aA ∪ aAR) := by
      intro z hz; simp only [Finset.mem_union] at hz ⊢
      rcases hz with ((hzO | hzX) | hzBR) | hzAR
      · exact Or.inl (Or.inl hzO)
      · exact Or.inl (Or.inr (Or.inl (Finset.mem_filter.mp hzX).2.1))
      · exact Or.inl (Or.inr (Or.inr hzBR))
      · exact Or.inr (Or.inr hzAR)
    have hp' : Relation.ReflTransGen (fun x y ↦ y ∈ neighbors x ∧ y ∈ O ∪ (aF ∪ aBR) ∪ (aA ∪ aAR)) o t :=
      Relation.ReflTransGen.mono (fun _ _ hs ↦ ⟨hs.1, hS hs.2⟩) _ _ hp
    rcases Finset.mem_union.mp ho with hoO | hoX
    · exact ⟨o, hoO, t, ht, hp'⟩
    · obtain ⟨_, hoaF, a, ha_used, ha_aA, ha_nbr⟩ := Finset.mem_filter.mp hoX
      have ha_S : a ∈ O ∪ (aF ∪ aBR) ∪ (aA ∪ aAR) :=
        Finset.mem_union_right _ (Finset.mem_union_left _ ha_aA)
      have ho_S : o ∈ O ∪ (aF ∪ aBR) ∪ (aA ∪ aAR) :=
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ hoaF))
      rcases Finset.mem_union.mp (hA_nbr ha_used) with ha_b1 | ha_b2
      · exact ⟨b₁, hb₁O, t, ht,
          Relation.ReflTransGen.head ⟨ha_b1, ha_S⟩ (Relation.ReflTransGen.head ⟨neighbors_symm'.mp ha_nbr, ho_S⟩ hp')⟩
      · exact ⟨b₂, hb₂O, t, ht,
          Relation.ReflTransGen.head ⟨ha_b2, ha_S⟩ (Relation.ReflTransGen.head ⟨neighbors_symm'.mp ha_nbr, ho_S⟩ hp')⟩
  split_ifs with h1 h2
  · exact le_refl _
  · exact False.elim (h2 (himp h1))
  · norm_num
  · exact le_refl _

theorem siteReachProb_peel_pair_template {nA nB : ℕ} {sA : Fin nA → Site} {sB : Fin nB → Site}
    (hsA : Function.Injective sA) (hsB : Function.Injective sB) (hnA : nA ≤ 6) (hnB : nB ≤ 6)
    {W_B W_A V O A_insp T F : Finset Site} {b₁ b₂ : Site}
    (hb₁O : b₁ ∈ O) (hb₂O : b₂ ∈ O) (hF_sub : F ⊆ W_B \ V) (hF_img : F ⊆ Finset.univ.image sB)
    (hA_disj : Disjoint ((neighbors b₁ ∪ neighbors b₂).filter (fun a ↦ ∃ z ∈ F, a ∈ neighbors z)) A_insp)
    (hWA1 : neighbors b₁ ⊆ W_A) (hWA2 : neighbors b₂ ⊆ W_A)
    (hsA_nbr : ∀ i, sA i ∈ neighbors b₁ ∪ neighbors b₂)
    (hA_img : ((neighbors b₁ ∪ neighbors b₂).filter (fun a ↦ ∃ z ∈ F, a ∈ neighbors z)) ⊆ Finset.univ.image sA)
    (avail : Fin (2 ^ nA) → Fin (2 ^ nB))
    (havail : ∀ mA j, bitK (avail mA) j = true ↔ ∃ a ∈ decodeK sA mA, a ∈ neighbors (sB j))
    (P : Fin (2 ^ nB) → ℚ)
    (hP : ∀ x, (P x : ℝ) = ∑ a : Fin (2 ^ nA), (u0 ^ (pop6 a.1) * (1 - u0) ^ (nA - pop6 a.1)) *
      ∑ b' : Fin (2 ^ nB), (u0 ^ (pop6 b'.1) * (1 - u0) ^ (nB - pop6 b'.1)) *
        (if (b'.1 &&& (avail a).1) = x.1 then (1 : ℝ) else 0)) :
    ∑ x : Fin (2 ^ nB), (P x : ℝ) *
      siteReachProb W_B W_A u0 (V ∪ F) (O ∪ (decodeK sB x ∩ F))
        (A_insp ∪ ((neighbors b₁ ∪ neighbors b₂).filter (fun a ↦ ∃ z ∈ F, a ∈ neighbors z))) T ≤
    siteReachProb W_B W_A u0 V O A_insp T := by
  set A_used := (neighbors b₁ ∪ neighbors b₂).filter (fun a ↦ ∃ z ∈ F, a ∈ neighbors z)
  have hA_sub : A_used ⊆ W_A \ A_insp := fun a ha ↦
    Finset.mem_sdiff.mpr ⟨Finset.union_subset hWA1 hWA2 (Finset.mem_filter.mp ha).1,
      Finset.disjoint_left.mp hA_disj ha⟩
  have hA_nbr : A_used ⊆ neighbors b₁ ∪ neighbors b₂ := fun a ha ↦ (Finset.mem_filter.mp ha).1
  refine le_trans ?_ (siteReachProb_peel_pair hb₁O hb₂O hF_sub hA_sub hA_nbr)
  have hsum_eq :
      (∑ x : Fin (2 ^ nB), (P x : ℝ) *
        siteReachProb W_B W_A u0 (V ∪ F) (O ∪ (decodeK sB x ∩ F)) (A_insp ∪ A_used) T) =
      maskMean (Finset.univ.image sA) u0 (fun aA ↦
        maskMean (Finset.univ.image sB) u0 (fun aB ↦
          siteReachProb W_B W_A u0 (V ∪ F)
            (O ∪ (((Finset.univ.image sB).filter (fun b' ↦ b' ∈ aB ∧ ∃ a ∈ aA, a ∈ neighbors b')) ∩ F))
            (A_insp ∪ A_used) T)) := by
    have hreach := maskMean_finK_reach hsA hsB hnA hnB avail havail
      (fun x ↦ siteReachProb W_B W_A u0 (V ∪ F) (O ∪ (decodeK sB x ∩ F)) (A_insp ∪ A_used) T)
    simp_rw [← hP] at hreach
    rw [← hreach]
    apply maskMean_congr; intro aA _
    apply maskMean_congr; intro aB _
    congr 1; congr 1; congr 1
    rw [decodeK_encodeK (Finset.filter_subset _ _)]
  rw [hsum_eq, maskMean_sub_embed hA_img]
  apply maskMean_mono (p := u0I); intro aA haA
  rw [maskMean_sub_embed hF_img]
  apply maskMean_mono (p := u0I); intro aB _
  apply siteReachProb_mono_O (u := u0I)
  apply Finset.union_subset_union_right
  intro z hz
  simp only [Finset.mem_inter, Finset.mem_filter] at hz ⊢
  obtain ⟨⟨_, hzB, a, haA_mem, haz⟩, hzF⟩ := hz
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (haA haA_mem)
  have ha_used : sA i ∈ A_used := Finset.mem_filter.mpr ⟨hsA_nbr i, z, hzF, haz⟩
  exact ⟨hzF, ⟨hzB, hzF⟩, sA i, ha_used, ⟨haA_mem, ha_used⟩, haz⟩

/-- Reusable `starReachProb` single-site peel identity. -/
theorem starReachProb_peel {W_B V O T : Finset Site} {b : Site} (hbO : b ∈ O) :
    let F := (starNbrs b ∩ W_B) \ V
    starReachProb W_B (1 - u0) V O T =
      maskMean F (1 - u0) (fun aF ↦ starReachProb W_B (1 - u0) (V ∪ F) (O ∪ aF) T) := by
  intro F
  have hsp : W_B \ V = F ∪ (W_B \ (V ∪ F)) := by
    ext z; simp only [Finset.mem_union, Finset.mem_sdiff, F, Finset.mem_inter]; tauto
  have hdj : Disjoint F (W_B \ (V ∪ F)) := by
    rw [Finset.disjoint_left]; intro z hzF hzR
    exact (Finset.mem_sdiff.mp hzR).2 (Finset.mem_union_right V hzF)
  unfold starReachProb
  conv_lhs => rw [hsp, maskMean_union hdj]
  apply maskMean_congr; intro aF haF
  apply maskMean_congr; intro aR _
  have hiff : starConnected (O ∪ (aF ∪ aR)) O T ↔ starConnected ((O ∪ aF) ∪ aR) (O ∪ aF) T := by
    rw [Finset.union_assoc]
    constructor
    · exact starConnected_mono (Finset.Subset.refl _) Finset.subset_union_left
    · rintro ⟨o, ho, t, ht, hp⟩
      rcases Finset.mem_union.mp ho with hoO | hoaF
      · exact ⟨o, hoO, t, ht, hp⟩
      · have hob : o ∈ starNbrs b := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (haF hoaF)).1).1
        have hoS : o ∈ O ∪ (aF ∪ aR) := Finset.mem_union_right _ (Finset.mem_union_left _ hoaF)
        exact ⟨b, hbO, t, ht, Relation.ReflTransGen.head ⟨hob, hoS⟩ hp⟩
  exact if_congr hiff rfl rfl

/-- Reusable `siteReachProb` single-site peel lower bound. -/
theorem siteReachProb_peel {W_B W_A V O A_insp T F A_used : Finset Site} {b : Site}
    (hbO : b ∈ O) (hF_sub : F ⊆ W_B \ V) (hA_sub : A_used ⊆ W_A \ A_insp)
    (hA_nbr : A_used ⊆ neighbors b) :
    maskMean A_used u0 (fun aA ↦ maskMean F u0 (fun aF ↦
      siteReachProb W_B W_A u0 (V ∪ F)
        (O ∪ F.filter (fun b' ↦ b' ∈ aF ∧ ∃ a ∈ A_used, a ∈ aA ∧ a ∈ neighbors b'))
        (A_insp ∪ A_used) T)) ≤
    siteReachProb W_B W_A u0 V O A_insp T := by
  have hWV_split : W_B \ V = F ∪ (W_B \ (V ∪ F)) := by
    ext z; simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨hzW, hzV⟩; by_cases hzF : z ∈ F
      · exact Or.inl hzF
      · exact Or.inr ⟨hzW, by simp [hzV, hzF]⟩
    · rintro (hzF | ⟨hzW, hzVF⟩)
      · exact Finset.mem_sdiff.mp (hF_sub hzF)
      · exact ⟨hzW, fun h ↦ hzVF (Or.inl h)⟩
  have hWV_disj : Disjoint F (W_B \ (V ∪ F)) := by
    rw [Finset.disjoint_left]; intro z hzF hzR
    exact (Finset.mem_sdiff.mp hzR).2 (Finset.mem_union_right V hzF)
  have hWA_split : W_A \ A_insp = A_used ∪ (W_A \ (A_insp ∪ A_used)) := by
    ext a; simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨haW, haI⟩; by_cases haU : a ∈ A_used
      · exact Or.inl haU
      · exact Or.inr ⟨haW, by simp [haI, haU]⟩
    · rintro (haU | ⟨haW, haIU⟩)
      · exact Finset.mem_sdiff.mp (hA_sub haU)
      · exact ⟨haW, fun h ↦ haIU (Or.inl h)⟩
  have hWA_disj : Disjoint A_used (W_A \ (A_insp ∪ A_used)) := by
    rw [Finset.disjoint_left]; intro a haU haR
    exact (Finset.mem_sdiff.mp haR).2 (Finset.mem_union_right A_insp haU)
  unfold siteReachProb
  conv_rhs => rw [hWA_split, maskMean_union hWA_disj]
  apply maskMean_mono (p := u0I); intro aA haA
  have hswap :
      maskMean (W_A \ (A_insp ∪ A_used)) u0 (fun aAR ↦
        maskMean (W_B \ V) u0 (fun aB ↦
          if siteConnected (O ∪ aB ∪ (aA ∪ aAR)) O T then (1 : ℝ) else 0)) =
      maskMean F u0 (fun aF ↦
        maskMean (W_A \ (A_insp ∪ A_used)) u0 (fun aAR ↦
          maskMean (W_B \ (V ∪ F)) u0 (fun aBR ↦
            if siteConnected (O ∪ (aF ∪ aBR) ∪ (aA ∪ aAR)) O T then (1 : ℝ) else 0))) := by
    have h1 : ∀ aAR ⊆ W_A \ (A_insp ∪ A_used),
        maskMean (W_B \ V) u0 (fun aB ↦
          if siteConnected (O ∪ aB ∪ (aA ∪ aAR)) O T then (1 : ℝ) else 0) =
        maskMean F u0 (fun aF ↦ maskMean (W_B \ (V ∪ F)) u0 (fun aBR ↦
          if siteConnected (O ∪ (aF ∪ aBR) ∪ (aA ∪ aAR)) O T then (1 : ℝ) else 0)) := by
      intro aAR _; rw [hWV_split, maskMean_union hWV_disj]
    rw [maskMean_congr h1]
    set g : Finset Site → Finset Site → ℝ := fun aAR aF ↦
      maskMean (W_B \ (V ∪ F)) u0 (fun aBR ↦
        if siteConnected (O ∪ (aF ∪ aBR) ∪ (aA ∪ aAR)) O T then (1 : ℝ) else 0)
    change maskMean (W_A \ (A_insp ∪ A_used)) u0 (fun aAR ↦ maskMean F u0 (fun aF ↦ g aAR aF)) =
      maskMean F u0 (fun aF ↦ maskMean (W_A \ (A_insp ∪ A_used)) u0 (fun aAR ↦ g aAR aF))
    unfold maskMean; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro aF _
    apply Finset.sum_congr rfl; intro aAR _; ring
  rw [hswap]
  apply maskMean_mono (p := u0I); intro aF haF
  apply maskMean_mono (p := u0I); intro aAR _
  apply maskMean_mono (p := u0I); intro aBR _
  set X := F.filter (fun b' ↦ b' ∈ aF ∧ ∃ a ∈ A_used, a ∈ aA ∧ a ∈ neighbors b')
  have himp : siteConnected (O ∪ X ∪ aBR ∪ aAR) (O ∪ X) T →
      siteConnected (O ∪ (aF ∪ aBR) ∪ (aA ∪ aAR)) O T := by
    rintro ⟨o, ho, t, ht, hp⟩
    have hS : O ∪ X ∪ aBR ∪ aAR ⊆ O ∪ (aF ∪ aBR) ∪ (aA ∪ aAR) := by
      intro z hz; simp only [Finset.mem_union] at hz ⊢
      rcases hz with ((hzO | hzX) | hzBR) | hzAR
      · exact Or.inl (Or.inl hzO)
      · exact Or.inl (Or.inr (Or.inl (Finset.mem_filter.mp hzX).2.1))
      · exact Or.inl (Or.inr (Or.inr hzBR))
      · exact Or.inr (Or.inr hzAR)
    have hp' : Relation.ReflTransGen (fun x y ↦ y ∈ neighbors x ∧ y ∈ O ∪ (aF ∪ aBR) ∪ (aA ∪ aAR)) o t :=
      Relation.ReflTransGen.mono (fun _ _ hs ↦ ⟨hs.1, hS hs.2⟩) _ _ hp
    rcases Finset.mem_union.mp ho with hoO | hoX
    · exact ⟨o, hoO, t, ht, hp'⟩
    · obtain ⟨_, hoaF, a, ha_used, ha_aA, ha_nbr⟩ := Finset.mem_filter.mp hoX
      have ha_b : a ∈ neighbors b := hA_nbr ha_used
      have ha_S : a ∈ O ∪ (aF ∪ aBR) ∪ (aA ∪ aAR) :=
        Finset.mem_union_right _ (Finset.mem_union_left _ ha_aA)
      have ho_S : o ∈ O ∪ (aF ∪ aBR) ∪ (aA ∪ aAR) :=
        Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ hoaF))
      exact ⟨b, hbO, t, ht, Relation.ReflTransGen.head ⟨ha_b, ha_S⟩
        (Relation.ReflTransGen.head ⟨neighbors_symm'.mp ha_nbr, ho_S⟩ hp')⟩
  split_ifs with h1 h2
  · exact le_refl _
  · exact False.elim (h2 (himp h1))
  · norm_num
  · exact le_refl _

/-- Embedding a subset `F ⊆ Finset.univ.image sB` and `A_used ⊆ Finset.univ.image sA` into the
canonical `reachP` sum on `Fin (2 ^ nB)`. -/
theorem siteReachProb_peel_template {nA nB : ℕ}
    {W_B W_A V O A_insp T F : Finset Site} {b : Site}
    {sA : Fin nA → Site} {sB : Fin nB → Site}
    (hsA : Function.Injective sA) (hsB : Function.Injective sB)
    (hnA : nA ≤ 6) (hnB : nB ≤ 6)
    (hbO : b ∈ O) (hF_sub : F ⊆ W_B \ V) (hF_img : F ⊆ Finset.univ.image sB)
    (hA_disj : Disjoint ((neighbors b).filter (fun a ↦ ∃ b' ∈ F, a ∈ neighbors b')) A_insp)
    (hA_WA : ∀ a ∈ neighbors b, a ∈ W_A)
    (hsA_nbr : ∀ i, sA i ∈ neighbors b)
    (hA_img : (neighbors b).filter (fun a ↦ ∃ b' ∈ F, a ∈ neighbors b') ⊆ Finset.univ.image sA)
    (avail : Fin (2 ^ nA) → Fin (2 ^ nB))
    (havail : ∀ mA j, bitK (avail mA) j = true ↔ ∃ a ∈ decodeK sA mA, a ∈ neighbors (sB j))
    (P : Fin (2 ^ nB) → ℚ)
    (hP : ∀ x, (P x : ℝ) = ∑ a : Fin (2 ^ nA), (u0 ^ (pop6 a.1) * (1 - u0) ^ (nA - pop6 a.1)) *
      ∑ m : Fin (2 ^ nB), (u0 ^ (pop6 m.1) * (1 - u0) ^ (nB - pop6 m.1)) *
        (if (m.1 &&& (avail a).1) = x.1 then (1 : ℝ) else 0)) :
    ∑ x : Fin (2 ^ nB), (P x : ℝ) *
      siteReachProb W_B W_A u0 (V ∪ F) (O ∪ (decodeK sB x ∩ F))
        (A_insp ∪ (neighbors b).filter (fun a ↦ ∃ b' ∈ F, a ∈ neighbors b')) T ≤
    siteReachProb W_B W_A u0 V O A_insp T := by
  set A_used := (neighbors b).filter (fun a ↦ ∃ b' ∈ F, a ∈ neighbors b')
  have hA_sub : A_used ⊆ W_A \ A_insp := fun a ha ↦
    Finset.mem_sdiff.mpr ⟨hA_WA a (Finset.mem_filter.mp ha).1, Finset.disjoint_left.mp hA_disj ha⟩
  have hA_nbr : A_used ⊆ neighbors b := fun a ha ↦ (Finset.mem_filter.mp ha).1
  refine le_trans ?_ (siteReachProb_peel hbO hF_sub hA_sub hA_nbr)
  have hL :
      (∑ x : Fin (2 ^ nB), (P x : ℝ) *
        siteReachProb W_B W_A u0 (V ∪ F) (O ∪ (decodeK sB x ∩ F)) (A_insp ∪ A_used) T) =
      maskMean (Finset.univ.image sA) u0 (fun aA ↦
        maskMean (Finset.univ.image sB) u0 (fun aB ↦
          siteReachProb W_B W_A u0 (V ∪ F)
            (O ∪ (((Finset.univ.image sB).filter (fun b' ↦ b' ∈ aB ∧ ∃ a ∈ aA, a ∈ neighbors b')) ∩ F))
            (A_insp ∪ A_used) T)) := by
    have hreach := maskMean_finK_reach hsA hsB hnA hnB avail havail
      (fun x ↦ siteReachProb W_B W_A u0 (V ∪ F) (O ∪ (decodeK sB x ∩ F)) (A_insp ∪ A_used) T)
    simp_rw [← hP] at hreach
    rw [← hreach]
    apply maskMean_congr; intro aA _
    apply maskMean_congr; intro aB _
    congr 1; congr 1; congr 1
    exact decodeK_encodeK (Finset.filter_subset _ _)
  rw [hL]
  rw [maskMean_sub_embed hA_img]
  apply maskMean_mono (p := u0I); intro aA haA
  rw [maskMean_sub_embed hF_img]
  apply maskMean_mono (p := u0I); intro aB _
  apply siteReachProb_mono_O (u := u0I)
  apply Finset.union_subset_union_right
  intro z hz
  simp only [Finset.mem_inter, Finset.mem_filter] at hz ⊢
  obtain ⟨⟨_, hzB, a, haA_mem, haz⟩, hzF⟩ := hz
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (haA haA_mem)
  have ha_used : sA i ∈ A_used := Finset.mem_filter.mpr ⟨hsA_nbr i, z, hzF, haz⟩
  exact ⟨hzF, ⟨hzB, hzF⟩, sA i, ha_used, ⟨haA_mem, ha_used⟩, haz⟩

/-- Bit-level helpers for `dropBit`, `projO`, `projD`, `unproj*`, and `isUnexp`. -/
private def dropFin (drop : Fin 3) (j : Fin 4) : Fin 5 :=
  ⟨if j.1 < drop.1 then j.1 else j.1 + 1, by split_ifs <;> omega⟩

private theorem dropFin_inj (drop : Fin 3) : Function.Injective (dropFin drop) := by
  intro i j h; fin_cases drop <;> fin_cases i <;> fin_cases j <;> simp [dropFin] at h ⊢

private theorem dropFin_ne (drop : Fin 3) (j : Fin 4) : (dropFin drop j).1 ≠ drop.1 := by
  fin_cases drop <;> fin_cases j <;> simp [dropFin]

private theorem decodeK_dropBit {s5 : Fin 5 → Site} (_hs5 : Function.Injective s5)
    (drop : Fin 3) (x : Fin 32) {F : Finset Site}
    (_hF : F ⊆ Finset.univ.image s5) (hnd : s5 ⟨drop.1, by omega⟩ ∉ F) :
    decodeK s5 x ∩ F = decodeK (s5 ∘ dropFin drop) (dropBit drop.1 x) ∩ F := by
  ext z; simp only [Finset.mem_inter, decodeK, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, hzF⟩
    have hjne : j.1 ≠ drop.1 := fun h ↦ hnd (by have heq : j = ⟨drop.1, by omega⟩ := Fin.ext h; rwa [← heq])
    have hbit : ∀ j' : Fin 4, dropFin drop j' = j → bitK (dropBit drop.1 x) j' = true := by
      intro j' hj'
      have h1 : ∀ (d : Fin 3) (m : Fin 32) (i : Fin 4),
          bitK (dropBit d.1 m) i = bitK m (dropFin d i) := by
        decide
      rw [h1, hj']; exact hj
    refine ⟨⟨⟨if j.1 < drop.1 then j.1 else j.1 - 1, by split_ifs <;> omega⟩, ?_, ?_⟩, hzF⟩
    · apply hbit; apply Fin.ext; simp only [dropFin]; split_ifs <;> omega
    · simp only [Function.comp_apply]; congr 1; apply Fin.ext; simp only [dropFin]; split_ifs <;> omega
  · rintro ⟨⟨i, hi, rfl⟩, hzF⟩
    have h1 : ∀ (d : Fin 3) (m : Fin 32) (i : Fin 4),
        bitK (dropBit d.1 m) i = bitK m (dropFin d i) := by
      decide
    rw [h1] at hi
    exact ⟨⟨dropFin drop i, hi, rfl⟩, hzF⟩

/-- 1-step domination on `F ⊆ Finset.univ.image s5` when one of the 5 sites is missing (`F ⊊ S5`). -/
private theorem step4_dom_core {sA : Fin 3 → Site} {s5 : Fin 5 → Site}
    (_hsA : Function.Injective sA) (hs5 : Function.Injective s5)
    (_havail : ∀ mA j, bitK (availS5 mA) j = true ↔ ∃ a ∈ decodeK sA mA, a ∈ neighbors (s5 j))
    (drop : Fin 3) (F : Finset Site)
    (hF_sub : F ⊆ Finset.univ.image s5) (hnd : s5 ⟨drop.1, by omega⟩ ∉ F)
    (g h : Finset Site → ℝ) (hg_nn : ∀ Y, Y ⊆ F → 0 ≤ g Y)
    (hg_mono : ∀ Y₁ Y₂, Y₁ ⊆ Y₂ → Y₂ ⊆ F → g Y₁ ≤ g Y₂)
    (hgh : ∀ Y X, Y ⊆ X → X ⊆ F → g Y ≤ h X) :
    maskMean F (1 - u0) g ≤
      ∑ x : Fin 32, (reachP5 x : ℝ) * h (decodeK s5 x ∩ F) := by
  have hF4 : F ⊆ Finset.univ.image (s5 ∘ dropFin drop) := by
    intro z hz
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hF_sub hz)
    have hjne : j.1 ≠ drop.1 := fun h ↦ hnd (by have heq : j = ⟨drop.1, by omega⟩ := Fin.ext h; rwa [← heq])
    refine Finset.mem_image.mpr ⟨⟨if j.1 < drop.1 then j.1 else j.1 - 1, by split_ifs <;> omega⟩, Finset.mem_univ _, ?_⟩
    simp only [Function.comp_apply]; congr 1; apply Fin.ext; simp only [dropFin]; split_ifs <;> omega
  have hs4 : Function.Injective (s5 ∘ dropFin drop) := hs5.comp (dropFin_inj drop)
  rw [maskMean_sub_embed hF4, maskMean_finK_targetQ hs4 (by omega)]
  have hR_eq :
      (∑ x : Fin 32, (reachP5 x : ℝ) * h (decodeK s5 x ∩ F)) =
      ∑ x4 : Fin 16, (reachP4 drop.1 x4 : ℝ) * h (decodeK (s5 ∘ dropFin drop) x4 ∩ F) := by
    have h1 : ∀ x : Fin 32, h (decodeK s5 x ∩ F) =
        h (decodeK (s5 ∘ dropFin drop) (dropBit drop.1 x) ∩ F) := fun x ↦ by
      rw [decodeK_dropBit hs5 drop x hF_sub hnd]
    simp_rw [h1]
    calc ∑ x : Fin 32, (reachP5 x : ℝ) * h (decodeK (s5 ∘ dropFin drop) (dropBit drop.1 x) ∩ F)
        = ∑ x : Fin 32, ∑ x4 : Fin 16,
            if dropBit drop.1 x = x4 then (reachP5 x : ℝ) * h (decodeK (s5 ∘ dropFin drop) x4 ∩ F) else 0 := by
          apply Finset.sum_congr rfl; intro x _; simp
      _ = ∑ x4 : Fin 16, ∑ x : Fin 32,
            if dropBit drop.1 x = x4 then (reachP5 x : ℝ) * h (decodeK (s5 ∘ dropFin drop) x4 ∩ F) else 0 := by
          rw [Finset.sum_comm]
      _ = _ := by
          apply Finset.sum_congr rfl; intro x4 _
          unfold reachP4
          simp only [Rat.cast_sum, apply_ite (Rat.cast (K := ℝ)), Rat.cast_zero, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro x _; split_ifs <;> ring
  rw [hR_eq]
  have hgnn : ∀ y : Fin 16, 0 ≤ g (decodeK (s5 ∘ dropFin drop) y ∩ F) := fun y ↦
    hg_nn _ Finset.inter_subset_right
  have hgmo : ∀ x y : Fin 16, bitSub y x = true →
      g (decodeK (s5 ∘ dropFin drop) y ∩ F) ≤ g (decodeK (s5 ∘ dropFin drop) x ∩ F) := fun x y hxy ↦
    hg_mono _ _ (Finset.inter_subset_inter_right ((decodeK_subset_iff hs4 y x).mpr hxy)) Finset.inter_subset_right
  have hle : ∀ x : Fin 16, g (decodeK (s5 ∘ dropFin drop) x ∩ F) ≤ h (decodeK (s5 ∘ dropFin drop) x ∩ F) := fun x ↦
    hgh _ _ Finset.Subset.rfl Finset.inter_subset_right
  fin_cases drop
  · exact dom4_d0 _ _ hgnn hgmo hle
  · exact dom4_d1 _ _ hgnn hgmo hle
  · exact dom4_d2 _ _ hgnn hgmo hle

/-- Mirror reversal on `Fin 5` and `Fin 3` (swapping `0 ↔ 4` and `1 ↔ 3` in `S5_rot`). -/
private def rev5F (j : Fin 5) : Fin 5 := ⟨4 - j.1, by omega⟩
private def rev3F (i : Fin 3) : Fin 3 := ⟨2 - i.1, by omega⟩

private theorem rev5F_inj : Function.Injective rev5F := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp [rev5F] at h ⊢

private theorem rev3F_inj : Function.Injective rev3F := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp [rev3F] at h ⊢

private theorem availS5_rev_iff (b : Site) (k : Fin 4) (mA : Fin 8) (j : Fin 5) :
    bitK (availS5 mA) j = true ↔
      ∃ a ∈ decodeK (A3_rot b k ∘ rev3F) mA, a ∈ neighbors ((S5_rot b k ∘ rev5F) j) :=
  avail_iff_generic (fun b k ↦ A3_rot b k ∘ rev3F) (fun b k ↦ S5_rot b k ∘ rev5F) availS5
    (fun i j ↦ by
      obtain ⟨bx, by_⟩ := b; fin_cases k <;> fin_cases i <;> fin_cases j <;>
        simp [A3_rot, S5_rot, rev3F, rev5F, shiftRot, rot90, neighbors, Prod.mk.injEq] <;> omega)
    (fun mA j ↦ by clear b; revert k mA j; decide +kernel) mA j

/-- Neighbor containment for `S5_rot`, `N2_o1_rot`, `N2_o3_rot`, `N2_d0_rot`, `N2_d4_rot`. -/
private theorem S5_rot_nbr_in_A3 (b : Site) (k : Fin 4) (j : Fin 5) {a : Site}
    (ha1 : a ∈ neighbors b) (ha2 : a ∈ neighbors (S5_rot b k j)) :
    a ∈ Finset.univ.image (A3_rot b k) := by
  obtain ⟨bx, by_⟩ := b; obtain ⟨ax, ay⟩ := a
  fin_cases k <;> fin_cases j <;>
    (simp only [S5_rot, shiftRot, rot90, neighbors, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq] at ha1 ha2;
     rw [Finset.mem_image];
     rcases ha1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
     rcases ha2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
     first
     | omega
     | exact ⟨0, Finset.mem_univ _, by simp [A3_rot, shiftRot, rot90]; omega⟩
     | exact ⟨1, Finset.mem_univ _, by simp [A3_rot, shiftRot, rot90]; omega⟩
     | exact ⟨2, Finset.mem_univ _, by simp [A3_rot, shiftRot, rot90]; omega⟩)

private theorem N2_nbr_in_A2_origin :
    ∀ k : Fin 4,
      (∀ j : Fin 3, ∀ a ∈ neighbors (S5_rot (0, 0) k 1), a ∈ neighbors (N2_o1_rot (0, 0) k j) →
        a ∈ Finset.univ.image (A2_o1_rot (0, 0) k)) ∧
      (∀ j : Fin 3, ∀ a ∈ neighbors (S5_rot (0, 0) k 3), a ∈ neighbors (N2_o3_rot (0, 0) k j) →
        a ∈ Finset.univ.image (A2_o3_rot (0, 0) k)) ∧
      (∀ j : Fin 4, ∀ a ∈ neighbors (S5_rot (0, 0) k 0), a ∈ neighbors (N2_d0_rot (0, 0) k j) →
        a ∈ Finset.univ.image (A2_d0_rot (0, 0) k)) ∧
      (∀ j : Fin 4, ∀ a ∈ neighbors (S5_rot (0, 0) k 4), a ∈ neighbors (N2_d4_rot (0, 0) k j) →
        a ∈ Finset.univ.image (A2_d4_rot (0, 0) k)) := by
  decide

private theorem shift_N2_nbr_in_A2 {b : Site} {k : Fin 4} {idx : Fin 5} {nA nB : ℕ}
    {sA : Site → Fin 4 → Fin nA → Site} {sB : Site → Fin 4 → Fin nB → Site}
    (hA : ∀ i, sA b k i = (b.1 + (sA (0, 0) k i).1, b.2 + (sA (0, 0) k i).2))
    (hB : ∀ j, sB b k j = (b.1 + (sB (0, 0) k j).1, b.2 + (sB (0, 0) k j).2))
    (horig : ∀ j : Fin nB, ∀ a ∈ neighbors (S5_rot (0, 0) k idx), a ∈ neighbors (sB (0, 0) k j) →
      a ∈ Finset.univ.image (sA (0, 0) k))
    (j : Fin nB) {a : Site} (ha1 : a ∈ neighbors (S5_rot b k idx)) (ha2 : a ∈ neighbors (sB b k j)) :
    a ∈ Finset.univ.image (sA b k) := by
  have ha1' : (a.1 - b.1, a.2 - b.2) ∈ neighbors (S5_rot (0, 0) k idx) := by
    obtain ⟨bx, by_⟩ := b; obtain ⟨ax, ay⟩ := a
    simp only [S5_rot, shiftRot, neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ha1 ⊢
    omega
  have ha2' : (a.1 - b.1, a.2 - b.2) ∈ neighbors (sB (0, 0) k j) := by
    rw [hB j] at ha2
    obtain ⟨bx, by_⟩ := b; obtain ⟨ax, ay⟩ := a
    simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ha2 ⊢
    omega
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (horig j _ ha1' ha2')
  refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
  rw [hA i, hi]
  obtain ⟨bx, by_⟩ := b; obtain ⟨ax, ay⟩ := a
  simp only [Prod.mk.injEq]; omega

/-- Pair second-step containment and A-neighbor containment at the origin for `(d0, o1)` and `(o3, d4)`. -/
private theorem N2_pair_contain_origin :
    ∀ k : Fin 4,
      let w0 := shiftRot (0, 0) k (-2, 0)
      let base := insert (0, 0) (starNbrs (0, 0)) ∪ insert w0 (starNbrs w0)
      ((starNbrs (S5_rot (0, 0) k 0) ∪ starNbrs (S5_rot (0, 0) k 1)) \ base ⊆ Finset.univ.image (N2_d0o1_rot (0, 0) k)) ∧
      ((starNbrs (S5_rot (0, 0) k 4) ∪ starNbrs (S5_rot (0, 0) k 3)) \ base ⊆ Finset.univ.image (N2_o3d4_rot (0, 0) k)) := by
  decide +kernel

private theorem N2_pair_nbr_in_A2_origin :
    ∀ k : Fin 4,
      (∀ j : Fin 5, ∀ a ∈ neighbors (S5_rot (0, 0) k 0) ∪ neighbors (S5_rot (0, 0) k 1),
        a ∈ neighbors (N2_d0o1_rot (0, 0) k j) → a ∈ Finset.univ.image (A2_d0o1_rot (0, 0) k)) ∧
      (∀ j : Fin 5, ∀ a ∈ neighbors (S5_rot (0, 0) k 4) ∪ neighbors (S5_rot (0, 0) k 3),
        a ∈ neighbors (N2_o3d4_rot (0, 0) k j) → a ∈ Finset.univ.image (A2_o3d4_rot (0, 0) k)) := by
  decide +kernel

private theorem N2_o12_contain_origin :
    ∀ k : Fin 4,
      let w0 := shiftRot (0, 0) k (-2, 0)
      let base := insert (0, 0) (starNbrs (0, 0)) ∪ insert w0 (starNbrs w0)
      ((starNbrs (S5_rot (0, 0) k 1) ∪ starNbrs (S5_rot (0, 0) k 2)) \ base ⊆ Finset.univ.image (N2_o1o2_rot (0, 0) k)) ∧
      ((starNbrs (S5_rot (0, 0) k 3) ∪ starNbrs (S5_rot (0, 0) k 2)) \ base ⊆ Finset.univ.image (N2_o2o3_rot (0, 0) k)) := by
  decide +kernel

private theorem N2_o12_nbr_in_A2_origin :
    ∀ k : Fin 4,
      (∀ j : Fin 6, ∀ a ∈ neighbors (S5_rot (0, 0) k 1) ∪ neighbors (S5_rot (0, 0) k 2),
        a ∈ neighbors (N2_o1o2_rot (0, 0) k j) → a ∈ Finset.univ.image (A2_o1o2_rot (0, 0) k)) ∧
      (∀ j : Fin 6, ∀ a ∈ neighbors (S5_rot (0, 0) k 3) ∪ neighbors (S5_rot (0, 0) k 2),
        a ∈ neighbors (N2_o2o3_rot (0, 0) k j) → a ∈ Finset.univ.image (A2_o2o3_rot (0, 0) k)) := by
  decide +kernel

private theorem shift_N2_pair_contain {b : Site} {k : Fin 4} {idx₁ idx₂ : Fin 5} {nB : ℕ}
    {N2 : Site → Fin 4 → Fin nB → Site}
    (hshift : ∀ j, N2 b k j = (b.1 + (N2 (0, 0) k j).1, b.2 + (N2 (0, 0) k j).2))
    (horig : (starNbrs (S5_rot (0, 0) k idx₁) ∪ starNbrs (S5_rot (0, 0) k idx₂)) \
      (insert (0, 0) (starNbrs (0, 0)) ∪
        insert (shiftRot (0, 0) k (-2, 0)) (starNbrs (shiftRot (0, 0) k (-2, 0)))) ⊆
      Finset.univ.image (N2 (0, 0) k)) :
    (starNbrs (S5_rot b k idx₁) ∪ starNbrs (S5_rot b k idx₂)) \
      (insert b (starNbrs b) ∪ insert (shiftRot b k (-2, 0)) (starNbrs (shiftRot b k (-2, 0)))) ⊆
      Finset.univ.image (N2 b k) := by
  intro z hz
  rw [Finset.mem_sdiff] at hz
  have hz1 : (z.1 - b.1, z.2 - b.2) ∈ starNbrs (S5_rot (0, 0) k idx₁) ∪ starNbrs (S5_rot (0, 0) k idx₂) := by
    rcases Finset.mem_union.mp hz.1 with h1 | h2
    · apply Finset.mem_union_left; rw [starNbrs_shift]
      have hsub : (z.1 - b.1 - (S5_rot (0, 0) k idx₁).1, z.2 - b.2 - (S5_rot (0, 0) k idx₁).2) =
          (z.1 - (S5_rot b k idx₁).1, z.2 - (S5_rot b k idx₁).2) := by simp [S5_rot, shiftRot]; omega
      rw [hsub]; exact (starNbrs_shift _ _).mp h1
    · apply Finset.mem_union_right; rw [starNbrs_shift]
      have hsub : (z.1 - b.1 - (S5_rot (0, 0) k idx₂).1, z.2 - b.2 - (S5_rot (0, 0) k idx₂).2) =
          (z.1 - (S5_rot b k idx₂).1, z.2 - (S5_rot b k idx₂).2) := by simp [S5_rot, shiftRot]; omega
      rw [hsub]; exact (starNbrs_shift _ _).mp h2
  have hz2 : (z.1 - b.1, z.2 - b.2) ∉
      insert (0, 0) (starNbrs (0, 0)) ∪
      insert (shiftRot (0, 0) k (-2, 0)) (starNbrs (shiftRot (0, 0) k (-2, 0))) := by
    intro hm; apply hz.2
    rcases Finset.mem_union.mp hm with h1 | h2
    · apply Finset.mem_union_left
      rcases Finset.mem_insert.mp h1 with hEq | hSt
      · apply Finset.mem_insert.mpr; left; obtain ⟨bx, by_⟩ := b; obtain ⟨zx, zy⟩ := z
        simp only [Prod.mk.injEq] at hEq ⊢; omega
      · exact Finset.mem_insert_of_mem ((starNbrs_shift b z).mpr hSt)
    · apply Finset.mem_union_right
      rcases Finset.mem_insert.mp h2 with hEq | hSt
      · apply Finset.mem_insert.mpr; left; obtain ⟨bx, by_⟩ := b; obtain ⟨zx, zy⟩ := z
        simp only [shiftRot, Prod.mk.injEq] at hEq ⊢; omega
      · apply Finset.mem_insert_of_mem; rw [starNbrs_shift]
        have hsub : (z.1 - (shiftRot b k (-2, 0)).1, z.2 - (shiftRot b k (-2, 0)).2) =
            (z.1 - b.1 - (shiftRot (0, 0) k (-2, 0)).1, z.2 - b.2 - (shiftRot (0, 0) k (-2, 0)).2) := by
          simp [shiftRot]; omega
        rw [hsub]; exact (starNbrs_shift _ _).mp hSt
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (horig (Finset.mem_sdiff.mpr ⟨hz1, hz2⟩))
  refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
  rw [hshift j, hj]; obtain ⟨bx, by_⟩ := b; obtain ⟨zx, zy⟩ := z; simp only [Prod.mk.injEq]; omega

private theorem shift_N2_pair_nbr_in_A2 {b : Site} {k : Fin 4} {idx₁ idx₂ : Fin 5} {nB : ℕ}
    {sA : Site → Fin 4 → Fin 4 → Site} {sB : Site → Fin 4 → Fin nB → Site}
    (hA : ∀ i, sA b k i = (b.1 + (sA (0, 0) k i).1, b.2 + (sA (0, 0) k i).2))
    (hB : ∀ j, sB b k j = (b.1 + (sB (0, 0) k j).1, b.2 + (sB (0, 0) k j).2))
    (horig : ∀ j : Fin nB, ∀ a ∈ neighbors (S5_rot (0, 0) k idx₁) ∪ neighbors (S5_rot (0, 0) k idx₂),
      a ∈ neighbors (sB (0, 0) k j) → a ∈ Finset.univ.image (sA (0, 0) k))
    (j : Fin nB) {a : Site}
    (ha1 : a ∈ neighbors (S5_rot b k idx₁) ∪ neighbors (S5_rot b k idx₂)) (ha2 : a ∈ neighbors (sB b k j)) :
    a ∈ Finset.univ.image (sA b k) := by
  have ha1' : (a.1 - b.1, a.2 - b.2) ∈ neighbors (S5_rot (0, 0) k idx₁) ∪ neighbors (S5_rot (0, 0) k idx₂) := by
    obtain ⟨bx, by_⟩ := b; obtain ⟨ax, ay⟩ := a
    rcases Finset.mem_union.mp ha1 with h1 | h2
    · apply Finset.mem_union_left
      simp only [S5_rot, shiftRot, neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 ⊢; omega
    · apply Finset.mem_union_right
      simp only [S5_rot, shiftRot, neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h2 ⊢; omega
  have ha2' : (a.1 - b.1, a.2 - b.2) ∈ neighbors (sB (0, 0) k j) := by
    rw [hB j] at ha2; obtain ⟨bx, by_⟩ := b; obtain ⟨ax, ay⟩ := a
    simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ha2 ⊢; omega
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (horig j _ ha1' ha2')
  refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, ?_⟩
  rw [hA i, hi]; obtain ⟨bx, by_⟩ := b; obtain ⟨ax, ay⟩ := a; simp only [Prod.mk.injEq]; omega

/-- Bitmask membership and `clearMask` erase helpers for `decodeK (S5_rot b rot)`. -/
private theorem decodeK_mem_of_bit {b : Site} {k : Fin 4} {y : Fin 32} (j : Fin 5)
    (hj : bitK y j = true) : S5_rot b k j ∈ decodeK (S5_rot b k) y :=
  Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩

private theorem decodeK_clearMask_single {b : Site} {k : Fin 4} (y : Fin 32) (j : Fin 5) :
    (decodeK (S5_rot b k) y).erase (S5_rot b k j) = decodeK (S5_rot b k) (clearMask y (1 <<< j.1)) := by
  ext z; simp only [Finset.mem_erase, decodeK, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  have hbit : ∀ i : Fin 5, bitK (clearMask y (1 <<< j.1)) i = true ↔ i ≠ j ∧ bitK y i = true := by
    intro i; revert y j i; decide
  constructor
  · rintro ⟨hne, i, hi, rfl⟩
    refine ⟨i, (hbit i).mpr ⟨fun h ↦ hne (congrArg (S5_rot b k) h), hi⟩, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨hne, hyi⟩ := (hbit i).mp hi
    exact ⟨fun h ↦ hne (S5_rot_inj b k h), i, hyi, rfl⟩

private theorem decodeK_clearMask_pair {b : Site} {k : Fin 4} (y : Fin 32) (j₁ j₂ : Fin 5) (m : ℕ)
    (hm : ∀ i : Fin 5, bitK (clearMask y m) i = true ↔ i ≠ j₁ ∧ i ≠ j₂ ∧ bitK y i = true) :
    ((decodeK (S5_rot b k) y).erase (S5_rot b k j₁)).erase (S5_rot b k j₂) =
      decodeK (S5_rot b k) (clearMask y m) := by
  ext z; simp only [Finset.mem_erase, decodeK, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hne2, hne1, i, hi, rfl⟩
    exact ⟨i, (hm i).mpr ⟨fun h ↦ hne1 (congrArg (S5_rot b k) h), fun h ↦ hne2 (congrArg (S5_rot b k) h), hi⟩, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨hne1, hne2, hyi⟩ := (hm i).mp hi
    exact ⟨fun h ↦ hne2 (S5_rot_inj b k h), fun h ↦ hne1 (S5_rot_inj b k h), i, hyi, rfl⟩

private theorem decodeK_pair_partial_16 (b : Site) (k : Fin 4) :
    decodeK (N2_d0o1_rot b k) ⟨16, by decide⟩ = decodeK (N2_o1_rot b k) ⟨4, by decide⟩ ∧
    decodeK (N2_o3d4_rot b k) ⟨16, by decide⟩ = decodeK (N2_o3_rot b k) ⟨4, by decide⟩ := by
  constructor
  · ext z; simp only [decodeK, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩; fin_cases j <;> simp [bitK] at hj
      exact ⟨⟨2, by decide⟩, by decide, by simp [N2_d0o1_rot, N2_o1_rot]⟩
    · rintro ⟨j, hj, rfl⟩; fin_cases j <;> simp [bitK] at hj
      exact ⟨⟨4, by decide⟩, by decide, by simp [N2_d0o1_rot, N2_o1_rot]⟩
  · ext z; simp only [decodeK, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩; fin_cases j <;> simp [bitK] at hj
      exact ⟨⟨2, by decide⟩, by decide, by simp [N2_o3d4_rot, N2_o3_rot]⟩
    · rintro ⟨j, hj, rfl⟩; fin_cases j <;> simp [bitK] at hj
      exact ⟨⟨4, by decide⟩, by decide, by simp [N2_o3d4_rot, N2_o3_rot]⟩

private theorem decodeK_pair_partial_123 (b : Site) (k : Fin 4) (z : Fin 32) (hz : z.1 = 1 ∨ z.1 = 2 ∨ z.1 = 3) :
    decodeK (N2_d0o1_rot b k) z = decodeK (N2_d0_rot b k) ⟨z.1, by omega⟩ ∧
    decodeK (N2_o3d4_rot b k) z = decodeK (N2_d4_rot b k) ⟨z.1, by omega⟩ := by
  rcases hz with h1 | h2 | h3
  · have hz' : z = ⟨1, by decide⟩ := Fin.ext h1; subst hz'
    constructor
    · ext w; simp only [decodeK, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩; fin_cases j <;> simp [bitK] at hj
        exact ⟨⟨0, by decide⟩, by simp [bitK], by simp [N2_d0o1_rot, N2_d0_rot]⟩
      · rintro ⟨j, hj, rfl⟩; fin_cases j <;> simp [bitK] at hj
        exact ⟨⟨0, by decide⟩, by simp [bitK], by simp [N2_d0o1_rot, N2_d0_rot]⟩
    · ext w; simp only [decodeK, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩; fin_cases j <;> simp [bitK] at hj
        exact ⟨⟨0, by decide⟩, by simp [bitK], by simp [N2_o3d4_rot, N2_d4_rot]⟩
      · rintro ⟨j, hj, rfl⟩; fin_cases j <;> simp [bitK] at hj
        exact ⟨⟨0, by decide⟩, by simp [bitK], by simp [N2_o3d4_rot, N2_d4_rot]⟩
  · have hz' : z = ⟨2, by decide⟩ := Fin.ext h2; subst hz'
    constructor
    · ext w; simp only [decodeK, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩; fin_cases j <;> simp [bitK] at hj
        exact ⟨⟨1, by decide⟩, by simp [bitK], by simp [N2_d0o1_rot, N2_d0_rot]⟩
      · rintro ⟨j, hj, rfl⟩; fin_cases j <;> simp [bitK] at hj
        exact ⟨⟨1, by decide⟩, by simp [bitK], by simp [N2_d0o1_rot, N2_d0_rot]⟩
    · ext w; simp only [decodeK, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩; fin_cases j <;> simp [bitK] at hj
        exact ⟨⟨1, by decide⟩, by simp [bitK], by simp [N2_o3d4_rot, N2_d4_rot]⟩
      · rintro ⟨j, hj, rfl⟩; fin_cases j <;> simp [bitK] at hj
        exact ⟨⟨1, by decide⟩, by simp [bitK], by simp [N2_o3d4_rot, N2_d4_rot]⟩
  · have hz' : z = ⟨3, by decide⟩ := Fin.ext h3; subst hz'
    constructor
    · ext w; simp only [decodeK, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩; fin_cases j <;> simp [bitK] at hj
        · exact ⟨⟨0, by decide⟩, by simp [bitK], by simp [N2_d0o1_rot, N2_d0_rot]⟩
        · exact ⟨⟨1, by decide⟩, by simp [bitK], by simp [N2_d0o1_rot, N2_d0_rot]⟩
      · rintro ⟨j, hj, rfl⟩; fin_cases j <;> simp [bitK] at hj
        · exact ⟨⟨0, by decide⟩, by simp [bitK], by simp [N2_d0o1_rot, N2_d0_rot]⟩
        · exact ⟨⟨1, by decide⟩, by simp [bitK], by simp [N2_d0o1_rot, N2_d0_rot]⟩
    · ext w; simp only [decodeK, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩; fin_cases j <;> simp [bitK] at hj
        · exact ⟨⟨0, by decide⟩, by simp [bitK], by simp [N2_o3d4_rot, N2_d4_rot]⟩
        · exact ⟨⟨1, by decide⟩, by simp [bitK], by simp [N2_o3d4_rot, N2_d4_rot]⟩
      · rintro ⟨j, hj, rfl⟩; fin_cases j <;> simp [bitK] at hj
        · exact ⟨⟨0, by decide⟩, by simp [bitK], by simp [N2_o3d4_rot, N2_d4_rot]⟩
        · exact ⟨⟨1, by decide⟩, by simp [bitK], by simp [N2_o3d4_rot, N2_d4_rot]⟩

private theorem union_sdiff_pair (V' A B W : Finset Site) :
    V' ∪ (((A ∪ B) ∩ W) \ V') = (V' ∪ ((B ∩ W) \ V')) ∪ ((A ∩ W) \ (V' ∪ ((B ∩ W) \ V'))) := by
  ext z; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto

set_option maxHeartbeats 1000000 in
/-- **Core 2-Step Exploration Induction** at `u₀ = 6198 / 10000 = 0.6198`:
for any valid exploration state `(U, V, O, A_insp)` with `T_star ⊆ T_site` buffered by 1 step,
`starReachProb W_B (1 - u0) V O T_star ≤ siteReachProb W_B W_A u0 V O A_insp T_site`. -/
theorem starReachProb_le_siteReachProb (W_B W_A T_star T_site : Finset Site)
    (hWA : ∀ b ∈ W_B, neighbors b ⊆ W_A)
    (hT_sub : T_star ⊆ T_site)
    (hT_buf : ∀ b ∈ W_B, b ∉ T_site → ∀ z ∈ starNbrs b, z ∉ T_star) :
    ∀ k : ℕ, ∀ U V O A_insp : Finset Site,
      (W_B \ U).card ≤ k →
      U ⊆ O → O ⊆ V → V ⊆ W_B →
      (∀ w ∈ U, starNbrs w ∩ W_B ⊆ V) →
      A_insp ⊆ U.biUnion neighbors →
      (∀ b ∈ O \ U, ∃ w ∈ U, w ∈ starNbrs b) →
      starReachProb W_B (1 - u0) V O T_star ≤ siteReachProb W_B W_A u0 V O A_insp T_site := by
  intro k
  induction k with
  | zero =>
    intro U V O A_insp hk hUO hOV hVW hV hA hpar
    have hWU : W_B \ U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    have hWV : W_B \ V = ∅ := by
      ext z; simp only [Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and, not_not]
      intro hzW; by_contra hzV
      have : z ∈ W_B \ U := Finset.mem_sdiff.mpr ⟨hzW, fun h ↦ hzV (hOV (hUO h))⟩
      rw [hWU] at this; exact Finset.notMem_empty z this
    by_cases hOT : (O ∩ T_site).Nonempty
    · obtain ⟨z, hz⟩ := hOT
      have hR : siteReachProb W_B W_A u0 V O A_insp T_site = 1 := by
        unfold siteReachProb
        have hc : ∀ aA ⊆ W_A \ A_insp,
            maskMean (W_B \ V) u0 (fun aB ↦ if siteConnected (O ∪ aB ∪ aA) O T_site then (1 : ℝ) else 0) = 1 := by
          intro aA _
          have hc2 : ∀ aB ⊆ W_B \ V, (if siteConnected (O ∪ aB ∪ aA) O T_site then (1 : ℝ) else 0) = 1 :=
            fun aB _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd ⟨z, (Finset.mem_inter.mp hz).1, z, (Finset.mem_inter.mp hz).2, .refl⟩ h
          rw [maskMean_congr hc2, maskMean_const]
        rw [maskMean_congr hc, maskMean_const]
      rw [hR]; exact starReachProb_le_one W_B V O T_star (σ u0I)
    · have hL : starReachProb W_B (1 - u0) V O T_star = 0 := by
        unfold starReachProb
        rw [hWV, maskMean_empty]
        apply ite_eq_right_iff.mpr; intro h; exfalso; revert h
        rintro ⟨o, ho, t, ht, hp⟩
        have hstay : ∀ {x y : Site}, Relation.ReflTransGen (fun a b ↦ b ∈ starNbrs a ∧ b ∈ O ∪ ∅) x y →
            x ∈ O → y ∈ O := by
          intro x y hpath
          induction hpath with
          | refl => exact id
          | tail _ hst _ => intro _; exact by simpa using hst.2
        exact hOT ⟨t, Finset.mem_inter.mpr ⟨hstay hp ho, hT_sub ht⟩⟩
      rw [hL]; exact siteReachProb_nonneg W_B W_A V O A_insp T_site u0I
  | succ k ih =>
    intro U V O A_insp hk hUO hOV hVW hV hA hpar
    by_cases hOT : (O ∩ T_site).Nonempty
    · obtain ⟨z, hz⟩ := hOT
      have hR : siteReachProb W_B W_A u0 V O A_insp T_site = 1 := by
        unfold siteReachProb
        have hc : ∀ aA ⊆ W_A \ A_insp,
            maskMean (W_B \ V) u0 (fun aB ↦ if siteConnected (O ∪ aB ∪ aA) O T_site then (1 : ℝ) else 0) = 1 := by
          intro aA _
          have hc2 : ∀ aB ⊆ W_B \ V, (if siteConnected (O ∪ aB ∪ aA) O T_site then (1 : ℝ) else 0) = 1 :=
            fun aB _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd ⟨z, (Finset.mem_inter.mp hz).1, z, (Finset.mem_inter.mp hz).2, .refl⟩ h
          rw [maskMean_congr hc2, maskMean_const]
        rw [maskMean_congr hc, maskMean_const]
      rw [hR]; exact starReachProb_le_one W_B V O T_star (σ u0I)
    · by_cases hOU : (O \ U).Nonempty
      · obtain ⟨b, hbOU⟩ := hOU
        have hbO : b ∈ O := (Finset.mem_sdiff.mp hbOU).1
        have hbnU : b ∉ U := (Finset.mem_sdiff.mp hbOU).2
        have hbW : b ∈ W_B := hVW (hOV hbO)
        have hbnT : b ∉ T_site := fun h ↦ hOT ⟨b, Finset.mem_inter.mpr ⟨hbO, h⟩⟩
        obtain ⟨w, hwU, hwb⟩ := hpar b hbOU
        set F := (starNbrs b ∩ W_B) \ V
        set A_used := (neighbors b).filter (fun a ↦ ∃ b' ∈ F, a ∈ neighbors b')
        set U' := insert b U
        set V' := V ∪ F
        set A_insp' := A_insp ∪ A_used
        have hF_sub : F ⊆ W_B \ V := fun z hz ↦
          Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hz).1).2, (Finset.mem_sdiff.mp hz).2⟩
        have hA_disj : Disjoint A_used A_insp := freshA_disjoint (hUO.trans hOV) hV hA
        have hk' : (W_B \ U').card ≤ k := by
          have hmem : b ∈ W_B \ U := Finset.mem_sdiff.mpr ⟨hbW, hbnU⟩
          have hcard : (W_B \ U').card = (W_B \ U).card - 1 := by
            have : W_B \ U' = (W_B \ U).erase b := by
              ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, U', Finset.mem_insert]
              tauto
            rw [this, Finset.card_erase_of_mem hmem]
          omega
        have hV'_W : V' ⊆ W_B := Finset.union_subset hVW (hF_sub.trans Finset.sdiff_subset)
        have hV'_inv : ∀ u ∈ U', starNbrs u ∩ W_B ⊆ V' := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | huU
          · intro z hz; by_cases hzV : z ∈ V
            · exact Finset.mem_union_left F hzV
            · exact Finset.mem_union_right V (Finset.mem_sdiff.mpr ⟨hz, hzV⟩)
          · exact (hV u huU).trans Finset.subset_union_left
        have hA'_inv : A_insp' ⊆ U'.biUnion neighbors := by
          intro a ha
          rcases Finset.mem_union.mp ha with haI | haU
          · obtain ⟨u, huU, hau⟩ := Finset.mem_biUnion.mp (hA haI)
            exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_insert_of_mem huU, hau⟩
          · exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_insert_self b U, (Finset.mem_filter.mp haU).1⟩
        have hIH_un : ∀ Y X : Finset Site, Y ⊆ X → X ⊆ F →
            starReachProb W_B (1 - u0) V' (O ∪ Y) T_star ≤
              siteReachProb W_B W_A u0 V' (O ∪ X) A_insp' T_site := by
          intro Y X hYX hXF
          refine le_trans (starReachProb_mono_O (q := σ u0I) (Finset.union_subset_union_right hYX)) ?_
          apply ih U' V' (O ∪ X) A_insp' hk'
            (Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left X hbO, hUO.trans Finset.subset_union_left⟩)
            (Finset.union_subset (hOV.trans Finset.subset_union_left) (hXF.trans Finset.subset_union_right))
            hV'_W hV'_inv hA'_inv
          intro c hc
          obtain ⟨hcOX, hcnU'⟩ := Finset.mem_sdiff.mp hc
          rcases Finset.mem_union.mp hcOX with hcO | hcX
          · have hcnU : c ∉ U := fun h ↦ hcnU' (Finset.mem_insert_of_mem h)
            obtain ⟨u, huU, huc⟩ := hpar c (Finset.mem_sdiff.mpr ⟨hcO, hcnU⟩)
            exact ⟨u, Finset.mem_insert_of_mem huU, huc⟩
          · exact ⟨b, Finset.mem_insert_self b U, starNbrs_symm (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hXF hcX)).1).1⟩
        obtain ⟨rot, hrot⟩ := freshF_subset_S5 hwb
        have hF_rot : F ⊆ Finset.univ.image (S5_rot b rot) := by
          intro z hz
          apply hrot
          rw [Finset.mem_sdiff]
          refine ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hz).1).1, ?_⟩
          intro hzw
          rcases Finset.mem_insert.mp hzw with rfl | hzs
          · exact (Finset.mem_sdiff.mp hz).2 (hOV (hUO hwU))
          · exact (Finset.mem_sdiff.mp hz).2 (hV w hwU (Finset.mem_inter.mpr ⟨hzs, (Finset.mem_inter.mp (Finset.mem_sdiff.mp hz).1).2⟩))
        have hA_rot : A_used ⊆ Finset.univ.image (A3_rot b rot) := by
          intro a ha
          obtain ⟨hab, b', hb'F, hab'⟩ := Finset.mem_filter.mp ha
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hF_rot hb'F)
          exact S5_rot_nbr_in_A3 b rot j hab hab'
        have hLHS := starReachProb_peel (W_B := W_B) (V := V) (O := O) (T := T_star) hbO
        have hRHS_S5 :
            ∑ x : Fin 32, (reachP5 x : ℝ) *
              siteReachProb W_B W_A u0 V' (O ∪ (decodeK (S5_rot b rot) x ∩ F)) A_insp' T_site ≤
            siteReachProb W_B W_A u0 V O A_insp T_site :=
          siteReachProb_peel_template (A3_rot_inj b rot) (S5_rot_inj b rot) (by omega) (by omega)
            hbO hF_sub hF_rot hA_disj (hWA b hbW) (A3_rot_mem_neighbors b rot) hA_rot
            availS5 (availS5_iff b rot) reachP5 reachP5_cast
        -- Split: Case 1 (F ⊊ S5) vs Case 2 (F = S5)
        by_cases hfull : ∀ j : Fin 5, S5_rot b rot j ∈ F
        · -- CASE 2: F = Finset.univ.image (S5_rot b rot) — apply 4-way 2-step domination!
          have hFeq : F = Finset.univ.image (S5_rot b rot) :=
            Finset.Subset.antisymm hF_rot fun z hz ↦ by
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz; exact hfull j
          have hdiag : w = shiftRot b rot (-2, 0) := by
            apply diag_parent_of_full_S5 hwb
            intro j hj
            have hmemF := hfull j
            have hnV : S5_rot b rot j ∉ V := (Finset.mem_sdiff.mp hmemF).2
            have hW : S5_rot b rot j ∈ W_B := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hmemF).1).2
            rcases Finset.mem_insert.mp hj with hEq | hSt
            · exact hnV (hEq ▸ hOV (hUO hwU))
            · exact hnV (hV w hwU (Finset.mem_inter.mpr ⟨hSt, hW⟩))
          -- Helper for each of the 4 expanded vertices `v = S5_rot b rot idx`
          have hexpand_helper :
              ∀ (idx : Fin 5) (nA nB : ℕ)
                (sA : Site → Fin 4 → Fin nA → Site) (sB : Site → Fin 4 → Fin nB → Site)
                (avail : Fin (2 ^ nA) → Fin (2 ^ nB)) (Pv : Fin (2 ^ nB) → ℚ),
                Function.Injective (sA b rot) → Function.Injective (sB b rot) →
                nA ≤ 5 → nB ≤ 5 →
                (∀ i, sA b rot i ∈ neighbors (S5_rot b rot idx)) →
                (∀ i, sA b rot i = (b.1 + (sA (0, 0) rot i).1, b.2 + (sA (0, 0) rot i).2)) →
                (∀ j, sB b rot j = (b.1 + (sB (0, 0) rot j).1, b.2 + (sB (0, 0) rot j).2)) →
                (starNbrs (S5_rot (0, 0) rot idx) \
                  (insert (0, 0) (starNbrs (0, 0)) ∪
                    insert (shiftRot (0, 0) rot (-2, 0)) (starNbrs (shiftRot (0, 0) rot (-2, 0)))) ⊆
                  Finset.univ.image (sB (0, 0) rot)) →
                (∀ j : Fin nB, ∀ a ∈ neighbors (S5_rot (0, 0) rot idx), a ∈ neighbors (sB (0, 0) rot j) →
                  a ∈ Finset.univ.image (sA (0, 0) rot)) →
                (∀ mA j, bitK (avail mA) j = true ↔ ∃ a ∈ decodeK (sA b rot) mA, a ∈ neighbors (sB b rot j)) →
                (∀ x, (Pv x : ℝ) = ∑ a : Fin (2 ^ nA), (u0 ^ (pop6 a.1) * (1 - u0) ^ (nA - pop6 a.1)) *
                  ∑ m : Fin (2 ^ nB), (u0 ^ (pop6 m.1) * (1 - u0) ^ (nB - pop6 m.1)) *
                    (if (m.1 &&& (avail a).1) = x.1 then (1 : ℝ) else 0)) →
                let v := S5_rot b rot idx
                let Fv := (starNbrs v ∩ W_B) \ V'
                let Av := (neighbors v).filter (fun a ↦ ∃ z ∈ Fv, a ∈ neighbors z)
                (∀ O₁ : Finset Site, v ∈ O₁ → O₁ ⊆ V' →
                  starReachProb W_B (1 - u0) V' O₁ T_star =
                    ∑ z : Fin (2 ^ nB), (targetQ nB z : ℝ) *
                      starReachProb W_B (1 - u0) (V' ∪ Fv) (O₁ ∪ (decodeK (sB b rot) z ∩ Fv)) T_star) ∧
                (∀ O₁ : Finset Site, v ∈ O₁ →
                  ∑ zs : Fin (2 ^ nB), (Pv zs : ℝ) *
                    siteReachProb W_B W_A u0 (V' ∪ Fv) (O₁ ∪ (decodeK (sB b rot) zs ∩ Fv)) (A_insp' ∪ Av) T_site ≤
                  siteReachProb W_B W_A u0 V' O₁ A_insp' T_site) ∧
                (∀ Y X : Finset Site, v ∈ Y → Y ⊆ X → X ⊆ F →
                  ∀ z zs : Fin (2 ^ nB), bitSub z zs = true →
                  starReachProb W_B (1 - u0) (V' ∪ Fv) (O ∪ Y ∪ (decodeK (sB b rot) z ∩ Fv)) T_star ≤
                  siteReachProb W_B W_A u0 (V' ∪ Fv) (O ∪ X ∪ (decodeK (sB b rot) zs ∩ Fv)) (A_insp' ∪ Av) T_site) ∧
                (∀ Y : Finset Site, v ∈ Y →
                  starReachProb W_B (1 - u0) (V' ∪ Fv) (O ∪ Y ∪ (decodeK (sB b rot) 0 ∩ Fv)) T_star ≤
                  starReachProb W_B (1 - u0) V' (O ∪ Y.erase v) T_star) := by
            intro idx nA nB sA sB avail Pv hsA_i hsB_i hnA hnB hsA_n hA_sh hB_sh horig_N horig_A hav hPv
            set v := S5_rot b rot idx
            set Fv := (starNbrs v ∩ W_B) \ V'
            set Av := (neighbors v).filter (fun a ↦ ∃ z ∈ Fv, a ∈ neighbors z)
            have hvF : v ∈ F := hfull idx
            have hvW : v ∈ W_B := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hvF).1).2
            have hvnV : v ∉ V := (Finset.mem_sdiff.mp hvF).2
            have hvnU' : v ∉ U' := by
              intro h; rcases Finset.mem_insert.mp h with hEq | hU
              · exact (Finset.mem_sdiff.mp hvF).2 (hEq ▸ hOV hbO)
              · exact hvnV (hOV (hUO hU))
            have hv_star_b : v ∈ starNbrs b := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hvF).1).1
            have hvnT : v ∉ T_star := hT_buf b hbW hbnT v hv_star_b
            have hFv_sub : Fv ⊆ W_B \ V' := fun z hz ↦
              Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hz).1).2, (Finset.mem_sdiff.mp hz).2⟩
            have hFv_img : Fv ⊆ Finset.univ.image (sB b rot) := by
              intro z hz
              apply shift_N2_contain hB_sh horig_N
              rw [Finset.mem_sdiff]
              refine ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hz).1).1, ?_⟩
              have hzW : z ∈ W_B := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hz).1).2
              have hznV' : z ∉ V' := (Finset.mem_sdiff.mp hz).2
              intro hbad
              rcases Finset.mem_union.mp hbad with hb1 | hw1
              · rcases Finset.mem_insert.mp hb1 with rfl | hbs
                · exact hznV' (Finset.mem_union_left F (hOV hbO))
                · exact hznV' (hV'_inv b (Finset.mem_insert_self b U) (Finset.mem_inter.mpr ⟨hbs, hzW⟩))
              · rw [← hdiag] at hw1
                rcases Finset.mem_insert.mp hw1 with rfl | hws
                · exact hznV' (Finset.mem_union_left F (hOV (hUO hwU)))
                · exact hznV' (Finset.mem_union_left F (hV w hwU (Finset.mem_inter.mpr ⟨hws, hzW⟩)))
            have hAv_disj : Disjoint Av A_insp' :=
              freshA_disjoint (Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left F (hOV hbO),
                (hUO.trans hOV).trans Finset.subset_union_left⟩) hV'_inv hA'_inv
            have hAv_img : Av ⊆ Finset.univ.image (sA b rot) := by
              intro a ha
              obtain ⟨hav, z, hzFv, haz⟩ := Finset.mem_filter.mp ha
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hFv_img hzFv)
              exact shift_N2_nbr_in_A2 hA_sh hB_sh horig_A j hav haz
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro O₁ hvO₁ _
              rw [starReachProb_peel hvO₁, maskMean_sub_embed hFv_img, maskMean_finK_targetQ hsB_i (by omega)]
            · intro O₁ hvO₁
              exact siteReachProb_peel_template hsA_i hsB_i (by omega) (by omega) hvO₁ hFv_sub hFv_img
                hAv_disj (hWA v hvW) hsA_n hAv_img avail hav Pv hPv
            · intro Y X hvY hYX hXF z zs hzzs
              have hsubZ : decodeK (sB b rot) z ∩ Fv ⊆ decodeK (sB b rot) zs ∩ Fv :=
                Finset.inter_subset_inter_right ((decodeK_subset_iff hsB_i z zs).mpr hzzs)
              refine le_trans (starReachProb_mono_O (q := σ u0I)
                (Finset.union_subset_union (Finset.union_subset_union_right hYX) hsubZ)) ?_
              have hk'' : (W_B \ insert v U').card ≤ k := by
                have hle : (W_B \ insert v U').card ≤ (W_B \ U').card :=
                  Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.Subset.rfl (Finset.subset_insert v U'))
                exact hle.trans hk'
              apply ih (insert v U') (V' ∪ Fv) (O ∪ X ∪ (decodeK (sB b rot) zs ∩ Fv)) (A_insp' ∪ Av) hk''
              · refine Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (hYX hvY)), ?_⟩
                exact (Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left _ hbO,
                  hUO.trans Finset.subset_union_left⟩).trans Finset.subset_union_left
              · refine Finset.union_subset ?_ (Finset.inter_subset_right.trans Finset.subset_union_right)
                exact (Finset.union_subset (hOV.trans Finset.subset_union_left)
                  (hXF.trans Finset.subset_union_right)).trans Finset.subset_union_left
              · exact Finset.union_subset hV'_W (hFv_sub.trans Finset.sdiff_subset)
              · intro u hu
                rcases Finset.mem_insert.mp hu with rfl | huU'
                · intro z' hz'; by_cases hzV' : z' ∈ V'
                  · exact Finset.mem_union_left Fv hzV'
                  · exact Finset.mem_union_right V' (Finset.mem_sdiff.mpr ⟨hz', hzV'⟩)
                · exact (hV'_inv u huU').trans Finset.subset_union_left
              · intro a ha
                rcases Finset.mem_union.mp ha with haI | haV
                · obtain ⟨u, huU', hau⟩ := Finset.mem_biUnion.mp (hA'_inv haI)
                  exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_insert_of_mem huU', hau⟩
                · exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_insert_self v U', (Finset.mem_filter.mp haV).1⟩
              · intro c hc
                obtain ⟨hcO, hcnU''⟩ := Finset.mem_sdiff.mp hc
                rcases Finset.mem_union.mp hcO with hcOX | hcZ
                · rcases Finset.mem_union.mp hcOX with hcO' | hcX
                  · have hcnU : c ∉ U := fun h ↦ hcnU'' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
                    obtain ⟨u, huU, huc⟩ := hpar c (Finset.mem_sdiff.mpr ⟨hcO', hcnU⟩)
                    exact ⟨u, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem huU), huc⟩
                  · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self b U),
                      starNbrs_symm (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hXF hcX)).1).1⟩
                · exact ⟨v, Finset.mem_insert_self v U',
                    starNbrs_symm (Finset.mem_inter.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hcZ).2).1).1⟩
            · intro Y hvY
              have hdec0 : decodeK (sB b rot) 0 = ∅ := by
                ext z; simp [decodeK, bitK]
              rw [hdec0, Finset.empty_inter, Finset.union_empty]
              refine le_trans (starReachProb_dead_end_collapse (q := σ u0I) hvnT) ?_
              apply starReachProb_mono_O (q := σ u0I)
              intro z hz
              obtain ⟨hzne, hzOY⟩ := Finset.mem_erase.mp hz
              rcases Finset.mem_union.mp hzOY with hzO | hzY
              · exact Finset.mem_union_left _ hzO
              · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hzne, hzY⟩)
          -- Instantiate the helper for o1, o3, d0, d4!
          have ho1 := hexpand_helper 1 2 3 A2_o1_rot N2_o1_rot availO reachPo1
            (A2_o1_rot_inj b rot) (N2_o1_rot_inj b rot) (by omega) (by omega)
            (A2_o1_mem_neighbors b rot)
            (fun j ↦ by simp [A2_o1_rot, shiftRot]) (fun j ↦ by simp [N2_o1_rot, shiftRot])
            (N2_contain_origin rot).1 (N2_nbr_in_A2_origin rot).1 (availO1_iff b rot) reachPo1_cast
          have ho3 := hexpand_helper 3 2 3 A2_o3_rot N2_o3_rot availO reachPo1
            (A2_o3_rot_inj b rot) (N2_o3_rot_inj b rot) (by omega) (by omega)
            (A2_o3_mem_neighbors b rot)
            (fun j ↦ by simp [A2_o3_rot, shiftRot]) (fun j ↦ by simp [N2_o3_rot, shiftRot])
            (N2_contain_origin rot).2.1 (N2_nbr_in_A2_origin rot).2.1 (availO3_iff b rot) reachPo1_cast
          have hd0 := hexpand_helper 0 3 4 A2_d0_rot N2_d0_rot availD reachPd0
            (A2_d0_rot_inj b rot) (N2_d0_rot_inj b rot) (by omega) (by omega)
            (A2_d0_mem_neighbors b rot)
            (fun j ↦ by simp [A2_d0_rot, shiftRot]) (fun j ↦ by simp [N2_d0_rot, shiftRot])
            (N2_contain_origin rot).2.2.1 (N2_nbr_in_A2_origin rot).2.2.1 (availD0_iff b rot) reachPd0_cast
          have hd4 := hexpand_helper 4 3 4 A2_d4_rot N2_d4_rot availD reachPd0
            (A2_d4_rot_inj b rot) (N2_d4_rot_inj b rot) (by omega) (by omega)
            (A2_d4_mem_neighbors b rot)
            (fun j ↦ by simp [A2_d4_rot, shiftRot]) (fun j ↦ by simp [N2_d4_rot, shiftRot])
            (N2_contain_origin rot).2.2.2 (N2_nbr_in_A2_origin rot).2.2.2 (availD4_iff b rot) reachPd0_cast
          -- Pair expansion helper for `(idx₁, idx₂) ∈ {(0, 1), (4, 3), (1, 2), (3, 2)}`
          have hexpand_pair_helper :
              ∀ (idx₁ idx₂ : Fin 5) (nB : ℕ) (hnB : nB ≤ 6)
                (sA : Site → Fin 4 → Fin 4 → Site) (sB : Site → Fin 4 → Fin nB → Site)
                (availP : Fin (2 ^ 4) → Fin (2 ^ nB)) (Pv : Fin (2 ^ nB) → ℚ),
                Function.Injective (sA b rot) → Function.Injective (sB b rot) →
                (∀ i, sA b rot i ∈ neighbors (S5_rot b rot idx₁) ∪ neighbors (S5_rot b rot idx₂)) →
                (∀ i, sA b rot i = (b.1 + (sA (0, 0) rot i).1, b.2 + (sA (0, 0) rot i).2)) →
                (∀ j, sB b rot j = (b.1 + (sB (0, 0) rot j).1, b.2 + (sB (0, 0) rot j).2)) →
                ((starNbrs (S5_rot (0, 0) rot idx₁) ∪ starNbrs (S5_rot (0, 0) rot idx₂)) \
                  (insert (0, 0) (starNbrs (0, 0)) ∪
                    insert (shiftRot (0, 0) rot (-2, 0)) (starNbrs (shiftRot (0, 0) rot (-2, 0)))) ⊆
                  Finset.univ.image (sB (0, 0) rot)) →
                (∀ j : Fin nB, ∀ a ∈ neighbors (S5_rot (0, 0) rot idx₁) ∪ neighbors (S5_rot (0, 0) rot idx₂),
                  a ∈ neighbors (sB (0, 0) rot j) → a ∈ Finset.univ.image (sA (0, 0) rot)) →
                (∀ mA j, bitK (availP mA) j = true ↔ ∃ a ∈ decodeK (sA b rot) mA, a ∈ neighbors (sB b rot j)) →
                (∀ x, (Pv x : ℝ) = ∑ a : Fin (2 ^ 4), (u0 ^ (pop6 a.1) * (1 - u0) ^ (4 - pop6 a.1)) *
                  ∑ m : Fin (2 ^ nB), (u0 ^ (pop6 m.1) * (1 - u0) ^ (nB - pop6 m.1)) *
                    (if (m.1 &&& (availP a).1) = x.1 then (1 : ℝ) else 0)) →
                let v₁ := S5_rot b rot idx₁
                let v₂ := S5_rot b rot idx₂
                let F₁ := (starNbrs v₁ ∩ W_B) \ V'
                let F₂ := (starNbrs v₂ ∩ W_B) \ V'
                let Fp := ((starNbrs v₁ ∪ starNbrs v₂) ∩ W_B) \ V'
                let Ap := (neighbors v₁ ∪ neighbors v₂).filter (fun a ↦ ∃ z ∈ Fp, a ∈ neighbors z)
                (∀ O₁, v₁ ∈ O₁ → v₂ ∈ O₁ →
                  starReachProb W_B (1 - u0) V' O₁ T_star =
                    ∑ z : Fin (2 ^ nB), (targetQ nB z : ℝ) *
                      starReachProb W_B (1 - u0) (V' ∪ Fp) (O₁ ∪ (decodeK (sB b rot) z ∩ Fp)) T_star) ∧
                (∀ O₁, v₁ ∈ O₁ → v₂ ∈ O₁ →
                  ∑ zs : Fin (2 ^ nB), (Pv zs : ℝ) *
                    siteReachProb W_B W_A u0 (V' ∪ Fp) (O₁ ∪ (decodeK (sB b rot) zs ∩ Fp)) (A_insp' ∪ Ap) T_site ≤
                  siteReachProb W_B W_A u0 V' O₁ A_insp' T_site) ∧
                (∀ Y X, v₁ ∈ Y → v₂ ∈ Y → Y ⊆ X → X ⊆ F → ∀ z zs : Fin (2 ^ nB), bitSub z zs = true →
                  starReachProb W_B (1 - u0) (V' ∪ Fp) (O ∪ Y ∪ (decodeK (sB b rot) z ∩ Fp)) T_star ≤
                    siteReachProb W_B W_A u0 (V' ∪ Fp) (O ∪ X ∪ (decodeK (sB b rot) zs ∩ Fp)) (A_insp' ∪ Ap) T_site) ∧
                (∀ Y, v₁ ∈ Y → v₂ ∈ Y →
                  starReachProb W_B (1 - u0) (V' ∪ Fp) (O ∪ Y ∪ (decodeK (sB b rot) 0 ∩ Fp)) T_star ≤
                    starReachProb W_B (1 - u0) V' (O ∪ (Y.erase v₁).erase v₂) T_star) ∧
                (∀ Y Z, Z ⊆ F₂ →
                  starReachProb W_B (1 - u0) (V' ∪ Fp) (O ∪ Y ∪ Z) T_star ≤
                    starReachProb W_B (1 - u0) (V' ∪ F₂) (O ∪ Y.erase v₁ ∪ Z) T_star) ∧
                (∀ Y Z, Z ⊆ F₁ →
                  starReachProb W_B (1 - u0) (V' ∪ Fp) (O ∪ Y ∪ Z) T_star ≤
                    starReachProb W_B (1 - u0) (V' ∪ F₁) (O ∪ Y.erase v₂ ∪ Z) T_star) := by
            intro idx₁ idx₂ nB hnB sA sB availP Pv hsA_i hsB_i hsA_n hA_sh hB_sh horig_N horig_A hav hPv
            set v₁ := S5_rot b rot idx₁
            set v₂ := S5_rot b rot idx₂
            set F₁ := (starNbrs v₁ ∩ W_B) \ V'
            set F₂ := (starNbrs v₂ ∩ W_B) \ V'
            set Fp := ((starNbrs v₁ ∪ starNbrs v₂) ∩ W_B) \ V'
            set Ap := (neighbors v₁ ∪ neighbors v₂).filter (fun a ↦ ∃ z ∈ Fp, a ∈ neighbors z)
            have hv₁F : v₁ ∈ F := hfull idx₁
            have hv₂F : v₂ ∈ F := hfull idx₂
            have hv₁W : v₁ ∈ W_B := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv₁F).1).2
            have hv₂W : v₂ ∈ W_B := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv₂F).1).2
            have hv₁nT : v₁ ∉ T_star := hT_buf b hbW hbnT v₁ (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv₁F).1).1
            have hv₂nT : v₂ ∉ T_star := hT_buf b hbW hbnT v₂ (Finset.mem_inter.mp (Finset.mem_sdiff.mp hv₂F).1).1
            have hFp_sub : Fp ⊆ W_B \ V' := fun z hz ↦
              Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hz).1).2, (Finset.mem_sdiff.mp hz).2⟩
            have hFp_img : Fp ⊆ Finset.univ.image (sB b rot) := by
              have hcont := shift_N2_pair_contain hB_sh horig_N
              intro z hz; apply hcont; rw [Finset.mem_sdiff]
              refine ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hz).1).1, ?_⟩
              intro hm
              have hzW : z ∈ W_B := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hz).1).2
              apply (Finset.mem_sdiff.mp hz).2
              rcases Finset.mem_union.mp hm with h1 | h2
              · rcases Finset.mem_insert.mp h1 with rfl | hsb
                · exact Finset.mem_union_left F (hOV hbO)
                · exact hV'_inv b (Finset.mem_insert_self b U) (Finset.mem_inter.mpr ⟨hsb, hzW⟩)
              · rw [← hdiag] at h2
                rcases Finset.mem_insert.mp h2 with rfl | hsw
                · exact Finset.mem_union_left F (hOV (hUO hwU))
                · exact Finset.mem_union_left F (hV w hwU (Finset.mem_inter.mpr ⟨hsw, hzW⟩))
            have hAp_disj : Disjoint Ap A_insp' := by
              rw [Finset.disjoint_left]; intro a haAp haI
              obtain ⟨_, z, hzFp, haz⟩ := Finset.mem_filter.mp haAp
              have hzW : z ∈ W_B := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hzFp).1).2
              have hznV' : z ∉ V' := (Finset.mem_sdiff.mp hzFp).2
              obtain ⟨u, huU', hau⟩ := Finset.mem_biUnion.mp (hA'_inv haI)
              by_cases hzu : z = u
              · subst hzu
                have huV' : z ∈ V' :=
                  (Finset.insert_subset_iff.mp (Finset.insert_subset_iff.mpr
                    ⟨Finset.mem_union_left F (hOV hbO), (hUO.trans hOV).trans Finset.subset_union_left⟩)) |>
                    fun h ↦ Finset.mem_insert.mp huU' |>.elim (fun h1 ↦ h1 ▸ h.1) (fun h2 ↦ h.2 h2)
                exact hznV' huV'
              · exact hznV' (hV'_inv u huU' (Finset.mem_inter.mpr
                  ⟨mem_starNbrs_iff.mpr ⟨hzu, a, hau, neighbors_symm'.mp haz⟩, hzW⟩))
            have hAp_img : Ap ⊆ Finset.univ.image (sA b rot) := by
              intro a ha
              obtain ⟨hav, z, hzFp, haz⟩ := Finset.mem_filter.mp ha
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hFp_img hzFp)
              exact shift_N2_pair_nbr_in_A2 hA_sh hB_sh horig_A j hav haz
            have hV_eq1 : V' ∪ Fp = (V' ∪ F₂) ∪ ((starNbrs v₁ ∩ W_B) \ (V' ∪ F₂)) :=
              union_sdiff_pair V' (starNbrs v₁) (starNbrs v₂) W_B
            have hV_eq2 : V' ∪ Fp = (V' ∪ F₁) ∪ ((starNbrs v₂ ∩ W_B) \ (V' ∪ F₁)) := by
              have hc : starNbrs v₁ ∪ starNbrs v₂ = starNbrs v₂ ∪ starNbrs v₁ := Finset.union_comm _ _
              simpa only [Fp, hc] using union_sdiff_pair V' (starNbrs v₂) (starNbrs v₁) W_B
            have hv₁nO : v₁ ∉ O := fun h ↦ (Finset.mem_sdiff.mp hv₁F).2 (hOV h)
            have hv₂nO : v₂ ∉ O := fun h ↦ (Finset.mem_sdiff.mp hv₂F).2 (hOV h)
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro O₁ hv₁O₁ hv₂O₁
              rw [starReachProb_peel_pair hv₁O₁ hv₂O₁, maskMean_sub_embed hFp_img, maskMean_finK_targetQ hsB_i hnB]
            · intro O₁ hv₁O₁ hv₂O₁
              exact siteReachProb_peel_pair_template hsA_i hsB_i (by omega) hnB hv₁O₁ hv₂O₁
                hFp_sub hFp_img hAp_disj (hWA v₁ hv₁W) (hWA v₂ hv₂W) hsA_n hAp_img
                availP hav Pv hPv
            · intro Y X hv₁Y hv₂Y hYX hXF z zs hzzs
              set U'' := insert v₁ (insert v₂ U')
              set V'' := V' ∪ Fp
              set O'' := O ∪ X ∪ (decodeK (sB b rot) zs ∩ Fp)
              set A'' := A_insp' ∪ Ap
              refine le_trans (starReachProb_mono_O (q := σ u0I) (Finset.union_subset_union
                (Finset.union_subset_union_right hYX)
                (Finset.inter_subset_inter_right ((decodeK_subset_iff hsB_i z zs).mpr hzzs)))) ?_
              apply ih U'' V'' O'' A''
              · exact le_trans (Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.Subset.rfl
                  (Finset.subset_insert v₂ U' |>.trans (Finset.subset_insert v₁ _)))) hk'
              · intro u hu
                rcases Finset.mem_insert.mp hu with rfl | hu2
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hYX hv₁Y))
                · rcases Finset.mem_insert.mp hu2 with rfl | hu'
                  · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hYX hv₂Y))
                  · rcases Finset.mem_insert.mp hu' with rfl | huU
                    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hbO)
                    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hUO huU))
              · exact Finset.union_subset
                  (Finset.union_subset (hOV.trans Finset.subset_union_left) (hXF.trans Finset.subset_union_right)
                    |>.trans Finset.subset_union_left)
                  (Finset.inter_subset_right.trans Finset.subset_union_right)
              · exact Finset.union_subset hV'_W (hFp_sub.trans Finset.sdiff_subset)
              · intro u hu z' hz'
                rcases Finset.mem_insert.mp hu with rfl | hu2
                · by_cases hz'V' : z' ∈ V'
                  · exact Finset.mem_union_left _ hz'V'
                  · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
                      ⟨Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_inter.mp hz').1, (Finset.mem_inter.mp hz').2⟩, hz'V'⟩)
                · rcases Finset.mem_insert.mp hu2 with rfl | hu'
                  · by_cases hz'V' : z' ∈ V'
                    · exact Finset.mem_union_left _ hz'V'
                    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
                        ⟨Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_inter.mp hz').1, (Finset.mem_inter.mp hz').2⟩, hz'V'⟩)
                  · exact Finset.mem_union_left _ (hV'_inv u hu' hz')
              · exact Finset.union_subset
                  (hA'_inv.trans (Finset.biUnion_subset_biUnion_of_subset_left _
                    (Finset.subset_insert v₂ U' |>.trans (Finset.subset_insert v₁ _))))
                  (fun a ha ↦ by
                    rcases Finset.mem_union.mp (Finset.mem_filter.mp ha).1 with ha1 | ha2
                    · exact Finset.mem_biUnion.mpr ⟨v₁, Finset.mem_insert_self v₁ _, ha1⟩
                    · exact Finset.mem_biUnion.mpr ⟨v₂, Finset.mem_insert_of_mem (Finset.mem_insert_self v₂ _), ha2⟩)
              · intro c hc
                obtain ⟨hcO'', hcnU''⟩ := Finset.mem_sdiff.mp hc
                rcases Finset.mem_union.mp hcO'' with hcOX | hcZ
                · rcases Finset.mem_union.mp hcOX with hcO | hcX
                  · have hcnU : c ∉ U := fun h ↦ hcnU'' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))
                    obtain ⟨w', hw'U, hw'c⟩ := hpar c (Finset.mem_sdiff.mpr ⟨hcO, hcnU⟩)
                    exact ⟨w', Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw'U)), hw'c⟩
                  · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self b U)),
                      starNbrs_symm (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hXF hcX)).1).1⟩
                · have hcFp := (Finset.mem_inter.mp hcZ).2
                  rcases Finset.mem_union.mp (Finset.mem_inter.mp (Finset.mem_sdiff.mp hcFp).1).1 with hc1 | hc2
                  · exact ⟨v₁, Finset.mem_insert_self v₁ _, starNbrs_symm hc1⟩
                  · exact ⟨v₂, Finset.mem_insert_of_mem (Finset.mem_insert_self v₂ _), starNbrs_symm hc2⟩
            · intro Y _ _
              have h0 : decodeK (sB b rot) 0 = ∅ := by
                ext z; simp [decodeK, bitK]
              rw [h0, Finset.empty_inter, Finset.union_empty, hV_eq1]
              refine le_trans (starReachProb_dead_end_collapse (q := σ u0I) (v := v₁) hv₁nT) ?_
              have hsub1 : (O ∪ Y).erase v₁ ⊆ O ∪ Y.erase v₁ := by
                intro z hz; obtain ⟨hne, hOY⟩ := Finset.mem_erase.mp hz
                rcases Finset.mem_union.mp hOY with hO | hY
                · exact Finset.mem_union_left _ hO
                · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, hY⟩)
              refine le_trans (starReachProb_mono_O (q := σ u0I) hsub1) ?_
              refine le_trans (starReachProb_dead_end_collapse (q := σ u0I) (v := v₂) hv₂nT) ?_
              apply starReachProb_mono_O (q := σ u0I)
              intro z hz; obtain ⟨hne, hOY⟩ := Finset.mem_erase.mp hz
              rcases Finset.mem_union.mp hOY with hO | hY
              · exact Finset.mem_union_left _ hO
              · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, hY⟩)
            · intro Y Z hZF2
              rw [hV_eq1]
              refine le_trans (starReachProb_dead_end_collapse (q := σ u0I) (v := v₁) hv₁nT) ?_
              apply starReachProb_mono_O (q := σ u0I)
              intro z hz; obtain ⟨hne, hOYZ⟩ := Finset.mem_erase.mp hz
              rcases Finset.mem_union.mp hOYZ with hOY | hZ
              · rcases Finset.mem_union.mp hOY with hO | hY
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ hO)
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, hY⟩))
              · exact Finset.mem_union_right _ hZ
            · intro Y Z hZF1
              rw [hV_eq2]
              refine le_trans (starReachProb_dead_end_collapse (q := σ u0I) (v := v₂) hv₂nT) ?_
              apply starReachProb_mono_O (q := σ u0I)
              intro z hz; obtain ⟨hne, hOYZ⟩ := Finset.mem_erase.mp hz
              rcases Finset.mem_union.mp hOYZ with hOY | hZ
              · rcases Finset.mem_union.mp hOY with hO | hY
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ hO)
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, hY⟩))
              · exact Finset.mem_union_right _ hZ
          have hdo := hexpand_pair_helper 0 1 5 (by omega) A2_d0o1_rot N2_d0o1_rot availDO reachPdo
            (A2_d0o1_rot_inj b rot) (N2_d0o1_rot_inj b rot)
            (A2_d0o1_mem_neighbors b rot)
            (fun i ↦ by simp [A2_d0o1_rot, shiftRot]) (fun j ↦ by simp [N2_d0o1_rot, shiftRot])
            (N2_pair_contain_origin rot).1 (N2_pair_nbr_in_A2_origin rot).1 (availDO_iff b rot) reachPdo_cast
          have ho3d4 := hexpand_pair_helper 4 3 5 (by omega) A2_o3d4_rot N2_o3d4_rot availDO reachPdo
            (A2_o3d4_rot_inj b rot) (N2_o3d4_rot_inj b rot)
            (A2_o3d4_mem_neighbors b rot)
            (fun i ↦ by simp [A2_o3d4_rot, shiftRot]) (fun j ↦ by simp [N2_o3d4_rot, shiftRot])
            (N2_pair_contain_origin rot).2 (N2_pair_nbr_in_A2_origin rot).2 (availO3D4_iff b rot) reachPdo_cast
          have ho12 := hexpand_pair_helper 1 2 6 (by omega) A2_o1o2_rot N2_o1o2_rot availO12 reachPo12
            (A2_o1o2_rot_inj b rot) (N2_o1o2_rot_inj b rot)
            (A2_o1o2_mem_neighbors b rot)
            (fun i ↦ by simp [A2_o1o2_rot, shiftRot]) (fun j ↦ by simp [N2_o1o2_rot, shiftRot])
            (N2_o12_contain_origin rot).1 (N2_o12_nbr_in_A2_origin rot).1 (availO12_iff b rot) reachPo12_cast
          have ho23 := hexpand_pair_helper 3 2 6 (by omega) A2_o2o3_rot N2_o2o3_rot availO12 reachPo12
            (A2_o2o3_rot_inj b rot) (N2_o2o3_rot_inj b rot)
            (A2_o2o3_mem_neighbors b rot)
            (fun i ↦ by simp [A2_o2o3_rot, shiftRot]) (fun j ↦ by simp [N2_o2o3_rot, shiftRot])
            (N2_o12_contain_origin rot).2 (N2_o12_nbr_in_A2_origin rot).2 (availO23_iff b rot) reachPo12_cast
          -- Assemble LHS and apply 6-bucket `twoStep_dom` + `hRHS_S5`!
          rw [hLHS]
          change maskMean F (1 - u0) (fun aF ↦ starReachProb W_B (1 - u0) V' (O ∪ aF) T_star) ≤ _
          rw [hFeq, maskMean_finK_targetQ (S5_rot_inj b rot) (by omega)]
          have hdec_sub : ∀ m : Fin 32, decodeK (S5_rot b rot) m ⊆ F := fun m z hz ↦ by
            rw [hFeq]; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
            exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
          have hdec_inter : ∀ m : Fin 32, decodeK (S5_rot b rot) m ∩ F = decodeK (S5_rot b rot) m :=
            fun m ↦ Finset.inter_eq_left.mpr (hdec_sub m)
          refine le_trans ?_ (by simpa only [hdec_inter] using hRHS_S5)
          -- Bit-membership helpers
          have hmem_o1 : ∀ y : Fin 32, (y.1 &&& 2) = 2 → S5_rot b rot 1 ∈ decodeK (S5_rot b rot) y :=
            fun y hy ↦ decodeK_mem_of_bit 1 (by revert y hy; decide)
          have hmem_o3 : ∀ y : Fin 32, (y.1 &&& 8) = 8 → S5_rot b rot 3 ∈ decodeK (S5_rot b rot) y :=
            fun y hy ↦ decodeK_mem_of_bit 3 (by revert y hy; decide)
          have hmem_d0 : ∀ y : Fin 32, (y.1 &&& 1) = 1 → S5_rot b rot 0 ∈ decodeK (S5_rot b rot) y :=
            fun y hy ↦ decodeK_mem_of_bit 0 (by revert y hy; decide)
          have hmem_d4 : ∀ y : Fin 32, (y.1 &&& 16) = 16 → S5_rot b rot 4 ∈ decodeK (S5_rot b rot) y :=
            fun y hy ↦ decodeK_mem_of_bit 4 (by revert y hy; decide)
          have hmem_do : ∀ y : Fin 32, (y.1 &&& 3) = 3 →
              S5_rot b rot 0 ∈ decodeK (S5_rot b rot) y ∧ S5_rot b rot 1 ∈ decodeK (S5_rot b rot) y :=
            fun y hy ↦ ⟨decodeK_mem_of_bit 0 (by revert y hy; decide), decodeK_mem_of_bit 1 (by revert y hy; decide)⟩
          have hmem_o3d4 : ∀ y : Fin 32, (y.1 &&& 24) = 24 →
              S5_rot b rot 4 ∈ decodeK (S5_rot b rot) y ∧ S5_rot b rot 3 ∈ decodeK (S5_rot b rot) y :=
            fun y hy ↦ ⟨decodeK_mem_of_bit 4 (by revert y hy; decide), decodeK_mem_of_bit 3 (by revert y hy; decide)⟩
          have hmem_o12 : ∀ y : Fin 32, (y.1 &&& 6) = 6 →
              S5_rot b rot 1 ∈ decodeK (S5_rot b rot) y ∧ S5_rot b rot 2 ∈ decodeK (S5_rot b rot) y :=
            fun y hy ↦ ⟨decodeK_mem_of_bit 1 (by revert y hy; decide), decodeK_mem_of_bit 2 (by revert y hy; decide)⟩
          have hmem_o23 : ∀ y : Fin 32, (y.1 &&& 12) = 12 →
              S5_rot b rot 3 ∈ decodeK (S5_rot b rot) y ∧ S5_rot b rot 2 ∈ decodeK (S5_rot b rot) y :=
            fun y hy ↦ ⟨decodeK_mem_of_bit 3 (by revert y hy; decide), decodeK_mem_of_bit 2 (by revert y hy; decide)⟩
          -- Define the 7 pairs of LHS/RHS functions on Fin 32 (and Fin 32 × Fin M)
          let Fo1 := (starNbrs (S5_rot b rot 1) ∩ W_B) \ V'
          let Fo3 := (starNbrs (S5_rot b rot 3) ∩ W_B) \ V'
          let Fd0 := (starNbrs (S5_rot b rot 0) ∩ W_B) \ V'
          let Fd4 := (starNbrs (S5_rot b rot 4) ∩ W_B) \ V'
          let Fdo := ((starNbrs (S5_rot b rot 0) ∪ starNbrs (S5_rot b rot 1)) ∩ W_B) \ V'
          let Fo3d4 := ((starNbrs (S5_rot b rot 4) ∪ starNbrs (S5_rot b rot 3)) ∩ W_B) \ V'
          let Fo12 := ((starNbrs (S5_rot b rot 1) ∪ starNbrs (S5_rot b rot 2)) ∩ W_B) \ V'
          let Fo23 := ((starNbrs (S5_rot b rot 3) ∪ starNbrs (S5_rot b rot 2)) ∩ W_B) \ V'
          let Ao1 := (neighbors (S5_rot b rot 1)).filter (fun a ↦ ∃ z ∈ Fo1, a ∈ neighbors z)
          let Ao3 := (neighbors (S5_rot b rot 3)).filter (fun a ↦ ∃ z ∈ Fo3, a ∈ neighbors z)
          let Ad0 := (neighbors (S5_rot b rot 0)).filter (fun a ↦ ∃ z ∈ Fd0, a ∈ neighbors z)
          let Ad4 := (neighbors (S5_rot b rot 4)).filter (fun a ↦ ∃ z ∈ Fd4, a ∈ neighbors z)
          let Ado := (neighbors (S5_rot b rot 0) ∪ neighbors (S5_rot b rot 1)).filter (fun a ↦ ∃ z ∈ Fdo, a ∈ neighbors z)
          let Ao3d4 := (neighbors (S5_rot b rot 4) ∪ neighbors (S5_rot b rot 3)).filter (fun a ↦ ∃ z ∈ Fo3d4, a ∈ neighbors z)
          let Ao12 := (neighbors (S5_rot b rot 1) ∪ neighbors (S5_rot b rot 2)).filter (fun a ↦ ∃ z ∈ Fo12, a ∈ neighbors z)
          let Ao23 := (neighbors (S5_rot b rot 3) ∪ neighbors (S5_rot b rot 2)).filter (fun a ↦ ∃ z ∈ Fo23, a ∈ neighbors z)
          exact twoStep_dom
            (fun y ↦ starReachProb W_B (1 - u0) V' (O ∪ decodeK (S5_rot b rot) y) T_star)
            (fun x ↦ siteReachProb W_B W_A u0 V' (O ∪ decodeK (S5_rot b rot) x) A_insp' T_site)
            (fun y z ↦ starReachProb W_B (1 - u0) (V' ∪ Fo1) (O ∪ decodeK (S5_rot b rot) y ∪ (decodeK (N2_o1_rot b rot) z ∩ Fo1)) T_star)
            (fun x z ↦ siteReachProb W_B W_A u0 (V' ∪ Fo1) (O ∪ decodeK (S5_rot b rot) x ∪ (decodeK (N2_o1_rot b rot) z ∩ Fo1)) (A_insp' ∪ Ao1) T_site)
            (fun y z ↦ starReachProb W_B (1 - u0) (V' ∪ Fo3) (O ∪ decodeK (S5_rot b rot) y ∪ (decodeK (N2_o3_rot b rot) z ∩ Fo3)) T_star)
            (fun x z ↦ siteReachProb W_B W_A u0 (V' ∪ Fo3) (O ∪ decodeK (S5_rot b rot) x ∪ (decodeK (N2_o3_rot b rot) z ∩ Fo3)) (A_insp' ∪ Ao3) T_site)
            (fun y z ↦ starReachProb W_B (1 - u0) (V' ∪ Fd0) (O ∪ decodeK (S5_rot b rot) y ∪ (decodeK (N2_d0_rot b rot) z ∩ Fd0)) T_star)
            (fun x z ↦ siteReachProb W_B W_A u0 (V' ∪ Fd0) (O ∪ decodeK (S5_rot b rot) x ∪ (decodeK (N2_d0_rot b rot) z ∩ Fd0)) (A_insp' ∪ Ad0) T_site)
            (fun y z ↦ starReachProb W_B (1 - u0) (V' ∪ Fd4) (O ∪ decodeK (S5_rot b rot) y ∪ (decodeK (N2_d4_rot b rot) z ∩ Fd4)) T_star)
            (fun x z ↦ siteReachProb W_B W_A u0 (V' ∪ Fd4) (O ∪ decodeK (S5_rot b rot) x ∪ (decodeK (N2_d4_rot b rot) z ∩ Fd4)) (A_insp' ∪ Ad4) T_site)
            (fun y z ↦ starReachProb W_B (1 - u0) (V' ∪ Fdo) (O ∪ decodeK (S5_rot b rot) y ∪ (decodeK (N2_d0o1_rot b rot) z ∩ Fdo)) T_star)
            (fun x z ↦ siteReachProb W_B W_A u0 (V' ∪ Fdo) (O ∪ decodeK (S5_rot b rot) x ∪ (decodeK (N2_d0o1_rot b rot) z ∩ Fdo)) (A_insp' ∪ Ado) T_site)
            (fun y z ↦ starReachProb W_B (1 - u0) (V' ∪ Fo3d4) (O ∪ decodeK (S5_rot b rot) y ∪ (decodeK (N2_o3d4_rot b rot) z ∩ Fo3d4)) T_star)
            (fun x z ↦ siteReachProb W_B W_A u0 (V' ∪ Fo3d4) (O ∪ decodeK (S5_rot b rot) x ∪ (decodeK (N2_o3d4_rot b rot) z ∩ Fo3d4)) (A_insp' ∪ Ao3d4) T_site)
            (fun y z ↦ starReachProb W_B (1 - u0) (V' ∪ Fo12) (O ∪ decodeK (S5_rot b rot) y ∪ (decodeK (N2_o1o2_rot b rot) z ∩ Fo12)) T_star)
            (fun x z ↦ siteReachProb W_B W_A u0 (V' ∪ Fo12) (O ∪ decodeK (S5_rot b rot) x ∪ (decodeK (N2_o1o2_rot b rot) z ∩ Fo12)) (A_insp' ∪ Ao12) T_site)
            (fun y z ↦ starReachProb W_B (1 - u0) (V' ∪ Fo23) (O ∪ decodeK (S5_rot b rot) y ∪ (decodeK (N2_o2o3_rot b rot) z ∩ Fo23)) T_star)
            (fun x z ↦ siteReachProb W_B W_A u0 (V' ∪ Fo23) (O ∪ decodeK (S5_rot b rot) x ∪ (decodeK (N2_o2o3_rot b rot) z ∩ Fo23)) (A_insp' ∪ Ao23) T_site)
            -- Nonnegativity (9)
            (fun _ ↦ starReachProb_nonneg W_B (σ u0I) _ _ _)
            (fun _ _ _ ↦ starReachProb_nonneg W_B (σ u0I) _ _ _)
            (fun _ _ _ ↦ starReachProb_nonneg W_B (σ u0I) _ _ _)
            (fun _ _ _ ↦ starReachProb_nonneg W_B (σ u0I) _ _ _)
            (fun _ _ _ ↦ starReachProb_nonneg W_B (σ u0I) _ _ _)
            (fun _ _ _ ↦ starReachProb_nonneg W_B (σ u0I) _ _ _)
            (fun _ _ _ ↦ starReachProb_nonneg W_B (σ u0I) _ _ _)
            (fun _ _ _ ↦ starReachProb_nonneg W_B (σ u0I) _ _ _)
            (fun _ _ _ ↦ starReachProb_nonneg W_B (σ u0I) _ _ _)
            -- Monotonicity of g* (9)
            (fun x y hxy ↦ starReachProb_mono_O (q := σ u0I) (Finset.union_subset_union_right ((decodeK_subset_iff (S5_rot_inj b rot) y x).mpr hxy)))
            (fun x y zx zy _ _ hxy hz ↦ starReachProb_mono_O (q := σ u0I) (Finset.union_subset_union
              (Finset.union_subset_union_right ((decodeK_subset_iff (S5_rot_inj b rot) y x).mpr hxy))
              (Finset.inter_subset_inter_right ((decodeK_subset_iff (N2_o1_rot_inj b rot) zy zx).mpr hz))))
            (fun x y zx zy _ _ hxy hz ↦ starReachProb_mono_O (q := σ u0I) (Finset.union_subset_union
              (Finset.union_subset_union_right ((decodeK_subset_iff (S5_rot_inj b rot) y x).mpr hxy))
              (Finset.inter_subset_inter_right ((decodeK_subset_iff (N2_o3_rot_inj b rot) zy zx).mpr hz))))
            (fun x y zx zy _ _ hxy hz ↦ starReachProb_mono_O (q := σ u0I) (Finset.union_subset_union
              (Finset.union_subset_union_right ((decodeK_subset_iff (S5_rot_inj b rot) y x).mpr hxy))
              (Finset.inter_subset_inter_right ((decodeK_subset_iff (N2_d0_rot_inj b rot) zy zx).mpr hz))))
            (fun x y zx zy _ _ hxy hz ↦ starReachProb_mono_O (q := σ u0I) (Finset.union_subset_union
              (Finset.union_subset_union_right ((decodeK_subset_iff (S5_rot_inj b rot) y x).mpr hxy))
              (Finset.inter_subset_inter_right ((decodeK_subset_iff (N2_d4_rot_inj b rot) zy zx).mpr hz))))
            (fun x y zx zy _ _ hxy hz ↦ starReachProb_mono_O (q := σ u0I) (Finset.union_subset_union
              (Finset.union_subset_union_right ((decodeK_subset_iff (S5_rot_inj b rot) y x).mpr hxy))
              (Finset.inter_subset_inter_right ((decodeK_subset_iff (N2_d0o1_rot_inj b rot) zy zx).mpr hz))))
            (fun x y zx zy _ _ hxy hz ↦ starReachProb_mono_O (q := σ u0I) (Finset.union_subset_union
              (Finset.union_subset_union_right ((decodeK_subset_iff (S5_rot_inj b rot) y x).mpr hxy))
              (Finset.inter_subset_inter_right ((decodeK_subset_iff (N2_o3d4_rot_inj b rot) zy zx).mpr hz))))
            (fun x y zx zy _ _ hxy hz ↦ starReachProb_mono_O (q := σ u0I) (Finset.union_subset_union
              (Finset.union_subset_union_right ((decodeK_subset_iff (S5_rot_inj b rot) y x).mpr hxy))
              (Finset.inter_subset_inter_right ((decodeK_subset_iff (N2_o1o2_rot_inj b rot) zy zx).mpr hz))))
            (fun x y zx zy _ _ hxy hz ↦ starReachProb_mono_O (q := σ u0I) (Finset.union_subset_union
              (Finset.union_subset_union_right ((decodeK_subset_iff (S5_rot_inj b rot) y x).mpr hxy))
              (Finset.inter_subset_inter_right ((decodeK_subset_iff (N2_o2o3_rot_inj b rot) zy zx).mpr hz))))
            -- Pointwise g* ≤ h* (9)
            (fun x ↦ hIH_un _ _ Finset.Subset.rfl (hdec_sub x))
            (fun x z hx ↦ ho1.2.2.1 _ _ (hmem_o1 x hx) Finset.Subset.rfl (hdec_sub x) z z (by revert z; decide))
            (fun x z hx ↦ ho3.2.2.1 _ _ (hmem_o3 x hx) Finset.Subset.rfl (hdec_sub x) z z (by revert z; decide))
            (fun x z hx ↦ hd0.2.2.1 _ _ (hmem_d0 x hx) Finset.Subset.rfl (hdec_sub x) z z (by revert z; decide))
            (fun x z hx ↦ hd4.2.2.1 _ _ (hmem_d4 x hx) Finset.Subset.rfl (hdec_sub x) z z (by revert z; decide))
            (fun x z hx ↦ hdo.2.2.1 _ _ (hmem_do x hx).1 (hmem_do x hx).2 Finset.Subset.rfl (hdec_sub x) z z (by revert z; decide))
            (fun x z hx ↦ ho3d4.2.2.1 _ _ (hmem_o3d4 x hx).1 (hmem_o3d4 x hx).2 Finset.Subset.rfl (hdec_sub x) z z (by revert z; decide))
            (fun x z hx ↦ ho12.2.2.1 _ _ (hmem_o12 x hx).1 (hmem_o12 x hx).2 Finset.Subset.rfl (hdec_sub x) z z (by revert z; decide))
            (fun x z hx ↦ ho23.2.2.1 _ _ (hmem_o23 x hx).1 (hmem_o23 x hx).2 Finset.Subset.rfl (hdec_sub x) z z (by revert z; decide))
            -- LHS peel equalities (8)
            (fun y hy ↦ ho1.1 _ (Finset.mem_union_right O (hmem_o1 y hy))
              (Finset.union_subset (hOV.trans Finset.subset_union_left) ((hdec_sub y).trans Finset.subset_union_right)))
            (fun y hy ↦ ho3.1 _ (Finset.mem_union_right O (hmem_o3 y hy))
              (Finset.union_subset (hOV.trans Finset.subset_union_left) ((hdec_sub y).trans Finset.subset_union_right)))
            (fun y hy ↦ hd0.1 _ (Finset.mem_union_right O (hmem_d0 y hy))
              (Finset.union_subset (hOV.trans Finset.subset_union_left) ((hdec_sub y).trans Finset.subset_union_right)))
            (fun y hy ↦ hd4.1 _ (Finset.mem_union_right O (hmem_d4 y hy))
              (Finset.union_subset (hOV.trans Finset.subset_union_left) ((hdec_sub y).trans Finset.subset_union_right)))
            (fun y hy ↦ hdo.1 _ (Finset.mem_union_right O (hmem_do y hy).1) (Finset.mem_union_right O (hmem_do y hy).2))
            (fun y hy ↦ ho3d4.1 _ (Finset.mem_union_right O (hmem_o3d4 y hy).1) (Finset.mem_union_right O (hmem_o3d4 y hy).2))
            (fun y hy ↦ ho12.1 _ (Finset.mem_union_right O (hmem_o12 y hy).1) (Finset.mem_union_right O (hmem_o12 y hy).2))
            (fun y hy ↦ ho23.1 _ (Finset.mem_union_right O (hmem_o23 y hy).1) (Finset.mem_union_right O (hmem_o23 y hy).2))
            -- RHS peel inequalities (8)
            (fun x hx ↦ ho1.2.1 _ (Finset.mem_union_right O (hmem_o1 x hx)))
            (fun x hx ↦ ho3.2.1 _ (Finset.mem_union_right O (hmem_o3 x hx)))
            (fun x hx ↦ hd0.2.1 _ (Finset.mem_union_right O (hmem_d0 x hx)))
            (fun x hx ↦ hd4.2.1 _ (Finset.mem_union_right O (hmem_d4 x hx)))
            (fun x hx ↦ hdo.2.1 _ (Finset.mem_union_right O (hmem_do x hx).1) (Finset.mem_union_right O (hmem_do x hx).2))
            (fun x hx ↦ ho3d4.2.1 _ (Finset.mem_union_right O (hmem_o3d4 x hx).1) (Finset.mem_union_right O (hmem_o3d4 x hx).2))
            (fun x hx ↦ ho12.2.1 _ (Finset.mem_union_right O (hmem_o12 x hx).1) (Finset.mem_union_right O (hmem_o12 x hx).2))
            (fun x hx ↦ ho23.2.1 _ (Finset.mem_union_right O (hmem_o23 x hx).1) (Finset.mem_union_right O (hmem_o23 x hx).2))
            -- Full dead-end collapses z = 0 (8)
            (fun y hy ↦ by
              have hcl : (decodeK (S5_rot b rot) y).erase (S5_rot b rot 1) = decodeK (S5_rot b rot) (clearMask y 2) := decodeK_clearMask_single (b := b) (k := rot) y 1
              rw [← hcl]; exact ho1.2.2.2 _ (hmem_o1 y hy))
            (fun y hy ↦ by
              have hcl : (decodeK (S5_rot b rot) y).erase (S5_rot b rot 3) = decodeK (S5_rot b rot) (clearMask y 8) := decodeK_clearMask_single (b := b) (k := rot) y 3
              rw [← hcl]; exact ho3.2.2.2 _ (hmem_o3 y hy))
            (fun y hy ↦ by
              have hcl : (decodeK (S5_rot b rot) y).erase (S5_rot b rot 0) = decodeK (S5_rot b rot) (clearMask y 1) := decodeK_clearMask_single (b := b) (k := rot) y 0
              rw [← hcl]; exact hd0.2.2.2 _ (hmem_d0 y hy))
            (fun y hy ↦ by
              have hcl : (decodeK (S5_rot b rot) y).erase (S5_rot b rot 4) = decodeK (S5_rot b rot) (clearMask y 16) := decodeK_clearMask_single (b := b) (k := rot) y 4
              rw [← hcl]; exact hd4.2.2.2 _ (hmem_d4 y hy))
            (fun y hy ↦ by
              have hcl := decodeK_clearMask_pair (b := b) (k := rot) y 0 1 3 (fun i ↦ by revert y i; decide)
              rw [← hcl]; exact hdo.2.2.2.1 _ (hmem_do y hy).1 (hmem_do y hy).2)
            (fun y hy ↦ by
              have hcl := decodeK_clearMask_pair (b := b) (k := rot) y 4 3 24 (fun i ↦ by revert y i; decide)
              rw [← hcl]; exact ho3d4.2.2.2.1 _ (hmem_o3d4 y hy).1 (hmem_o3d4 y hy).2)
            (fun y hy ↦ by
              have hcl := decodeK_clearMask_pair (b := b) (k := rot) y 1 2 6 (fun i ↦ by revert y i; decide)
              rw [← hcl]; exact ho12.2.2.2.1 _ (hmem_o12 y hy).1 (hmem_o12 y hy).2)
            (fun y hy ↦ by
              have hcl := decodeK_clearMask_pair (b := b) (k := rot) y 3 2 12 (fun i ↦ by revert y i; decide)
              rw [← hcl]; exact ho23.2.2.2.1 _ (hmem_o23 y hy).1 (hmem_o23 y hy).2)
            -- Partial dead-end collapses (4)
            (fun y _ ↦ by
              have hcl : (decodeK (S5_rot b rot) y).erase (S5_rot b rot 0) = decodeK (S5_rot b rot) (clearMask y 1) := decodeK_clearMask_single (b := b) (k := rot) y 0
              have hzeq := (decodeK_pair_partial_16 b rot).1
              have hsubZ : decodeK (N2_d0o1_rot b rot) ⟨16, by decide⟩ ∩ Fdo =
                  decodeK (N2_o1_rot b rot) ⟨4, by decide⟩ ∩ Fo1 := by
                rw [hzeq]; ext z; simp only [Finset.mem_inter, Fdo, Fo1, Finset.mem_sdiff, Finset.mem_union]
                constructor
                · rintro ⟨hz, ⟨_, hzW⟩, hznV'⟩
                  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
                  have hj2 : j = ⟨2, by decide⟩ := by fin_cases j <;> simp [bitK] at hj ⊢
                  subst hj2
                  have hst : N2_o1_rot b rot ⟨2, by decide⟩ ∈ starNbrs (S5_rot b rot 1) := by
                    rw [starNbrs_shift]
                    have hsh : ((N2_o1_rot b rot ⟨2, by decide⟩).1 - (S5_rot b rot 1).1,
                        (N2_o1_rot b rot ⟨2, by decide⟩).2 - (S5_rot b rot 1).2) =
                        ((N2_o1_rot (0, 0) rot ⟨2, by decide⟩).1 - (S5_rot (0, 0) rot 1).1,
                         (N2_o1_rot (0, 0) rot ⟨2, by decide⟩).2 - (S5_rot (0, 0) rot 1).2) := by
                      simp [N2_o1_rot, S5_rot, shiftRot]
                    rw [hsh]
                    exact (by decide : ∀ r : Fin 4, ((N2_o1_rot (0, 0) r ⟨2, by decide⟩).1 - (S5_rot (0, 0) r 1).1, (N2_o1_rot (0, 0) r ⟨2, by decide⟩).2 - (S5_rot (0, 0) r 1).2) ∈ starNbrs (0, 0)) rot
                  exact ⟨hz, ⟨hst, hzW⟩, hznV'⟩
                · rintro ⟨hz, ⟨hst, hzW⟩, hznV'⟩
                  exact ⟨hz, ⟨Or.inr hst, hzW⟩, hznV'⟩
              rw [← hcl, hsubZ]
              exact hdo.2.2.2.2.1 _ _ Finset.inter_subset_right)
            (fun y _ z hz ↦ by
              have hcl : (decodeK (S5_rot b rot) y).erase (S5_rot b rot 1) = decodeK (S5_rot b rot) (clearMask y 2) := decodeK_clearMask_single (b := b) (k := rot) y 1
              have hzeq := (decodeK_pair_partial_123 b rot z hz).1
              have hsubZ : decodeK (N2_d0o1_rot b rot) z ∩ Fdo =
                  decodeK (N2_d0_rot b rot) ⟨z.1, by omega⟩ ∩ Fd0 := by
                rw [hzeq]; ext w; simp only [Finset.mem_inter, Fdo, Fd0, Finset.mem_sdiff, Finset.mem_union]
                constructor
                · rintro ⟨hw, ⟨_, hwW⟩, hwnV'⟩
                  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
                  have hst : N2_d0_rot b rot j ∈ starNbrs (S5_rot b rot 0) := by
                    rw [starNbrs_shift]
                    have hsh : ((N2_d0_rot b rot j).1 - (S5_rot b rot 0).1,
                        (N2_d0_rot b rot j).2 - (S5_rot b rot 0).2) =
                        ((N2_d0_rot (0, 0) rot j).1 - (S5_rot (0, 0) rot 0).1,
                         (N2_d0_rot (0, 0) rot j).2 - (S5_rot (0, 0) rot 0).2) := by
                      simp [N2_d0_rot, S5_rot, shiftRot]
                    rw [hsh]
                    exact (by decide : ∀ (r : Fin 4) (j : Fin 4), ((N2_d0_rot (0, 0) r j).1 - (S5_rot (0, 0) r 0).1, (N2_d0_rot (0, 0) r j).2 - (S5_rot (0, 0) r 0).2) ∈ starNbrs (0, 0)) rot j
                  exact ⟨hw, ⟨hst, hwW⟩, hwnV'⟩
                · rintro ⟨hw, ⟨hst, hwW⟩, hwnV'⟩
                  exact ⟨hw, ⟨Or.inl hst, hwW⟩, hwnV'⟩
              rw [← hcl, hsubZ]
              exact hdo.2.2.2.2.2 _ _ Finset.inter_subset_right)
            (fun y _ ↦ by
              have hcl : (decodeK (S5_rot b rot) y).erase (S5_rot b rot 4) = decodeK (S5_rot b rot) (clearMask y 16) := decodeK_clearMask_single (b := b) (k := rot) y 4
              have hzeq := (decodeK_pair_partial_16 b rot).2
              have hsubZ : decodeK (N2_o3d4_rot b rot) ⟨16, by decide⟩ ∩ Fo3d4 =
                  decodeK (N2_o3_rot b rot) ⟨4, by decide⟩ ∩ Fo3 := by
                rw [hzeq]; ext z; simp only [Finset.mem_inter, Fo3d4, Fo3, Finset.mem_sdiff, Finset.mem_union]
                constructor
                · rintro ⟨hz, ⟨_, hzW⟩, hznV'⟩
                  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
                  have hj2 : j = ⟨2, by decide⟩ := by fin_cases j <;> simp [bitK] at hj ⊢
                  subst hj2
                  have hst : N2_o3_rot b rot ⟨2, by decide⟩ ∈ starNbrs (S5_rot b rot 3) := by
                    rw [starNbrs_shift]
                    have hsh : ((N2_o3_rot b rot ⟨2, by decide⟩).1 - (S5_rot b rot 3).1,
                        (N2_o3_rot b rot ⟨2, by decide⟩).2 - (S5_rot b rot 3).2) =
                        ((N2_o3_rot (0, 0) rot ⟨2, by decide⟩).1 - (S5_rot (0, 0) rot 3).1,
                         (N2_o3_rot (0, 0) rot ⟨2, by decide⟩).2 - (S5_rot (0, 0) rot 3).2) := by
                      simp [N2_o3_rot, S5_rot, shiftRot]
                    rw [hsh]
                    exact (by decide : ∀ r : Fin 4, ((N2_o3_rot (0, 0) r ⟨2, by decide⟩).1 - (S5_rot (0, 0) r 3).1, (N2_o3_rot (0, 0) r ⟨2, by decide⟩).2 - (S5_rot (0, 0) r 3).2) ∈ starNbrs (0, 0)) rot
                  exact ⟨hz, ⟨hst, hzW⟩, hznV'⟩
                · rintro ⟨hz, ⟨hst, hzW⟩, hznV'⟩
                  exact ⟨hz, ⟨Or.inr hst, hzW⟩, hznV'⟩
              rw [← hcl, hsubZ]
              exact ho3d4.2.2.2.2.1 _ _ Finset.inter_subset_right)
            (fun y _ z hz ↦ by
              have hcl : (decodeK (S5_rot b rot) y).erase (S5_rot b rot 3) = decodeK (S5_rot b rot) (clearMask y 8) := decodeK_clearMask_single (b := b) (k := rot) y 3
              have hzeq := (decodeK_pair_partial_123 b rot z hz).2
              have hsubZ : decodeK (N2_o3d4_rot b rot) z ∩ Fo3d4 =
                  decodeK (N2_d4_rot b rot) ⟨z.1, by omega⟩ ∩ Fd4 := by
                rw [hzeq]; ext w; simp only [Finset.mem_inter, Fo3d4, Fd4, Finset.mem_sdiff, Finset.mem_union]
                constructor
                · rintro ⟨hw, ⟨_, hwW⟩, hwnV'⟩
                  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
                  have hst : N2_d4_rot b rot j ∈ starNbrs (S5_rot b rot 4) := by
                    rw [starNbrs_shift]
                    have hsh : ((N2_d4_rot b rot j).1 - (S5_rot b rot 4).1,
                        (N2_d4_rot b rot j).2 - (S5_rot b rot 4).2) =
                        ((N2_d4_rot (0, 0) rot j).1 - (S5_rot (0, 0) rot 4).1,
                         (N2_d4_rot (0, 0) rot j).2 - (S5_rot (0, 0) rot 4).2) := by
                      simp [N2_d4_rot, S5_rot, shiftRot]
                    rw [hsh]
                    exact (by decide : ∀ (r : Fin 4) (j : Fin 4), ((N2_d4_rot (0, 0) r j).1 - (S5_rot (0, 0) r 4).1, (N2_d4_rot (0, 0) r j).2 - (S5_rot (0, 0) r 4).2) ∈ starNbrs (0, 0)) rot j
                  exact ⟨hw, ⟨hst, hwW⟩, hwnV'⟩
                · rintro ⟨hw, ⟨hst, hwW⟩, hwnV'⟩
                  exact ⟨hw, ⟨Or.inl hst, hwW⟩, hwnV'⟩
              rw [← hcl, hsubZ]
              exact ho3d4.2.2.2.2.2 _ _ Finset.inter_subset_right)
        · -- CASE 1: F ⊊ S5 — some `j : Fin 5` is missing from `F`, apply 1-step `step4_dom_core`!
          push Not at hfull
          obtain ⟨j, hj⟩ := hfull
          rw [hLHS]
          fin_cases j
          · exact le_trans (step4_dom_core (A3_rot_inj b rot) (S5_rot_inj b rot) (availS5_iff b rot)
              0 F hF_rot hj _ _ (fun _ _ ↦ starReachProb_nonneg W_B (σ u0I) _ _ _) (fun _ _ h12 _ ↦ starReachProb_mono_O (q := σ u0I) (Finset.union_subset_union_right h12)) hIH_un) hRHS_S5
          · exact le_trans (step4_dom_core (A3_rot_inj b rot) (S5_rot_inj b rot) (availS5_iff b rot)
              1 F hF_rot hj _ _ (fun _ _ ↦ starReachProb_nonneg W_B (σ u0I) _ _ _) (fun _ _ h12 _ ↦ starReachProb_mono_O (q := σ u0I) (Finset.union_subset_union_right h12)) hIH_un) hRHS_S5
          · exact le_trans (step4_dom_core (A3_rot_inj b rot) (S5_rot_inj b rot) (availS5_iff b rot)
              2 F hF_rot hj _ _ (fun _ _ ↦ starReachProb_nonneg W_B (σ u0I) _ _ _) (fun _ _ h12 _ ↦ starReachProb_mono_O (q := σ u0I) (Finset.union_subset_union_right h12)) hIH_un) hRHS_S5
          · -- j = 3: mirror reverse (3 ↦ 1)!
            have hF_rev : F ⊆ Finset.univ.image (S5_rot b rot ∘ rev5F) := fun z hz ↦ by
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hF_rot hz)
              exact Finset.mem_image.mpr ⟨rev5F i, Finset.mem_univ _, by
                simp only [Function.comp_apply]; congr 1; fin_cases i <;> decide⟩
            have hA_rev : A_used ⊆ Finset.univ.image (A3_rot b rot ∘ rev3F) := fun a ha ↦ by
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hA_rot ha)
              exact Finset.mem_image.mpr ⟨rev3F i, Finset.mem_univ _, by
                simp only [Function.comp_apply]; congr 1; fin_cases i <;> decide⟩
            have hRHS_rev :
                ∑ x : Fin 32, (reachP5 x : ℝ) *
                  siteReachProb W_B W_A u0 V' (O ∪ (decodeK (S5_rot b rot ∘ rev5F) x ∩ F)) A_insp' T_site ≤
                siteReachProb W_B W_A u0 V O A_insp T_site :=
              siteReachProb_peel_template ((A3_rot_inj b rot).comp rev3F_inj) ((S5_rot_inj b rot).comp rev5F_inj)
                (by omega) (by omega) hbO hF_sub hF_rev hA_disj (hWA b hbW)
                (fun i ↦ A3_rot_mem_neighbors b rot (rev3F i)) hA_rev
                availS5 (availS5_rev_iff b rot) reachP5 reachP5_cast
            exact le_trans (step4_dom_core ((A3_rot_inj b rot).comp rev3F_inj) ((S5_rot_inj b rot).comp rev5F_inj)
              (availS5_rev_iff b rot) 1 F hF_rev hj _ _ (fun _ _ ↦ starReachProb_nonneg W_B (σ u0I) _ _ _) (fun _ _ h12 _ ↦ starReachProb_mono_O (q := σ u0I) (Finset.union_subset_union_right h12)) hIH_un) hRHS_rev
          · -- j = 4: mirror reverse (4 ↦ 0)!
            have hF_rev : F ⊆ Finset.univ.image (S5_rot b rot ∘ rev5F) := fun z hz ↦ by
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hF_rot hz)
              exact Finset.mem_image.mpr ⟨rev5F i, Finset.mem_univ _, by
                simp only [Function.comp_apply]; congr 1; fin_cases i <;> decide⟩
            have hA_rev : A_used ⊆ Finset.univ.image (A3_rot b rot ∘ rev3F) := fun a ha ↦ by
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hA_rot ha)
              exact Finset.mem_image.mpr ⟨rev3F i, Finset.mem_univ _, by
                simp only [Function.comp_apply]; congr 1; fin_cases i <;> decide⟩
            have hRHS_rev :
                ∑ x : Fin 32, (reachP5 x : ℝ) *
                  siteReachProb W_B W_A u0 V' (O ∪ (decodeK (S5_rot b rot ∘ rev5F) x ∩ F)) A_insp' T_site ≤
                siteReachProb W_B W_A u0 V O A_insp T_site :=
              siteReachProb_peel_template ((A3_rot_inj b rot).comp rev3F_inj) ((S5_rot_inj b rot).comp rev5F_inj)
                (by omega) (by omega) hbO hF_sub hF_rev hA_disj (hWA b hbW)
                (fun i ↦ A3_rot_mem_neighbors b rot (rev3F i)) hA_rev
                availS5 (availS5_rev_iff b rot) reachP5 reachP5_cast
            exact le_trans (step4_dom_core ((A3_rot_inj b rot).comp rev3F_inj) ((S5_rot_inj b rot).comp rev5F_inj)
              (availS5_rev_iff b rot) 0 F hF_rev hj _ _ (fun _ _ ↦ starReachProb_nonneg W_B (σ u0I) _ _ _) (fun _ _ h12 _ ↦ starReachProb_mono_O (q := σ u0I) (Finset.union_subset_union_right h12)) hIH_un) hRHS_rev
      · -- O \ U = ∅: no unexpanded open frontier sites remain
        have hOeqU : O = U :=
          Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hOU)) hUO
        have hL : starReachProb W_B (1 - u0) V O T_star = 0 := by
          unfold starReachProb
          have hc : ∀ aB ⊆ W_B \ V, (if starConnected (O ∪ aB) O T_star then (1 : ℝ) else 0) = 0 := by
            intro aB haB
            apply ite_eq_right_iff.mpr; intro h; exfalso; revert h
            rintro ⟨o, ho, t, ht, hp⟩
            have hstay : ∀ {x y : Site},
                Relation.ReflTransGen (fun a b ↦ b ∈ starNbrs a ∧ b ∈ O ∪ aB) x y →
                x ∈ O → y ∈ O := by
              intro x y hpath
              induction hpath with
              | refl => exact id
              | tail _ hst ih' =>
                intro hx; have hyO := ih' hx
                rcases Finset.mem_union.mp hst.2 with hzO | hzaB
                · exact hzO
                · have hzw := (Finset.mem_sdiff.mp (haB hzaB)).1
                  have hznV := (Finset.mem_sdiff.mp (haB hzaB)).2
                  exact False.elim (hznV (hV _ (hOeqU ▸ hyO) (Finset.mem_inter.mpr ⟨hst.1, hzw⟩)))
            exact hOT ⟨t, Finset.mem_inter.mpr ⟨hstay hp ho, hT_sub ht⟩⟩
          rw [maskMean_congr hc, maskMean_const]
        rw [hL]; exact siteReachProb_nonneg W_B W_A V O A_insp T_site u0I

/-! ### Part 5: Root step, union bound, and main upper bound theorem `p_c(S) ≤ 6205/10000` -/

private theorem disjoint_psi_neighbors (B0 : Finset Site) :
    Disjoint (B0.image psi) ((B0.image psi).biUnion neighbors) := by
  rw [Finset.disjoint_left]
  intro z hzB hzA
  obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hzB
  obtain ⟨b, hbB, hzb⟩ := Finset.mem_biUnion.mp hzA
  obtain ⟨⟨i', j'⟩, _, rfl⟩ := Finset.mem_image.mp hbB
  simp only [psi, neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hzb
  omega

private theorem path_diags {R : Site → Site → Prop} (hR : ∀ u v, R u v → v ∈ neighbors u)
    {a b : Site} (h : Relation.ReflTransGen R a b) :
    ∀ d : ℤ, a.2 - a.1 ≤ d → d ≤ b.2 - b.1 →
      ∃ w, Relation.ReflTransGen R a w ∧ w.2 - w.1 = d := by
  induction h with
  | refl => exact fun d h1 h2 ↦ ⟨a, .refl, le_antisymm h1 h2⟩
  | @tail u v hau huv ih =>
    intro d h1 h2
    by_cases hd : d ≤ u.2 - u.1
    · exact ih d h1 hd
    · refine ⟨v, hau.tail huv, ?_⟩
      have hn := hR u v huv
      obtain ⟨p, q⟩ := u; obtain ⟨r, s⟩ := v
      simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hn
      simp only at hd h2 ⊢
      omega

set_option maxHeartbeats 800000 in
/-- Root step: for `n ≥ 1` and `x ∈ [0, n]`, the probability of a matching-lattice path from
`psi (x, 0)` to `T_star = {y = n}` is at most `((1 - u0) / u0^5) * clusterTail (n - 1) u0I`. -/
private theorem starReachFrom_le_clusterTail (n : ℕ) (hn : 1 ≤ n) (x : ℤ)
    (hx : x ∈ Finset.Icc (0 : ℤ) n) :
    let W_B := (boardFS n n).image psi
    let b0 := psi (x, 0)
    let T_star := (Finset.Icc (0 : ℤ) n).image (fun i ↦ psi (i, n))
    maskMean W_B (1 - u0) (fun a ↦ if b0 ∈ a ∧ starConnected a {b0} T_star then 1 else 0) ≤
      ((1 - u0) / u0 ^ 5) * clusterTail (n - 1) u0I := by
  intro W_B b0 T_star
  set T_site := ((boardFS n n).filter (fun z ↦ (n : ℤ) - 1 ≤ z.2)).image psi
  set W_A := W_B.biUnion neighbors
  have hb0_mem : b0 ∈ W_B :=
    Finset.mem_image.mpr ⟨(x, 0), mem_boardFS.mpr ⟨(Finset.mem_Icc.mp hx).1, (Finset.mem_Icc.mp hx).2,
      le_refl 0, Nat.cast_nonneg n⟩, rfl⟩
  have hWA : ∀ b ∈ W_B, neighbors b ⊆ W_A := fun b hb z hz ↦ Finset.mem_biUnion.mpr ⟨b, hb, hz⟩
  have hT_sub : T_star ⊆ T_site := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_image.mpr ⟨(i, n), Finset.mem_filter.mpr ⟨mem_boardFS.mpr
      ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2, Nat.cast_nonneg n, le_refl _⟩, by omega⟩, rfl⟩
  have hT_buf : ∀ b ∈ W_B, b ∉ T_site → ∀ z ∈ starNbrs b, z ∉ T_star := by
    intro b hbW hbnT z hzb hzT
    obtain ⟨⟨bx, by_⟩, hbin, rfl⟩ := Finset.mem_image.mp hbW
    obtain ⟨zx, hzx, rfl⟩ := Finset.mem_image.mp hzT
    have hadj : matchingAdjacent (bx, by_) (zx, n) := psi_matchingAdjacent.mpr hzb
    have hby_lt : by_ < (n : ℤ) - 1 := by
      by_contra hge; push Not at hge
      exact hbnT (Finset.mem_image.mpr ⟨(bx, by_), Finset.mem_filter.mpr ⟨hbin, hge⟩, rfl⟩)
    unfold matchingAdjacent at hadj
    omega
  set F0 := (starNbrs b0 ∩ W_B) \ {b0}
  set V1 := insert b0 F0
  set A1 := neighbors b0
  -- 1. Peel off b0 (factor 1 - u0) and F0 on the LHS
  have hL1 :
      maskMean W_B (1 - u0) (fun a ↦ if b0 ∈ a ∧ starConnected a {b0} T_star then (1 : ℝ) else 0) =
      (1 - u0) * maskMean F0 (1 - u0) (fun aF ↦ starReachProb W_B (1 - u0) V1 (insert b0 aF) T_star) := by
    have hsplit0 : W_B = insert b0 (W_B.erase b0) := (Finset.insert_erase hb0_mem).symm
    conv_lhs => rw [hsplit0, maskMean_insert (Finset.notMem_erase b0 W_B)]
    have hzero : maskMean (W_B.erase b0) (1 - u0)
        (fun a ↦ if b0 ∈ a ∧ starConnected a {b0} T_star then (1 : ℝ) else 0) = 0 := by
      have hc : ∀ a ⊆ W_B.erase b0,
          (if b0 ∈ a ∧ starConnected a {b0} T_star then (1 : ℝ) else 0) = 0 :=
        fun a ha ↦ ite_eq_right_iff.mpr fun ⟨hb, _⟩ ↦ absurd (ha hb) (Finset.notMem_erase b0 W_B)
      rw [maskMean_congr hc, maskMean_const]
    rw [hzero, mul_zero, zero_add]
    congr 1
    have hsplit1 : W_B.erase b0 = F0 ∪ (W_B \ V1) := by
      ext z; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
        F0, V1, Finset.mem_inter, Finset.mem_singleton]
      tauto
    have hdisj1 : Disjoint F0 (W_B \ V1) := by
      rw [Finset.disjoint_left]; intro z hzF hzR
      exact (Finset.mem_sdiff.mp hzR).2 (Finset.mem_insert_of_mem hzF)
    conv_lhs => rw [hsplit1, maskMean_union hdisj1]
    apply maskMean_congr; intro aF haF
    unfold starReachProb
    apply maskMean_congr; intro aR _
    have hiff : (b0 ∈ insert b0 (aF ∪ aR) ∧ starConnected (insert b0 (aF ∪ aR)) {b0} T_star) ↔
        starConnected (insert b0 aF ∪ aR) (insert b0 aF) T_star := by
      have hun : insert b0 (aF ∪ aR) = insert b0 aF ∪ aR := by
        ext z; simp [Finset.mem_insert, Finset.mem_union]
      rw [hun]
      constructor
      · rintro ⟨_, h⟩
        exact starConnected_mono (Finset.Subset.refl _) (by intro z hz; simp at hz; simp [hz]) h
      · intro h
        refine ⟨by simp, ?_⟩
        obtain ⟨o, ho, t, ht, hp⟩ := h
        rcases Finset.mem_insert.mp ho with rfl | hoaF
        · exact ⟨b0, Finset.mem_singleton_self b0, t, ht, hp⟩
        · have hob : o ∈ starNbrs b0 := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (haF hoaF)).1).1
          have hoS : o ∈ insert b0 aF ∪ aR := Finset.mem_union_left _ (Finset.mem_insert_of_mem hoaF)
          exact ⟨b0, Finset.mem_singleton_self b0, t, ht, Relation.ReflTransGen.head ⟨hob, hoS⟩ hp⟩
    exact if_congr hiff rfl rfl
  -- 2. Apply maskMean_mono_param (1 - u0 ≤ u0) + starReachProb_le_siteReachProb
  have h1mu_le_u0 : 1 - u0 ≤ u0 := by rw [u0_eq]; norm_num
  have h1mu_nn : 0 ≤ 1 - u0 := by rw [u0_eq]; norm_num
  have hu0_le1 : u0 ≤ 1 := by rw [u0_eq]; norm_num
  have hL2 :
      maskMean F0 (1 - u0) (fun aF ↦ starReachProb W_B (1 - u0) V1 (insert b0 aF) T_star) ≤
      maskMean F0 u0 (fun aF ↦ siteReachProb W_B W_A u0 V1 (insert b0 aF) A1 T_site) := by
    refine le_trans (maskMean_mono_param F0 h1mu_nn h1mu_le_u0 hu0_le1
      fun a₁ a₂ h12 _ ↦ starReachProb_mono_O (q := σ u0I) (Finset.insert_subset_insert b0 h12)) ?_
    apply maskMean_mono (p := u0I); intro aF haF
    apply starReachProb_le_siteReachProb W_B W_A T_star T_site hWA hT_sub hT_buf
      (W_B \ {b0}).card {b0} V1 (insert b0 aF) A1 (le_refl _)
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self b0 aF)
    · exact Finset.insert_subset_insert b0 haF
    · exact Finset.insert_subset_iff.mpr ⟨hb0_mem, fun z hz ↦ (Finset.mem_inter.mp (Finset.mem_sdiff.mp hz).1).2⟩
    · intro w hw; rw [Finset.mem_singleton.mp hw]
      intro z hz; by_cases hzb : z = b0
      · exact hzb ▸ Finset.mem_insert_self b0 F0
      · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hz, by simpa using hzb⟩)
    · simp [A1]
    · intro b hb
      obtain ⟨hbO, hbn⟩ := Finset.mem_sdiff.mp hb
      have hbaF : b ∈ aF := (Finset.mem_insert.mp hbO).resolve_left (by simpa using hbn)
      exact ⟨b0, Finset.mem_singleton_self b0,
        starNbrs_symm (Finset.mem_inter.mp (Finset.mem_sdiff.mp (haF hbaF)).1).1⟩
  -- 3. Force b0 open and all 4 neighbors A1 open (factor u0^5)
  have hA1_card : A1.card = 4 := by
    obtain ⟨bx, by_⟩ := b0; unfold A1 neighbors
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [Prod.mk.injEq] <;> omega
  have hu05_pos : (0 : ℝ) < u0 ^ 5 := by rw [u0_eq]; norm_num
  have hR_bound :
      u0 ^ 5 * maskMean F0 u0 (fun aF ↦ siteReachProb W_B W_A u0 V1 (insert b0 aF) A1 T_site) ≤
      maskMean (W_B ∪ W_A) u0 (fun a ↦ if b0 ∈ a ∧ siteConnected a {b0} T_site then 1 else 0) := by
    have hdisjBA : Disjoint W_B W_A := disjoint_psi_neighbors (boardFS n n)
    rw [maskMean_union hdisjBA]
    have hWB_sp : W_B = insert b0 (W_B.erase b0) := (Finset.insert_erase hb0_mem).symm
    have hWA_sp : W_A = A1 ∪ (W_A \ A1) := (Finset.union_sdiff_of_subset (hWA b0 hb0_mem)).symm
    have hF0_sp : W_B.erase b0 = F0 ∪ (W_B \ V1) := by
      ext z; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
        F0, V1, Finset.mem_inter, Finset.mem_singleton]; tauto
    have hF0_dj : Disjoint F0 (W_B \ V1) := by
      rw [Finset.disjoint_left]; intro z hzF hzR
      exact (Finset.mem_sdiff.mp hzR).2 (Finset.mem_insert_of_mem hzF)
    conv_rhs => rw [hWB_sp, maskMean_insert (Finset.notMem_erase b0 W_B)]
    have hnonneg0 : 0 ≤ (1 - u0) * maskMean (W_B.erase b0) u0
        (fun a₁ ↦ maskMean W_A u0 (fun a₂ ↦ if b0 ∈ a₁ ∪ a₂ ∧ siteConnected (a₁ ∪ a₂) {b0} T_site then (1 : ℝ) else 0)) := by
      apply mul_nonneg h1mu_nn
      have h0 : (0 : ℝ) = maskMean (W_B.erase b0) u0 (fun _ ↦ maskMean W_A u0 (fun _ ↦ 0)) := by simp
      rw [h0]; apply maskMean_mono (p := u0I); intro _ _
      apply maskMean_mono (p := u0I); intro _ _; split_ifs <;> norm_num
    refine le_trans ?_ (le_add_of_nonneg_left hnonneg0)
    have hstepA : ∀ aB ⊆ W_B.erase b0,
        u0 ^ 4 * maskMean (W_A \ A1) u0 (fun aAR ↦
          if b0 ∈ insert b0 aB ∪ (A1 ∪ aAR) ∧ siteConnected (insert b0 aB ∪ (A1 ∪ aAR)) {b0} T_site then (1 : ℝ) else 0) ≤
        maskMean W_A u0 (fun aA ↦
          if b0 ∈ insert b0 aB ∪ aA ∧ siteConnected (insert b0 aB ∪ aA) {b0} T_site then (1 : ℝ) else 0) := by
      intro aB _
      conv_rhs => rw [hWA_sp, maskMean_union Finset.disjoint_sdiff]
      set g : Finset Site → ℝ := fun a₁ ↦ maskMean (W_A \ A1) u0 (fun aAR ↦
        if b0 ∈ insert b0 aB ∪ (a₁ ∪ aAR) ∧ siteConnected (insert b0 aB ∪ (a₁ ∪ aAR)) {b0} T_site then (1 : ℝ) else 0)
      change u0 ^ 4 * g A1 ≤ maskMean A1 u0 g
      rw [maskMean]
      have hmem : A1 ∈ A1.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl A1)
      have hterm : u0 ^ 4 * g A1 = u0 ^ A1.card * (1 - u0) ^ (A1 \ A1).card * g A1 := by
        rw [hA1_card, Finset.sdiff_self, Finset.card_empty, pow_zero, mul_one]
      rw [hterm]
      have hu0_nn : (0 : ℝ) ≤ u0 := by rw [u0_eq]; norm_num
      refine Finset.single_le_sum (f := fun a ↦ u0 ^ a.card * (1 - u0) ^ (A1 \ a).card * g a)
        (fun a _ ↦ mul_nonneg (mul_nonneg (pow_nonneg hu0_nn _) (pow_nonneg h1mu_nn _)) ?_) hmem
      have h0 : (0 : ℝ) = maskMean (W_A \ A1) u0 (fun _ ↦ 0) := by simp
      rw [h0]; apply maskMean_mono (p := u0I); intro _ _; split_ifs <;> norm_num
    have hpull : u0 ^ 5 * maskMean F0 u0 (fun aF ↦ siteReachProb W_B W_A u0 V1 (insert b0 aF) A1 T_site) =
        u0 * maskMean (W_B.erase b0) u0 (fun aB ↦
          u0 ^ 4 * maskMean (W_A \ A1) u0 (fun aAR ↦
            if siteConnected ((insert b0 (aB ∩ F0)) ∪ (aB \ F0) ∪ aAR) (insert b0 (aB ∩ F0)) T_site then (1 : ℝ) else 0)) := by
      have h5 : u0 ^ 5 = u0 * u0 ^ 4 := by ring
      rw [h5, mul_assoc]; congr 1
      rw [hF0_sp, maskMean_union hF0_dj]
      have hmul_out : ∀ (d : Finset Site) (c : ℝ) (f : Finset Site → ℝ),
          c * maskMean d u0 f = maskMean d u0 (fun a ↦ c * f a) := by
        intro d c f; unfold maskMean; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _; ring
      rw [hmul_out]
      apply maskMean_congr; intro aF haF
      unfold siteReachProb
      have hswap2 :
          maskMean (W_A \ A1) u0 (fun aAR ↦ maskMean (W_B \ V1) u0 (fun aBR ↦
            if siteConnected (insert b0 aF ∪ aBR ∪ aAR) (insert b0 aF) T_site then (1 : ℝ) else 0)) =
          maskMean (W_B \ V1) u0 (fun aBR ↦ maskMean (W_A \ A1) u0 (fun aAR ↦
            if siteConnected (insert b0 aF ∪ aBR ∪ aAR) (insert b0 aF) T_site then (1 : ℝ) else 0)) := by
        unfold maskMean; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro _ _; apply Finset.sum_congr rfl; intro _ _; ring
      rw [hswap2, hmul_out]
      apply maskMean_congr; intro aBR haBR
      have hcap : (aF ∪ aBR) ∩ F0 = aF := by
        ext z; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨h, hz⟩ ↦ h.elim id (fun h2 ↦ False.elim (Finset.disjoint_left.mp hF0_dj hz (haBR h2))),
               fun hz ↦ ⟨Or.inl hz, haF hz⟩⟩
      have hsdf : (aF ∪ aBR) \ F0 = aBR := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨h, hz⟩ ↦ h.elim (fun h1 ↦ False.elim (hz (haF h1))) id,
               fun hz ↦ ⟨Or.inr hz, fun hF ↦ Finset.disjoint_left.mp hF0_dj hF (haBR hz)⟩⟩
      rw [hcap, hsdf]
    rw [hpull]
    apply mul_le_mul_of_nonneg_left _ (by rw [u0_eq]; norm_num)
    apply maskMean_mono (p := u0I); intro aB haB
    refine le_trans ?_ (hstepA aB haB)
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by rw [u0_eq]; norm_num) 4)
    apply maskMean_mono (p := u0I); intro aAR _
    have himp : siteConnected (insert b0 (aB ∩ F0) ∪ (aB \ F0) ∪ aAR) (insert b0 (aB ∩ F0)) T_site →
        b0 ∈ insert b0 aB ∪ (A1 ∪ aAR) ∧ siteConnected (insert b0 aB ∪ (A1 ∪ aAR)) {b0} T_site := by
      rintro ⟨o, ho, t, ht, hp⟩
      refine ⟨by simp, ?_⟩
      have hS : insert b0 (aB ∩ F0) ∪ (aB \ F0) ∪ aAR ⊆ insert b0 aB ∪ (A1 ∪ aAR) := by
        intro z hz; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_inter, Finset.mem_sdiff] at hz ⊢
        tauto
      have hp' : Relation.ReflTransGen (fun x y ↦ y ∈ neighbors x ∧ y ∈ insert b0 aB ∪ (A1 ∪ aAR)) o t :=
        Relation.ReflTransGen.mono (fun _ _ hs ↦ ⟨hs.1, hS hs.2⟩) _ _ hp
      rcases Finset.mem_insert.mp ho with rfl | hoF
      · exact ⟨b0, Finset.mem_singleton_self b0, t, ht, hp'⟩
      · have hoaB : o ∈ aB := (Finset.mem_inter.mp hoF).1
        have hoF0 : o ∈ F0 := (Finset.mem_inter.mp hoF).2
        have hostar : o ∈ starNbrs b0 := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hoF0).1).1
        obtain ⟨_, a, hab0, hoa⟩ := mem_starNbrs_iff.mp hostar
        have haS : a ∈ insert b0 aB ∪ (A1 ∪ aAR) := Finset.mem_union_right _ (Finset.mem_union_left _ hab0)
        have hoS : o ∈ insert b0 aB ∪ (A1 ∪ aAR) := Finset.mem_union_left _ (Finset.mem_insert_of_mem hoaB)
        exact ⟨b0, Finset.mem_singleton_self b0, t, ht,
          Relation.ReflTransGen.head ⟨hab0, haS⟩ (Relation.ReflTransGen.head ⟨hoa, hoS⟩ hp')⟩
    split_ifs with h1 h2
    · exact le_refl _
    · exact False.elim (h2 (himp h1))
    · norm_num
    · exact le_refl _
  -- 4. Connect maskMean (W_B ∪ W_A) u0 to bigClusterAt u0I (n - 1) b0 ≤ clusterTail (n - 1) u0I
  have hC : maskMean (W_B ∪ W_A) u0 (fun a ↦ if b0 ∈ a ∧ siteConnected a {b0} T_site then 1 else 0) ≤
      clusterTail (n - 1) u0I := by
    have hme := maskMean_event (W_B ∪ W_A) u0I (fun a ↦ b0 ∈ a ∧ siteConnected a {b0} T_site)
    change maskMean (W_B ∪ W_A) (u0I : ℝ) _ ≤ _
    rw [hme]
    refine le_trans ?_ (bigClusterAt_le u0I (n - 1) b0)
    apply measureReal_mono _ (measure_ne_top _ _)
    rintro r ⟨hb0r, o, ho, t, ht, hp⟩
    rw [Finset.mem_singleton] at ho; subst ho
    have hb0_occ : occupiedAt u0I r b0 = true := (Finset.mem_filter.mp hb0r).2
    obtain ⟨⟨ti, tj⟩, htf, rfl⟩ := Finset.mem_image.mp ht
    have htj : (n : ℤ) - 1 ≤ tj := (Finset.mem_filter.mp htf).2
    have hpath_occ : Relation.ReflTransGen (fun a b ↦ b ∈ neighbors a ∧ occupiedAt u0I r b = true)
        b0 (psi (ti, tj)) :=
      Relation.ReflTransGen.mono (fun _ _ hs ↦ ⟨hs.1, (Finset.mem_filter.mp hs.2).2⟩) _ _ hp
    have hdiags := path_diags (fun _ _ hs ↦ hs.1) hpath_occ
    have hb0_d : b0.2 - b0.1 = 0 := by simp [b0, psi]
    have ht_d : (psi (ti, tj)).2 - (psi (ti, tj)).1 = 2 * tj := by simp [psi]; ring
    have pick : ∀ d : ℤ, ∃ w, (0 ≤ d → d ≤ ((n - 1 : ℕ) : ℤ) →
        Relation.ReflTransGen (fun a b ↦ b ∈ neighbors a ∧ occupiedAt u0I r b = true) b0 w ∧
        w.2 - w.1 = d) := fun d ↦
      if h : 0 ≤ d ∧ d ≤ ((n - 1 : ℕ) : ℤ) then
        (hdiags d (by omega) (by omega)).imp fun _ hw _ _ ↦ hw
      else ⟨b0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
    choose W hW using pick
    refine ⟨(Finset.Icc (0 : ℤ) ((n - 1 : ℕ) : ℤ)).image W, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn, Int.card_Icc]
      · omega
      · intro d₁ hd₁ d₂ hd₂ heq
        simp only [Finset.coe_Icc, mem_Icc] at hd₁ hd₂
        rw [← (hW d₁ hd₁.1 hd₁.2).2, ← (hW d₂ hd₂.1 hd₂.2).2, heq]
    · intro z hz
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hz
      simp only [Finset.mem_Icc] at hd
      exact ⟨hb0_occ, (hW d hd.1 hd.2).1⟩
  rw [hL1]
  have hcomb : u0 ^ 5 * maskMean F0 (1 - u0) (fun aF ↦ starReachProb W_B (1 - u0) V1 (insert b0 aF) T_star) ≤
      clusterTail (n - 1) u0I :=
    le_trans (mul_le_mul_of_nonneg_left hL2 hu05_pos.le) (le_trans hR_bound hC)
  have hdiv : maskMean F0 (1 - u0) (fun aF ↦ starReachProb W_B (1 - u0) V1 (insert b0 aF) T_star) ≤
      clusterTail (n - 1) u0I / u0 ^ 5 := (le_div_iff₀' hu05_pos).mpr hcomb
  calc (1 - u0) * maskMean F0 (1 - u0) (fun aF ↦ starReachProb W_B (1 - u0) V1 (insert b0 aF) T_star)
      ≤ (1 - u0) * (clusterTail (n - 1) u0I / u0 ^ 5) := mul_le_mul_of_nonneg_left hdiv h1mu_nn
    _ = ((1 - u0) / u0 ^ 5) * clusterTail (n - 1) u0I := by ring

/-- Union bound over the bottom boundary `{0, ..., n} × {0}` for `n ≥ 1`. -/
theorem starCrossProb_le_scaled_tail (n : ℕ) (hn : 1 ≤ n) :
    starCrossProb (σ u0I) n ≤ (n + 1 : ℝ) * ((1 - u0) / u0 ^ 5) * clusterTail (n - 1) u0I := by
  set W_B := (boardFS n n).image psi
  set T := (Finset.Icc (0 : ℤ) n).image (fun i ↦ psi (i, n))
  have hsub :
      {u : Ranks | closedStarCrossingBT (fun z ↦ !decide (u z ≤ σ u0I)) n n} ⊆
      ⋃ x ∈ Finset.Icc (0 : ℤ) n,
        {u : Ranks | psi (x, 0) ∈ ((boardFS n n).filter (fun z ↦ occupiedAt (σ u0I) u z = true)).image psi ∧
          starConnected (((boardFS n n).filter (fun z ↦ occupiedAt (σ u0I) u z = true)).image psi)
            {psi (x, 0)} T} := by
    rintro u ⟨a, b, ha, ha0, hocc, hb, hab⟩
    obtain ⟨ax, ay⟩ := a; simp only at ha0; subst ha0
    refine Set.mem_iUnion₂.mpr ⟨ax, Finset.mem_Icc.mpr ⟨ha.1, ha.2.1⟩, ?_, ?_⟩
    · refine Finset.mem_image.mpr ⟨(ax, 0), Finset.mem_filter.mpr ⟨mem_boardFS.mpr ha, ?_⟩, rfl⟩
      simp only [occupiedAt]; simp only [Bool.not_eq_false'] at hocc; exact hocc
    · have hb_in : inBoard n n b := by
        cases hab with
        | refl => exact ha
        | tail _ hst => exact hst.2.1
      obtain ⟨bx, by_⟩ := b; simp only at hb; subst hb
      refine ⟨psi (ax, 0), Finset.mem_singleton_self _, psi (bx, n),
        Finset.mem_image.mpr ⟨bx, Finset.mem_Icc.mpr ⟨hb_in.1, hb_in.2.1⟩, rfl⟩, ?_⟩
      exact Relation.ReflTransGen.lift psi
        (fun u v hst ↦ ⟨psi_matchingAdjacent.mp hst.1,
          Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨mem_boardFS.mpr hst.2.1, by
            have h22 := hst.2.2; simp only [occupiedAt]; simp only [Bool.not_eq_false'] at h22; exact h22⟩, rfl⟩⟩)
        (ax, 0) (bx, n) hab
  calc starCrossProb (σ u0I) n
      ≤ marks.real (⋃ x ∈ Finset.Icc (0 : ℤ) n,
          {u : Ranks | psi (x, 0) ∈ ((boardFS n n).filter (fun z ↦ occupiedAt (σ u0I) u z = true)).image psi ∧
            starConnected (((boardFS n n).filter (fun z ↦ occupiedAt (σ u0I) u z = true)).image psi)
              {psi (x, 0)} T}) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ x ∈ Finset.Icc (0 : ℤ) n,
          marks.real {u : Ranks | psi (x, 0) ∈ ((boardFS n n).filter (fun z ↦ occupiedAt (σ u0I) u z = true)).image psi ∧
            starConnected (((boardFS n n).filter (fun z ↦ occupiedAt (σ u0I) u z = true)).image psi)
              {psi (x, 0)} T} := measureReal_biUnion_finset_le _ _
    _ = ∑ x ∈ Finset.Icc (0 : ℤ) n,
          maskMean W_B (1 - u0) (fun a ↦ if psi (x, 0) ∈ a ∧ starConnected a {psi (x, 0)} T then 1 else 0) := by
        apply Finset.sum_congr rfl; intro x _
        have hme := maskMean_event (boardFS n n) (σ u0I)
          (fun a ↦ psi (x, 0) ∈ a.image psi ∧ starConnected (a.image psi) {psi (x, 0)} T)
        rw [← hme]
        have hsig : ((σ u0I : unitInterval) : ℝ) = 1 - u0 := rfl
        rw [hsig, maskMean_image_inj psi_inj]
    _ ≤ ∑ _x ∈ Finset.Icc (0 : ℤ) n, ((1 - u0) / u0 ^ 5) * clusterTail (n - 1) u0I :=
        Finset.sum_le_sum fun x hx ↦ starReachFrom_le_clusterTail n hn x hx
    _ = (n + 1 : ℝ) * ((1 - u0) / u0 ^ 5) * clusterTail (n - 1) u0I := by
        rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_assoc]
        congr 1
        push_cast [show ((n : ℤ) + 1 - 0).toNat = n + 1 by omega]
        ring

/-- **Purely analytical 2-step Fresh-A-Site exploration upper bound**:
`p_c(S) ≤ 6198 / 10000 = 0.6198`. -/
public theorem threshold_upper_freshA :
    (criticalProbability : ℝ) ≤ 6198 / 10000 := by
  by_contra hlt
  push Not at hlt
  have hu0_lt : u0I < criticalProbability := by
    change (u0 : ℝ) < (criticalProbability : ℝ)
    rw [u0_eq]; exact hlt
  have hcross0 : Tendsto (crossProb u0I) atTop (𝓝 0) :=
    crossProb_tendsto_zero subcritical_scaled_tail u0I hu0_lt
  have hstar1 : Tendsto (starCrossProb (σ u0I)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n ↦ (1 : ℝ) - crossProb u0I n) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hcross0
    rw [sub_zero] at h1
    refine h1.congr fun n ↦ ?_
    linarith [crossProb_add_starCrossProb u0I n]
  have htail0 : Tendsto (fun n : ℕ ↦ (n : ℝ) * clusterTail n u0I) atTop (𝓝 0) :=
    subcritical_scaled_tail u0I hu0_lt
  have htail0_shift : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) * clusterTail (n - 1) u0I) atTop (𝓝 0) :=
    htail0.comp (tendsto_sub_atTop_nat 1)
  have hupper0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * ((1 - u0) / u0 ^ 5) * clusterTail (n - 1) u0I)
      atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ ↦ (3 * ((1 - u0) / u0 ^ 5)) * (((n - 1 : ℕ) : ℝ) * clusterTail (n - 1) u0I))
        atTop (𝓝 0) := by
      simpa using htail0_shift.const_mul (3 * ((1 - u0) / u0 ^ 5))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
    · filter_upwards with n
      have hct : 0 ≤ clusterTail (n - 1) u0I := by rw [clusterTail_eq_measure]; exact measureReal_nonneg
      have hc : 0 ≤ (1 - u0) / u0 ^ 5 := by rw [u0_eq]; norm_num
      positivity
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hct : 0 ≤ clusterTail (n - 1) u0I := by rw [clusterTail_eq_measure]; exact measureReal_nonneg
      have hc : 0 ≤ (1 - u0) / u0 ^ 5 := by rw [u0_eq]; norm_num
      have hle_n : ((n : ℝ) + 1) ≤ 3 * ((n - 1 : ℕ) : ℝ) := by
        have : (n - 1 : ℕ) + 1 = n := by omega
        have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast this
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hmul : 0 ≤ ((1 - u0) / u0 ^ 5) * clusterTail (n - 1) u0I := mul_nonneg hc hct
      nlinarith
  have hle : (1 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto hstar1 hupper0 (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact starCrossProb_le_scaled_tail n hn)
  linarith

end Exploration

end SquareSite.Upper.FreshAExploration
