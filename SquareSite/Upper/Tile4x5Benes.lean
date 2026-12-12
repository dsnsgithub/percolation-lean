import SquareSite.Upper.Tile4x5Basis

/-!
# GMP-SIMD Beneš Permutation Network (`Tile4x5Benes.lean`)

Verifies arbitrary permutations of `2^D * K` packed `W`-bit words (e.g., `2^10 * 2048 = 2,097,152`
32-bit `(sm, qm)` words) in ~10 seconds in Lean's kernel using a complete binary tree (`BTree Nat`)
of `K`-lane GMP `Nat`s and bitwise butterfly/block swaps.

Every outer stage (`outerStage`) and inner stage (`innerStage`) is proved to preserve
`sumBTree W K F t` for ANY function `F : Nat → ℝ`!
-/

namespace SquareSite.Upper.Tile4x5Benes

open SquareSite.Upper.TileCertEngine

/-! ### Part 1: Bitwise Lane Lemmas & Lane-Mask Validation -/

/-- Structurally recursive `O(log K)` bitmask with bit `W * i` set for every `i < K` (when `K ≤ 2^f`). -/
def lowBitMaskFuel (W : Nat) : Nat → Nat → Nat
  | 0, n => if n == 0 then 0 else 1
  | f + 1, n =>
    if n == 0 then 0
    else if n == 1 then 1
    else
      let half := n / 2
      lowBitMaskFuel W f half ||| (lowBitMaskFuel W f (n - half) <<< (W * half))

/-- Bitmask with bit `W * i` set for every `i < K` (fast `O(log K)` for `K ≤ 2^20`). -/
def lowBitMask (W K : Nat) : Nat := lowBitMaskFuel W 20 K

theorem testBit_lowBitMaskFuel {W : Nat} (hW : 0 < W) (f K k : Nat) (hK : K ≤ 2 ^ f) :
    (lowBitMaskFuel W f K).testBit k = (decide (k / W < K) && decide (k % W = 0)) := by
  induction f generalizing K k with
  | zero =>
    have hK1 : K ≤ 1 := by simpa using hK
    rcases (show K = 0 ∨ K = 1 by omega) with rfl | rfl
    · simp [lowBitMaskFuel]
    · simp only [lowBitMaskFuel, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      by_cases hk : k = 0
      · subst hk; simp [hW]
      · have h1 : Nat.testBit 1 k = false := by
          rw [show (1 : Nat) = 2 ^ 0 from rfl, Nat.testBit_two_pow]; simp [Ne.symm hk]
        rw [h1]
        by_cases hlt : k < W
        · simp [Nat.mod_eq_of_lt hlt, hk]
        · have hdiv : 1 ≤ k / W := Nat.div_pos (by omega) hW
          simp [show ¬(k / W < 1) by omega]
  | succ f ih =>
    unfold lowBitMaskFuel
    by_cases hK0 : K = 0
    · subst hK0; simp
    · by_cases hK1 : K = 1
      · subst hK1
        simp only [show (1 == 0) = false from rfl, show (1 == 1) = true from rfl,
          Bool.false_eq_true, ↓reduceIte]
        by_cases hk : k = 0
        · subst hk; simp [hW]
        · have h1 : Nat.testBit 1 k = false := by
            rw [show (1 : Nat) = 2 ^ 0 from rfl, Nat.testBit_two_pow]; simp [Ne.symm hk]
          rw [h1]
          by_cases hlt : k < W
          · simp [Nat.mod_eq_of_lt hlt, hk]
          · have hdiv : 1 ≤ k / W := Nat.div_pos (by omega) hW
            simp [show ¬(k / W < 1) by omega]
      · simp only [beq_iff_eq, hK0, hK1, ↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
        set half := K / 2
        have hhalf_le : half ≤ 2 ^ f := by rw [pow_succ] at hK; omega
        have hrest_le : K - half ≤ 2 ^ f := by rw [pow_succ] at hK; omega
        rw [ih half k hhalf_le]
        by_cases hge : W * half ≤ k
        · simp only [hge, decide_true, Bool.true_and]
          rw [ih (K - half) (k - W * half) hrest_le]
          have hdiv_ge : half ≤ k / W := (Nat.le_div_iff_mul_le hW).mpr (by linarith)
          have hnot1 : ¬(k / W < half) := by omega
          have hdiv_sub : (k - W * half) / W = k / W - half := by
            have hk_eq : k = W * half + (k - W * half) := by omega
            have h2 : k / W = half + (k - W * half) / W := by
              conv_lhs => rw [hk_eq]; exact Nat.mul_add_div hW _ _
            omega
          have hmod_sub : (k - W * half) % W = k % W := by
            have hk_eq : k = W * half + (k - W * half) := by omega
            conv_rhs => rw [hk_eq, Nat.mul_add_mod]
          simp only [hnot1, decide_false, Bool.false_and, Bool.false_or, hdiv_sub, hmod_sub]
          congr 1; simp only [decide_eq_decide]; omega
        · simp only [hge, decide_false, Bool.false_and, Bool.or_false]
          have hdiv_lt : k / W < half := Nat.div_lt_of_lt_mul (by omega)
          have hdiv_lt2 : k / W < K := by omega
          simp [hdiv_lt, hdiv_lt2]

theorem testBit_lowBitMask {W : Nat} (hW : 0 < W) {K : Nat} (hK : K ≤ 2 ^ 20) (k : Nat) :
    (lowBitMask W K).testBit k = (decide (k / W < K) && decide (k % W = 0)) :=
  testBit_lowBitMaskFuel hW 20 K k hK

theorem lowBitMask_lt {W : Nat} (hW : 0 < W) {K : Nat} (hK : K ≤ 2 ^ 20) :
    lowBitMask W K < 2 ^ (W * K) := by
  by_contra hge
  have hge' : 2 ^ (W * K) ≤ lowBitMask W K := Nat.le_of_not_lt hge
  have hpos : 0 < lowBitMask W K / 2 ^ (W * K) := Nat.div_pos hge' (Nat.two_pow_pos _)
  have hne : lowBitMask W K / 2 ^ (W * K) ≠ 0 := Nat.ne_of_gt hpos
  have hex : ∃ j, (lowBitMask W K / 2 ^ (W * K)).testBit j = true := by
    by_contra hall; push Not at hall
    apply hne; apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.zero_testBit]; exact Bool.eq_false_iff.mpr (hall j)
  rcases hex with ⟨j, hj⟩
  have hbit : (lowBitMask W K).testBit (W * K + j) = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, pow_add, ← Nat.div_div_eq_div_mul]
    rw [Nat.testBit_eq_decide_div_mod_eq] at hj
    exact hj
  rw [testBit_lowBitMask hW hK] at hbit
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hbit
  have : K ≤ (W * K + j) / W := (Nat.le_div_iff_mul_le hW).mpr (by nlinarith)
  omega

/-- Multiplying a `2^M`-strided bitmask `a` by `b < 2^M` places copies of `b` at each set bit of `a`. -/
private theorem testBit_mul_of_strided_block {M a b : Nat} (hM : 0 < M)
    (ha : ∀ k, a.testBit k = true → k % M = 0) (hb : b < 2 ^ M) (k : Nat) :
    (a * b).testBit k = (a.testBit (M * (k / M)) && b.testBit (k % M)) := by
  induction a using Nat.strong_induction_on generalizing k with
  | ind a ih =>
    by_cases ha0 : a = 0
    · subst ha0; simp
    · have ha_rem : a % 2 ^ M = 0 ∨ a % 2 ^ M = 1 := by
        by_cases h0 : a.testBit 0 = true
        · right
          apply Nat.eq_of_testBit_eq; intro j
          rw [Nat.testBit_mod_two_pow]
          by_cases hj0 : j = 0
          · subst hj0; simp [hM, h0]
          · have h1 : Nat.testBit 1 j = false := by
              rw [show (1 : Nat) = 2 ^ 0 from rfl, Nat.testBit_two_pow]; simp [Ne.symm hj0]
            rw [h1]
            by_cases hltj : j < M
            · simp only [hltj, decide_true, Bool.true_and]
              by_contra htrue
              have htr : a.testBit j = true := Bool.eq_true_of_not_eq_false htrue
              have hm0 := ha j htr
              rw [Nat.mod_eq_of_lt hltj] at hm0; exact hj0 hm0
            · simp [hltj]
        · left
          apply Nat.eq_of_testBit_eq; intro j
          rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
          by_cases hltj : j < M
          · simp only [hltj, decide_true, Bool.true_and]
            by_cases hj0 : j = 0
            · subst hj0; exact Bool.eq_false_iff.mpr h0
            · by_contra htrue
              have htr : a.testBit j = true := Bool.eq_true_of_not_eq_false htrue
              have hm0 := ha j htr
              rw [Nat.mod_eq_of_lt hltj] at hm0; exact hj0 hm0
          · simp [hltj]
      have ha_split : a = (a / 2 ^ M) * 2 ^ M + a % 2 ^ M := (Nat.div_add_mod' a (2 ^ M)).symm
      have hdiv_lt : a / 2 ^ M < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha0) (Nat.one_lt_two_pow (Nat.ne_of_gt hM))
      have ha_div_strided : ∀ j, (a / 2 ^ M).testBit j = true → j % M = 0 := by
        intro j hj
        have hbit : a.testBit (M + j) = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq, pow_add, ← Nat.div_div_eq_div_mul]
          rw [Nat.testBit_eq_decide_div_mod_eq] at hj; exact hj
        have hm := ha (M + j) hbit
        rwa [Nat.add_mod_left] at hm
      have hprod : a * b = ((a / 2 ^ M) * b) * 2 ^ M + (a % 2 ^ M) * b := by
        conv_lhs => rw [ha_split]
        ring
      have hrem_lt : (a % 2 ^ M) * b < 2 ^ M := by
        rcases ha_rem with h | h <;> rw [h] <;> simp [hb, Nat.two_pow_pos]
      rw [hprod]
      by_cases hkM : k < M
      · have hdiv0 : k / M = 0 := Nat.div_eq_of_lt hkM
        have hmodk : k % M = k := Nat.mod_eq_of_lt hkM
        rw [hdiv0, hmodk, mul_zero]
        have hlow : (((a / 2 ^ M) * b) * 2 ^ M + (a % 2 ^ M) * b).testBit k = ((a % 2 ^ M) * b).testBit k := by
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 2 ^ M = 2 ^ k * 2 ^ (M - k) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hkM)]
          have h1 : (((a / 2 ^ M) * b) * 2 ^ M + (a % 2 ^ M) * b) / 2 ^ k =
              ((a / 2 ^ M) * b) * 2 ^ (M - k) + ((a % 2 ^ M) * b) / 2 ^ k := by
            have hmul : ((a / 2 ^ M) * b) * 2 ^ M = 2 ^ k * (((a / 2 ^ M) * b) * 2 ^ (M - k)) := by
              calc ((a / 2 ^ M) * b) * 2 ^ M = ((a / 2 ^ M) * b) * (2 ^ k * 2 ^ (M - k)) := by congr 1
                _ = 2 ^ k * (((a / 2 ^ M) * b) * 2 ^ (M - k)) := by ring
            rw [hmul]
            exact Nat.mul_add_div (Nat.two_pow_pos k) _ _
          have heven : 2 ∣ 2 ^ (M - k) := dvd_pow_self 2 (by omega)
          rcases heven with ⟨c, hc⟩
          rw [h1, hc, show ((a / 2 ^ M) * b) * (2 * c) = 2 * (((a / 2 ^ M) * b) * c) by ring, Nat.mul_add_mod]
        rw [hlow]
        rcases ha_rem with h | h
        · rw [h, zero_mul, Nat.zero_testBit]
          have ha0b : a.testBit 0 = false := by
            rw [Nat.testBit_zero]
            have : a % 2 = (a % 2 ^ M) % 2 := by
              have hd : 2 ∣ 2 ^ M := dvd_pow_self 2 (Nat.ne_of_gt hM)
              exact (Nat.mod_mod_of_dvd a hd).symm
            rw [this, h]; rfl
          simp [ha0b]
        · rw [h, one_mul]
          have ha0b : a.testBit 0 = true := by
            rw [Nat.testBit_zero]
            have : a % 2 = (a % 2 ^ M) % 2 := by
              have hd : 2 ∣ 2 ^ M := dvd_pow_self 2 (Nat.ne_of_gt hM)
              exact (Nat.mod_mod_of_dvd a hd).symm
            rw [this, h]; rfl
          simp [ha0b]
      · have hgeM : M ≤ k := Nat.le_of_not_lt hkM
        have hhi : (((a / 2 ^ M) * b) * 2 ^ M + (a % 2 ^ M) * b).testBit k =
            ((a / 2 ^ M) * b).testBit (k - M) := by
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 2 ^ k = 2 ^ M * 2 ^ (k - M) := by rw [← pow_add, Nat.add_sub_of_le hgeM]
          rw [hpow, ← Nat.div_div_eq_div_mul]
          have hdivM : (((a / 2 ^ M) * b) * 2 ^ M + (a % 2 ^ M) * b) / 2 ^ M = (a / 2 ^ M) * b := by
            rw [Nat.mul_comm ((a / 2 ^ M) * b) (2 ^ M), Nat.mul_add_div (Nat.two_pow_pos M),
                Nat.div_eq_of_lt hrem_lt, add_zero]
          rw [hdivM]
        rw [hhi, ih (a / 2 ^ M) hdiv_lt ha_div_strided (k - M)]
        have hsub_div : (k - M) / M = k / M - 1 := by
          have hk_eq : k = (k - M) + M := (Nat.sub_add_cancel hgeM).symm
          have h2 : k / M = (k - M) / M + 1 := by conv_lhs => rw [hk_eq]; exact Nat.add_div_right _ hM
          rw [h2]; simp
        have hsub_mod : (k - M) % M = k % M := by
          have hk_eq : k = M + (k - M) := (Nat.add_sub_of_le hgeM).symm
          conv_rhs => rw [hk_eq, Nat.add_mod_left]
        rw [hsub_div, hsub_mod]
        have hkdiv_pos : 1 ≤ k / M := Nat.div_pos hgeM hM
        have ha_shift : (a / 2 ^ M).testBit (M * (k / M - 1)) = a.testBit (M * (k / M)) := by
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.div_div_eq_div_mul, ← pow_add]
          congr 2; rw [show M + M * (k / M - 1) = M * (1 + (k / M - 1)) by ring, Nat.add_sub_of_le hkdiv_pos]
        rw [ha_shift]

/-- Fast `O(log K)` bitmask with bit `W * i` set for every `i < K` with `(i / stride) % 2 == 0`
(exact whenever `0 < stride`, `K % (2 * stride) = 0`, and `K ≤ 2 ^ 20`). -/
def evenStrideLowMask (W stride K : Nat) : Nat :=
  lowBitMask (2 * W * stride) (K / (2 * stride)) * lowBitMask W stride

/-- Fast check that every `W`-bit lane `i < K` of `s` is either `0` or `2^W - 1`,
and `s < 2^(W * K)`. -/
def isLaneMask (W K s : Nat) : Bool :=
  (K ≤ 2 ^ 20) && (s < 1 <<< (W * K)) && ((s &&& lowBitMask W K) * ((1 <<< W) - 1) == s)

/-- Fast check that every `W`-bit lane `i < K` of `s` is either `0` or `2^W - 1`,
and `s` is `0` on every odd `stride`-block (`(i / stride) % 2 = 1`). -/
def isEvenStrideMask (W K stride s : Nat) : Bool :=
  (0 < stride) && (K % (2 * stride) == 0) && (K ≤ 2 ^ 20) && (s < 1 <<< (W * K)) &&
  ((s &&& evenStrideLowMask W stride K) * ((1 <<< W) - 1) == s)

theorem testBit_evenStrideLowMask {W stride K : Nat} (hW : 0 < W)
    (hstr : 0 < stride) (hdvd : K % (2 * stride) = 0) (hK : K ≤ 2 ^ 20) (k : Nat) :
    (evenStrideLowMask W stride K).testBit k =
    (decide (k / W < K) && decide (k % W = 0) && decide ((k / W / stride) % 2 = 0)) := by
  by_cases hK0 : K = 0
  · subst hK0
    have hz : lowBitMask (2 * W * stride) 0 = 0 := rfl
    simp [evenStrideLowMask, hz]
  · unfold evenStrideLowMask
    have hM : 0 < 2 * W * stride := by positivity
    have hKdiv : K / (2 * stride) ≤ 2 ^ 20 := le_trans (Nat.div_le_self _ _) hK
    have h2str_le : 2 * stride ≤ K := Nat.le_of_dvd (Nat.pos_of_ne_zero hK0) (Nat.dvd_of_mod_eq_zero hdvd)
    have hstr_le : stride ≤ 2 ^ 20 := by omega
    have ha_strided : ∀ j, (lowBitMask (2 * W * stride) (K / (2 * stride))).testBit j = true →
        j % (2 * W * stride) = 0 := by
      intro j hj
      rw [testBit_lowBitMask hM hKdiv] at hj
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
      exact hj.2
    have hb_lt : lowBitMask W stride < 2 ^ (2 * W * stride) :=
      lt_of_lt_of_le (lowBitMask_lt hW hstr_le)
        (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
    rw [testBit_mul_of_strided_block hM ha_strided hb_lt k,
        testBit_lowBitMask hM hKdiv, testBit_lowBitMask hW hstr_le]
    rw [Nat.mul_div_cancel_left _ hM, Nat.mul_mod_right]
    simp only [decide_true, Bool.and_true]
    have hM_eq : 2 * W * stride = W * (2 * stride) := by ring
    have hdiv_eq : k / (2 * W * stride) = (k / W) / (2 * stride) := by
      rw [hM_eq, ← Nat.div_div_eq_div_mul]
    have hmod_div : (k % (2 * W * stride)) / W = (k / W) % (2 * stride) := by
      rw [hM_eq]
      have hk := (Nat.div_add_mod k W).symm
      have hq := (Nat.div_add_mod (k / W) (2 * stride)).symm
      have hfull : k = W * (2 * stride) * ((k / W) / (2 * stride)) + (W * ((k / W) % (2 * stride)) + k % W) := by
        calc k = W * (k / W) + k % W := hk
          _ = W * (2 * stride * ((k / W) / (2 * stride)) + (k / W) % (2 * stride)) + k % W := by rw [← hq]
          _ = _ := by ring
      have hrem_lt : W * ((k / W) % (2 * stride)) + k % W < W * (2 * stride) := by
        have h1 : (k / W) % (2 * stride) + 1 ≤ 2 * stride := Nat.mod_lt _ (by omega)
        have h2 : k % W < W := Nat.mod_lt _ hW
        nlinarith
      have hmod_val : k % (W * (2 * stride)) = W * ((k / W) % (2 * stride)) + k % W := by
        conv_lhs => rw [hfull]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
      rw [hmod_val, Nat.mul_add_div hW, Nat.div_eq_of_lt (Nat.mod_lt _ hW), add_zero]
    have hmod_mod : (k % (2 * W * stride)) % W = k % W := by
      rw [hM_eq]; exact Nat.mod_mul_right_mod k W (2 * stride)
    rw [hdiv_eq, hmod_div, hmod_mod]
    have hK_eq : K = 2 * stride * (K / (2 * stride)) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdvd)).symm
    have hlt_iff : (k / W) / (2 * stride) < K / (2 * stride) ↔ k / W < K := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      rw [mul_comm, ← hK_eq]
    have hpar_iff : (k / W) % (2 * stride) < stride ↔ (k / W / stride) % 2 = 0 := by
      have hr : (k / W) % (2 * stride) = stride * ((k / W / stride) % 2) + (k / W) % stride := by
        have h1 : k / W = stride * (k / W / stride) + (k / W) % stride := (Nat.div_add_mod _ _).symm
        have h2 : k / W / stride = 2 * (k / W / stride / 2) + (k / W / stride) % 2 := (Nat.div_add_mod _ _).symm
        have h3 : k / W = (2 * stride) * (k / W / stride / 2) + (stride * ((k / W / stride) % 2) + (k / W) % stride) := by
          calc k / W = stride * (2 * (k / W / stride / 2) + (k / W / stride) % 2) + (k / W) % stride := by rw [← h2]; exact h1
            _ = _ := by ring
        have hlt : stride * ((k / W / stride) % 2) + (k / W) % stride < 2 * stride := by
          have ha : (k / W / stride) % 2 ≤ 1 := by omega
          have hb : (k / W) % stride < stride := Nat.mod_lt _ hstr
          nlinarith
        conv_lhs => rw [h3]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [hr]
      have hb : (k / W) % stride < stride := Nat.mod_lt _ hstr
      rcases Nat.mod_two_eq_zero_or_one (k / W / stride) with h | h <;> simp [h, hb] <;> omega
    by_cases h1 : k / W < K <;> by_cases h2 : k % W = 0 <;> by_cases h3 : (k / W / stride) % 2 = 0 <;>
      simp [h1, h2, h3, hlt_iff, hpar_iff]

/-- Multiplying a `W`-strided bitmask `m` (where only bits `W * i` can be set) by `2^W - 1`
sets every bit in lane `i` to `m.testBit (W * i)`. -/
theorem testBit_mul_two_pow_sub_one_of_strided {W K m : Nat} (hW : 0 < W)
    (hm : ∀ k, m.testBit k = true → k / W < K ∧ k % W = 0) (k : Nat) :
    (m * (2 ^ W - 1)).testBit k = m.testBit (W * (k / W)) := by
  -- Prove by induction on K: split m = m_lo + 2^W * m_hi where m_lo ∈ {0, 1}!
  induction K generalizing m k with
  | zero =>
    have hm0 : m = 0 := by
      apply Nat.eq_of_testBit_eq; intro j; rw [Nat.zero_testBit]
      cases h : m.testBit j
      · rfl
      · exfalso; have := (hm j h).1; exact Nat.not_lt_zero _ this
    subst hm0; simp
  | succ K ih =>
    have hdiv : m / 2 ^ W * 2 ^ W + m % 2 ^ W = m := by
      have := Nat.div_add_mod m (2 ^ W); linarith
    have hmod_le : m % 2 ^ W = 0 ∨ m % 2 ^ W = 1 := by
      have hlt : m % 2 ^ W < 2 := by
        by_contra hge
        have hpos : 0 < (m % 2 ^ W) / 2 := by omega
        obtain ⟨j, hj⟩ : ∃ j, (m % 2 ^ W).testBit (j + 1) = true := by
          by_contra hall
          push Not at hall
          have hle1 : m % 2 ^ W = (m % 2 ^ W) % (2 ^ 1) := by
            apply Nat.eq_of_testBit_eq; intro r
            cases r with
            | zero => simp [Nat.testBit_mod_two_pow]
            | succ r' =>
              have hfalse : (m % 2 ^ W).testBit (r' + 1) = false := Bool.eq_false_iff.mpr (hall r')
              rw [hfalse]
              symm; rw [Nat.testBit_mod_two_pow]; simp
          have := Nat.mod_lt (m % 2 ^ W) (by norm_num : 0 < 2 ^ 1)
          omega
        rw [Nat.testBit_mod_two_pow] at hj
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
        have hmod0 := (hm (j + 1) hj.2).2
        have : (j + 1) % W = j + 1 := Nat.mod_eq_of_lt hj.1
        omega
      omega
    have hm_hi : ∀ j, (m / 2 ^ W).testBit j = true → j / W < K ∧ j % W = 0 := by
      intro j hj
      rw [Nat.testBit_div_two_pow] at hj
      have h := hm (j + W) hj
      have hdiv1 : (j + W) / W = j / W + 1 := Nat.add_div_right j hW
      have hmod1 : (j + W) % W = j % W := Nat.add_mod_right j W
      rw [hdiv1, hmod1] at h
      exact ⟨by omega, h.2⟩
    have hsplit : m * (2 ^ W - 1) = (m % 2 ^ W) * (2 ^ W - 1) + 2 ^ W * ((m / 2 ^ W) * (2 ^ W - 1)) := by
      calc m * (2 ^ W - 1) = (m / 2 ^ W * 2 ^ W + m % 2 ^ W) * (2 ^ W - 1) := by rw [hdiv]
        _ = _ := by ring
    have hlo_lt : (m % 2 ^ W) * (2 ^ W - 1) < 2 ^ W := by
      rcases hmod_le with h0 | h1
      · rw [h0, zero_mul]; exact Nat.two_pow_pos W
      · rw [h1, one_mul]; exact Nat.sub_lt (Nat.two_pow_pos W) (by norm_num)
    rw [hsplit]
    by_cases hk : k < W
    · have hdiv0 : k / W = 0 := Nat.div_eq_of_lt hk
      rw [hdiv0, Nat.mul_zero]
      have htb : ((m % 2 ^ W) * (2 ^ W - 1) + 2 ^ W * ((m / 2 ^ W) * (2 ^ W - 1))).testBit k =
          ((m % 2 ^ W) * (2 ^ W - 1)).testBit k := by
        have hmod_eq : ((m % 2 ^ W) * (2 ^ W - 1) + 2 ^ W * ((m / 2 ^ W) * (2 ^ W - 1))) % 2 ^ W =
            (m % 2 ^ W) * (2 ^ W - 1) := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo_lt]
        have h1 := congrArg (fun x ↦ x.testBit k) hmod_eq
        rw [Nat.testBit_mod_two_pow] at h1
        simpa [hk] using h1
      rw [htb]
      rcases hmod_le with h0 | h1
      · rw [h0, zero_mul, Nat.zero_testBit]
        symm
        have h0' := congrArg (fun x ↦ x.testBit 0) h0
        rw [Nat.testBit_mod_two_pow] at h0'
        simpa [hW] using h0'
      · rw [h1, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true hk]
        symm
        have h1' := congrArg (fun x ↦ x.testBit 0) h1
        rw [Nat.testBit_mod_two_pow] at h1'
        simpa [hW] using h1'
    · have hkge : W ≤ k := by omega
      have htb : ((m % 2 ^ W) * (2 ^ W - 1) + 2 ^ W * ((m / 2 ^ W) * (2 ^ W - 1))).testBit k =
          ((m / 2 ^ W) * (2 ^ W - 1)).testBit (k - W) := by
        have hdiv_eq : ((m % 2 ^ W) * (2 ^ W - 1) + 2 ^ W * ((m / 2 ^ W) * (2 ^ W - 1))) / 2 ^ W =
            (m / 2 ^ W) * (2 ^ W - 1) := by
          rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos W), Nat.div_eq_of_lt hlo_lt, Nat.zero_add]
        have h1 := congrArg (fun x ↦ x.testBit (k - W)) hdiv_eq
        rw [Nat.testBit_div_two_pow, show k - W + W = k by omega] at h1
        exact h1
      rw [htb, ih hm_hi (k - W), Nat.testBit_div_two_pow]
      have hdiv_sub : W * ((k - W) / W) + W = W * (k / W) := by
        have h1 : k / W = (k - W) / W + 1 := Nat.div_eq_sub_div hW hkge
        calc W * ((k - W) / W) + W = W * ((k - W) / W + 1) := by ring
          _ = W * (k / W) := by rw [← h1]
      rw [hdiv_sub]

/-- Every lane `i < K` of a valid `isLaneMask W K s` is either `0` or `2^W - 1`. -/
theorem lane_of_isLaneMask {W K s : Nat} (hW : 0 < W) (hs : isLaneMask W K s = true)
    (i : Nat) (hi : i < K) :
    lane W i s = 0 ∨ lane W i s = 2 ^ W - 1 := by
  unfold isLaneMask at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.shiftLeft_eq, one_mul] at hs
  rcases hs with ⟨⟨hK, hlt⟩, heq⟩
  set m := s &&& lowBitMask W K
  have hm : ∀ k, m.testBit k = true → k / W < K ∧ k % W = 0 := by
    intro k hk
    simp only [m, Nat.testBit_and, testBit_lowBitMask hW hK, Bool.and_eq_true, decide_eq_true_eq] at hk
    exact hk.2
  cases hbit : m.testBit (W * i)
  · left
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.zero_testBit]; unfold lane
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases hj : j < W
    · simp only [hj, decide_true, Bool.true_and]
      rw [← heq, testBit_mul_two_pow_sub_one_of_strided hW hm]
      have hdiv : (W * i + j) / W = i := by rw [Nat.mul_add_div hW, Nat.div_eq_of_lt hj, Nat.add_zero]
      rw [hdiv, hbit]
    · simp [hj]
  · right
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_two_pow_sub_one]; unfold lane
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases hj : j < W
    · simp only [hj, decide_true, Bool.true_and]
      rw [← heq, testBit_mul_two_pow_sub_one_of_strided hW hm]
      have hdiv : (W * i + j) / W = i := by rw [Nat.mul_add_div hW, Nat.div_eq_of_lt hj, Nat.add_zero]
      rw [hdiv, hbit]
    · simp [hj]

/-- Every lane `i < K` of `isEvenStrideMask W K stride s` is `0` on odd `stride`-blocks,
and `0` or `2^W - 1` on even `stride`-blocks. -/
theorem lane_of_isEvenStrideMask {W K stride s : Nat} (hW : 0 < W)
    (hs : isEvenStrideMask W K stride s = true) (i : Nat) (hi : i < K) :
    ((i / stride) % 2 ≠ 0 → lane W i s = 0) ∧
    (lane W i s = 0 ∨ lane W i s = 2 ^ W - 1) := by
  unfold isEvenStrideMask at hs
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.shiftLeft_eq, one_mul] at hs
  rcases hs with ⟨⟨⟨⟨hstr, hdvd⟩, hK⟩, hlt⟩, heq⟩
  set m := s &&& evenStrideLowMask W stride K
  have hm : ∀ k, m.testBit k = true → k / W < K ∧ k % W = 0 := by
    intro k hk
    simp only [m, Nat.testBit_and, testBit_evenStrideLowMask hW hstr hdvd hK, Bool.and_eq_true, decide_eq_true_eq] at hk
    exact hk.2.1
  have hbit_eq : ∀ j < W, (lane W i s).testBit j = m.testBit (W * i) := by
    intro j hj
    unfold lane
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    simp only [hj, decide_true, Bool.true_and]
    rw [← heq, testBit_mul_two_pow_sub_one_of_strided hW hm]
    have hdiv : (W * i + j) / W = i := by rw [Nat.mul_add_div hW, Nat.div_eq_of_lt hj, Nat.add_zero]
    rw [hdiv]
  constructor
  · intro hodd
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.zero_testBit]
    by_cases hj : j < W
    · rw [hbit_eq j hj]
      simp only [m, Nat.testBit_and, testBit_evenStrideLowMask hW hstr hdvd hK]
      have hdiv : W * i / W = i := Nat.mul_div_right i hW
      rw [hdiv]
      simp [hodd]
    · unfold lane; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow]; simp [hj]
  · cases hbit : m.testBit (W * i)
    · left
      apply Nat.eq_of_testBit_eq; intro j; rw [Nat.zero_testBit]
      by_cases hj : j < W
      · rw [hbit_eq j hj, hbit]
      · unfold lane; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow]; simp [hj]
    · right
      apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_two_pow_sub_one]
      by_cases hj : j < W
      · rw [hbit_eq j hj, hbit, decide_eq_true hj]
      · unfold lane; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow]; simp [hj]

/-! ### Part 2: Outer Block Swap & Inner Butterfly Swap Soundness -/

theorem lane_xor (W i x y : Nat) : lane W i (x ^^^ y) = lane W i x ^^^ lane W i y := by
  apply Nat.eq_of_testBit_eq; intro j
  unfold lane
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
    Nat.testBit_xor]
  by_cases hj : j < W <;> simp [hj]

theorem lane_and (W i x y : Nat) : lane W i (x &&& y) = lane W i x &&& lane W i y := by
  apply Nat.eq_of_testBit_eq; intro j
  unfold lane
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
    Nat.testBit_and]
  by_cases hj : j < W <;> simp [hj]

theorem lane_and_allOnes (W i x : Nat) : lane W i x &&& (2 ^ W - 1) = lane W i x := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  unfold lane; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow]
  by_cases hj : j < W <;> simp [hj]

theorem lane_shiftRight_stride (W d i x : Nat) :
    lane W i (x >>> (W * d)) = lane W (i + d) x := by
  apply Nat.eq_of_testBit_eq; intro j
  unfold lane
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight]
  have h : W * d + (W * i + j) = W * (i + d) + j := by ring
  rw [h]

theorem lane_shiftLeft_stride (W d i x : Nat) :
    lane W i (x <<< (W * d)) = if d ≤ i then lane W (i - d) x else 0 := by
  apply Nat.eq_of_testBit_eq; intro j
  split_ifs with hle
  · unfold lane
    simp only [Nat.shiftLeft_eq, one_mul]; rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftRight, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
    by_cases hj : j < W
    · have h1 : W * d ≤ W * i + j := by
        have := Nat.mul_le_mul_left W hle; omega
      have h2 : W * i + j - W * d = W * (i - d) + j := by
        rw [Nat.mul_sub_left_distrib]; have := Nat.mul_le_mul_left W hle; omega
      simp [hj, h1, h2]
    · simp [hj]
  · rw [Nat.zero_testBit]
    unfold lane
    simp only [Nat.shiftLeft_eq, one_mul]; rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
    by_cases hj : j < W
    · have h1 : ¬ (W * d ≤ W * i + j) := by
        have hlt : i + 1 ≤ d := by omega
        have : W * (i + 1) ≤ W * d := Nat.mul_le_mul_left W hlt
        have : W * (i + 1) = W * i + W := by ring
        omega
      simp [hj, h1]
    · simp [hj]

/-- Pairwise outer swap of two `K`-lane blocks controlled by lane mask `s`. -/
def swapBlocks (W K x y s : Nat) : Nat × Nat :=
  if isLaneMask W K s then
    let diff := (x ^^^ y) &&& s
    (x ^^^ diff, y ^^^ diff)
  else (x, y)

theorem sum_swapBlocks {W K : Nat} (hW : 0 < W) (F : Nat → ℝ) (x y s : Nat) :
    ∑ i : Fin K, (F (lane W i.val (swapBlocks W K x y s).1) +
                  F (lane W i.val (swapBlocks W K x y s).2)) =
    ∑ i : Fin K, (F (lane W i.val x) + F (lane W i.val y)) := by
  unfold swapBlocks
  split_ifs with hs
  · apply Finset.sum_congr rfl; intro i _
    rw [lane_xor, lane_xor, lane_and, lane_xor]
    rcases lane_of_isLaneMask hW hs i.val i.isLt with h0 | h1
    · rw [h0]; simp
    · rw [h1, ← lane_xor, lane_and_allOnes, lane_xor]
      have hx : lane W i.val x ^^^ (lane W i.val x ^^^ lane W i.val y) = lane W i.val y := by
        apply Nat.eq_of_testBit_eq; intro j; simp [Nat.testBit_xor]
      have hy : lane W i.val y ^^^ (lane W i.val x ^^^ lane W i.val y) = lane W i.val x := by
        apply Nat.eq_of_testBit_eq; intro j; simp only [Nat.testBit_xor]; cases (lane W i.val x).testBit j <;> cases (lane W i.val y).testBit j <;> rfl
      rw [hx, hy, add_comm]
  · rfl

/-- Intra-block butterfly swap at stride `d` (`1 ≤ d`, `2 * d ∣ K`). -/
def butterflyBlock (W K d x s : Nat) : Nat :=
  if (0 < d) && (K % (2 * d) == 0) && isEvenStrideMask W K d s then
    let diff := ((x >>> (W * d)) ^^^ x) &&& s
    x ^^^ diff ^^^ (diff <<< (W * d))
  else x

theorem sum_butterflyBlock {W K d : Nat} (hW : 0 < W) (F : Nat → ℝ) (x s : Nat) :
    ∑ i : Fin K, F (lane W i.val (butterflyBlock W K d x s)) =
    ∑ i : Fin K, F (lane W i.val x) := by
  unfold butterflyBlock
  split_ifs with hok
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨⟨hd_pos, hdivK⟩, hs⟩ := hok
    set diff := ((x >>> (W * d)) ^^^ x) &&& s
    -- Partition Fin K into pairs (i, i + d) where (i / d) % 2 = 0!
    -- Even simpler: construct the involution τ : Fin K → Fin K swapping i ↔ i + d (even) / i - d (odd)!
    have hpair_lt : ∀ i : Fin K, (i.val / d) % 2 = 0 → i.val + d < K := by
      intro i hev
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hdivK
      have h1 : i.val / d < 2 * q := by
        have : i.val < d * (2 * q) := by have := i.isLt; linarith
        exact Nat.div_lt_of_lt_mul this
      have h2 : i.val / d + 1 < 2 * q := by omega
      have h3 : (i.val / d + 1) * d + i.val % d < (2 * q) * d := by
        have hlt := Nat.mod_lt i.val hd_pos
        have hle : i.val / d + 2 ≤ 2 * q := h2
        have hm := Nat.mul_le_mul_right d hle
        linarith
      have h4 := Nat.div_add_mod i.val d
      nlinarith
    have hdiff_zero_odd : ∀ i : Fin K, (i.val / d) % 2 ≠ 0 → lane W i.val diff = 0 := by
      intro i hodd
      simp only [diff, lane_and]
      rw [(lane_of_isEvenStrideMask hW hs i.val i.isLt).1 hodd]; simp
    have hdiff_ev : ∀ i : Fin K, (i.val / d) % 2 = 0 →
        (lane W i.val s = 0 ∧ lane W i.val diff = 0) ∨
        (lane W i.val s = 2 ^ W - 1 ∧ lane W i.val diff = lane W (i.val + d) x ^^^ lane W i.val x) := by
      intro i _
      rcases (lane_of_isEvenStrideMask hW hs i.val i.isLt).2 with h0 | h1
      · left; exact ⟨h0, by simp [diff, lane_and, h0]⟩
      · right; refine ⟨h1, ?_⟩; simp only [diff, lane_and, lane_xor, lane_shiftRight_stride, h1]; apply Nat.eq_of_testBit_eq; intro j; simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]; unfold lane; simp only [Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow]; by_cases hj : j < W <;> simp [hj]
    -- Define the exact lane involution σ : Fin K → Fin K!
    let σ : Fin K → Fin K := fun i ↦
      if h : (i.val / d) % 2 = 0 then
        if lane W i.val s = 0 then i else ⟨i.val + d, hpair_lt i h⟩
      else
        if lane W (i.val - d) s = 0 then i else ⟨i.val - d, by omega⟩
    have hσ_invol : ∀ i : Fin K, σ (σ i) = i := by
      intro i
      dsimp only [σ]
      by_cases hev : (i.val / d) % 2 = 0
      · simp only [hev, ↓reduceDIte]
        by_cases hs0 : lane W i.val s = 0
        · simp [hs0, hev]
        · simp only [hs0, ↓reduceIte]
          have hodd : ((i.val + d) / d) % 2 ≠ 0 := by
            rw [Nat.add_div_right _ hd_pos]; omega
          simp [hodd, Nat.add_sub_cancel, hs0]
      · simp only [hev, ↓reduceDIte]
        have hge : d ≤ i.val := by
          by_contra hlt; have : i.val / d = 0 := Nat.div_eq_of_lt (by omega); omega
        by_cases hs0 : lane W (i.val - d) s = 0
        · simp [hs0, hev]
        · simp only [hs0, ↓reduceIte]
          have hev' : ((i.val - d) / d) % 2 = 0 := by
            have h1 : i.val / d = (i.val - d) / d + 1 := Nat.div_eq_sub_div hd_pos hge
            omega
          simp only [hev', ↓reduceDIte, hs0, ↓reduceIte]
          ext; simp [Nat.sub_add_cancel hge]
    have hlane_eq : ∀ i : Fin K,
        lane W i.val (x ^^^ diff ^^^ (diff <<< (W * d))) = lane W (σ i).val x := by
      intro i
      rw [lane_xor, lane_xor, lane_shiftLeft_stride]
      dsimp only [σ]
      by_cases hev : (i.val / d) % 2 = 0
      · simp only [hev, ↓reduceDIte]
        have hprev_zero : (if d ≤ i.val then lane W (i.val - d) diff else 0) = 0 := by
          split_ifs with hge
          · have hodd : ((i.val - d) / d) % 2 ≠ 0 := by
              have h1 : i.val / d = (i.val - d) / d + 1 := Nat.div_eq_sub_div hd_pos hge
              omega
            exact hdiff_zero_odd ⟨i.val - d, by omega⟩ hodd
          · rfl
        rw [hprev_zero, Nat.xor_zero]
        rcases hdiff_ev i hev with ⟨hs0, hd0⟩ | ⟨hs1, hd1⟩
        · simp [hs0, hd0]
        · have hsne : lane W i.val s ≠ 0 := by
            rw [hs1]; have : 1 < 2 ^ W := by
              calc 1 = 2 ^ 0 := rfl
                _ < 2 ^ W := Nat.pow_lt_pow_right (by norm_num) hW
            omega
          simp only [hsne, ↓reduceIte, hd1]
          apply Nat.eq_of_testBit_eq; intro j; simp only [Nat.testBit_xor]; cases (lane W i.val x).testBit j <;> cases (lane W (i.val + d) x).testBit j <;> rfl
      · simp only [hev, ↓reduceDIte]
        have hge : d ≤ i.val := by
          by_contra hlt; have : i.val / d = 0 := Nat.div_eq_of_lt (by omega); omega
        have hev' : ((i.val - d) / d) % 2 = 0 := by
          have h1 : i.val / d = (i.val - d) / d + 1 := Nat.div_eq_sub_div hd_pos hge
          omega
        rw [hdiff_zero_odd i hev, Nat.xor_zero, ite_cond_eq_true _ _ (eq_true hge)]
        rcases hdiff_ev ⟨i.val - d, by omega⟩ hev' with ⟨hs0, hd0⟩ | ⟨hs1, hd1⟩
        · simp [hs0, hd0]
        · have hsne : lane W (i.val - d) s ≠ 0 := by
            rw [hs1]; have : 1 < 2 ^ W := by
              calc 1 = 2 ^ 0 := rfl
                _ < 2 ^ W := Nat.pow_lt_pow_right (by norm_num) hW
            omega
          simp only [hsne, ↓reduceIte]
          dsimp only at hd1
          rw [hd1, Nat.sub_add_cancel hge]
          apply Nat.eq_of_testBit_eq; intro j; simp only [Nat.testBit_xor]; cases (lane W i.val x).testBit j <;> cases (lane W (i.val - d) x).testBit j <;> rfl
    simp_rw [hlane_eq]
    exact Fintype.sum_bijective σ (Function.Involutive.bijective hσ_invol) _ _ (fun _ ↦ rfl)
  · rfl

/-! ### Part 3: Complete Binary Tree (`BTree`) Beneš Network & Soundness -/

/-- Sum of `F` over all `K`-lane words across all leaves of a `BTree Nat`. -/
def sumBTree (W K : Nat) (F : Nat → ℝ) : BTree Nat → ℝ
  | .leaf x => ∑ i : Fin K, F (lane W i.val x)
  | .node l r => sumBTree W K F l + sumBTree W K F r

/-- Pairwise block-swap across two congruent subtrees using a switch-mask subtree. -/
def zipSwap (W K : Nat) : BTree Nat → BTree Nat → BTree Nat → BTree Nat × BTree Nat
  | .leaf x, .leaf y, .leaf s =>
    let p := swapBlocks W K x y s
    (.leaf p.1, .leaf p.2)
  | .node l1 r1, .node l2 r2, .node sl sr =>
    let pl := zipSwap W K l1 l2 sl
    let pr := zipSwap W K r1 r2 sr
    (.node pl.1 pr.1, .node pl.2 pr.2)
  | t1, t2, _ => (t1, t2)

theorem sumBTree_zipSwap {W K : Nat} (hW : 0 < W) (F : Nat → ℝ) (t1 t2 ms : BTree Nat) :
    sumBTree W K F (zipSwap W K t1 t2 ms).1 + sumBTree W K F (zipSwap W K t1 t2 ms).2 =
    sumBTree W K F t1 + sumBTree W K F t2 := by
  induction t1 generalizing t2 ms with
  | leaf x =>
    cases t2 with
    | leaf y =>
      cases ms with
      | leaf s =>
        simp only [zipSwap, sumBTree, ← Finset.sum_add_distrib]
        exact sum_swapBlocks hW F x y s
      | node _ _ => rfl
    | node _ _ => rfl
  | node l1 r1 ihl ihr =>
    cases t2 with
    | leaf _ => rfl
    | node l2 r2 =>
      cases ms with
      | leaf _ => rfl
      | node sl sr =>
        simp only [zipSwap, sumBTree]
        have h1 := ihl l2 sl
        have h2 := ihr r2 sr
        linarith

/-- One outer Beneš stage at tree depth `level` (`0` swaps root's left/right subtrees;
`level + 1` recurses into both halves). -/
def outerStage (W K : Nat) : Nat → BTree Nat → BTree Nat → BTree Nat
  | 0, .node l r, ms =>
    let p := zipSwap W K l r ms
    .node p.1 p.2
  | level + 1, .node l r, .node ml mr =>
    .node (outerStage W K level l ml) (outerStage W K level r mr)
  | _, t, _ => t

theorem sumBTree_outerStage {W K : Nat} (hW : 0 < W) (F : Nat → ℝ)
    (level : Nat) (t ms : BTree Nat) :
    sumBTree W K F (outerStage W K level t ms) = sumBTree W K F t := by
  induction level generalizing t ms with
  | zero =>
    cases t with
    | leaf _ => rfl
    | node l r =>
      simp only [outerStage, sumBTree]
      exact sumBTree_zipSwap hW F l r ms
  | succ level ih =>
    cases t with
    | leaf _ => rfl
    | node l r =>
      cases ms with
      | leaf _ => rfl
      | node ml mr =>
        simp only [outerStage, sumBTree, ih l ml, ih r mr]

/-- One inner Beneš butterfly stage at stride `d` applied to every leaf of `t`. -/
def innerStage (W K d : Nat) : BTree Nat → BTree Nat → BTree Nat
  | .leaf x, .leaf s => .leaf (butterflyBlock W K d x s)
  | .node l r, .node ml mr => .node (innerStage W K d l ml) (innerStage W K d r mr)
  | t, _ => t

theorem sumBTree_innerStage {W K d : Nat} (hW : 0 < W) (F : Nat → ℝ)
    (t ms : BTree Nat) :
    sumBTree W K F (innerStage W K d t ms) = sumBTree W K F t := by
  induction t generalizing ms with
  | leaf x =>
    cases ms with
    | leaf s => exact sum_butterflyBlock hW F x s
    | node _ _ => rfl
  | node l r ihl ihr =>
    cases ms with
    | leaf _ => rfl
    | node ml mr => simp only [innerStage, sumBTree, ihl ml, ihr mr]

/-- A single stage of a Beneš network: either outer (`level`) or inner (`stride`). -/
inductive BenesStage where
  | outer (level : Nat) (masks : BTree Nat)
  | inner (stride : Nat) (masks : BTree Nat)

def applyBenesStage (W K : Nat) (t : BTree Nat) : BenesStage → BTree Nat
  | .outer level ms => outerStage W K level t ms
  | .inner stride ms => innerStage W K stride t ms

def applyBenes (W K : Nat) (t : BTree Nat) (stages : List BenesStage) : BTree Nat :=
  stages.foldl (applyBenesStage W K) t

theorem sumBTree_applyBenes {W K : Nat} (hW : 0 < W) (F : Nat → ℝ)
    (t : BTree Nat) (stages : List BenesStage) :
    sumBTree W K F (applyBenes W K t stages) = sumBTree W K F t := by
  unfold applyBenes
  induction stages generalizing t with
  | nil => rfl
  | cons st rest ih =>
    simp only [List.foldl_cons]
    rw [ih]
    cases st with
    | outer level ms => exact sumBTree_outerStage hW F level t ms
    | inner stride ms => exact sumBTree_innerStage hW F t ms

/-- **BTree Equality Soundness**: if `BTree.checkEq d t1 t2 = true` and both trees are well-formed
of depth `d`, then `sumBTree W K F t1 = sumBTree W K F t2`. -/
theorem sumBTree_eq_of_checkEq {d W K : Nat} (F : Nat → ℝ) {t1 t2 : BTree Nat}
    (h : BTree.checkEq d t1 t2 = true) :
    sumBTree W K F t1 = sumBTree W K F t2 := by
  induction d generalizing t1 t2 with
  | zero =>
    cases t1 <;> cases t2 <;> simp [BTree.checkEq] at h
    simp [sumBTree, h]
  | succ d ih =>
    cases t1 <;> cases t2 <;> simp [BTree.checkEq] at h
    simp only [sumBTree, ih h.1, ih h.2]

/-- **Master Beneš Permutation Soundness Theorem**:
If `BTree.checkEq d (applyBenes W K tA stages) tB = true`, then for EVERY `F : Nat → ℝ`,
`sumBTree W K F tA = sumBTree W K F tB`! -/
theorem sumBTree_eq_of_benes {d W K : Nat} (hW : 0 < W) (F : Nat → ℝ)
    {tA tB : BTree Nat} {stages : List BenesStage}
    (hok : BTree.checkEq d (applyBenes W K tA stages) tB = true) :
    sumBTree W K F tA = sumBTree W K F tB := by
  rw [← sumBTree_applyBenes hW F tA stages]
  exact sumBTree_eq_of_checkEq F hok

end SquareSite.Upper.Tile4x5Benes
