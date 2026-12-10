module

public import SquareSite.Upper.DiffSub.TileSymmetry
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Bitmask encoding, D₂ symmetries, and bit-parallel BFS for the 3×4 tile

This module provides a pure-kernel computable bitmask representation of `3 × 4` tile configurations
(`12` sites, `6` switches) and proves soundness of:
1. `maskToSites34` / `sitesToMask34` and `maskToSwitches34` / `switchesToMask34`.
2. `checkerMask34`: computable 6-bit mask of checkerboard switches.
3. `symA34` / `symB34`: computable D₂ reflections on bitmasks, preserving `gTile`.
4. `tileReach34` / `bdrySig34`: bit-parallel 11-step BFS and 120-bit boundary connectivity signature,
   with soundness `tileConnLe_of_sigLe` and `gTile_eq_of_sig_eq`.
-/

@[expose] public section

namespace SquareSite.Upper.DiffSub

open SquareSite.Comparison SquareSite.Duality Finset

/-! ### 1. Bitmask encoding of 3×4 sites (12 bits) and switches (6 bits) -/

/-- Linear index `0..11` for a site `(x, y) : TileSite 3 4`. -/
def idxV34 (v : TileSite 3 4) : ℕ := v.1.val + 3 * v.2.val

/-- Linear index `0..5` for a switch `(x, y) : TileSwitch 3 4`. -/
def idxQ34 (q : TileSwitch 3 4) : ℕ := q.1.val + 2 * q.2.val

theorem idxV34_lt (v : TileSite 3 4) : idxV34 v < 12 := by
  have := v.1.isLt; have := v.2.isLt; unfold idxV34; omega

theorem idxQ34_lt (q : TileSwitch 3 4) : idxQ34 q < 6 := by
  have := q.1.isLt; have := q.2.isLt; unfold idxQ34; omega

theorem idxV34_inj : Function.Injective idxV34 := by
  intro u v h
  have := u.1.isLt; have := u.2.isLt; have := v.1.isLt; have := v.2.isLt
  unfold idxV34 at h
  ext <;> omega

theorem idxQ34_inj : Function.Injective idxQ34 := by
  intro u v h
  have := u.1.isLt; have := u.2.isLt; have := v.1.isLt; have := v.2.isLt
  unfold idxQ34 at h
  ext <;> omega

/-- Test bit `i` of a natural number `m`. -/
@[inline] def testBitN (m i : ℕ) : Bool := (m >>> i) &&& 1 == 1

theorem testBitN_eq_testBit (m i : ℕ) : testBitN m i = m.testBit i := by
  simp only [testBitN, Nat.testBit, Nat.and_one_is_mod]
  cases h : (m >>> i) % 2 == 1 <;> simp_all

def maskToSites34 (ma : ℕ) : Finset (TileSite 3 4) :=
  Finset.univ.filter (fun v ↦ testBitN ma (idxV34 v))

def maskToSwitches34 (mb : ℕ) : Finset (TileSwitch 3 4) :=
  Finset.univ.filter (fun q ↦ testBitN mb (idxQ34 q))

theorem mem_maskToSites34 (ma : ℕ) (v : TileSite 3 4) :
    v ∈ maskToSites34 ma ↔ ma.testBit (idxV34 v) = true := by
  simp [maskToSites34, testBitN_eq_testBit]

theorem mem_maskToSwitches34 (mb : ℕ) (q : TileSwitch 3 4) :
    q ∈ maskToSwitches34 mb ↔ mb.testBit (idxQ34 q) = true := by
  simp [maskToSwitches34, testBitN_eq_testBit]

def sitesToMask34 (a : Finset (TileSite 3 4)) : ℕ :=
  ∑ v ∈ a, 2 ^ idxV34 v

def switchesToMask34 (b : Finset (TileSwitch 3 4)) : ℕ :=
  ∑ q ∈ b, 2 ^ idxQ34 q

theorem testBit_two_pow_add_of_false {n k : ℕ} (h : n.testBit k = false) (j : ℕ) :
    (2 ^ k + n).testBit j = (j == k || n.testBit j) := by
  have h1 : 2 ^ k + n = 2 ^ k * (1 + n / 2 ^ k) + n % 2 ^ k := by
    have := Nat.div_add_mod n (2 ^ k); linarith
  have hbit : (n / 2 ^ k) % 2 = 0 := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at h
    have := Nat.mod_two_eq_zero_or_one (n / 2 ^ k)
    rcases this with h0 | h1'
    · exact h0
    · simp [h1'] at h
  by_cases hjk : j < k
  · have hne : (j == k) = false := beq_false_of_ne (by omega)
    rw [hne, Bool.false_or]
    have hdiv : (2 ^ k + n) / 2 ^ j = 2 ^ (k - j) + n / 2 ^ j := by
      have hk : 2 ^ k = 2 ^ (k - j) * 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      rw [hk, mul_comm (2 ^ (k - j)), Nat.mul_add_div (Nat.two_pow_pos j)]
    have heven : 2 ^ (k - j) % 2 = 0 := by
      obtain ⟨m, hm⟩ : ∃ m, k - j = m + 1 := ⟨k - j - 1, by omega⟩
      rw [hm, pow_succ]; omega
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, Nat.one_and_eq_mod_two]
    have : (2 ^ (k - j) + n / 2 ^ j) % 2 = (n / 2 ^ j) % 2 := by omega
    rw [this]
  · by_cases hjeq : j = k
    · subst hjeq
      simp only [beq_self_eq_true, Bool.true_or, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hdiv : (2 ^ j + n) / 2 ^ j = 1 + n / 2 ^ j := by
        have := Nat.add_div_left n (Nat.two_pow_pos j)
        omega
      rw [hdiv]
      have : (1 + n / 2 ^ j) % 2 = 1 := by omega
      simp [this]
    · have hgt : k < j := by omega
      have hne : (j == k) = false := beq_false_of_ne (by omega)
      rw [hne, Bool.false_or]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hpow : 2 ^ j = 2 ^ k * 2 ^ (j - k) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      have h2 : 2 ^ (j - k) = 2 * 2 ^ (j - k - 1) := by
        obtain ⟨m, hm⟩ : ∃ m, j - k = m + 1 := ⟨j - k - 1, by omega⟩
        rw [hm, Nat.add_sub_cancel, pow_succ, mul_comm]
      have hdiv1 : (2 ^ k + n) / 2 ^ j = ((2 ^ k + n) / 2 ^ k) / 2 ^ (j - k) := by
        rw [hpow, Nat.div_div_eq_div_mul]
      have hdiv2 : n / 2 ^ j = (n / 2 ^ k) / 2 ^ (j - k) := by
        rw [hpow, Nat.div_div_eq_div_mul]
      have hstep : (2 ^ k + n) / 2 ^ k = 1 + n / 2 ^ k := by
        have := Nat.add_div_left n (Nat.two_pow_pos k); omega
      rw [hdiv1, hdiv2, hstep, h2, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
      have hhalf : (1 + n / 2 ^ k) / 2 = (n / 2 ^ k) / 2 := by omega
      rw [hhalf]

theorem testBit_sum_pow2 {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ)
    (hf : Function.Injective f) (k : ℕ) :
    (∑ x ∈ s, 2 ^ f x).testBit k = true ↔ ∃ x ∈ s, f x = k := by
  induction s using Finset.induction_on generalizing k with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hfalse : (∑ x ∈ s, 2 ^ f x).testBit (f a) = false := by
      cases h : (∑ x ∈ s, 2 ^ f x).testBit (f a)
      · rfl
      · obtain ⟨x, hx, hfx⟩ := (ih (f a)).mp h
        exact absurd (hf hfx ▸ hx) ha
    rw [testBit_two_pow_add_of_false hfalse k, Bool.or_eq_true, beq_iff_eq, ih k]
    constructor
    · rintro (rfl | ⟨x, hx, hfx⟩)
      · exact ⟨a, Finset.mem_insert_self a s, rfl⟩
      · exact ⟨x, Finset.mem_insert_of_mem hx, hfx⟩
    · rintro ⟨x, hx, hfx⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · exact Or.inl hfx.symm
      · exact Or.inr ⟨x, hxs, hfx⟩

theorem maskToSites34_sitesToMask34 (a : Finset (TileSite 3 4)) :
    maskToSites34 (sitesToMask34 a) = a := by
  ext v
  rw [mem_maskToSites34, sitesToMask34, testBit_sum_pow2 a idxV34 idxV34_inj]
  exact ⟨fun ⟨w, hw, h⟩ ↦ idxV34_inj h ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩

theorem maskToSwitches34_switchesToMask34 (b : Finset (TileSwitch 3 4)) :
    maskToSwitches34 (switchesToMask34 b) = b := by
  ext q
  rw [mem_maskToSwitches34, switchesToMask34, testBit_sum_pow2 b idxQ34 idxQ34_inj]
  exact ⟨fun ⟨r, hr, h⟩ ↦ idxQ34_inj h ▸ hr, fun hq ↦ ⟨q, hq, rfl⟩⟩

theorem sitesToMask34_lt (a : Finset (TileSite 3 4)) : sitesToMask34 a < 2 ^ 12 := by
  apply Nat.lt_pow_two_of_testBit
  intro k hk
  cases h : (sitesToMask34 a).testBit k
  · rfl
  · obtain ⟨v, -, hv⟩ := (testBit_sum_pow2 a idxV34 idxV34_inj k).mp h
    have := idxV34_lt v; omega

theorem switchesToMask34_lt (b : Finset (TileSwitch 3 4)) : switchesToMask34 b < 2 ^ 6 := by
  apply Nat.lt_pow_two_of_testBit
  intro k hk
  cases h : (switchesToMask34 b).testBit k
  · rfl
  · obtain ⟨q, -, hq⟩ := (testBit_sum_pow2 b idxQ34 idxQ34_inj k).mp h
    have := idxQ34_lt q; omega

theorem sitesToMask34_maskToSites34 {ma : ℕ} (hma : ma < 2 ^ 12) :
    sitesToMask34 (maskToSites34 ma) = ma := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 12
  · have : ∃ v : TileSite 3 4, idxV34 v = k :=
      ⟨(⟨k % 3, by omega⟩, ⟨k / 3, by omega⟩), by simp only [idxV34]; omega⟩
    obtain ⟨v, rfl⟩ := this
    cases h : ma.testBit (idxV34 v)
    · cases h2 : (sitesToMask34 (maskToSites34 ma)).testBit (idxV34 v)
      · rfl
      · obtain ⟨w, hw, hwv⟩ := (testBit_sum_pow2 _ idxV34 idxV34_inj _).mp h2
        rw [idxV34_inj hwv, mem_maskToSites34] at hw
        exact absurd hw (by simp [h])
    · exact (testBit_sum_pow2 _ idxV34 idxV34_inj _).mpr ⟨v, (mem_maskToSites34 ma v).mpr h, rfl⟩
  · have h1 : ma.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hma (Nat.pow_le_pow_right (by omega) (by omega)))
    have h2 : (sitesToMask34 (maskToSites34 ma)).testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (sitesToMask34_lt _) (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [h1, h2]

theorem switchesToMask34_maskToSwitches34 {mb : ℕ} (hmb : mb < 2 ^ 6) :
    switchesToMask34 (maskToSwitches34 mb) = mb := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 6
  · have : ∃ q : TileSwitch 3 4, idxQ34 q = k :=
      ⟨(⟨k % 2, by omega⟩, ⟨k / 2, by omega⟩), by simp only [idxQ34]; omega⟩
    obtain ⟨q, rfl⟩ := this
    cases h : mb.testBit (idxQ34 q)
    · cases h2 : (switchesToMask34 (maskToSwitches34 mb)).testBit (idxQ34 q)
      · rfl
      · obtain ⟨r, hr, hrq⟩ := (testBit_sum_pow2 _ idxQ34 idxQ34_inj _).mp h2
        rw [idxQ34_inj hrq, mem_maskToSwitches34] at hr
        exact absurd hr (by simp [h])
    · exact (testBit_sum_pow2 _ idxQ34 idxQ34_inj _).mpr ⟨q, (mem_maskToSwitches34 mb q).mpr h, rfl⟩
  · have h1 : mb.testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hmb (Nat.pow_le_pow_right (by omega) (by omega)))
    have h2 : (switchesToMask34 (maskToSwitches34 mb)).testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (switchesToMask34_lt _) (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [h1, h2]

/-! ### 2. Computable checkerboard mask & D₂ symmetries on bitmasks -/

@[inline] def isCheckerBit (ma c0 c1 c2 c3 : ℕ) : Bool :=
  let b0 := testBitN ma c0; let b1 := testBitN ma c1
  let b2 := testBitN ma c2; let b3 := testBitN ma c3
  (b0 && b2 && !b1 && !b3) || (b1 && b3 && !b0 && !b2)

/-- Computable 6-bit mask of checkerboard switches for `ma : ℕ`. -/
def checkerMask34 (ma : ℕ) : ℕ :=
  (if isCheckerBit ma 0 1 4 3 then 1 else 0) |||
  (if isCheckerBit ma 1 2 5 4 then 2 else 0) |||
  (if isCheckerBit ma 3 4 7 6 then 4 else 0) |||
  (if isCheckerBit ma 4 5 8 7 then 8 else 0) |||
  (if isCheckerBit ma 6 7 10 9 then 16 else 0) |||
  (if isCheckerBit ma 7 8 11 10 then 32 else 0)

theorem maskToSwitches34_checkerMask34 (ma : ℕ) :
    maskToSwitches34 (checkerMask34 ma) = checkerSet (maskToSites34 ma) := by
  have hcb : ∀ c0 c1 c2 c3,
      isCheckerBit ma c0 c1 c2 c3 = true ↔
      (ma.testBit c0 = true ∧ ma.testBit c2 = true ∧ ma.testBit c1 ≠ true ∧ ma.testBit c3 ≠ true) ∨
      (ma.testBit c1 = true ∧ ma.testBit c3 = true ∧ ma.testBit c0 ≠ true ∧ ma.testBit c2 ≠ true) := by
    intro c0 c1 c2 c3
    simp only [isCheckerBit, testBitN_eq_testBit]
    cases ma.testBit c0 <;> cases ma.testBit c1 <;> cases ma.testBit c2 <;> cases ma.testBit c3 <;> decide
  ext ⟨⟨qx, hqx⟩, ⟨qy, hqy⟩⟩
  simp only [mem_maskToSwitches34, checkerSet, Finset.mem_filter, Finset.mem_univ, true_and,
    isChecker, mem_maskToSites34]
  have h1 : ∀ (b0 b1 b2 b3 b4 b5 : Bool) (k : Fin 6),
      ((if b0 then 1 else 0) ||| (if b1 then 2 else 0) ||| (if b2 then 4 else 0) |||
       (if b3 then 8 else 0) ||| (if b4 then 16 else 0) ||| (if b5 then 32 else 0)).testBit k.val =
      match k.val with
      | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | _ => b5 := by decide
  unfold checkerMask34
  rw [h1 _ _ _ _ _ _ ⟨idxQ34 (⟨qx, hqx⟩, ⟨qy, hqy⟩), idxQ34_lt _⟩]
  interval_cases qx <;> interval_cases qy <;> simp only [idxQ34, tileCorner, idxV34] <;> exact hcb _ _ _ _

/-- Horizontal flip of a 12-bit site mask on `3×4`. -/
def hflipMaskA34 (ma : ℕ) : ℕ :=
  ((ma &&& 0x249) <<< 2) ||| (ma &&& 0x492) ||| ((ma &&& 0x924) >>> 2)

/-- Vertical flip of a 12-bit site mask on `3×4`. -/
def vflipMaskA34 (ma : ℕ) : ℕ :=
  ((ma &&& 0x007) <<< 9) ||| ((ma &&& 0x038) <<< 3) |||
  ((ma &&& 0x1C0) >>> 3) ||| ((ma &&& 0xE00) >>> 9)

/-- Horizontal flip of a 6-bit switch mask on `3×4`. -/
def hflipMaskB34 (mb : ℕ) : ℕ :=
  ((mb &&& 0x15) <<< 1) ||| ((mb &&& 0x2A) >>> 1)

/-- Vertical flip of a 6-bit switch mask on `3×4`. -/
def vflipMaskB34 (mb : ℕ) : ℕ :=
  ((mb &&& 0x03) <<< 4) ||| (mb &&& 0x0C) ||| ((mb &&& 0x30) >>> 4)

def symA34 (s : ℕ) (ma : ℕ) : ℕ :=
  let m1 := if s &&& 1 == 1 then hflipMaskA34 ma else ma
  if s &&& 2 == 2 then vflipMaskA34 m1 else m1

def symB34 (s : ℕ) (mb : ℕ) : ℕ :=
  let m1 := if s &&& 1 == 1 then hflipMaskB34 mb else mb
  if s &&& 2 == 2 then vflipMaskB34 m1 else m1

theorem maskToSites34_hflip (ma : ℕ) :
    maskToSites34 (hflipMaskA34 ma) = (maskToSites34 ma).image hflipTileSite := by
  ext ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  simp only [mem_maskToSites34, Finset.mem_image]
  constructor
  · intro h
    refine ⟨(⟨2 - x, by omega⟩, ⟨y, hy⟩), ?_, by ext <;> simp [hflipTileSite]; omega⟩
    interval_cases x <;> interval_cases y <;>
      simp +decide [idxV34, hflipMaskA34, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
        Nat.testBit_shiftRight] at h ⊢ <;> exact h
  · rintro ⟨⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩, hv, heq⟩
    simp only [hflipTileSite, Prod.mk.injEq, Fin.ext_iff] at heq
    obtain ⟨rfl, rfl⟩ := heq
    interval_cases x' <;> interval_cases y' <;>
      simp +decide [idxV34, hflipMaskA34, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
        Nat.testBit_shiftRight] at hv ⊢ <;> exact hv

theorem maskToSites34_vflip (ma : ℕ) :
    maskToSites34 (vflipMaskA34 ma) = (maskToSites34 ma).image vflipTileSite := by
  ext ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  simp only [mem_maskToSites34, Finset.mem_image]
  constructor
  · intro h
    refine ⟨(⟨x, hx⟩, ⟨3 - y, by omega⟩), ?_, by ext <;> simp [vflipTileSite]; omega⟩
    interval_cases x <;> interval_cases y <;>
      simp +decide [idxV34, vflipMaskA34, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
        Nat.testBit_shiftRight] at h ⊢ <;> exact h
  · rintro ⟨⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩, hv, heq⟩
    simp only [vflipTileSite, Prod.mk.injEq, Fin.ext_iff] at heq
    obtain ⟨rfl, rfl⟩ := heq
    interval_cases x' <;> interval_cases y' <;>
      simp +decide [idxV34, vflipMaskA34, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
        Nat.testBit_shiftRight] at hv ⊢ <;> exact hv

theorem maskToSwitches34_hflip (mb : ℕ) :
    maskToSwitches34 (hflipMaskB34 mb) = (maskToSwitches34 mb).image hflipTileSwitch := by
  ext ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  simp only [mem_maskToSwitches34, Finset.mem_image]
  constructor
  · intro h
    refine ⟨(⟨1 - x, by omega⟩, ⟨y, hy⟩), ?_, by ext <;> simp [hflipTileSwitch]; omega⟩
    interval_cases x <;> interval_cases y <;>
      simp +decide [idxQ34, hflipMaskB34, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
        Nat.testBit_shiftRight] at h ⊢ <;> exact h
  · rintro ⟨⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩, hv, heq⟩
    simp only [hflipTileSwitch, Prod.mk.injEq, Fin.ext_iff] at heq
    obtain ⟨rfl, rfl⟩ := heq
    interval_cases x' <;> interval_cases y' <;>
      simp +decide [idxQ34, hflipMaskB34, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
        Nat.testBit_shiftRight] at hv ⊢ <;> exact hv

theorem maskToSwitches34_vflip (mb : ℕ) :
    maskToSwitches34 (vflipMaskB34 mb) = (maskToSwitches34 mb).image vflipTileSwitch := by
  ext ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  simp only [mem_maskToSwitches34, Finset.mem_image]
  constructor
  · intro h
    refine ⟨(⟨x, hx⟩, ⟨2 - y, by omega⟩), ?_, by ext <;> simp [vflipTileSwitch]; omega⟩
    interval_cases x <;> interval_cases y <;>
      simp +decide [idxQ34, vflipMaskB34, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
        Nat.testBit_shiftRight] at h ⊢ <;> exact h
  · rintro ⟨⟨⟨x', hx'⟩, ⟨y', hy'⟩⟩, hv, heq⟩
    simp only [vflipTileSwitch, Prod.mk.injEq, Fin.ext_iff] at heq
    obtain ⟨rfl, rfl⟩ := heq
    interval_cases x' <;> interval_cases y' <;>
      simp +decide [idxQ34, vflipMaskB34, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
        Nat.testBit_shiftRight] at hv ⊢ <;> exact hv

theorem gTile_sym34 {n : ℕ} [NeZero n] (p s : ℝ) (sym ma mb : ℕ) :
    gTile n 3 4 p s (maskToSites34 (symA34 sym ma)) (maskToSwitches34 (symB34 sym mb)) =
      gTile n 3 4 p s (maskToSites34 ma) (maskToSwitches34 mb) := by
  unfold symA34 symB34
  by_cases h1 : (sym &&& 1 == 1) = true <;> by_cases h2 : (sym &&& 2 == 2) = true
  · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
    rw [maskToSites34_vflip, maskToSwitches34_vflip, gTile_vflip (by omega),
        maskToSites34_hflip, maskToSwitches34_hflip, gTile_hflip (by omega)]
  · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
    rw [maskToSites34_hflip, maskToSwitches34_hflip, gTile_hflip (by omega)]
  · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
    rw [maskToSites34_vflip, maskToSwitches34_vflip, gTile_vflip (by omega)]
  · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]

/-! ### 3. Bit-parallel BFS and 120-bit boundary signature `bdrySig34` -/

@[inline] def orIf (b : Bool) (x y : ℕ) : ℕ := if b then x ||| y else x

theorem testBit_orIf (b : Bool) (x y k : ℕ) :
    (orIf b x y).testBit k = (x.testBit k || (b && y.testBit k)) := by
  cases b <;> simp [orIf, Nat.testBit_or]

/-- One step of bit-parallel adjacency expansion on `3×4` inside open mask `ma`. -/
def tileStep34 (ma mb cur : ℕ) : ℕ :=
  let n0 := cur ||| ((cur &&& 0xDB6) >>> 1) ||| ((cur &&& 0x6DB) <<< 1) |||
            ((cur &&& 0xFF8) >>> 3) ||| ((cur &&& 0x1FF) <<< 3)
  let n1 := orIf (testBitN mb 0) n0
    (((cur &&& 0x001) <<< 4) ||| ((cur &&& 0x010) >>> 4) |||
     ((cur &&& 0x002) <<< 2) ||| ((cur &&& 0x008) >>> 2))
  let n2 := orIf (testBitN mb 1) n1
    (((cur &&& 0x002) <<< 4) ||| ((cur &&& 0x020) >>> 4) |||
     ((cur &&& 0x004) <<< 2) ||| ((cur &&& 0x010) >>> 2))
  let n3 := orIf (testBitN mb 2) n2
    (((cur &&& 0x008) <<< 4) ||| ((cur &&& 0x080) >>> 4) |||
     ((cur &&& 0x010) <<< 2) ||| ((cur &&& 0x040) >>> 2))
  let n4 := orIf (testBitN mb 3) n3
    (((cur &&& 0x010) <<< 4) ||| ((cur &&& 0x100) >>> 4) |||
     ((cur &&& 0x020) <<< 2) ||| ((cur &&& 0x080) >>> 2))
  let n5 := orIf (testBitN mb 4) n4
    (((cur &&& 0x040) <<< 4) ||| ((cur &&& 0x400) >>> 4) |||
     ((cur &&& 0x080) <<< 2) ||| ((cur &&& 0x200) >>> 2))
  let n6 := orIf (testBitN mb 5) n5
    (((cur &&& 0x080) <<< 4) ||| ((cur &&& 0x800) >>> 4) |||
     ((cur &&& 0x100) <<< 2) ||| ((cur &&& 0x400) >>> 2))
  n6 &&& ma

def tileReachIter34 (ma mb : ℕ) : ℕ → ℕ → ℕ
  | 0, cur => cur
  | k + 1, cur =>
    let next := tileStep34 ma mb cur
    if next == cur then cur else tileReachIter34 ma mb k next

/-- Reachability bitmask from site index `u ∈ 0..11` in `(ma, mb)`. -/
def tileReach34 (ma mb u : ℕ) : ℕ :=
  if testBitN ma u then tileReachIter34 ma mb 11 (1 <<< u) else 0

/-- 120-bit packed boundary connectivity signature (10 boundary sites × 12 bits). -/
def bdrySig34 (ma mb : ℕ) : ℕ :=
  let b := 0xF6F
  ((tileReach34 ma mb 0 &&& b)) |||
  ((tileReach34 ma mb 1 &&& b) <<< 12) |||
  ((tileReach34 ma mb 2 &&& b) <<< 24) |||
  ((tileReach34 ma mb 3 &&& b) <<< 36) |||
  ((tileReach34 ma mb 5 &&& b) <<< 48) |||
  ((tileReach34 ma mb 6 &&& b) <<< 60) |||
  ((tileReach34 ma mb 8 &&& b) <<< 72) |||
  ((tileReach34 ma mb 9 &&& b) <<< 84) |||
  ((tileReach34 ma mb 10 &&& b) <<< 96) |||
  ((tileReach34 ma mb 11 &&& b) <<< 108)

/-- Exhaustive expansion of `∃ u : TileSite 3 4, P u`. -/
private theorem exists_tileSite34 (P : TileSite 3 4 → Prop) :
    (∃ u : TileSite 3 4, P u) ↔
      P (⟨0, by omega⟩, ⟨0, by omega⟩) ∨ P (⟨1, by omega⟩, ⟨0, by omega⟩) ∨ P (⟨2, by omega⟩, ⟨0, by omega⟩) ∨
      P (⟨0, by omega⟩, ⟨1, by omega⟩) ∨ P (⟨1, by omega⟩, ⟨1, by omega⟩) ∨ P (⟨2, by omega⟩, ⟨1, by omega⟩) ∨
      P (⟨0, by omega⟩, ⟨2, by omega⟩) ∨ P (⟨1, by omega⟩, ⟨2, by omega⟩) ∨ P (⟨2, by omega⟩, ⟨2, by omega⟩) ∨
      P (⟨0, by omega⟩, ⟨3, by omega⟩) ∨ P (⟨1, by omega⟩, ⟨3, by omega⟩) ∨ P (⟨2, by omega⟩, ⟨3, by omega⟩) := by
  constructor
  · rintro ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, h⟩
    interval_cases x <;> interval_cases y <;> tauto
  · rintro (h|h|h|h|h|h|h|h|h|h|h|h) <;> exact ⟨_, h⟩

private theorem exists_tileSwitch34 (P : TileSwitch 3 4 → Prop) :
    (∃ q : TileSwitch 3 4, P q) ↔
      P (⟨0, by omega⟩, ⟨0, by omega⟩) ∨ P (⟨1, by omega⟩, ⟨0, by omega⟩) ∨
      P (⟨0, by omega⟩, ⟨1, by omega⟩) ∨ P (⟨1, by omega⟩, ⟨1, by omega⟩) ∨
      P (⟨0, by omega⟩, ⟨2, by omega⟩) ∨ P (⟨1, by omega⟩, ⟨2, by omega⟩) := by
  constructor
  · rintro ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, h⟩
    interval_cases x <;> interval_cases y <;> tauto
  · rintro (h|h|h|h|h|h) <;> exact ⟨_, h⟩

private theorem exists_fin4 (P : Fin 4 → Prop) :
    (∃ k : Fin 4, P k) ↔ P 0 ∨ P 1 ∨ P 2 ∨ P 3 := by
  constructor
  · rintro ⟨k, h⟩; fin_cases k <;> tauto
  · rintro (h|h|h|h) <;> exact ⟨_, h⟩

/-- Bit-level correctness of one step of `tileStep34`. -/
theorem testBit_tileStep34 (ma mb cur : ℕ) (v : TileSite 3 4) :
    (tileStep34 ma mb cur).testBit (idxV34 v) = true ↔
      v ∈ maskToSites34 ma ∧
      (cur.testBit (idxV34 v) = true ∨
        ∃ u : TileSite 3 4, cur.testBit (idxV34 u) = true ∧
          tileAdj (maskToSwitches34 mb) u v) := by
  rw [mem_maskToSites34]
  have hcard : ∀ (w : TileSite 3 4),
      ((cur ||| ((cur &&& 0xDB6) >>> 1) ||| ((cur &&& 0x6DB) <<< 1) |||
        ((cur &&& 0xFF8) >>> 3) ||| ((cur &&& 0x1FF) <<< 3)).testBit (idxV34 w) = true) ↔
      (cur.testBit (idxV34 w) = true ∨
        ∃ u : TileSite 3 4, cur.testBit (idxV34 u) = true ∧
          tileToSite w ∈ neighbors (tileToSite u)) := by
    rintro ⟨⟨wx, hwx⟩, ⟨wy, hwy⟩⟩
    rw [exists_tileSite34]
    interval_cases wx <;> interval_cases wy <;>
    · simp only [idxV34, Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft,
        Nat.testBit_shiftRight, Bool.or_eq_true, Bool.and_eq_true,
        Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul]
      simp +decide only [tileToSite, neighbors, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, and_false, and_true, or_false, false_or, false_and, true_and]
      tauto
  unfold tileStep34
  rw [Nat.testBit_and, Bool.and_eq_true, and_comm]
  apply and_congr_right
  intro _
  have hsw_iff : ∀ (w : TileSite 3 4),
      (∃ q ∈ maskToSwitches34 mb, ∃ k : Fin 4,
        corner (tileSwitchToSite q) k = tileToSite w ∧
        ∃ u : TileSite 3 4, cur.testBit (idxV34 u) = true ∧
          corner (tileSwitchToSite q) (k + 2) = tileToSite u) ↔
      (∃ u : TileSite 3 4, cur.testBit (idxV34 u) = true ∧
        ∃ q ∈ maskToSwitches34 mb, ∃ k : Fin 4,
          corner (tileSwitchToSite q) k = tileToSite u ∧
          corner (tileSwitchToSite q) (k + 2) = tileToSite w) := by
    intro w
    constructor
    · rintro ⟨q, hq, k, hk1, u, hu, hk2⟩
      exact ⟨u, hu, q, hq, k + 2, hk2, by rwa [show k + 2 + 2 = k by fin_cases k <;> rfl]⟩
    · rintro ⟨u, hu, q, hq, k, hk1, hk2⟩
      exact ⟨q, hq, k + 2, hk2, u, hu, by rwa [show k + 2 + 2 = k by fin_cases k <;> rfl]⟩
  have hdiag : ∀ (w : TileSite 3 4) (n0 : ℕ),
      ((let n1 := orIf (testBitN mb 0) n0
          (((cur &&& 0x001) <<< 4) ||| ((cur &&& 0x010) >>> 4) |||
           ((cur &&& 0x002) <<< 2) ||| ((cur &&& 0x008) >>> 2))
        let n2 := orIf (testBitN mb 1) n1
          (((cur &&& 0x002) <<< 4) ||| ((cur &&& 0x020) >>> 4) |||
           ((cur &&& 0x004) <<< 2) ||| ((cur &&& 0x010) >>> 2))
        let n3 := orIf (testBitN mb 2) n2
          (((cur &&& 0x008) <<< 4) ||| ((cur &&& 0x080) >>> 4) |||
           ((cur &&& 0x010) <<< 2) ||| ((cur &&& 0x040) >>> 2))
        let n4 := orIf (testBitN mb 3) n3
          (((cur &&& 0x010) <<< 4) ||| ((cur &&& 0x100) >>> 4) |||
           ((cur &&& 0x020) <<< 2) ||| ((cur &&& 0x080) >>> 2))
        let n5 := orIf (testBitN mb 4) n4
          (((cur &&& 0x040) <<< 4) ||| ((cur &&& 0x400) >>> 4) |||
           ((cur &&& 0x080) <<< 2) ||| ((cur &&& 0x200) >>> 2))
        orIf (testBitN mb 5) n5
          (((cur &&& 0x080) <<< 4) ||| ((cur &&& 0x800) >>> 4) |||
           ((cur &&& 0x100) <<< 2) ||| ((cur &&& 0x400) >>> 2))).testBit (idxV34 w) = true) ↔
      (n0.testBit (idxV34 w) = true ∨
        ∃ q ∈ maskToSwitches34 mb, ∃ k : Fin 4,
          corner (tileSwitchToSite q) k = tileToSite w ∧
          ∃ u : TileSite 3 4, cur.testBit (idxV34 u) = true ∧
            corner (tileSwitchToSite q) (k + 2) = tileToSite u) := by
    rintro ⟨⟨wx, hwx⟩, ⟨wy, hwy⟩⟩ n0
    simp only [mem_maskToSwitches34, exists_tileSwitch34, exists_fin4, exists_tileSite34]
    interval_cases wx <;> interval_cases wy <;>
    · simp only [idxV34, idxQ34, testBit_orIf, testBitN_eq_testBit, Nat.testBit_or, Nat.testBit_and,
        Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Bool.or_eq_true, Bool.and_eq_true,
        Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul]
      simp +decide only [corner, tileSwitchToSite, tileToSite,
        and_false, and_true, or_false, false_or, false_and, true_and]
      try tauto
  rw [hdiag, hcard, hsw_iff]
  unfold tileAdj
  constructor
  · rintro ((h | ⟨u, hu, hnn⟩) | ⟨u, hu, hsw⟩)
    · exact Or.inl h
    · exact Or.inr ⟨u, hu, Or.inl hnn⟩
    · exact Or.inr ⟨u, hu, Or.inr hsw⟩
  · rintro (h | ⟨u, hu, hnn | hsw⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨u, hu, hnn⟩)
    · exact Or.inr ⟨u, hu, hsw⟩

private theorem exists_dup_split {α : Type*} : ∀ (L : List α), ¬ L.Nodup →
    ∃ a l₁ l₂ l₃, L = l₁ ++ a :: l₂ ++ a :: l₃
  | [], h => (h List.nodup_nil).elim
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    by_cases hx : x ∈ xs
    · obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem hx
      exact ⟨x, [], l₂, l₃, rfl⟩
    · have hxs : ¬ xs.Nodup := fun hnd ↦ h ⟨hx, hnd⟩
      obtain ⟨a, l₁, l₂, l₃, rfl⟩ := exists_dup_split xs hxs
      exact ⟨a, x :: l₁, l₂, l₃, rfl⟩

private def tileReachIter34Slow (ma mb : ℕ) : ℕ → ℕ → ℕ
  | 0, cur => cur
  | k + 1, cur => tileReachIter34Slow ma mb k (tileStep34 ma mb cur)

private theorem tileReachIter34Slow_fixed (ma mb cur : ℕ) (h : tileStep34 ma mb cur = cur) :
    ∀ k, tileReachIter34Slow ma mb k cur = cur
  | 0 => rfl
  | k + 1 => by simp only [tileReachIter34Slow, h]; exact tileReachIter34Slow_fixed ma mb cur h k

private theorem tileReachIter34_eq_slow (ma mb : ℕ) :
    ∀ k cur, tileReachIter34 ma mb k cur = tileReachIter34Slow ma mb k cur
  | 0, _ => rfl
  | k + 1, cur => by
    simp only [tileReachIter34, tileReachIter34Slow]
    split_ifs with h
    · have hfix := beq_iff_eq.mp h
      rw [hfix, tileReachIter34Slow_fixed ma mb cur hfix k]
    · exact tileReachIter34_eq_slow ma mb k (tileStep34 ma mb cur)

/-- `tileReach34 ma mb (idxV34 u)` equals the exact `tileConn` reachable set of `u`! -/
theorem testBit_tileReach34 (ma mb : ℕ) (u v : TileSite 3 4) :
    (tileReach34 ma mb (idxV34 u)).testBit (idxV34 v) = true ↔
      tileConn (maskToSites34 ma) (maskToSwitches34 mb) u v := by
  let R : TileSite 3 4 → TileSite 3 4 → Prop :=
    fun x y ↦ tileAdj (maskToSwitches34 mb) x y ∧ y ∈ maskToSites34 ma
  have hiter : ∀ k (cur : ℕ), (∀ w : TileSite 3 4, cur.testBit (idxV34 w) = true → w ∈ maskToSites34 ma) →
      ∀ v : TileSite 3 4,
        (tileReachIter34Slow ma mb k cur).testBit (idxV34 v) = true ↔
        ∃ l : List (TileSite 3 4), l.length ≤ k ∧
          ∃ w : TileSite 3 4, cur.testBit (idxV34 w) = true ∧
            List.IsChain R (w :: l) ∧ (w :: l).getLast (List.cons_ne_nil _ _) = v := by
    intro k
    induction k with
    | zero =>
      intro cur _ v
      simp only [tileReachIter34Slow, Nat.le_zero, List.length_eq_zero_iff]
      constructor
      · intro h; exact ⟨[], rfl, v, h, by simp, rfl⟩
      · rintro ⟨_, rfl, w, hw, -, rfl⟩; exact hw
    | succ k ih =>
      intro cur hcur v
      simp only [tileReachIter34Slow]
      have hstep_sub : ∀ w : TileSite 3 4, (tileStep34 ma mb cur).testBit (idxV34 w) = true →
          w ∈ maskToSites34 ma := fun w hw ↦ ((testBit_tileStep34 ma mb cur w).mp hw).1
      rw [ih (tileStep34 ma mb cur) hstep_sub v]
      constructor
      · rintro ⟨l, hlen, w, hw, hchain, hlast⟩
        obtain ⟨hwa, hcur_w | ⟨x, hx, hadj⟩⟩ := (testBit_tileStep34 ma mb cur w).mp hw
        · exact ⟨l, by omega, w, hcur_w, hchain, hlast⟩
        · refine ⟨w :: l, by simp; omega, x, hx, ?_, ?_⟩
          · exact List.isChain_cons_cons.mpr ⟨⟨hadj, hwa⟩, hchain⟩
          · simpa using hlast
      · rintro ⟨l, hlen, x, hx, hchain, hlast⟩
        cases l with
        | nil =>
          simp only [List.getLast_singleton] at hlast; subst hlast
          refine ⟨[], by simp, x, (testBit_tileStep34 ma mb cur x).mpr ⟨hcur x hx, Or.inl hx⟩,
            by simp, rfl⟩
        | cons w rest =>
          have ⟨hr, hchain'⟩ := List.isChain_cons_cons.mp hchain
          refine ⟨rest, by simp at hlen; omega, w,
            (testBit_tileStep34 ma mb cur w).mpr ⟨hr.2, Or.inr ⟨x, hx, hr.1⟩⟩,
            hchain', by simpa using hlast⟩
  unfold tileReach34
  rw [testBitN_eq_testBit]
  by_cases hu : ma.testBit (idxV34 u) = true
  · simp only [hu, ↓reduceIte]
    have hcur : ∀ w : TileSite 3 4, (1 <<< idxV34 u).testBit (idxV34 w) = true → w ∈ maskToSites34 ma := by
      intro w hw
      rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at hw
      rw [← idxV34_inj hw, mem_maskToSites34]; exact hu
    rw [tileReachIter34_eq_slow, hiter 11 (1 <<< idxV34 u) hcur v]
    constructor
    · rintro ⟨l, -, w, hw, hchain, hlast⟩
      rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at hw
      have hwu : w = u := idxV34_inj hw.symm
      subst w
      have hpath : Relation.ReflTransGen R u v := by
        clear hcur hiter hu hw
        induction l generalizing u with
        | nil => simp at hlast; subst hlast; exact .refl
        | cons y ys ih_l =>
          have ⟨huy, hch⟩ := List.isChain_cons_cons.mp hchain
          exact Relation.ReflTransGen.head huy (ih_l y hch (by simpa using hlast))
      have hv : v ∈ maskToSites34 ma := by
        cases hpath with
        | refl => exact (mem_maskToSites34 ma u).mpr hu
        | tail _ hs => exact hs.2
      exact ⟨(mem_maskToSites34 ma u).mpr hu, hv, hpath⟩
    · rintro ⟨-, -, hpath⟩
      have hex_list : ∃ l : List (TileSite 3 4),
          List.IsChain R (u :: l) ∧ (u :: l).getLast (List.cons_ne_nil _ _) = v := by
        induction hpath with
        | refl => exact ⟨[], by simp, rfl⟩
        | @tail x y _ hxy ih_p =>
          obtain ⟨l, hch, hlast⟩ := ih_p
          refine ⟨l ++ [y], ?_, by simp⟩
          rw [← List.cons_append]
          exact List.isChain_append.mpr ⟨hch, by simp, fun z hz w hw ↦ by
            have hzx : z = x := by
              rw [Option.mem_def, List.getLast?_eq_some_getLast (List.cons_ne_nil u l),
                Option.some.injEq] at hz
              exact hz.symm.trans hlast
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hw
            rw [hzx, ← hw]; exact hxy⟩
      classical
      let P_len : ℕ → Prop := fun k ↦ ∃ l : List (TileSite 3 4), l.length = k ∧
        List.IsChain R (u :: l) ∧ (u :: l).getLast (List.cons_ne_nil _ _) = v
      have hex_k : ∃ k, P_len k := let ⟨l, h1, h2⟩ := hex_list; ⟨l.length, l, rfl, h1, h2⟩
      let kmin := Nat.find hex_k
      obtain ⟨l, hlen, hch, hlast⟩ := Nat.find_spec hex_k
      have hnodup : (u :: l).Nodup := by
        by_contra hdup
        obtain ⟨a, l₁, l₂, l₃, heq⟩ := exists_dup_split (u :: l) hdup
        have hshort : (l₁ ++ a :: l₃).length < (u :: l).length := by
          rw [heq]; simp
        have hne_short : l₁ ++ a :: l₃ ≠ [] := by simp
        cases hsp : l₁ ++ a :: l₃ with
        | nil => exact hne_short hsp
        | cons u' l' =>
          have hu' : u' = u := by
            cases l₁ with
            | nil =>
              simp only [List.nil_append, List.cons_append, List.cons.injEq] at hsp heq
              rw [← hsp.1, ← heq.1]
            | cons x xs =>
              simp only [List.cons_append, List.cons.injEq] at hsp heq
              rw [← hsp.1, ← heq.1]
          subst u'
          have hch' : List.IsChain R (u :: l') := by
            rw [← hsp]
            rw [heq] at hch
            have hch_split : List.IsChain R ((l₁ ++ a :: l₂) ++ a :: l₃) := by
              simpa [List.append_assoc] using hch
            have h1 : List.IsChain R (l₁ ++ a :: l₂) := (List.isChain_append.mp hch_split).1
            have h2 : List.IsChain R (a :: l₃) := (List.isChain_append.mp hch_split).2.1
            have h1' : List.IsChain R (l₁ ++ [a]) := by
              have := List.isChain_append.mp h1
              exact List.isChain_append.mpr ⟨this.1, by simp, fun z hz w hw ↦ by
                simp at hw; subst hw; exact this.2.2 z hz a (by simp)⟩
            exact List.isChain_append.mpr ⟨(List.isChain_append.mp h1').1, h2, fun z hz w hw ↦ by
              simp at hw; subst hw; exact (List.isChain_append.mp h1').2.2 z hz a (by simp)⟩
          have hlast' : (u :: l').getLast (List.cons_ne_nil _ _) = v := by
            rw [← hlast]
            have h1 : (u :: l').getLast (List.cons_ne_nil _ _) = (a :: l₃).getLast (List.cons_ne_nil _ _) := by
              simp only [← hsp, List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
            have heq' : u :: l = (l₁ ++ a :: l₂) ++ a :: l₃ := by simpa [List.append_assoc] using heq
            have h2 : (u :: l).getLast (List.cons_ne_nil _ _) = (a :: l₃).getLast (List.cons_ne_nil _ _) := by
              simp only [heq', List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
            rw [h1, h2]
          have hlt : l'.length < kmin := by
            dsimp only [kmin]; rw [← hlen]; rw [hsp] at hshort; simp only [List.length_cons] at hshort; omega
          exact Nat.find_min hex_k hlt ⟨l', rfl, hch', hlast'⟩
      have hlen11 : l.length ≤ 11 := by
        have hcard := hnodup.length_le_card
        have h12 : Fintype.card (TileSite 3 4) = 12 := by decide
        rw [h12, List.length_cons] at hcard; omega
      refine ⟨l, hlen11, u, ?_, hch, hlast⟩
      rw [Nat.one_shiftLeft, Nat.testBit_two_pow]; simp
  · simp only [hu, Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, false_iff]
    rintro ⟨hu', -, -⟩
    rw [mem_maskToSites34] at hu'
    exact hu hu'

/-- Soundness of `bdrySig34` bitwise inclusion: `(sig1 &&& sig2) == sig1` implies `tileConnLe`. -/
theorem tileConnLe_of_sigLe {ma1 mb1 ma2 mb2 : ℕ}
    (h : ((bdrySig34 ma1 mb1 &&& bdrySig34 ma2 mb2) == bdrySig34 ma1 mb1) = true) :
    tileConnLe 3 4 (maskToSites34 ma1) (maskToSwitches34 mb1)
      (maskToSites34 ma2) (maskToSwitches34 mb2) := by
  rw [beq_iff_eq] at h
  have hbit : ∀ k, (bdrySig34 ma1 mb1).testBit k = true → (bdrySig34 ma2 mb2).testBit k = true := by
    intro k hk
    have := congrArg (fun x ↦ x.testBit k) h
    rw [Nat.testBit_and, hk, Bool.true_and] at this
    exact this
  intro u v hu hv hconn
  rw [← testBit_tileReach34] at hconn ⊢
  have hslot : ∀ (w : TileSite 3 4), isTileBdry w →
      ∃ slot : ℕ, slot < 10 ∧
        ∀ (ma mb : ℕ) (z : TileSite 3 4), isTileBdry z →
          (bdrySig34 ma mb).testBit (12 * slot + idxV34 z) = (tileReach34 ma mb (idxV34 w)).testBit (idxV34 z) := by
    intro ⟨⟨wx, hwx⟩, ⟨wy, hwy⟩⟩ hwb
    have hlt_reach : ∀ ma mb u0, (tileReach34 ma mb u0 &&& 0xF6F) < 2 ^ 12 := by
      intro ma mb u0
      have : 0xF6F < 2 ^ 12 := by decide
      exact lt_of_le_of_lt Nat.and_le_right this
    have hslot_test : ∀ (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℕ),
        x0 < 2^12 → x1 < 2^12 → x2 < 2^12 → x3 < 2^12 → x4 < 2^12 →
        x5 < 2^12 → x6 < 2^12 → x7 < 2^12 → x8 < 2^12 → x9 < 2^12 →
        ∀ (s j : ℕ), j < 12 →
          (x0 ||| (x1 <<< 12) ||| (x2 <<< 24) ||| (x3 <<< 36) ||| (x4 <<< 48) |||
           (x5 <<< 60) ||| (x6 <<< 72) ||| (x7 <<< 84) ||| (x8 <<< 96) ||| (x9 <<< 108)).testBit (12 * s + j) =
          match s with
          | 0 => x0.testBit j | 1 => x1.testBit j | 2 => x2.testBit j | 3 => x3.testBit j
          | 4 => x4.testBit j | 5 => x5.testBit j | 6 => x6.testBit j | 7 => x7.testBit j
          | 8 => x8.testBit j | 9 => x9.testBit j | _ => false := by
      intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 s j hj
      have hge : ∀ x k, x < 2 ^ 12 → 12 ≤ k → x.testBit k = false := fun x k hx hk ↦
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hk))
      rcases s with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | s'
      all_goals (
        simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.reduceMul, Nat.zero_add]
        repeat first
          | rw [decide_eq_false (by omega)]
          | rw [decide_eq_true (by omega)]
          | rw [hge _ _ (by assumption) (by omega)]
        simp)
    have hbdry_bit : ∀ z : TileSite 3 4, isTileBdry z → (0xF6F : ℕ).testBit (idxV34 z) = true := by
      rintro ⟨⟨zx, hzx⟩, ⟨zy, hzy⟩⟩ hzb
      interval_cases zx <;> interval_cases zy <;> simp [isTileBdry, idxV34] at hzb ⊢ <;> decide
    have hmain : ∀ s, s < 10 →
        ∀ u0, (match s with
          | 0 => u0 = 0 | 1 => u0 = 1 | 2 => u0 = 2 | 3 => u0 = 3 | 4 => u0 = 5
          | 5 => u0 = 6 | 6 => u0 = 8 | 7 => u0 = 9 | 8 => u0 = 10 | 9 => u0 = 11 | _ => False) →
        ∀ ma mb (z : TileSite 3 4), isTileBdry z →
          (bdrySig34 ma mb).testBit (12 * s + idxV34 z) = (tileReach34 ma mb u0).testBit (idxV34 z) := by
      intro s hs u0 hu0 ma mb z hz
      unfold bdrySig34
      rw [hslot_test _ _ _ _ _ _ _ _ _ _ (hlt_reach _ _ _) (hlt_reach _ _ _) (hlt_reach _ _ _)
        (hlt_reach _ _ _) (hlt_reach _ _ _) (hlt_reach _ _ _) (hlt_reach _ _ _) (hlt_reach _ _ _)
        (hlt_reach _ _ _) (hlt_reach _ _ _) s (idxV34 z) (idxV34_lt z)]
      interval_cases s <;> subst hu0 <;> simp [Nat.testBit_and, hbdry_bit z hz]
    interval_cases wx <;> interval_cases wy <;> simp [isTileBdry] at hwb
    · exact ⟨0, by omega, hmain 0 (by omega) 0 rfl⟩
    · exact ⟨3, by omega, hmain 3 (by omega) 3 rfl⟩
    · exact ⟨5, by omega, hmain 5 (by omega) 6 rfl⟩
    · exact ⟨7, by omega, hmain 7 (by omega) 9 rfl⟩
    · exact ⟨1, by omega, hmain 1 (by omega) 1 rfl⟩
    · exact ⟨8, by omega, hmain 8 (by omega) 10 rfl⟩
    · exact ⟨2, by omega, hmain 2 (by omega) 2 rfl⟩
    · exact ⟨4, by omega, hmain 4 (by omega) 5 rfl⟩
    · exact ⟨6, by omega, hmain 6 (by omega) 8 rfl⟩
    · exact ⟨9, by omega, hmain 9 (by omega) 11 rfl⟩
  obtain ⟨slot, -, hslot_eq⟩ := hslot u hu
  rw [← hslot_eq ma2 mb2 v hv]
  exact hbit (12 * slot + idxV34 v) (by rw [hslot_eq ma1 mb1 v hv]; exact hconn)

theorem gTile_le_of_sigLe {n : ℕ} [NeZero n] (hn : 6 ≤ n)
    {p s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {sym ma1 mb1 ma2 mb2 : ℕ}
    (h : ((bdrySig34 (symA34 sym ma1) (symB34 sym mb1) &&& bdrySig34 ma2 mb2) ==
          bdrySig34 (symA34 sym ma1) (symB34 sym mb1)) = true) :
    gTile n 3 4 p s (maskToSites34 ma1) (maskToSwitches34 mb1) ≤
      gTile n 3 4 p s (maskToSites34 ma2) (maskToSwitches34 mb2) := by
  rw [← gTile_sym34 p s sym ma1 mb1]
  exact gTile_mono_of_tileConnLe (by omega) hp0 hp1 hs0 hs1 (tileConnLe_of_sigLe h)

theorem gTile_eq_of_sig_eq {n : ℕ} [NeZero n] (hn : 6 ≤ n)
    {p s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {sym ma1 mb1 ma2 mb2 : ℕ}
    (h : (bdrySig34 (symA34 sym ma1) (symB34 sym mb1) == bdrySig34 ma2 mb2) = true) :
    gTile n 3 4 p s (maskToSites34 ma1) (maskToSwitches34 mb1) =
      gTile n 3 4 p s (maskToSites34 ma2) (maskToSwitches34 mb2) := by
  rw [beq_iff_eq] at h
  rw [← gTile_sym34 p s sym ma1 mb1]
  apply le_antisymm
  · exact gTile_mono_of_tileConnLe (by omega) hp0 hp1 hs0 hs1
      (tileConnLe_of_sigLe (by rw [h, Nat.and_self, beq_self_eq_true]))
  · exact gTile_mono_of_tileConnLe (by omega) hp0 hp1 hs0 hs1
      (tileConnLe_of_sigLe (by rw [← h, Nat.and_self, beq_self_eq_true]))

end SquareSite.Upper.DiffSub
