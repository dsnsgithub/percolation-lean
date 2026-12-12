import SquareSite.Upper.Tile4x5Basis
import SquareSite.Upper.Tile4x5Benes

/-!
# 4×5 Geometric Reduction & Bit-Sliced `2048 × 32` Matrix Transpose

1. **Exact Conservation & Bottom Shift**: `∑ τ, tileDWeightSite = 0`, `∑ τ, tileDWeightSq = 0`,
   and shifting `g` to `g' τ := g τ - g botCfg` leaves the tile sum unchanged while setting
   `orbitVal 4 5 g' 0 = 0`.
2. **4×5 `D₂` Bitmask Reduction**: proves `activeMask4x5`, `flipX4x5`, `flipY4x5`, `isCanon4x5`,
   and `mult4x5` match the formal `TileSite 4 5` / `TileSq 4 5` definitions, and reduces the full
   `2^20` site sum to the `D₂`-canonical site masks weighted by `mult4x5 sm ∈ {1, 2, 4}`.
3. **Bit-Sliced `2048 × 32` Matrix Transpose**: 15-swap GMP bit-permutation `transpose2048x32`
   proving `(transpose2048x32 x).testBit (2048 * b + k) = x.testBit (32 * k + b)`.
-/

namespace SquareSite.Upper.Tile4x5Geom

open scoped BigOperators
open SquareSite.Upper.TorusRusso
open SquareSite.Upper.TileCertEngine
open SquareSite.Upper.TileVerifier
open SquareSite.Upper.TilePartition
open SquareSite.Upper.TilePartitionSound
open SquareSite.Upper.TileMaster
open SquareSite.Upper.TileCertBridge
open SquareSite.Upper.Tile4x5Engine
open SquareSite.Upper.Tile4x5Basis
open SquareSite.Upper.Tile4x5Benes

/-! ### Part 1: Exact Conservation & Bottom-Orbit Zero Shift -/

section Conservation

def toggleSite {Lx Ly : ℕ} (i : TileSite Lx Ly) (τ : TileCfg Lx Ly) : TileCfg Lx Ly :=
  (fun u ↦ if u = i then !τ.1 u else τ.1 u, τ.2)

theorem toggleSite_invol {Lx Ly : ℕ} (i : TileSite Lx Ly) :
    Function.Involutive (toggleSite (Lx := Lx) (Ly := Ly) i) := by
  intro τ; ext u
  · unfold toggleSite; by_cases h : u = i <;> simp [h]
  · rfl

theorem tileDWeightSite_toggleSite {Lx Ly : ℕ} (p s : ℝ) (i : TileSite Lx Ly) (τ : TileCfg Lx Ly) :
    tileDWeightSite Lx Ly p s i (toggleSite i τ) = -tileDWeightSite Lx Ly p s i τ := by
  unfold tileDWeightSite toggleSite
  dsimp only
  have hprod : ∏ u ∈ Finset.univ.erase i, (if (if u = i then !τ.1 u else τ.1 u) = true then p else 1 - p) =
      ∏ u ∈ Finset.univ.erase i, (if τ.1 u = true then p else 1 - p) := by
    apply Finset.prod_congr rfl
    intro u hu
    have hne : u ≠ i := Finset.ne_of_mem_erase hu
    simp [hne]
  rw [hprod]
  simp only [↓reduceIte]
  cases τ.1 i <;> simp

theorem sum_tileDWeightSite_eq_zero {Lx Ly : ℕ} (p s : ℝ) (i : TileSite Lx Ly) :
    ∑ τ : TileCfg Lx Ly, tileDWeightSite Lx Ly p s i τ = 0 := by
  have hbij := Function.Involutive.bijective (toggleSite_invol (Lx := Lx) (Ly := Ly) i)
  have h1 : ∑ τ : TileCfg Lx Ly, tileDWeightSite Lx Ly p s i (toggleSite i τ) =
      ∑ τ : TileCfg Lx Ly, tileDWeightSite Lx Ly p s i τ :=
    Fintype.sum_bijective (toggleSite i) hbij _ _ (fun _ ↦ rfl)
  simp_rw [tileDWeightSite_toggleSite, Finset.sum_neg_distrib] at h1
  linarith

def toggleSq {Lx Ly : ℕ} (j : TileSq Lx Ly) (τ : TileCfg Lx Ly) : TileCfg Lx Ly :=
  (τ.1, fun q ↦ if q = j then !τ.2 q else τ.2 q)

theorem toggleSq_invol {Lx Ly : ℕ} (j : TileSq Lx Ly) :
    Function.Involutive (toggleSq (Lx := Lx) (Ly := Ly) j) := by
  intro τ; ext u
  · rfl
  · unfold toggleSq; by_cases h : u = j <;> simp [h]

theorem tileDWeightSq_toggleSq {Lx Ly : ℕ} (p s : ℝ) (j : TileSq Lx Ly) (τ : TileCfg Lx Ly) :
    tileDWeightSq Lx Ly p s j (toggleSq j τ) = -tileDWeightSq Lx Ly p s j τ := by
  unfold tileDWeightSq toggleSq
  dsimp only
  have hprod : ∏ q ∈ Finset.univ.erase j, (if (if q = j then !τ.2 q else τ.2 q) = true then s else 1 - s) =
      ∏ q ∈ Finset.univ.erase j, (if τ.2 q = true then s else 1 - s) := by
    apply Finset.prod_congr rfl
    intro q hq
    have hne : q ≠ j := Finset.ne_of_mem_erase hq
    simp [hne]
  rw [hprod]
  simp only [↓reduceIte]
  cases τ.2 j <;> simp

theorem sum_tileDWeightSq_eq_zero {Lx Ly : ℕ} (p s : ℝ) (j : TileSq Lx Ly) :
    ∑ τ : TileCfg Lx Ly, tileDWeightSq Lx Ly p s j τ = 0 := by
  have hbij := Function.Involutive.bijective (toggleSq_invol (Lx := Lx) (Ly := Ly) j)
  have h1 : ∑ τ : TileCfg Lx Ly, tileDWeightSq Lx Ly p s j (toggleSq j τ) =
      ∑ τ : TileCfg Lx Ly, tileDWeightSq Lx Ly p s j τ :=
    Fintype.sum_bijective (toggleSq j) hbij _ _ (fun _ ↦ rfl)
  simp_rw [tileDWeightSq_toggleSq, Finset.sum_neg_distrib] at h1
  linarith

def botCfg (Lx Ly : ℕ) : TileCfg Lx Ly := (fun _ ↦ false, fun _ ↦ false)

theorem partLe_botCfg {Lx Ly : ℕ} (τ : TileCfg Lx Ly) : PartLe (botCfg Lx Ly) τ := by
  intro u v _ _ hr
  have h := hr.1
  simp [botCfg] at h

theorem orbitVal_zero_eq_zero {Lx Ly : ℕ} (hB : (bdyList Lx Ly).length < 16)
    {g : TileCfg Lx Ly → ℝ}
    (hg0 : ∀ τ, 0 ≤ g τ) (hg_mono : ∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂)
    (hgX : ∀ τ, g (tileFlipX τ) = g τ) (hgY : ∀ τ, g (tileFlipY τ) = g τ)
    (hgbot : g (botCfg Lx Ly) = 0) :
    orbitVal Lx Ly g 0 = 0 := by
  apply le_antisymm _ (orbitVal_nonneg hg0 0)
  unfold orbitVal
  by_cases hne : ({ x : ℝ | ∃ (sm : Fin (2 ^ (Lx * Ly))) (qm : Fin (2 ^ ((Lx - 1) * (Ly - 1)))) (f : Fin 4),
      CodeLeFlip Lx Ly f (partCode Lx Ly sm.val qm.val) 0 ∧
      x = g (cfgOfMasks Lx Ly sm.val qm.val) }).Nonempty
  · apply csSup_le hne
    rintro x ⟨sm, qm, f, hle, rfl⟩
    have hple : PartLe (d2TileFlip f (cfgOfMasks Lx Ly sm.val qm.val)) (botCfg Lx Ly) := by
      intro u v hu _ hr
      obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem (mem_bdyList_iff.mpr hu)
      obtain ⟨hb', hbb'⟩ := bdyList_flipPerm f b hb
      have hopen : (cfgOfMasks Lx Ly sm.val qm.val).1 ((bdyList Lx Ly)[(flipPerm Lx Ly f).getD b 0]'hb') = true := by
        have h1 := hr.1
        rw [hbb']
        fin_cases f <;> try (simpa [d2TileFlip, d2SiteFlip, tileFlipX, tileFlipY] using h1)
        have hcomm : ∀ v : TileSite Lx Ly, siteFlipY (siteFlipX v) = siteFlipX (siteFlipY v) := fun ⟨_, _⟩ ↦ rfl
        simpa [d2TileFlip, d2SiteFlip, tileFlipX, tileFlipY, hcomm] using h1
      have hne0 : nibble (partCode Lx Ly sm.val qm.val) ((flipPerm Lx Ly f).getD b 0) ≠ 0 := by
        intro h0
        have := (nibble_partCode hB _ hb').1.mp h0
        rw [hopen] at this; contradiction
      have h0 := hle.1 b hb hne0
      simp [nibble] at h0
    have h1 := hg_mono _ _ hple
    have h2 : g (d2TileFlip f (cfgOfMasks Lx Ly sm.val qm.val)) = g (cfgOfMasks Lx Ly sm.val qm.val) := by
      fin_cases f <;> simp [d2TileFlip, hgX, hgY]
    linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

theorem tile_sum_shift_bot {Lx Ly : ℕ} (p s p' s' : ℝ)
    (u : TileSite Lx Ly → ℝ) (w : TileSq Lx Ly → ℝ) (g : TileCfg Lx Ly → ℝ) :
    ∑ τ : TileCfg Lx Ly, g τ *
      (p' * (∑ i : TileSite Lx Ly, u i * tileDWeightSite Lx Ly p s i τ) +
       s' * (∑ j : TileSq Lx Ly, w j * tileDWeightSq Lx Ly p s j τ)) =
    ∑ τ : TileCfg Lx Ly, (g τ - g (botCfg Lx Ly)) *
      (p' * (∑ i : TileSite Lx Ly, u i * tileDWeightSite Lx Ly p s i τ) +
       s' * (∑ j : TileSq Lx Ly, w j * tileDWeightSq Lx Ly p s j τ)) := by
  set D : TileCfg Lx Ly → ℝ := fun τ ↦
    p' * (∑ i : TileSite Lx Ly, u i * tileDWeightSite Lx Ly p s i τ) +
    s' * (∑ j : TileSq Lx Ly, w j * tileDWeightSq Lx Ly p s j τ)
  have hD0 : ∑ τ : TileCfg Lx Ly, D τ = 0 := by
    simp only [D, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ τ : TileCfg Lx Ly, ∑ i : TileSite Lx Ly, u i * tileDWeightSite Lx Ly p s i τ = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro i _
      rw [← Finset.mul_sum, sum_tileDWeightSite_eq_zero, mul_zero]
    have h2 : ∑ τ : TileCfg Lx Ly, ∑ j : TileSq Lx Ly, w j * tileDWeightSq Lx Ly p s j τ = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro j _
      rw [← Finset.mul_sum, sum_tileDWeightSq_eq_zero, mul_zero]
    rw [h1, h2]; ring
  have hsplit : ∑ τ : TileCfg Lx Ly, (g τ - g (botCfg Lx Ly)) * D τ =
      (∑ τ : TileCfg Lx Ly, g τ * D τ) - g (botCfg Lx Ly) * (∑ τ : TileCfg Lx Ly, D τ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro τ _; ring
  rw [hsplit, hD0, mul_zero, sub_zero]

end Conservation

/-! ### Part 2: 4×5 Bitmask `activeMask4x5`, `D₂` Flips & Exact Reduction -/

section Bitmask4x5

private theorem testBit_lt_of_lt_two_pow {n k : ℕ} (h : n < 2 ^ k) : n.testBit k = false :=
  Nat.testBit_lt_two_pow h

private theorem testBit_ge_of_lt_two_pow {n m k : ℕ} (hn : n < 2 ^ m) (hm : m ≤ k) :
    n.testBit k = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) hm))

/-- 12-bit active square mask of a 20-bit 4×5 site mask `sm`. -/
def activeMask4x5 (sm : ℕ) : ℕ :=
  let r0 := sm &&& 0xF
  let r1 := (sm >>> 4) &&& 0xF
  let r2 := (sm >>> 8) &&& 0xF
  let r3 := (sm >>> 12) &&& 0xF
  let r4 := (sm >>> 16) &&& 0xF
  let sqRow (a b : ℕ) : ℕ :=
    let na := 0xF ^^^ a
    let nb := 0xF ^^^ b
    let p0 := a &&& (b >>> 1) &&& (na >>> 1) &&& nb
    let p1 := (a >>> 1) &&& b &&& na &&& (nb >>> 1)
    (p0 ||| p1) &&& 0x7
  (sqRow r0 r1) ||| ((sqRow r1 r2) <<< 3) ||| ((sqRow r2 r3) <<< 6) ||| ((sqRow r3 r4) <<< 9)

private theorem testBit_15 (k : ℕ) : Nat.testBit 15 k = decide (k < 4) := by
  have : (15 : ℕ) = 2 ^ 4 - 1 := rfl
  rw [this, Nat.testBit_two_pow_sub_one]

private theorem testBit_7 (k : ℕ) : Nat.testBit 7 k = decide (k < 3) := by
  have : (7 : ℕ) = 2 ^ 3 - 1 := rfl
  rw [this, Nat.testBit_two_pow_sub_one]

private theorem testBit_1 (k : ℕ) : Nat.testBit 1 k = decide (k = 0) := by
  cases k with | zero => rfl | succ k => simp [Nat.testBit_succ]

private theorem testBit_2 (k : ℕ) : Nat.testBit 2 k = decide (k = 1) := by
  have : (2 : ℕ) = 2 ^ 1 := rfl
  rw [this, Nat.testBit_two_pow]; by_cases h : k = 1 <;> simp [h, eq_comm]

private theorem testBit_4 (k : ℕ) : Nat.testBit 4 k = decide (k = 2) := by
  have : (4 : ℕ) = 2 ^ 2 := rfl
  rw [this, Nat.testBit_two_pow]; by_cases h : k = 2 <;> simp [h, eq_comm]

private theorem testBit_8 (k : ℕ) : Nat.testBit 8 k = decide (k = 3) := by
  have : (8 : ℕ) = 2 ^ 3 := rfl
  rw [this, Nat.testBit_two_pow]; by_cases h : k = 3 <;> simp [h, eq_comm]

private theorem testBit_sm_zero (sm : ℕ) : decide (sm % 2 = 1) = sm.testBit 0 := by
  rw [Nat.testBit_zero]

private theorem testBit_sm_shift_zero (sm s : ℕ) : decide ((sm >>> s) % 2 = 0) = !sm.testBit s := by
  have h1 : (sm >>> s).testBit 0 = sm.testBit s := by rw [Nat.testBit_shiftRight, Nat.add_zero]
  rw [← h1, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one (sm >>> s) with h | h <;> simp [h]

theorem testBit_activeMask4x5 (sm : ℕ) (q : TileSq 4 5) :
    (activeMask4x5 sm).testBit (sqIdx q) = isActiveSq (siteOfMask 4 5 sm) q := by
  have h4 : ∀ (a b c d : Bool),
      (a && d && !b && !c || b && c && !a && !d) =
      (a && d && !b && !c || !a && !d && b && c) := by decide
  rcases q with ⟨x, y⟩
  fin_cases x <;> fin_cases y <;>
    simp only [activeMask4x5, isActiveSq, siteOfMask, siteIdx, sqIdx,
      Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      testBit_15, testBit_7] <;>
    simp only [ge_iff_le, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceLT, Nat.reduceLeDiff,
      decide_true, decide_false, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false,
      Bool.false_or, Bool.or_false, Bool.true_xor, Bool.xor_true, Bool.not_true, Bool.not_false,
      testBit_sm_zero, testBit_sm_shift_zero] <;>
    exact h4 _ _ _ _

/-- Horizontal flip of a 4-bit row. -/
def flipRow4 (r : ℕ) : ℕ :=
  ((r &&& 1) <<< 3) ||| ((r &&& 2) <<< 1) ||| ((r &&& 4) >>> 1) ||| ((r &&& 8) >>> 3)

/-- Horizontal flip of a 20-bit 4×5 site mask (`siteFlipX`). -/
def flipX4x5 (sm : ℕ) : ℕ :=
  flipRow4 (sm &&& 0xF) |||
  (flipRow4 ((sm >>> 4) &&& 0xF) <<< 4) |||
  (flipRow4 ((sm >>> 8) &&& 0xF) <<< 8) |||
  (flipRow4 ((sm >>> 12) &&& 0xF) <<< 12) |||
  (flipRow4 ((sm >>> 16) &&& 0xF) <<< 16)

/-- Vertical flip of a 20-bit 4×5 site mask (`siteFlipY`). -/
def flipY4x5 (sm : ℕ) : ℕ :=
  ((sm &&& 0xF) <<< 16) |||
  (((sm >>> 4) &&& 0xF) <<< 12) |||
  (((sm >>> 8) &&& 0xF) <<< 8) |||
  (((sm >>> 12) &&& 0xF) <<< 4) |||
  ((sm >>> 16) &&& 0xF)

private theorem testBit_and_one (a k : ℕ) : (a &&& 1).testBit k = (decide (k = 0) && a.testBit 0) := by
  rw [Nat.testBit_and, testBit_1]; cases k <;> simp

theorem testBit_flipX4x5 (sm : ℕ) (v : TileSite 4 5) :
    (flipX4x5 sm).testBit (siteIdx v) = sm.testBit (siteIdx (siteFlipX v)) := by
  rcases v with ⟨x, y⟩
  fin_cases x <;> fin_cases y <;>
    simp only [flipX4x5, flipRow4, siteIdx, siteFlipX,
      Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      testBit_15, testBit_1, testBit_2, testBit_4, testBit_8] <;>
    simp

theorem testBit_flipY4x5 (sm : ℕ) (v : TileSite 4 5) :
    (flipY4x5 sm).testBit (siteIdx v) = sm.testBit (siteIdx (siteFlipY v)) := by
  rcases v with ⟨x, y⟩
  fin_cases x <;> fin_cases y <;>
    simp only [flipY4x5, siteIdx, siteFlipY,
      Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      testBit_15] <;>
    simp

theorem flipX4x5_lt (sm : ℕ) : flipX4x5 sm < 2 ^ 20 := by
  unfold flipX4x5 flipRow4
  have hrow : ∀ r, r < 16 →
      (((r &&& 1) <<< 3) ||| ((r &&& 2) <<< 1) ||| ((r &&& 4) >>> 1) ||| ((r &&& 8) >>> 3)) < 16 := by
    intro r hr; interval_cases r <;> decide
  have hb : ∀ x, x &&& 0xF < 16 := fun x ↦ by
    have : x &&& 0xF ≤ 0xF := Nat.and_le_right
    omega
  have hsh : ∀ a s, a < 16 → a <<< s < 2 ^ (s + 4) := fun a s ha ↦ by
    rw [Nat.shiftLeft_eq, pow_add, show 2 ^ 4 = 16 from rfl, Nat.mul_comm (2 ^ s)]
    exact Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos s)
  refine Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow ?_ ?_) ?_) ?_) ?_
  · exact lt_of_lt_of_le (hrow _ (hb sm)) (by norm_num)
  · exact lt_of_lt_of_le (hsh _ 4 (hrow _ (hb (sm >>> 4)))) (by norm_num)
  · exact lt_of_lt_of_le (hsh _ 8 (hrow _ (hb (sm >>> 8)))) (by norm_num)
  · exact lt_of_lt_of_le (hsh _ 12 (hrow _ (hb (sm >>> 12)))) (by norm_num)
  · exact lt_of_lt_of_le (hsh _ 16 (hrow _ (hb (sm >>> 16)))) (by norm_num)

theorem flipY4x5_lt (sm : ℕ) : flipY4x5 sm < 2 ^ 20 := by
  unfold flipY4x5
  have hb : ∀ x, x &&& 0xF < 16 := fun x ↦ by
    have : x &&& 0xF ≤ 0xF := Nat.and_le_right
    omega
  have hsh : ∀ a s, a < 16 → a <<< s < 2 ^ (s + 4) := fun a s ha ↦ by
    rw [Nat.shiftLeft_eq, pow_add, show 2 ^ 4 = 16 from rfl, Nat.mul_comm (2 ^ s)]
    exact Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos s)
  refine Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow ?_ ?_) ?_) ?_) ?_
  · exact lt_of_lt_of_le (hsh _ 16 (hb sm)) (by norm_num)
  · exact lt_of_lt_of_le (hsh _ 12 (hb (sm >>> 4))) (by norm_num)
  · exact lt_of_lt_of_le (hsh _ 8 (hb (sm >>> 8))) (by norm_num)
  · exact lt_of_lt_of_le (hsh _ 4 (hb (sm >>> 12))) (by norm_num)
  · exact lt_of_lt_of_le (hb (sm >>> 16)) (by norm_num)

theorem flipX4x5_invol {sm : ℕ} (hsm : sm < 2 ^ 20) : flipX4x5 (flipX4x5 sm) = sm := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 20
  · let v : TileSite 4 5 := (⟨k % 4, Nat.mod_lt _ (by norm_num)⟩, ⟨k / 4, by omega⟩)
    have hv : siteIdx v = k := by simp [siteIdx, v]; omega
    rw [← hv, testBit_flipX4x5, testBit_flipX4x5, siteFlipX_invol]
  · rw [testBit_ge_of_lt_two_pow (flipX4x5_lt _) (by omega),
        testBit_ge_of_lt_two_pow hsm (by omega)]

theorem flipY4x5_invol {sm : ℕ} (hsm : sm < 2 ^ 20) : flipY4x5 (flipY4x5 sm) = sm := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 20
  · let v : TileSite 4 5 := (⟨k % 4, Nat.mod_lt _ (by norm_num)⟩, ⟨k / 4, by omega⟩)
    have hv : siteIdx v = k := by simp [siteIdx, v]; omega
    rw [← hv, testBit_flipY4x5, testBit_flipY4x5, siteFlipY_invol]
  · rw [testBit_ge_of_lt_two_pow (flipY4x5_lt _) (by omega),
        testBit_ge_of_lt_two_pow hsm (by omega)]

theorem flipX4x5_comm_Y (sm : ℕ) : flipX4x5 (flipY4x5 sm) = flipY4x5 (flipX4x5 sm) := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 20
  · let v : TileSite 4 5 := (⟨k % 4, Nat.mod_lt _ (by norm_num)⟩, ⟨k / 4, by omega⟩)
    have hv : siteIdx v = k := by simp [siteIdx, v]; omega
    rw [← hv, testBit_flipX4x5, testBit_flipY4x5, testBit_flipY4x5, testBit_flipX4x5]
    congr 2
  · rw [testBit_ge_of_lt_two_pow (flipX4x5_lt _) (by omega),
        testBit_ge_of_lt_two_pow (flipY4x5_lt _) (by omega)]

def isCanon4x5 (sm : ℕ) : Bool :=
  decide (sm ≤ flipX4x5 sm) && decide (sm ≤ flipY4x5 sm) && decide (sm ≤ flipX4x5 (flipY4x5 sm))

def mult4x5 (sm : ℕ) : ℕ :=
  let fx := flipX4x5 sm
  let fy := flipY4x5 sm
  let fxy := flipX4x5 fy
  if fx == sm && fy == sm then 1
  else if fx == sm || fy == sm || fxy == sm then 2
  else 4

theorem sum_siteMask_D2_reduced (F : Fin (2 ^ 20) → ℝ)
    (hFX : ∀ sm : Fin (2 ^ 20), F ⟨flipX4x5 sm.val, flipX4x5_lt sm.val⟩ = F sm)
    (hFY : ∀ sm : Fin (2 ^ 20), F ⟨flipY4x5 sm.val, flipY4x5_lt sm.val⟩ = F sm) :
    ∑ sm : Fin (2 ^ 20), F sm =
    ∑ sm : Fin (2 ^ 20), if isCanon4x5 sm.val then (mult4x5 sm.val : ℝ) * F sm else 0 := by
  let fX : Fin (2 ^ 20) → Fin (2 ^ 20) := fun s ↦ ⟨flipX4x5 s.val, flipX4x5_lt s.val⟩
  let fY : Fin (2 ^ 20) → Fin (2 ^ 20) := fun s ↦ ⟨flipY4x5 s.val, flipY4x5_lt s.val⟩
  have hfX_inv : ∀ s, fX (fX s) = s := fun s ↦ Fin.ext (flipX4x5_invol s.isLt)
  have hfY_inv : ∀ s, fY (fY s) = s := fun s ↦ Fin.ext (flipY4x5_invol s.isLt)
  have hcomm : ∀ s, fX (fY s) = fY (fX s) := fun s ↦ Fin.ext (flipX4x5_comm_Y s.val)
  let canon : Fin (2 ^ 20) → Fin (2 ^ 20) := fun s ↦
    ⟨min (min s.val (fX s).val) (min (fY s).val (fX (fY s)).val), by
      have := s.isLt; omega⟩
  have hcanon_mem : ∀ s, canon s = s ∨ canon s = fX s ∨ canon s = fY s ∨ canon s = fX (fY s) := by
    intro s
    rcases min_choice (min s.val (fX s).val) (min (fY s).val (fX (fY s)).val) with h | h
    · rcases min_choice s.val (fX s).val with h1 | h1
      · left; exact Fin.ext (by dsimp [canon]; rw [h, h1])
      · right; left; exact Fin.ext (by dsimp [canon]; rw [h, h1])
    · rcases min_choice (fY s).val (fX (fY s)).val with h2 | h2
      · right; right; left; exact Fin.ext (by dsimp [canon]; rw [h, h2])
      · right; right; right; exact Fin.ext (by dsimp [canon]; rw [h, h2])
  have hcanon_inv : ∀ s, canon (fX s) = canon s ∧ canon (fY s) = canon s := by
    intro s; constructor <;> (apply Fin.ext; dsimp [canon])
    · rw [hfX_inv, ← hcomm, hfX_inv]; omega
    · rw [hfY_inv, hcomm]; exact min_comm _ _
  have hcanon_idem : ∀ s, canon (canon s) = canon s := by
    intro s
    rcases hcanon_mem s with h | h | h | h
    · conv_lhs => rw [h]
    · conv_lhs => rw [h]
      exact (hcanon_inv s).1
    · conv_lhs => rw [h]
      exact (hcanon_inv s).2
    · conv_lhs => rw [h]
      rw [(hcanon_inv (fY s)).1, (hcanon_inv s).2]
  have hF_canon : ∀ s, F s = F (canon s) := by
    intro s
    rcases hcanon_mem s with h | h | h | h
    · rw [h]
    · rw [h, hFX]
    · rw [h, hFY]
    · rw [h, hFX, hFY]
  have hisCanon_iff : ∀ s : Fin (2 ^ 20), isCanon4x5 s.val = true ↔ canon s = s := by
    intro s
    simp only [isCanon4x5, Bool.and_eq_true, decide_eq_true_eq, Fin.ext_iff, canon, fX, fY]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to (g := canon) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : isCanon4x5 c.val = true
  · simp only [hc, ↓reduceIte]
    have hcc : canon c = c := (hisCanon_iff c).mp hc
    have hfib_eq : Finset.univ.filter (fun s ↦ canon s = c) = ({c, fX c, fY c, fX (fY c)} : Finset (Fin (2 ^ 20))) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hsc
        rcases hcanon_mem s with h | h | h | h
        · left; exact h.symm.trans hsc
        · right; left; rw [← hsc, h, hfX_inv]
        · right; right; left; rw [← hsc, h, hfY_inv]
        · right; right; right; rw [← hsc, h, hcomm, hfX_inv, hfY_inv]
      · rintro (rfl | rfl | rfl | rfl)
        · exact hcc
        · rw [(hcanon_inv c).1, hcc]
        · rw [(hcanon_inv c).2, hcc]
        · rw [(hcanon_inv (fY c)).1, (hcanon_inv c).2, hcc]
    have hcard : ({c, fX c, fY c, fX (fY c)} : Finset (Fin (2 ^ 20))).card = mult4x5 c.val := by
      unfold mult4x5
      by_cases h1 : fX c = c
      · by_cases h2 : fY c = c
        · have h3 : fX (fY c) = c := by rw [h2, h1]
          have h1v : (flipX4x5 c.val == c.val) = true := beq_iff_eq.mpr (congrArg Fin.val h1)
          have h2v : (flipY4x5 c.val == c.val) = true := beq_iff_eq.mpr (congrArg Fin.val h2)
          simp [h1, h2, h3, h1v, h2v]
        · have h3 : fX (fY c) = fY c := by rw [hcomm, h1]
          have h1v : (flipX4x5 c.val == c.val) = true := beq_iff_eq.mpr (congrArg Fin.val h1)
          have h2v : (flipY4x5 c.val == c.val) = false := beq_false_of_ne (fun h ↦ h2 (Fin.ext h))
          simp [h1, h3, h1v, h2v, Finset.card_pair (Ne.symm h2)]
      · by_cases h2 : fY c = c
        · have h3 : fX (fY c) = fX c := by rw [h2]
          have h1v : (flipX4x5 c.val == c.val) = false := beq_false_of_ne (fun h ↦ h1 (Fin.ext h))
          have h2v : (flipY4x5 c.val == c.val) = true := beq_iff_eq.mpr (congrArg Fin.val h2)
          simp [h2, h3, h1v, h2v, Finset.card_pair (Ne.symm h1)]
        · by_cases h3 : fX (fY c) = c
          · have h4 : fY c = fX c := by rw [← hfX_inv (fY c), h3]
            have h1v : (flipX4x5 c.val == c.val) = false := beq_false_of_ne (fun h ↦ h1 (Fin.ext h))
            have h2v : (flipY4x5 c.val == c.val) = false := beq_false_of_ne (fun h ↦ h2 (Fin.ext h))
            have h3v : (flipX4x5 (flipY4x5 c.val) == c.val) = true := beq_iff_eq.mpr (congrArg Fin.val h3)
            simp [h3, h4, hfX_inv, h1v, h2v, h3v, Finset.card_pair h1]
          · have h12 : fX c ≠ fY c := fun h ↦ h3 (by rw [← h, hfX_inv])
            have h13 : fX c ≠ fX (fY c) := fun h ↦ h2 (by rw [← hfX_inv (fY c), ← h, hfX_inv])
            have h23 : fY c ≠ fX (fY c) := fun h ↦ h1 (by rw [← hfY_inv (fX c), ← hcomm, ← h, hfY_inv])
            have h1v : (flipX4x5 c.val == c.val) = false := beq_false_of_ne (fun h ↦ h1 (Fin.ext h))
            have h2v : (flipY4x5 c.val == c.val) = false := beq_false_of_ne (fun h ↦ h2 (Fin.ext h))
            have h3v : (flipX4x5 (flipY4x5 c.val) == c.val) = false := beq_false_of_ne (fun h ↦ h3 (Fin.ext h))
            simp [h1v, h2v, h3v, Finset.card_insert_of_notMem, Ne.symm h1, Ne.symm h2, Ne.symm h3, h12, h13, h23]
    calc ∑ s ∈ Finset.univ.filter (fun s ↦ canon s = c), F s
        = ∑ s ∈ Finset.univ.filter (fun s ↦ canon s = c), F c := by
          apply Finset.sum_congr rfl; intro s hs
          rw [hF_canon s, (Finset.mem_filter.mp hs).2]
      _ = ((Finset.univ.filter (fun s ↦ canon s = c)).card : ℝ) * F c := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (mult4x5 c.val : ℝ) * F c := by rw [hfib_eq, hcard]
  · simp only [hc, ↓reduceIte]
    apply Finset.sum_eq_zero; intro s hs
    exfalso
    have hsc : canon s = c := (Finset.mem_filter.mp hs).2
    have hcc : canon c = c := by rw [← hsc, hcanon_idem]
    exact hc ((hisCanon_iff c).mpr hcc)

end Bitmask4x5

/-! ### Part 3: Bit-Sliced `2048 × 32` Matrix Transpose (15 GMP Bit-Perm Swaps) -/

section BitTranspose

/-- Bit-index transposition swapping bit positions `p` and `q` in index `i`. -/
def swapIdxBits (p q i : ℕ) : ℕ :=
  if i.testBit p == i.testBit q then i
  else i ^^^ ((1 <<< p) ||| (1 <<< q))

/-- Fast structurally recursive `O(e)` bitmask with bit `W * i` set for every `i < 2 ^ e`. -/
def lowBitMaskPow2 (W : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 =>
    let half := lowBitMaskPow2 W e
    half ||| (half <<< (W * (1 <<< e)))

theorem testBit_lowBitMaskPow2 {W : ℕ} (hW : 0 < W) (e k : ℕ) :
    (lowBitMaskPow2 W e).testBit k = (decide (k / W < 2 ^ e) && decide (k % W = 0)) := by
  induction e generalizing k with
  | zero =>
    simp only [lowBitMaskPow2, pow_zero, testBit_1]
    by_cases hk : k = 0
    · subst hk; simp [hW]
    · have hpos : 0 < k := Nat.pos_of_ne_zero hk
      by_cases hlt : k < W
      · simp [hk, Nat.mod_eq_of_lt hlt]
      · have hdiv : 1 ≤ k / W := Nat.div_pos (by omega) hW
        simp [hk, show ¬(k / W < 1) by omega]
  | succ e ih =>
    simp only [lowBitMaskPow2, Nat.testBit_or, Nat.testBit_shiftLeft, ih]
    have hshift : W * (1 <<< e) = W * 2 ^ e := by simp [Nat.shiftLeft_eq]
    rw [hshift]
    by_cases hge : W * 2 ^ e ≤ k
    · simp only [hge, decide_true, Bool.true_and]
      have hdiv_ge : 2 ^ e ≤ k / W := (Nat.le_div_iff_mul_le hW).mpr (by linarith)
      have hnot1 : ¬(k / W < 2 ^ e) := by omega
      have hdiv_sub : (k - W * 2 ^ e) / W = k / W - 2 ^ e := by
        have hk_eq : k = W * 2 ^ e + (k - W * 2 ^ e) := by omega
        have h2 : k / W = 2 ^ e + (k - W * 2 ^ e) / W := by
          conv_lhs => rw [hk_eq]; exact Nat.mul_add_div hW _ _
        omega
      have hmod_sub : (k - W * 2 ^ e) % W = k % W := by
        have hk_eq : k = W * 2 ^ e + (k - W * 2 ^ e) := by omega
        conv_rhs => rw [hk_eq, Nat.mul_add_mod]
      simp only [hnot1, decide_false, Bool.false_and, Bool.false_or, hdiv_sub, hmod_sub]
      congr 1; simp only [decide_eq_decide, pow_succ]; omega
    · simp only [hge, decide_false, Bool.false_and, Bool.or_false]
      have hdiv_lt : k / W < 2 ^ e := Nat.div_lt_of_lt_mul (by omega)
      have hdiv_lt2 : k / W < 2 ^ (e + 1) := by rw [pow_succ]; omega
      simp [hdiv_lt, hdiv_lt2]

/-- `65536`-bit mask selecting indices `i < 65536` with `i.testBit p = false` and `i.testBit q = true`. -/
def bitZeroMask16 (b : ℕ) : ℕ :=
  let step := 1 <<< b
  lowBitMaskPow2 (2 * step) (15 - b) * ((1 <<< step) - 1)

def maskPQ16 (p q : ℕ) : ℕ :=
  (bitZeroMask16 p) &&& ((bitZeroMask16 q) <<< (1 <<< q))

private theorem testBit_bitZeroMask16 {b i : ℕ} (hb : b < 16) :
    (bitZeroMask16 b).testBit i = (decide (i < 65536) && !i.testBit b) := by
  unfold bitZeroMask16
  simp only [Nat.shiftLeft_eq, one_mul]
  have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
  have hpos2 : 0 < 2 * 2 ^ b := by omega
  have hstrided : ∀ k, (lowBitMaskPow2 (2 * 2 ^ b) (15 - b)).testBit k = true →
      k / 2 ^ b < 2 ^ (16 - b) ∧ k % 2 ^ b = 0 := by
    intro k hk
    rw [testBit_lowBitMaskPow2 hpos2] at hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
    have hlt : k < 2 * 2 ^ b * 2 ^ (15 - b) := by
      have := (Nat.div_lt_iff_lt_mul hpos2).mp hk.1
      linarith
    have hpow : 2 * 2 ^ b * 2 ^ (15 - b) = 2 ^ b * 2 ^ (16 - b) := by
      have : 2 * 2 ^ (15 - b) = 2 ^ (16 - b) := by
        rw [show 16 - b = (15 - b) + 1 by omega, pow_succ]; ring
      rw [← this]; ring
    refine ⟨(Nat.div_lt_iff_lt_mul hpos).mpr (by rw [mul_comm, ← hpow]; exact hlt), ?_⟩
    have hdvd : 2 ^ b ∣ 2 * 2 ^ b := dvd_mul_left _ _
    exact Nat.mod_eq_zero_of_dvd (dvd_trans hdvd (Nat.dvd_of_mod_eq_zero hk.2))
  rw [testBit_mul_two_pow_sub_one_of_strided hpos hstrided i, testBit_lowBitMaskPow2 hpos2]
  have hdiv2 : 2 ^ b * (i / 2 ^ b) / (2 * 2 ^ b) = (i / 2 ^ b) / 2 := by
    rw [mul_comm (2 : ℕ) (2 ^ b), Nat.mul_div_mul_left _ _ hpos]
  have hmod2 : 2 ^ b * (i / 2 ^ b) % (2 * 2 ^ b) = 0 ↔ (i / 2 ^ b) % 2 = 0 := by
    rw [mul_comm (2 : ℕ) (2 ^ b), Nat.mul_mod_mul_left]
    exact ⟨fun h => (mul_eq_zero.mp h).resolve_left (Nat.ne_of_gt hpos), fun h => by rw [h, mul_zero]⟩
  rw [hdiv2]
  have hlt_iff : (i / 2 ^ b) / 2 < 2 ^ (15 - b) ↔ i < 65536 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
    have : 2 ^ (15 - b) * (2 ^ b * 2) = 65536 := by
      rw [← mul_assoc, ← pow_add, show 15 - b + b = 15 by omega]; norm_num
    rw [this]
  have hpar : (i / 2 ^ b) % 2 = 0 ↔ !i.testBit b = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (i / 2 ^ b) with h | h <;> simp [h]
  by_cases hlt : i < 65536 <;> by_cases hbit : i.testBit b <;> simp [hlt, hbit, hlt_iff, hmod2, hpar]

theorem testBit_maskPQ16 {p q i : ℕ} (hp : p < 16) (hq : q < 16) :
    (maskPQ16 p q).testBit i = (decide (i < 65536) && !i.testBit p && i.testBit q) := by
  unfold maskPQ16
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, show (1 <<< q) = 2 ^ q by simp [Nat.shiftLeft_eq], testBit_bitZeroMask16 hp]
  by_cases hge : 2 ^ q ≤ i
  · simp only [ge_iff_le, hge, decide_true, Bool.true_and]
    rw [testBit_bitZeroMask16 hq]
    by_cases hlt : i < 65536
    · have hsub_lt' : i - 2 ^ q < 65536 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt
      have hflip : (i - 2 ^ q).testBit q = !i.testBit q := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hqpos : 0 < 2 ^ q := Nat.two_pow_pos q
        have h1 : i = (i - 2 ^ q) + 2 ^ q := (Nat.sub_add_cancel hge).symm
        have hdiv : i / 2 ^ q = (i - 2 ^ q) / 2 ^ q + 1 := by
          conv_lhs => rw [h1]
          exact Nat.add_div_right (i - 2 ^ q) hqpos
        rw [hdiv]
        cases h : (i - 2 ^ q) / 2 ^ q % 2 with
        | zero => simp [Nat.add_mod, h]
        | succ k =>
          have : (i - 2 ^ q) / 2 ^ q % 2 < 2 := Nat.mod_lt _ (by norm_num)
          have hk : k = 0 := by omega
          subst hk; simp [Nat.add_mod, h]
      simp [hlt, hsub_lt', hflip]
    · simp [hlt]
  · simp only [ge_iff_le, hge, decide_false, Bool.false_and, Bool.and_false]
    have hq0 : i.testBit q = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by omega)]; simp
    simp [hq0]

private theorem add_two_pow_of_testBit_false {n b : ℕ} (h : n.testBit b = false) :
    n + 2 ^ b = n ||| 2 ^ b := by
  induction b generalizing n with
  | zero =>
    rw [pow_zero]
    rw [Nat.testBit_zero] at h
    have hm : n % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
      · exact h0
      · simp [h1] at h
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_or, testBit_1]
    cases k with
    | zero =>
      rw [Nat.testBit_zero, Nat.add_mod, hm]; simp
    | succ k' =>
      rw [Nat.testBit_succ, Nat.testBit_succ]
      have hdiv : (n + 1) / 2 = n / 2 := by omega
      rw [hdiv]; simp
  | succ b ih =>
    rw [Nat.testBit_succ] at h
    have hrec := ih h
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_or, Nat.testBit_two_pow]
    cases k with
    | zero =>
      rw [Nat.testBit_zero, Nat.testBit_zero]
      have hpow : 2 ^ (b + 1) % 2 = 0 := by rw [pow_succ]; omega
      rw [Nat.add_mod, hpow]; simp
    | succ k' =>
      rw [Nat.testBit_succ, Nat.testBit_succ]
      have hdiv : (n + 2 ^ (b + 1)) / 2 = n / 2 + 2 ^ b := by
        rw [pow_succ]; omega
      rw [hdiv, hrec, Nat.testBit_or, Nat.testBit_two_pow]
      simp

private theorem sub_two_pow_testBit {n b : ℕ} (h : n.testBit b = true) (k : ℕ) :
    (n - 2 ^ b).testBit k = if k = b then false else n.testBit k := by
  have hle : 2 ^ b ≤ n := by
    by_contra hlt; push Not at hlt
    rw [Nat.testBit_lt_two_pow hlt] at h; exact Bool.false_ne_true h
  have hb0 : (n - 2 ^ b).testBit b = false := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at h ⊢
    have hadd : (n - 2 ^ b) + 2 ^ b = n := Nat.sub_add_cancel hle
    have hd : n / 2 ^ b = (n - 2 ^ b) / 2 ^ b + 1 := by
      conv_lhs => rw [← hadd]
      exact Nat.add_div_right _ (Nat.two_pow_pos b)
    rw [hd] at h
    rcases Nat.mod_two_eq_zero_or_one ((n - 2 ^ b) / 2 ^ b) with hm | hm
    · simp [hm]
    · simp [Nat.add_mod, hm] at h
  have hor := add_two_pow_of_testBit_false hb0
  rw [Nat.sub_add_cancel hle] at hor
  have hk := congrArg (fun m ↦ m.testBit k) hor
  rw [Nat.testBit_or, Nat.testBit_two_pow] at hk
  by_cases hkb : k = b
  · subst hkb; simp [hb0]
  · simp [hkb, Ne.symm hkb] at hk ⊢; exact hk.symm

/-- Key arithmetic identity: if `q < p` and `i.testBit p = false ∧ i.testBit q = true`,
then `i + (2^p - 2^q)` flips exactly bits `p` and `q` (and vice versa for `i - (2^p - 2^q)`). -/
private theorem testBit_add_sub_two_pow {p q i : ℕ} (hq : q < p)
    (hp0 : i.testBit p = false) (hq1 : i.testBit q = true) (k : ℕ) :
    (i + (2 ^ p - 2 ^ q)).testBit k =
    if k = p then true else if k = q then false else i.testBit k := by
  have hle_q : 2 ^ q ≤ i := by
    by_contra hlt; push Not at hlt
    rw [Nat.testBit_lt_two_pow hlt] at hq1; exact Bool.false_ne_true hq1
  have hlt_pq : 2 ^ q < 2 ^ p := Nat.pow_lt_pow_right (by norm_num) hq
  have heq : i + (2 ^ p - 2 ^ q) = (i - 2 ^ q) + 2 ^ p := by omega
  have hp0' : (i - 2 ^ q).testBit p = false := by
    rw [sub_two_pow_testBit hq1 p]; simp [show p ≠ q by omega, hp0]
  rw [heq, add_two_pow_of_testBit_false hp0', Nat.testBit_or, Nat.testBit_two_pow, sub_two_pow_testBit hq1 k]
  by_cases hkp : k = p
  · rw [hkp]; simp [show p ≠ q by omega]
  · by_cases hkq : k = q
    · rw [hkq]; simp [show q ≠ p by omega, show p ≠ q by omega]
    · simp [hkp, hkq, Ne.symm hkp]

private theorem testBit_sub_sub_two_pow {p q i : ℕ} (hq : q < p)
    (hp1 : i.testBit p = true) (hq0 : i.testBit q = false) (k : ℕ) :
    (i - (2 ^ p - 2 ^ q)).testBit k =
    if k = p then false else if k = q then true else i.testBit k := by
  have hle_p : 2 ^ p ≤ i := by
    by_contra hlt; push Not at hlt
    rw [Nat.testBit_lt_two_pow hlt] at hp1; exact Bool.false_ne_true hp1
  have hlt_pq : 2 ^ q < 2 ^ p := Nat.pow_lt_pow_right (by norm_num) hq
  have heq : i - (2 ^ p - 2 ^ q) = (i - 2 ^ p) + 2 ^ q := by
    have h1 : 2 ^ p - 2 ^ q ≤ i := le_trans (Nat.sub_le _ _) hle_p
    omega
  have hq0' : (i - 2 ^ p).testBit q = false := by
    rw [sub_two_pow_testBit hp1 q]; simp [show q ≠ p by omega, hq0]
  rw [heq, add_two_pow_of_testBit_false hq0', Nat.testBit_or, Nat.testBit_two_pow, sub_two_pow_testBit hp1 k]
  by_cases hkp : k = p
  · rw [hkp]; simp [show p ≠ q by omega, show q ≠ p by omega]
  · by_cases hkq : k = q
    · rw [hkq]; simp [show q ≠ p by omega]
    · simp [hkp, hkq, Ne.symm hkq]

/-- Single GMP bit-position swap on a `65536`-bit word `x` (`q < p < 16`). -/
def swapBitPos16 (p q x : ℕ) : ℕ :=
  let s := (1 <<< p) - (1 <<< q)
  let m := maskPQ16 p q
  let t := ((x >>> s) ^^^ x) &&& m
  x ^^^ t ^^^ (t <<< s)

theorem testBit_swapBitPos16 {p q i : ℕ} (hq : q < p) (hp : p < 16) (hi : i < 65536) (x : ℕ) :
    (swapBitPos16 p q x).testBit i = x.testBit (swapIdxBits p q i) := by
  have hq16 : q < 16 := by omega
  have hlt_pq : 2 ^ q < 2 ^ p := Nat.pow_lt_pow_right (by norm_num) hq
  set s := 2 ^ p - 2 ^ q
  -- Helper: `(i - s)` has `p=0 ∧ q=1` (with `s ≤ i`) iff `i` has `p=1 ∧ q=0`!
  have hms_iff : (decide (s ≤ i) && (decide (i - s < 65536) && !(i - s).testBit p && (i - s).testBit q)) =
      (i.testBit p && !i.testBit q) := by
    by_cases hge : s ≤ i
    · have hsub_lt : i - s < 65536 := by omega
      by_cases h1 : (i - s).testBit p = false ∧ (i - s).testBit q = true
      · have hi_eq : i = (i - s) + s := (Nat.sub_add_cancel hge).symm
        have hip : i.testBit p = true := by
          rw [hi_eq, testBit_add_sub_two_pow hq h1.1 h1.2 p]; simp
        have hiq : i.testBit q = false := by
          rw [hi_eq, testBit_add_sub_two_pow hq h1.1 h1.2 q]; simp [show q ≠ p by omega]
        simp [hge, hsub_lt, h1.1, h1.2, hip, hiq]
      · have hnot : ¬(i.testBit p = true ∧ i.testBit q = false) := by
          rintro ⟨hip, hiq⟩
          apply h1
          exact ⟨by rw [testBit_sub_sub_two_pow hq hip hiq p]; simp,
                 by rw [testBit_sub_sub_two_pow hq hip hiq q]; simp [show q ≠ p by omega]⟩
        cases hp' : (i - s).testBit p <;> cases hq' : (i - s).testBit q <;>
        cases hip : i.testBit p <;> cases hiq : i.testBit q <;>
          simp_all
    · have hnot : ¬(i.testBit p = true) := by
        intro hip
        have hle_p : 2 ^ p ≤ i := by
          by_contra hlt; push Not at hlt
          rw [Nat.testBit_lt_two_pow hlt] at hip; exact Bool.false_ne_true hip
        have : s ≤ 2 ^ p := Nat.sub_le _ _
        omega
      have hip : i.testBit p = false := Bool.eq_false_iff.mpr hnot
      simp [hge, hip]
  unfold swapBitPos16 swapIdxBits
  have hs_eq : (1 <<< p) - (1 <<< q) = s := by simp [s, Nat.shiftLeft_eq]
  rw [hs_eq]
  rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft,
      Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight,
      Nat.testBit_xor, Nat.testBit_shiftRight,
      testBit_maskPQ16 hp hq16, testBit_maskPQ16 hp hq16]
  have h1 : (decide (i ≥ s) && ((x.testBit (s + (i - s)) ^^ x.testBit (i - s)) &&
      (decide (i - s < 65536) && !(i - s).testBit p && (i - s).testBit q))) =
      ((x.testBit (s + (i - s)) ^^ x.testBit (i - s)) && (i.testBit p && !i.testBit q)) := by
    rw [← hms_iff]; simp only [ge_iff_le]
    cases decide (s ≤ i) <;> cases (decide (i - s < 65536) && !(i - s).testBit p && (i - s).testBit q) <;> simp
  change (x.testBit i ^^ ((x.testBit (s + i) ^^ x.testBit i) && (decide (i < 65536) && !i.testBit p && i.testBit q)) ^^
      (decide (i ≥ s) && ((x.testBit (s + (i - s)) ^^ x.testBit (i - s)) &&
        (decide (i - s < 65536) && !(i - s).testBit p && (i - s).testBit q)))) = _
  rw [h1]
  cases hbp : i.testBit p <;> cases hbq : i.testBit q
  · simp
  · have hxor_eq : i ^^^ (1 <<< p ||| 1 <<< q) = s + i := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.add_comm s i, testBit_add_sub_two_pow hq hbp hbq k,
          Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
      by_cases hkp : k = p
      · rw [hkp]; simp [show p ≠ q by omega, hbp]
      · by_cases hkq : k = q
        · rw [hkq]; simp [show q ≠ p by omega, hbq, show ¬(p ≤ q) by omega]
        · have hp1 : (decide (p ≤ k) && Nat.testBit 1 (k - p)) = false := by
            rw [testBit_1]; by_cases h : p ≤ k <;> simp [h]; omega
          have hq1 : (decide (q ≤ k) && Nat.testBit 1 (k - q)) = false := by
            rw [testBit_1]; by_cases h : q ≤ k <;> simp [h]; omega
          simp [hkp, hkq, hp1, hq1]
    simp only [hi, hxor_eq, decide_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.xor_false, Bool.false_and,
      show (false == true) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    cases x.testBit i <;> cases x.testBit (s + i) <;> rfl
  · have hle_p : 2 ^ p ≤ i := by
      by_contra hlt; push Not at hlt
      rw [Nat.testBit_lt_two_pow hlt] at hbp; exact Bool.false_ne_true hbp
    have hge : s ≤ i := le_trans (Nat.sub_le _ _) hle_p
    have hcancel : s + (i - s) = i := Nat.add_sub_of_le hge
    have hxor_eq : i ^^^ (1 <<< p ||| 1 <<< q) = i - s := by
      apply Nat.eq_of_testBit_eq; intro k
      rw [testBit_sub_sub_two_pow hq hbp hbq k,
          Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
      by_cases hkp : k = p
      · rw [hkp]; simp [show p ≠ q by omega, hbp]
      · by_cases hkq : k = q
        · rw [hkq]; simp [show q ≠ p by omega, hbq, show ¬(p ≤ q) by omega]
        · have hp1 : (decide (p ≤ k) && Nat.testBit 1 (k - p)) = false := by
            rw [testBit_1]; by_cases h : p ≤ k <;> simp [h]; omega
          have hq1 : (decide (q ≤ k) && Nat.testBit 1 (k - q)) = false := by
            rw [testBit_1]; by_cases h : q ≤ k <;> simp [h]; omega
          simp [hkp, hkq, hp1, hq1]
    simp [hcancel, hxor_eq]
  · simp

/-- The 15 bit-position swaps realizing the `2048 × 32` transpose `(32*k + b) ↔ (2048*b + k)`. -/
def transposeSwaps16 : List (ℕ × ℕ) :=
  [(11, 0), (12, 1), (13, 2), (14, 3), (15, 4),
   (11, 5), (12, 6), (13, 7), (14, 8), (15, 9),
   (11, 10), (12, 11), (13, 12), (14, 13), (15, 14)]

/-- Transpose a `65536`-bit word from `2048` 32-bit lanes (`32*k + b`) to `32` 2048-bit planes (`2048*b + k`). -/
def transpose2048x32 (x : ℕ) : ℕ :=
  transposeSwaps16.reverse.foldl (fun acc pq ↦ swapBitPos16 pq.1 pq.2 acc) x

theorem swapIdxBits_lt_65536 {p q i : ℕ} (hp : p < 16) (hq : q < 16) (hi : i < 65536) :
    swapIdxBits p q i < 65536 := by
  unfold swapIdxBits
  split_ifs
  · exact hi
  · refine Nat.xor_lt_two_pow (n := 16) hi ?_
    refine Nat.or_lt_two_pow (n := 16) ?_ ?_
    · rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by norm_num) hp
    · rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by norm_num) hq

theorem testBit_foldl_swapBitPos16 (sws : List (ℕ × ℕ))
    (hsws : ∀ pq ∈ sws, pq.2 < pq.1 ∧ pq.1 < 16)
    (x : ℕ) {i : ℕ} (hi : i < 65536) :
    (sws.reverse.foldl (fun acc pq ↦ swapBitPos16 pq.1 pq.2 acc) x).testBit i =
    x.testBit (sws.foldl (fun idx pq ↦ swapIdxBits pq.1 pq.2 idx) i) := by
  induction sws generalizing i with
  | nil => rfl
  | cons pq rest ih =>
    have hpq := hsws pq (List.mem_cons_self ..)
    have hrest : ∀ pq' ∈ rest, pq'.2 < pq'.1 ∧ pq'.1 < 16 :=
      fun pq' h ↦ hsws pq' (List.mem_cons_of_mem _ h)
    rw [List.reverse_cons, List.foldl_concat, List.foldl_cons]
    rw [testBit_swapBitPos16 hpq.1 hpq.2 hi]
    exact ih hrest (swapIdxBits_lt_65536 hpq.2 (by omega) hi)

private theorem testBit_add_mul_pow_lo {a b m k : ℕ} (ha : a < 2 ^ m) (hk : k < m) :
    (a + 2 ^ m * b).testBit k = a.testBit k := by
  have hdiv : (a + 2 ^ m * b) % 2 ^ m = a := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have h1 := congrArg (fun n ↦ n.testBit k) hdiv
  rw [Nat.testBit_mod_two_pow] at h1
  simpa [hk] using h1

private theorem testBit_add_mul_pow_hi {a b m k : ℕ} (ha : a < 2 ^ m) :
    (a + 2 ^ m * b).testBit (m + k) = b.testBit k := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos m),
      Nat.div_eq_of_lt ha, Nat.zero_add]

/-- Exact bit-level correctness of `transpose2048x32`:
bit `2048 * b + k` of `transpose2048x32 x` is bit `32 * k + b` of `x`! -/
theorem testBit_transpose2048x32 (x : ℕ) {k b : ℕ} (hk : k < 2048) (hb : b < 32) :
    (transpose2048x32 x).testBit (2048 * b + k) = x.testBit (32 * k + b) := by
  unfold transpose2048x32
  have hsws : ∀ pq ∈ transposeSwaps16, pq.2 < pq.1 ∧ pq.1 < 16 := by decide
  rw [testBit_foldl_swapBitPos16 transposeSwaps16 hsws x (by omega)]
  congr 1
  have hstep : ∀ {p q : ℕ}, q < p → ∀ (idx r : ℕ),
      (swapIdxBits p q idx).testBit r =
      if r = p then idx.testBit q else if r = q then idx.testBit p else idx.testBit r := by
    intro p q hqp idx r
    unfold swapIdxBits
    cases hp : idx.testBit p <;> cases hq : idx.testBit q
    · by_cases hrp : r = p <;> by_cases hrq : r = q <;> simp [hrp, hrq, hp, hq]
    · rw [if_neg (by simp), Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
      by_cases hrp : r = p
      · rw [hrp]; simp [show p ≠ q by omega, hp, hq]
      · by_cases hrq : r = q
        · rw [hrq]; simp [show q ≠ p by omega, show ¬(p ≤ q) by omega, hp, hq]
        · have hp1 : (decide (p ≤ r) && Nat.testBit 1 (r - p)) = false := by
            rw [testBit_1]; by_cases h : p ≤ r <;> simp [h]; omega
          have hq1 : (decide (q ≤ r) && Nat.testBit 1 (r - q)) = false := by
            rw [testBit_1]; by_cases h : q ≤ r <;> simp [h]; omega
          simp [hrp, hrq, hp1, hq1]
    · rw [if_neg (by simp), Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
      by_cases hrp : r = p
      · rw [hrp]; simp [show p ≠ q by omega, hp, hq]
      · by_cases hrq : r = q
        · rw [hrq]; simp [show q ≠ p by omega, show ¬(p ≤ q) by omega, hp, hq]
        · have hp1 : (decide (p ≤ r) && Nat.testBit 1 (r - p)) = false := by
            rw [testBit_1]; by_cases h : p ≤ r <;> simp [h]; omega
          have hq1 : (decide (q ≤ r) && Nat.testBit 1 (r - q)) = false := by
            rw [testBit_1]; by_cases h : q ≤ r <;> simp [h]; omega
          simp [hrp, hrq, hp1, hq1]
    · by_cases hrp : r = p <;> by_cases hrq : r = q <;> simp [hrp, hrq, hp, hq]
  apply Nat.eq_of_testBit_eq; intro j
  by_cases hj : j < 16
  · have hrot : ∀ r < 16,
        (transposeSwaps16.foldl (fun idx pq ↦ swapIdxBits pq.1 pq.2 idx) (2048 * b + k)).testBit r =
        (2048 * b + k).testBit ((r + 11) % 16) := by
      intro r hr
      interval_cases r <;> simp [transposeSwaps16, hstep]
    rw [hrot j hj]
    have h1 : (2048 * b + k).testBit ((j + 11) % 16) =
        if j < 5 then b.testBit j else k.testBit (j - 5) := by
      have heq : 2048 * b + k = k + 2 ^ 11 * b := by ring
      rw [heq]
      by_cases hj5 : j < 5
      · rw [show (j + 11) % 16 = 11 + j by omega, testBit_add_mul_pow_hi (by omega : k < 2 ^ 11)]; simp [hj5]
      · rw [show (j + 11) % 16 = j - 5 by omega, testBit_add_mul_pow_lo (by omega : k < 2 ^ 11) (by omega)]; simp [hj5]
    have h2 : (32 * k + b).testBit j = if j < 5 then b.testBit j else k.testBit (j - 5) := by
      have heq : 32 * k + b = b + 2 ^ 5 * k := by ring
      rw [heq]
      by_cases hj5 : j < 5
      · rw [testBit_add_mul_pow_lo (by omega : b < 2 ^ 5) hj5]; simp [hj5]
      · rw [show j = 5 + (j - 5) by omega, testBit_add_mul_pow_hi (by omega : b < 2 ^ 5)]; simp [hj5]
    rw [h1, h2]
  · have hlt1 : transposeSwaps16.foldl (fun idx pq ↦ swapIdxBits pq.1 pq.2 idx) (2048 * b + k) < 65536 := by
      have hpres : ∀ (sws : List (ℕ × ℕ)) (i : ℕ), (∀ pq ∈ sws, pq.2 < pq.1 ∧ pq.1 < 16) → i < 65536 →
          sws.foldl (fun idx pq ↦ swapIdxBits pq.1 pq.2 idx) i < 65536 := by
        intro sws
        induction sws with
        | nil => intro i _ hi; exact hi
        | cons pq rest ih =>
          intro i h hi
          have hpq := h pq (List.mem_cons_self ..)
          exact ih _ (fun x hx ↦ h x (List.mem_cons_of_mem _ hx)) (swapIdxBits_lt_65536 hpq.2 (by omega) hi)
      exact hpres transposeSwaps16 (2048 * b + k) hsws (by omega)
    rw [testBit_ge_of_lt_two_pow (show _ < 2 ^ 16 from hlt1) (by omega),
        testBit_ge_of_lt_two_pow (show 32 * k + b < 2 ^ 16 by omega) (by omega)]

end BitTranspose

end SquareSite.Upper.Tile4x5Geom
