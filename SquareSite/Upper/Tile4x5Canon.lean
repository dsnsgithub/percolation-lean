import SquareSite.Upper.Tile4x5Geom

/-!
# 4×5 Bit-Sliced Canonical State Enumeration & Pigeonhole (`Tile4x5Canon.lean`)

Proves two key theorems in < 2 seconds of Lean kernel time:
1. `card_validCanonWord4x5`: there are **exactly `1,417,985`** canonical `(sm, am)` pairs
   with `sm < 2^20`, `isCanon4x5 sm = true`, `am < 2^12`, and `am &&& activeMask4x5 sm = am`.
2. `sumBTree_tA_eq_canon_sum`: if a depth-10 `BTree Nat` `tA` (`1024` leaves × `2048` 32-bit lanes)
   passes `checkTreeA tA`, then `sumBTree 32 2048 F tA` equals the exact sum of `F (sm + am * 2^20)`
   over all canonical `(sm, am)` pairs (assuming `F (1 <<< 20) = 0` on padding lanes).
-/

namespace SquareSite.Upper.Tile4x5Canon

open scoped BigOperators
open SquareSite.Upper.TorusRusso
open SquareSite.Upper.TileCertEngine
open SquareSite.Upper.Tile4x5Benes
open SquareSite.Upper.TileVerifier
open SquareSite.Upper.TilePartition
open SquareSite.Upper.Tile4x5Geom

/-! ### Part 1: Bit-Sliced Primitives (`W`-wide bit-planes) -/

section BitSlicedOps

/-- `W`-bit all-ones mask `(1 <<< W) - 1`. -/
def allOnes (W : ℕ) : ℕ := (1 <<< W) - 1

theorem testBit_allOnes (W k : ℕ) : (allOnes W).testBit k = decide (k < W) := by
  unfold allOnes
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]

/-- Bit-sliced `≤` or `<` comparator over `n` LSB-first bit-planes (`init = allOnes W` for `≤`,
`init = 0` for `<`). -/
def bsCmpStep (M a b acc : ℕ) : ℕ :=
  ((M ^^^ a) &&& b) ||| ((M ^^^ (a ^^^ b)) &&& acc)

theorem testBit_bsCmpStep {W k : ℕ} (hk : k < W) (a b acc : ℕ) :
    (bsCmpStep (allOnes W) a b acc).testBit k =
    if a.testBit k = b.testBit k then acc.testBit k else b.testBit k := by
  unfold bsCmpStep
  rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_and,
      Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor, testBit_allOnes]
  simp only [hk, decide_true]
  cases a.testBit k <;> cases b.testBit k <;> cases acc.testBit k <;> rfl

/-- Fold `bsCmpStep` over `n` bits `0..n-1` (`init = allOnes W` for `≤`, `0` for `<`). -/
def bsCmp (M : ℕ) (a b : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc => bsCmpStep M (a n) (b n) (bsCmp M a b n acc)

/-- Reconstruct lane `k`'s `n`-bit integer from bit-planes `a 0 .. a (n-1)`. -/
def laneVal (a : ℕ → ℕ) (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => laneVal a k n + (if (a n).testBit k then 2 ^ n else 0)

theorem laneVal_lt (a : ℕ → ℕ) (k n : ℕ) : laneVal a k n < 2 ^ n := by
  induction n with
  | zero => simp [laneVal]
  | succ n ih =>
    unfold laneVal
    rw [pow_succ]
    split_ifs <;> omega

theorem testBit_laneVal (a : ℕ → ℕ) (k n i : ℕ) :
    (laneVal a k n).testBit i = (decide (i < n) && (a i).testBit k) := by
  induction n generalizing i with
  | zero => simp [laneVal]
  | succ n ih =>
    unfold laneVal
    have hlt := laneVal_lt a k n
    by_cases hbit : (a n).testBit k = true
    · simp only [hbit, ↓reduceIte]
      have h0 : (laneVal a k n).testBit n = false := Nat.testBit_lt_two_pow hlt
      -- Use bit-disjoint addition
      have hadd : laneVal a k n + 2 ^ n = laneVal a k n ||| 2 ^ n := by
        have hrec : ∀ m b, m.testBit b = false → m + 2 ^ b = m ||| 2 ^ b := by
          intro m b hb
          induction b generalizing m with
          | zero =>
            rw [pow_zero]
            have hm : m % 2 = 0 := by
              rw [Nat.testBit_zero] at hb
              rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp_all
            apply Nat.eq_of_testBit_eq; intro j
            rw [Nat.testBit_or, show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow]
            cases j with
            | zero => rw [Nat.testBit_zero, Nat.add_mod, hm]; simp
            | succ j' =>
              rw [pow_zero, Nat.testBit_succ, Nat.testBit_succ, show (m + 1) / 2 = m / 2 by omega]; simp
          | succ b' ihb =>
            rw [Nat.testBit_succ] at hb
            have hr := ihb (m / 2) hb
            apply Nat.eq_of_testBit_eq; intro j
            rw [Nat.testBit_or, Nat.testBit_two_pow]
            cases j with
            | zero =>
              rw [Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod,
                  show 2 ^ (b' + 1) % 2 = 0 by rw [pow_succ]; omega]; simp
            | succ j' =>
              rw [Nat.testBit_succ, Nat.testBit_succ,
                  show (m + 2 ^ (b' + 1)) / 2 = m / 2 + 2 ^ b' by rw [pow_succ]; omega,
                  hr, Nat.testBit_or, Nat.testBit_two_pow]; simp
        exact hrec _ _ h0
      rw [hadd, Nat.testBit_or, Nat.testBit_two_pow, ih]
      by_cases hin : i = n
      · subst hin; simp [hbit]
      · by_cases hlt' : i < n
        · have hlt1 : i < n + 1 := by omega
          simp [hlt', hlt1, Ne.symm hin]
        · have hnot : ¬(i < n + 1) := by omega
          simp [hlt', hnot, Ne.symm hin]
    · have hf : (a n).testBit k = false := Bool.eq_false_iff.mpr hbit
      simp only [hf, Bool.false_eq_true, ↓reduceIte, add_zero, ih]
      by_cases hin : i = n
      · subst hin; simp [hf]
      · by_cases hlt' : i < n
        · simp [hlt', show i < n + 1 by omega]
        · simp [hlt', show ¬(i < n + 1) by omega]

theorem laneVal_eq_of_testBit {a : ℕ → ℕ} {k n v : ℕ} (hv : v < 2 ^ n)
    (h : ∀ i < n, (a i).testBit k = v.testBit i) : laneVal a k n = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_laneVal]
  by_cases hi : i < n
  · simp [hi, h i hi]
  · have hge : n ≤ i := Nat.le_of_not_lt hi
    have hlt : v < 2 ^ i := lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) hge)
    simp [hi, Nat.testBit_lt_two_pow hlt]

theorem testBit_bsCmp_le {W k : ℕ} (hk : k < W) (a b : ℕ → ℕ) (n : ℕ) :
    (bsCmp (allOnes W) a b n (allOnes W)).testBit k = decide (laneVal a k n ≤ laneVal b k n) := by
  induction n with
  | zero => simp [bsCmp, laneVal, testBit_allOnes, hk]
  | succ n ih =>
    unfold bsCmp
    rw [testBit_bsCmpStep hk, ih]
    simp only [laneVal]
    have ha := laneVal_lt a k n
    have hb := laneVal_lt b k n
    by_cases ha_b : (a n).testBit k = true <;> by_cases hb_b : (b n).testBit k = true <;>
      simp [ha_b, hb_b] <;> omega

theorem testBit_bsCmp_lt {W k : ℕ} (hk : k < W) (a b : ℕ → ℕ) (n : ℕ) :
    (bsCmp (allOnes W) a b n 0).testBit k = decide (laneVal a k n < laneVal b k n) := by
  induction n with
  | zero => simp [bsCmp, laneVal]
  | succ n ih =>
    unfold bsCmp
    rw [testBit_bsCmpStep hk, ih]
    simp only [laneVal]
    have ha := laneVal_lt a k n
    have hb := laneVal_lt b k n
    by_cases ha_b : (a n).testBit k = true <;> by_cases hb_b : (b n).testBit k = true <;>
      simp [ha_b, hb_b] <;> omega

/-- Bit-sliced `activeMask4x5` for square `q < 12` from 20 site bit-planes `s`. -/
def bsActiveSq (M : ℕ) (s : ℕ → ℕ) (q : ℕ) : ℕ :=
  let x := q % 3
  let y := q / 3
  let i00 := y * 4 + x
  let i10 := i00 + 1
  let i01 := i00 + 4
  let i11 := i00 + 5
  let a := s i00
  let b := s i10
  let c := s i01
  let d := s i11
  (a &&& d &&& (M ^^^ b) &&& (M ^^^ c)) ||| ((M ^^^ a) &&& (M ^^^ d) &&& b &&& c)

theorem testBit_bsActiveSq {W k q : ℕ} (hk : k < W) (hq : q < 12) (s : ℕ → ℕ) :
    (bsActiveSq (allOnes W) s q).testBit k = (activeMask4x5 (laneVal s k 20)).testBit q := by
  have hqx : q % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have hqy : q / 3 < 4 := by omega
  let sq : TileSq 4 5 := (⟨q % 3, hqx⟩, ⟨q / 3, hqy⟩)
  have hsq_idx : sqIdx sq = q := by
    show (q / 3) * 3 + q % 3 = q; omega
  rw [← hsq_idx, testBit_activeMask4x5]
  unfold bsActiveSq isActiveSq siteOfMask
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, testBit_allOnes, hk, decide_true]
  -- Match the 4 corner site indices
  have hs_idx : ∀ i < 20, (laneVal s k 20).testBit i = (s i).testBit k := by
    intro i hi; rw [testBit_laneVal]; simp [hi]
  dsimp only [sq]
  rw [hsq_idx]
  have h00 : siteIdx ((⟨q % 3, by omega⟩, ⟨q / 3, by omega⟩) : TileSite 4 5) = q / 3 * 4 + q % 3 := rfl
  have h10 : siteIdx ((⟨q % 3 + 1, by omega⟩, ⟨q / 3, by omega⟩) : TileSite 4 5) = q / 3 * 4 + q % 3 + 1 := by
    show q / 3 * 4 + (q % 3 + 1) = _; omega
  have h01 : siteIdx ((⟨q % 3, by omega⟩, ⟨q / 3 + 1, by omega⟩) : TileSite 4 5) = q / 3 * 4 + q % 3 + 4 := by
    show (q / 3 + 1) * 4 + q % 3 = _; omega
  have h11 : siteIdx ((⟨q % 3 + 1, by omega⟩, ⟨q / 3 + 1, by omega⟩) : TileSite 4 5) = q / 3 * 4 + q % 3 + 5 := by
    show (q / 3 + 1) * 4 + (q % 3 + 1) = _; omega
  rw [h00, h10, h01, h11]
  rw [hs_idx ((q / 3) * 4 + q % 3) (by omega),
      hs_idx ((q / 3) * 4 + q % 3 + 1) (by omega),
      hs_idx ((q / 3) * 4 + q % 3 + 4) (by omega),
      hs_idx ((q / 3) * 4 + q % 3 + 5) (by omega)]
  cases (s ((q / 3) * 4 + q % 3)).testBit k <;>
  cases (s ((q / 3) * 4 + q % 3 + 1)).testBit k <;>
  cases (s ((q / 3) * 4 + q % 3 + 4)).testBit k <;>
  cases (s ((q / 3) * 4 + q % 3 + 5)).testBit k <;> rfl

/-- Site index permutation for `flipX4x5`, `flipY4x5`, and `flipXY4x5`. -/
def flipXIdx (i : ℕ) : ℕ := (i / 4) * 4 + (3 - i % 4)
def flipYIdx (i : ℕ) : ℕ := (4 - i / 4) * 4 + i % 4
def flipXYIdx (i : ℕ) : ℕ := (4 - i / 4) * 4 + (3 - i % 4)

theorem laneVal_flipX (s : ℕ → ℕ) (k : ℕ) :
    laneVal (fun i => s (flipXIdx i)) k 20 = flipX4x5 (laneVal s k 20) := by
  apply laneVal_eq_of_testBit (flipX4x5_lt _)
  intro i hi
  let v : TileSite 4 5 := (⟨i % 4, Nat.mod_lt _ (by norm_num)⟩, ⟨i / 4, by omega⟩)
  have hv : siteIdx v = i := by show (i / 4) * 4 + i % 4 = i; omega
  rw [← hv, testBit_flipX4x5, testBit_laneVal]
  have hfx : siteIdx (siteFlipX v) = flipXIdx i := by
    show (i / 4) * 4 + (4 - 1 - i % 4) = (i / 4) * 4 + (3 - i % 4); omega
  rw [hv, hfx, decide_eq_true (by unfold flipXIdx; omega)]; simp

theorem laneVal_flipY (s : ℕ → ℕ) (k : ℕ) :
    laneVal (fun i => s (flipYIdx i)) k 20 = flipY4x5 (laneVal s k 20) := by
  apply laneVal_eq_of_testBit (flipY4x5_lt _)
  intro i hi
  let v : TileSite 4 5 := (⟨i % 4, Nat.mod_lt _ (by norm_num)⟩, ⟨i / 4, by omega⟩)
  have hv : siteIdx v = i := by show (i / 4) * 4 + i % 4 = i; omega
  rw [← hv, testBit_flipY4x5, testBit_laneVal]
  have hfy : siteIdx (siteFlipY v) = flipYIdx i := by
    show (5 - 1 - i / 4) * 4 + i % 4 = (4 - i / 4) * 4 + i % 4; omega
  rw [hv, hfy, decide_eq_true (by unfold flipYIdx; omega)]; simp

theorem laneVal_flipXY (s : ℕ → ℕ) (k : ℕ) :
    laneVal (fun i => s (flipXYIdx i)) k 20 = flipX4x5 (flipY4x5 (laneVal s k 20)) := by
  apply laneVal_eq_of_testBit (flipX4x5_lt _)
  intro i hi
  let v : TileSite 4 5 := (⟨i % 4, Nat.mod_lt _ (by norm_num)⟩, ⟨i / 4, by omega⟩)
  have hv : siteIdx v = i := by show (i / 4) * 4 + i % 4 = i; omega
  rw [← hv, testBit_flipX4x5, testBit_flipY4x5, testBit_laneVal]
  have hfxy : siteIdx (siteFlipY (siteFlipX v)) = flipXYIdx i := by
    show (5 - 1 - i / 4) * 4 + (4 - 1 - i % 4) = (4 - i / 4) * 4 + (3 - i % 4); omega
  rw [hv, hfxy, decide_eq_true (by unfold flipXYIdx; omega)]; simp

/-- Bit-sliced `isCanon4x5` mask over `W` lanes. -/
def bsIsCanon (M : ℕ) (s : ℕ → ℕ) : ℕ :=
  bsCmp M s (fun i => s (flipXIdx i)) 20 M &&&
  bsCmp M s (fun i => s (flipYIdx i)) 20 M &&&
  bsCmp M s (fun i => s (flipXYIdx i)) 20 M

theorem testBit_bsIsCanon {W k : ℕ} (hk : k < W) (s : ℕ → ℕ) :
    (bsIsCanon (allOnes W) s).testBit k = isCanon4x5 (laneVal s k 20) := by
  unfold bsIsCanon isCanon4x5
  rw [Nat.testBit_and, Nat.testBit_and,
      testBit_bsCmp_le hk, testBit_bsCmp_le hk, testBit_bsCmp_le hk,
      laneVal_flipX, laneVal_flipY, laneVal_flipXY]

end BitSlicedOps

/-! ### Part 2: Fast `65536`-Bit Popcount & Exact Canonical Count (`1,417,985`) -/

section CanonCount

/-- Number of set bits in `x` among positions `0..n-1`. -/
def popcountN (n x : ℕ) : ℕ :=
  ∑ i : Fin n, if x.testBit i.val then 1 else 0

theorem card_submasks (n m : ℕ) :
    (Finset.univ.filter (fun a : Fin (2 ^ n) => (a.val &&& m) == a.val)).card = 2 ^ popcountN n m := by
  induction n generalizing m with
  | zero =>
    simp [popcountN]
  | succ n ih =>
    -- Split `a : Fin (2^(n+1))` into low bit `b ∈ {0, 1}` and high `n` bits `a' = a / 2 < 2^n`
    have hbij : (Finset.univ.filter (fun a : Fin (2 ^ (n + 1)) => (a.val &&& m) == a.val)).card =
        (if m.testBit 0 then 2 else 1) *
        (Finset.univ.filter (fun a : Fin (2 ^ n) => (a.val &&& (m / 2)) == a.val)).card := by
      let S := Finset.univ.filter (fun a : Fin (2 ^ (n + 1)) => (a.val &&& m) == a.val)
      let S0 := S.filter (fun a => a.val % 2 = 0)
      let S1 := S.filter (fun a => a.val % 2 = 1)
      have hpart : S.card = S0.card + S1.card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext a; simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro ha; rcases Nat.mod_two_eq_zero_or_one a.val with h | h
            · exact Or.inl ⟨ha, h⟩
            · exact Or.inr ⟨ha, h⟩
          · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
        · rw [Finset.disjoint_left]; intro a ha0 ha1
          simp only [S0, S1, Finset.mem_filter] at ha0 ha1; omega
      have hS0 : S0.card = (Finset.univ.filter (fun a : Fin (2 ^ n) => (a.val &&& (m / 2)) == a.val)).card := by
        refine Finset.card_bij (fun a _ => ⟨a.val / 2, by have := a.isLt; have : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n; omega⟩) ?_ ?_ ?_
        · intro a ha
          simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at ha ⊢
          apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.testBit_and, ← Nat.testBit_succ, ← Nat.testBit_succ]
          have := congrArg (fun z => z.testBit (k + 1)) ha.1
          rwa [Nat.testBit_and] at this
        · intro a ha b hb h
          simp only [Fin.mk.injEq] at h
          simp only [S0, Finset.mem_filter] at ha hb
          exact Fin.ext (by omega)
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at ha
          refine ⟨⟨2 * a.val, by have := a.isLt; have : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n; omega⟩, ?_, ?_⟩
          · simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
            refine ⟨?_, by omega⟩
            apply Nat.eq_of_testBit_eq; intro k
            rw [Nat.testBit_and]
            cases k with
            | zero => simp [Nat.testBit_zero]
            | succ k' =>
              rw [Nat.testBit_succ, Nat.testBit_succ, show 2 * a.val / 2 = a.val by omega]
              have := congrArg (fun z => z.testBit k') ha
              rwa [Nat.testBit_and] at this
          · ext; dsimp; omega
      have hS1 : S1.card = if m.testBit 0 then (Finset.univ.filter (fun a : Fin (2 ^ n) => (a.val &&& (m / 2)) == a.val)).card else 0 := by
        by_cases hm0 : m.testBit 0 = true
        · simp only [hm0, ↓reduceIte]
          refine Finset.card_bij (fun a _ => ⟨a.val / 2, by have := a.isLt; have : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n; omega⟩) ?_ ?_ ?_
          · intro a ha
            simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at ha ⊢
            apply Nat.eq_of_testBit_eq; intro k
            rw [Nat.testBit_and, ← Nat.testBit_succ, ← Nat.testBit_succ]
            have := congrArg (fun z => z.testBit (k + 1)) ha.1
            rwa [Nat.testBit_and] at this
          · intro a ha b hb h
            simp only [Fin.mk.injEq] at h
            simp only [S1, Finset.mem_filter] at ha hb
            exact Fin.ext (by omega)
          · intro a ha
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at ha
            refine ⟨⟨2 * a.val + 1, by have := a.isLt; have : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n; omega⟩, ?_, ?_⟩
            · simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq]
              refine ⟨?_, by omega⟩
              apply Nat.eq_of_testBit_eq; intro k
              rw [Nat.testBit_and]
              cases k with
              | zero =>
                rw [Nat.testBit_zero, hm0]; simp
              | succ k' =>
                rw [Nat.testBit_succ, Nat.testBit_succ, show (2 * a.val + 1) / 2 = a.val by omega]
                have := congrArg (fun z => z.testBit k') ha
                rwa [Nat.testBit_and] at this
            · ext; dsimp; omega
        · have hmf : m.testBit 0 = false := Bool.eq_false_iff.mpr hm0
          simp only [hmf, Bool.false_eq_true, ↓reduceIte]
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro a ha
          simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq] at ha
          have h0 := congrArg (fun z => z.testBit 0) ha.1
          rw [Nat.testBit_and, hmf, Bool.and_false, Nat.testBit_zero, ha.2] at h0
          simp at h0
      rw [hpart, hS0, hS1]
      split_ifs <;> ring
    rw [hbij, ih (m / 2)]
    have hpop : popcountN (n + 1) m = (if m.testBit 0 then 1 else 0) + popcountN n (m / 2) := by
      unfold popcountN
      rw [Fin.sum_univ_succ]
      congr 1
      apply Finset.sum_congr rfl; intro i _
      simp [Nat.testBit_succ]
    rw [hpop, pow_add]
    split_ifs <;> simp

/-- Exact GMP-SWAR popcount of a `65536`-bit word in ~20 bitwise ops + 1 multiply! -/
def popcount65536 (x : ℕ) : ℕ :=
  let m1 := lowBitMaskPow2 2 15                    -- 0x5555...
  let m2 := lowBitMaskPow2 4 14 * 3                -- 0x3333...
  let m4 := lowBitMaskPow2 8 13 * 15               -- 0x0F0F...
  let m8 := lowBitMaskPow2 16 12 * 255             -- 0x00FF...
  let m16 := lowBitMaskPow2 32 11 * 65535          -- 0x0000FFFF...
  let m32 := lowBitMaskPow2 64 10 * ((1 <<< 32) - 1)
  let x := (x &&& m1) + ((x >>> 1) &&& m1)
  let x := (x &&& m2) + ((x >>> 2) &&& m2)
  let x := (x &&& m4) + ((x >>> 4) &&& m4)
  let x := (x &&& m8) + ((x >>> 8) &&& m8)
  let x := (x &&& m16) + ((x >>> 16) &&& m16)
  let x := (x &&& m32) + ((x >>> 32) &&& m32)
  -- Sum the 1024 64-bit lanes via one multiplication by `lowBitMaskPow2 64 10`
  ((x * lowBitMaskPow2 64 10) >>> (64 * 1023)) % (1 <<< 64)

/-- Helper: lane `i` of `(x &&& m) + ((x >>> w) &&& m)` where `m` selects even `w`-bit lanes. -/
private theorem lane_swar_step {w e : ℕ} (hw : 0 < w) (x : ℕ)
    (hx : ∀ i < 2 ^ (e + 1), lane w i x ≤ 2 ^ (w - 1)) :
    let m := lowBitMaskPow2 (2 * w) e * ((1 <<< w) - 1)
    let y := (x &&& m) + ((x >>> w) &&& m)
    ∀ i < 2 ^ e, lane (2 * w) i y = lane w (2 * i) x + lane w (2 * i + 1) x := by
  intro m y i hi
  -- Each `(2*w)`-bit lane `i` of `x &&& m` is `lane w (2*i) x` (< 2^w),
  -- and lane `i` of `(x >>> w) &&& m` is `lane w (2*i + 1) x` (< 2^w).
  -- Their sum is `≤ 2^(w-1) + 2^(w-1) = 2^w ≤ 2^(2*w) - 1` (since `w ≥ 1`), so zero carry!
  have hm_bit : ∀ k, m.testBit k = (decide (k / (2 * w) < 2 ^ e) && decide (k % (2 * w) < w)) := by
    intro k
    have hpos : 0 < w := hw
    have hpos2 : 0 < 2 * w := by omega
    have hstrided : ∀ j, (lowBitMaskPow2 (2 * w) e).testBit j = true →
        j / w < 2 ^ (e + 1) ∧ j % w = 0 := by
      intro j hj
      rw [testBit_lowBitMaskPow2 hpos2] at hj
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
      have hlt : j < 2 ^ e * (2 * w) := (Nat.div_lt_iff_lt_mul hpos2).mp hj.1
      refine ⟨(Nat.div_lt_iff_lt_mul hpos).mpr (by rw [pow_succ]; linarith), ?_⟩
      exact Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_mul_left w 2) (Nat.dvd_of_mod_eq_zero hj.2))
    dsimp only [m]
    rw [Nat.shiftLeft_eq, one_mul, testBit_mul_two_pow_sub_one_of_strided hpos hstrided k,
        testBit_lowBitMaskPow2 hpos2]
    have hdiv2 : w * (k / w) / (2 * w) = k / (2 * w) := by
      rw [show 2 * w = w * 2 by ring, Nat.mul_div_mul_left _ _ hpos, Nat.div_div_eq_div_mul]
    have hmod2 : w * (k / w) % (2 * w) = 0 ↔ k % (2 * w) < w := by
      rw [show 2 * w = w * 2 by ring, Nat.mul_mod_mul_left]
      have hiff : (k / w) % 2 = 0 ↔ k % (w * 2) < w := by
        have hk : k % (w * 2) = w * ((k / w) % 2) + k % w := by
          have h1 := (Nat.div_add_mod k w).symm
          have h2 := (Nat.div_add_mod (k / w) 2).symm
          have h3 : k = (w * 2) * (k / w / 2) + (w * ((k / w) % 2) + k % w) := by
            calc k = w * (2 * (k / w / 2) + (k / w) % 2) + k % w := by rw [← h2]; exact h1
              _ = _ := by ring
          have hlt : w * ((k / w) % 2) + k % w < w * 2 := by
            have ha : (k / w) % 2 ≤ 1 := by omega
            have hb : k % w < w := Nat.mod_lt _ hpos
            nlinarith
          conv_lhs => rw [h3]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        rw [hk]
        have hb : k % w < w := Nat.mod_lt _ hpos
        rcases Nat.mod_two_eq_zero_or_one (k / w) with h | h <;> simp [h, hb] <;> omega
      exact ⟨fun h => hiff.mp ((mul_eq_zero.mp h).resolve_left (Nat.ne_of_gt hpos)),
             fun h => by rw [hiff.mpr h, mul_zero]⟩
    rw [hdiv2]
    by_cases h1 : k / (2 * w) < 2 ^ e <;> by_cases h2 : k % (2 * w) < w <;> simp [h1, h2, hmod2]
  have hlane_a : ∀ j, lane (2 * w) j (x &&& m) = if j < 2 ^ e then lane w (2 * j) x else 0 := by
    intro j
    apply Nat.eq_of_testBit_eq; intro b
    unfold lane
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
        Nat.testBit_and, hm_bit]
    by_cases hb2 : b < 2 * w
    · simp only [hb2, decide_true, Bool.true_and]
      have hdiv : (2 * w * j + b) / (2 * w) = j := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb2, add_zero]
      have hmod : (2 * w * j + b) % (2 * w) = b := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb2]
      rw [hdiv, hmod]
      by_cases hj : j < 2 ^ e
      · simp only [hj, decide_true, Bool.true_and, ↓reduceIte]
        rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, show w * (2 * j) + b = 2 * w * j + b by ring]
        by_cases hbw : b < w <;> simp [hbw]
      · simp [hj]
    · simp only [hb2, decide_false, Bool.false_and]
      split_ifs
      · rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow]; simp [show ¬(b < w) by omega]
      · simp
  have hlane_b : ∀ j, lane (2 * w) j ((x >>> w) &&& m) = if j < 2 ^ e then lane w (2 * j + 1) x else 0 := by
    intro j
    apply Nat.eq_of_testBit_eq; intro b
    unfold lane
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
        Nat.testBit_and, Nat.testBit_shiftRight, hm_bit]
    by_cases hb2 : b < 2 * w
    · simp only [hb2, decide_true, Bool.true_and]
      have hdiv : (2 * w * j + b) / (2 * w) = j := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb2, add_zero]
      have hmod : (2 * w * j + b) % (2 * w) = b := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb2]
      rw [hdiv, hmod]
      by_cases hj : j < 2 ^ e
      · simp only [hj, decide_true, Bool.true_and, ↓reduceIte]
        rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
            show w * (2 * j + 1) + b = w + (2 * w * j + b) by ring]
        by_cases hbw : b < w <;> simp [hbw]
      · simp [hj]
    · simp only [hb2, decide_false, Bool.false_and]
      split_ifs
      · rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow]; simp [show ¬(b < w) by omega]
      · simp
  -- Bound `m < 2 ^ (2 * w * 2 ^ e)` so both summands are `< 2 ^ (2 * w * 2 ^ e)`
  have hm_lt : m < 2 ^ (2 * w * 2 ^ e) := by
    by_contra hge
    have hge' : 2 ^ (2 * w * 2 ^ e) ≤ m := Nat.le_of_not_lt hge
    have hne : m / 2 ^ (2 * w * 2 ^ e) ≠ 0 := Nat.ne_of_gt (Nat.div_pos hge' (Nat.two_pow_pos _))
    have hex : ∃ j, (m / 2 ^ (2 * w * 2 ^ e)).testBit j = true := by
      by_contra hall; push Not at hall; apply hne; apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.zero_testBit]; exact Bool.eq_false_iff.mpr (hall j)
    rcases hex with ⟨j, hj⟩
    have hb : m.testBit (2 * w * 2 ^ e + j) = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq, pow_add, ← Nat.div_div_eq_div_mul]
      rw [Nat.testBit_eq_decide_div_mod_eq] at hj; exact hj
    rw [hm_bit] at hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    have : 2 ^ e ≤ (2 * w * 2 ^ e + j) / (2 * w) := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
    omega
  have hxa : x &&& m < 2 ^ (2 * w * 2 ^ e) := lt_of_le_of_lt Nat.and_le_right hm_lt
  have hxb : (x >>> w) &&& m < 2 ^ (2 * w * 2 ^ e) := lt_of_le_of_lt Nat.and_le_right hm_lt
  have hnoc : ∀ j < 2 ^ e, lane (2 * w) j (x &&& m) + lane (2 * w) j ((x >>> w) &&& m) < 2 ^ (2 * w) := by
    intro j hje
    rw [hlane_a j, hlane_b j, if_pos hje, if_pos hje]
    have h1 := hx (2 * j) (by rw [pow_succ]; linarith)
    have h2 := hx (2 * j + 1) (by rw [pow_succ]; linarith)
    have hpow : 2 ^ (w - 1) + 2 ^ (w - 1) = 2 ^ w := by
      have hw1 : w = (w - 1) + 1 := by omega
      conv_rhs => rw [hw1, pow_succ]
      ring
    have hlt : 2 ^ w < 2 ^ (2 * w) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hadd := (lane_add_no_carry (B := 2 * w) (L := 2 ^ e) hxa hxb hnoc).2 i hi
  rw [hadd, hlane_a i, hlane_b i, if_pos hi, if_pos hi]

/-- Lane `N - 1` of `x * lowBitMaskPow2 W e` equals `∑ i < 2^e, lane W i x` when no carry occurs! -/
private theorem lane_mul_lowBitMaskPow2 {W e : ℕ} (hW : 0 < W) (x : ℕ)
    (hx_hi : x < 2 ^ (W * 2 ^ e))
    (hsum : ∑ i : Fin (2 ^ e), lane W i.val x < 2 ^ W) :
    lane W (2 ^ e - 1) (x * lowBitMaskPow2 W e) = ∑ i : Fin (2 ^ e), lane W i.val x := by
  -- Express `x = ∑ i < 2^e, lane W i x * 2^(W * i)` and `lowBitMaskPow2 W e = ∑ j < 2^e, 2^(W * j)`.
  have hmask : lowBitMaskPow2 W e = ∑ j : Fin (2 ^ e), 2 ^ (W * j.val) := by
    clear hx_hi hsum
    induction e with
    | zero => simp [lowBitMaskPow2]
    | succ e ih =>
      unfold lowBitMaskPow2
      dsimp only
      rw [ih, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul]
      -- Disjoint bit ranges: `< W * 2^e` vs `≥ W * 2^e`
      have hdisj_or : ∀ a b, a < 2 ^ (W * 2 ^ e) → a ||| (b * 2 ^ (W * 2 ^ e)) = a + b * 2 ^ (W * 2 ^ e) := by
        intro a b ha
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_or]
        by_cases hk : k < W * 2 ^ e
        · have hb0 : (b * 2 ^ (W * 2 ^ e)).testBit k = false := by
            rw [Nat.testBit_eq_decide_div_mod_eq]
            have hpow : 2 ^ (W * 2 ^ e) = 2 ^ k * 2 ^ (W * 2 ^ e - k) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hk)]
            rw [hpow, show b * (2 ^ k * 2 ^ (W * 2 ^ e - k)) = 2 ^ k * (b * 2 ^ (W * 2 ^ e - k)) by ring,
                Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)]
            have hd : 2 ∣ 2 ^ (W * 2 ^ e - k) := dvd_pow_self 2 (by omega)
            rcases hd with ⟨c, hc⟩
            rw [hc, show b * (2 * c) = 2 * (b * c) by ring, Nat.mul_mod_right]; rfl
          rw [hb0, Bool.or_false]
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 2 ^ (W * 2 ^ e) = 2 ^ k * 2 ^ (W * 2 ^ e - k) := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hk)]
          have h1 : (a + b * 2 ^ (W * 2 ^ e)) / 2 ^ k = a / 2 ^ k + b * 2 ^ (W * 2 ^ e - k) := by
            rw [hpow, show b * (2 ^ k * 2 ^ (W * 2 ^ e - k)) = 2 ^ k * (b * 2 ^ (W * 2 ^ e - k)) by ring,
                Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos k), Nat.add_comm]
          have hd : 2 ∣ 2 ^ (W * 2 ^ e - k) := dvd_pow_self 2 (by omega)
          rcases hd with ⟨c, hc⟩
          rw [h1, hc, show b * (2 * c) = 2 * (b * c) by ring, Nat.add_mul_mod_self_left]
        · have hge : W * 2 ^ e ≤ k := Nat.le_of_not_lt hk
          have ha0 : a.testBit k = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hge))
          rw [ha0, Bool.false_or]
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hpow : 2 ^ k = 2 ^ (W * 2 ^ e) * 2 ^ (k - W * 2 ^ e) := by rw [← pow_add, Nat.add_sub_of_le hge]
          rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
          have hdiv1 : (a + b * 2 ^ (W * 2 ^ e)) / 2 ^ (W * 2 ^ e) = b := by
            rw [Nat.add_comm, Nat.mul_comm b _, Nat.mul_add_div (Nat.two_pow_pos _),
                Nat.div_eq_of_lt ha, add_zero]
          have hdiv2 : (b * 2 ^ (W * 2 ^ e)) / 2 ^ (W * 2 ^ e) = b :=
            Nat.mul_div_cancel b (Nat.two_pow_pos _)
          rw [hdiv1, hdiv2]
      have hlt_lhs : ∑ j : Fin (2 ^ e), 2 ^ (W * j.val) < 2 ^ (W * 2 ^ e) := by
        rw [← ih]
        have hlt_pow : ∀ f, lowBitMaskPow2 W f < 2 ^ (W * 2 ^ f) := by
          intro f
          by_contra hge
          have hge' : 2 ^ (W * 2 ^ f) ≤ lowBitMaskPow2 W f := Nat.le_of_not_lt hge
          have hne : lowBitMaskPow2 W f / 2 ^ (W * 2 ^ f) ≠ 0 :=
            Nat.ne_of_gt (Nat.div_pos hge' (Nat.two_pow_pos _))
          have hex : ∃ j, (lowBitMaskPow2 W f / 2 ^ (W * 2 ^ f)).testBit j = true := by
            by_contra hall; push Not at hall; apply hne; apply Nat.eq_of_testBit_eq; intro j
            rw [Nat.zero_testBit]; exact Bool.eq_false_iff.mpr (hall j)
          rcases hex with ⟨j, hj⟩
          have hb : (lowBitMaskPow2 W f).testBit (W * 2 ^ f + j) = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq, pow_add, ← Nat.div_div_eq_div_mul]
            rw [Nat.testBit_eq_decide_div_mod_eq] at hj; exact hj
          rw [testBit_lowBitMaskPow2 hW] at hb
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
          have : 2 ^ f ≤ (W * 2 ^ f + j) / W := (Nat.le_div_iff_mul_le hW).mpr (by nlinarith)
          omega
        exact hlt_pow e
      rw [hdisj_or _ _ hlt_lhs, Finset.sum_mul]
      -- Split `Fin (2^(e+1))` into `< 2^e` and `≥ 2^e`
      rw [show 2 ^ (e + 1) = 2 ^ e + 2 ^ e by rw [pow_succ]; ring]
      rw [Fin.sum_univ_add]
      congr 1
      apply Finset.sum_congr rfl; intro j _
      rw [← pow_add]; congr 1; dsimp; ring
  have hx_decomp : x = ∑ i : Fin (2 ^ e), lane W i.val x * 2 ^ (W * i.val) := by
    have hrec : ∀ N z, z < 2 ^ (W * N) → z = ∑ i : Fin N, lane W i.val z * 2 ^ (W * i.val) := by
      intro N
      induction N with
      | zero => intro z hz; simp at hz; simp [hz]
      | succ N ih =>
        intro z hz
        rw [Fin.sum_univ_castSucc]
        have hq : z / 2 ^ (W * N) = lane W N z := by
          unfold lane
          rw [Nat.shiftLeft_eq, one_mul, Nat.shiftRight_eq_div_pow]
          have hlt : z / 2 ^ (W * N) < 2 ^ W := by
            rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
                show W + W * N = W * (N + 1) by ring]; exact hz
          exact (Nat.mod_eq_of_lt hlt).symm
        have hr_lt : z % 2 ^ (W * N) < 2 ^ (W * N) := Nat.mod_lt _ (Nat.two_pow_pos _)
        have hlane_r : ∀ i : Fin N, lane W i.val (z % 2 ^ (W * N)) = lane W i.val z := by
          intro i
          apply Nat.eq_of_testBit_eq; intro b
          unfold lane
          rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
              Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow]
          by_cases hb : b < W
          · have hlt : W * i.val + b < W * N := by
              have := i.isLt; nlinarith
            simp [hb, hlt]
          · simp [hb]
        calc z = z % 2 ^ (W * N) + (z / 2 ^ (W * N)) * 2 ^ (W * N) := by
              have := Nat.div_add_mod z (2 ^ (W * N)); linarith
          _ = (∑ i : Fin N, lane W i.val (z % 2 ^ (W * N)) * 2 ^ (W * i.val)) + lane W N z * 2 ^ (W * N) := by
              rw [← ih _ hr_lt, hq]
          _ = _ := by congr 1; apply Finset.sum_congr rfl; intro i _; rw [hlane_r i]; rfl
    exact hrec (2 ^ e) x hx_hi
  -- Now split `x * lowBitMaskPow2 W e` into terms with `i + j < 2^e - 1`, `i + j = 2^e - 1`, and `i + j ≥ 2^e`!
  set N := 2 ^ e
  have hN : 0 < N := Nat.two_pow_pos e
  have hprod : x * lowBitMaskPow2 W e =
      ∑ i : Fin N, ∑ j : Fin N, lane W i.val x * 2 ^ (W * (i.val + j.val)) := by
    conv_lhs => rw [hx_decomp, hmask]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [mul_assoc, ← pow_add, mul_add]
  -- Partition `Fin N × Fin N` into `lo (i+j < N-1)`, `mid (i+j = N-1)`, `hi (i+j ≥ N)`
  let P := (Finset.univ : Finset (Fin N × Fin N))
  let Plo := P.filter (fun p => p.1.val + p.2.val < N - 1)
  let Pmid := P.filter (fun p => p.1.val + p.2.val = N - 1)
  let Phi := P.filter (fun p => N ≤ p.1.val + p.2.val)
  have hPsplit : x * lowBitMaskPow2 W e =
      (∑ p ∈ Plo, lane W p.1.val x * 2 ^ (W * (p.1.val + p.2.val))) +
      (∑ p ∈ Pmid, lane W p.1.val x * 2 ^ (W * (p.1.val + p.2.val))) +
      (∑ p ∈ Phi, lane W p.1.val x * 2 ^ (W * (p.1.val + p.2.val))) := by
    rw [hprod, ← Finset.sum_product', Finset.univ_product_univ]
    have hdisj1 : Disjoint Plo Pmid := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Plo, Pmid, Finset.mem_filter] at h1 h2; omega
    have hdisj2 : Disjoint (Plo ∪ Pmid) Phi := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Plo, Pmid, Phi, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    rw [← Finset.sum_union hdisj1, ← Finset.sum_union hdisj2]
    congr 1; ext p
    simp only [Plo, Pmid, Phi, P, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, true_iff]
    have hN1 : 1 ≤ N := hN
    omega
  have hmid : ∑ p ∈ Pmid, lane W p.1.val x * 2 ^ (W * (p.1.val + p.2.val)) =
      (∑ i : Fin N, lane W i.val x) * 2 ^ (W * (N - 1)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p1 hp1 p2 hp2 h
      simp only [Pmid, Finset.mem_filter] at hp1 hp2
      exact Prod.ext h (Fin.ext (by omega))
    · intro i _
      refine ⟨(i, ⟨N - 1 - i.val, by have := i.isLt; omega⟩), ?_, rfl⟩
      simp only [Pmid, P, Finset.mem_filter, Finset.mem_univ, true_and]; have hi := i.isLt; omega
    · intro p hp
      simp only [Pmid, Finset.mem_filter] at hp
      rw [hp.2]
  have hhi : ∃ Q, ∑ p ∈ Phi, lane W p.1.val x * 2 ^ (W * (p.1.val + p.2.val)) = Q * 2 ^ (W * N) := by
    refine ⟨∑ p ∈ Phi, lane W p.1.val x * 2 ^ (W * (p.1.val + p.2.val - N)), ?_⟩
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro p hp
    simp only [Phi, Finset.mem_filter] at hp
    rw [mul_assoc, ← pow_add]
    congr 2; have hle : N ≤ p.1.val + p.2.val := hp.2; rw [show W * (p.1.val + p.2.val - N) + W * N = W * (p.1.val + p.2.val - N + N) by ring, Nat.sub_add_cancel hle]
  have hlo : ∑ p ∈ Plo, lane W p.1.val x * 2 ^ (W * (p.1.val + p.2.val)) < 2 ^ (W * (N - 1)) := by
    -- Group by `s = i + j < N - 1`: for each `s`, sum of `lane W i x ≤ ∑ i, lane W i x < 2^W`,
    -- wait: ∑_{s < N-1} (2^W - 1) * 2^(W*s) = 2^(W*(N-1)) - 1 < 2^(W*(N-1))!
    have hbyS : ∑ p ∈ Plo, lane W p.1.val x * 2 ^ (W * (p.1.val + p.2.val)) =
        ∑ s : Fin (N - 1), (∑ p ∈ Plo.filter (fun p => p.1.val + p.2.val = s.val), lane W p.1.val x) * 2 ^ (W * s.val) := by
      have h1 : ∀ s : Fin (N - 1),
          (∑ p ∈ Plo.filter (fun p => p.1.val + p.2.val = s.val), lane W p.1.val x) * 2 ^ (W * s.val) =
          ∑ p ∈ Plo.filter (fun p => p.1.val + p.2.val = s.val), lane W p.1.val x * 2 ^ (W * (p.1.val + p.2.val)) := by
        intro s; rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro p hp
        simp only [Finset.mem_filter] at hp; rw [hp.2]
      simp_rw [h1]
      rw [← Finset.sum_biUnion]
      · congr 1; ext p
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, Plo, P]
        constructor
        · intro hp; exact ⟨⟨p.1.val + p.2.val, hp⟩, hp, rfl⟩
        · rintro ⟨_, hp, _⟩; exact hp
      · intro s1 _ s2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro p h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact hne (Fin.ext (by omega))
    rw [hbyS]
    have hcoeff : ∀ s : Fin (N - 1),
        ∑ p ∈ Plo.filter (fun p => p.1.val + p.2.val = s.val), lane W p.1.val x ≤ 2 ^ W - 1 := by
      intro s
      have hle : ∑ p ∈ Plo.filter (fun p => p.1.val + p.2.val = s.val), lane W p.1.val x ≤
          ∑ i : Fin N, lane W i.val x := by
        have hinj : ∀ p1 ∈ Plo.filter (fun p => p.1.val + p.2.val = s.val),
            ∀ p2 ∈ Plo.filter (fun p => p.1.val + p.2.val = s.val), p1.1 = p2.1 → p1 = p2 := by
          intro p1 h1 p2 h2 h
          simp only [Finset.mem_filter] at h1 h2
          exact Prod.ext h (Fin.ext (by omega))
        calc ∑ p ∈ Plo.filter (fun p => p.1.val + p.2.val = s.val), lane W p.1.val x
            = ∑ i ∈ (Plo.filter (fun p => p.1.val + p.2.val = s.val)).image Prod.fst, lane W i.val x := by
              rw [Finset.sum_image (fun a ha b hb h => hinj a ha b hb h)]
          _ ≤ ∑ i : Fin N, lane W i.val x :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      omega
    have hgeom : ∀ M, ∑ s : Fin M, (2 ^ W - 1) * 2 ^ (W * s.val) + 1 = 2 ^ (W * M) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Fin.sum_univ_castSucc]
        have h1 : 1 ≤ 2 ^ W := Nat.one_le_two_pow
        calc (∑ s : Fin M, (2 ^ W - 1) * 2 ^ (W * s.val)) + (2 ^ W - 1) * 2 ^ (W * M) + 1
            = ((∑ s : Fin M, (2 ^ W - 1) * 2 ^ (W * s.val)) + 1) + (2 ^ W - 1) * 2 ^ (W * M) := by omega
          _ = 2 ^ (W * M) + (2 ^ W - 1) * 2 ^ (W * M) := by rw [ih]
          _ = (1 + (2 ^ W - 1)) * 2 ^ (W * M) := by ring
          _ = 2 ^ W * 2 ^ (W * M) := by rw [Nat.add_sub_of_le h1]
          _ = 2 ^ (W * (M + 1)) := by rw [← pow_add, show W + W * M = W * (M + 1) by ring]
    have hle_sum : ∑ s : Fin (N - 1),
        (∑ p ∈ Plo.filter (fun p => p.1.val + p.2.val = s.val), lane W p.1.val x) * 2 ^ (W * s.val) ≤
        ∑ s : Fin (N - 1), (2 ^ W - 1) * 2 ^ (W * s.val) :=
      Finset.sum_le_sum (fun s _ => Nat.mul_le_mul_right _ (hcoeff s))
    have hg := hgeom (N - 1)
    omega
  rcases hhi with ⟨Q, hQ⟩
  rw [hPsplit, hmid, hQ]
  set L := ∑ p ∈ Plo, lane W p.1.val x * 2 ^ (W * (p.1.val + p.2.val))
  set S := ∑ i : Fin N, lane W i.val x
  unfold lane
  rw [Nat.shiftLeft_eq, one_mul, Nat.shiftRight_eq_div_pow]
  have hpowN : 2 ^ (W * N) = 2 ^ (W * (N - 1)) * 2 ^ W := by
    rw [← pow_add]; congr 1; rw [show W * (N - 1) + W = W * (N - 1 + 1) by ring, Nat.sub_add_cancel hN]
  rw [hpowN]
  have hdiv : (L + S * 2 ^ (W * (N - 1)) + Q * (2 ^ (W * (N - 1)) * 2 ^ W)) / 2 ^ (W * (N - 1)) =
      S + Q * 2 ^ W := by
    have h1 : L + S * 2 ^ (W * (N - 1)) + Q * (2 ^ (W * (N - 1)) * 2 ^ W) =
        2 ^ (W * (N - 1)) * (S + Q * 2 ^ W) + L := by ring
    rw [h1, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hlo, add_zero]
  change (L + S * 2 ^ (W * (N - 1)) + Q * (2 ^ (W * (N - 1)) * 2 ^ W)) / 2 ^ (W * (N - 1)) % 2 ^ W = S
  rw [hdiv, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsum]

theorem popcount65536_eq (x : ℕ) (hx : x < 2 ^ 65536) :
    popcount65536 x = popcountN 65536 x := by
  unfold popcount65536
  -- Step 0: 1-bit lanes of `x`
  have h0 : ∀ i < 2 ^ 16, lane 1 i x = if x.testBit i then 1 else 0 := by
    intro i _
    unfold lane
    rw [Nat.shiftLeft_eq, one_mul, pow_one, one_mul, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with h | h <;> simp [h]
  have hb0 : ∀ i < 2 ^ 16, lane 1 i x ≤ 2 ^ 0 := by
    intro i hi; rw [h0 i hi]; split_ifs <;> norm_num
  -- Apply `lane_swar_step` 6 times: 1 → 2 → 4 → 8 → 16 → 32 → 64 bits
  set x1 := (x &&& lowBitMaskPow2 2 15) + ((x >>> 1) &&& lowBitMaskPow2 2 15)
  have h1 : ∀ i < 2 ^ 15, lane 2 i x1 = lane 1 (2 * i) x + lane 1 (2 * i + 1) x := by
    have := lane_swar_step (w := 1) (e := 15) (by norm_num) x hb0
    simpa [x1] using this
  have hb1 : ∀ i < 2 ^ 15, lane 2 i x1 ≤ 2 ^ 1 := by
    intro i hi; rw [h1 i hi]
    have h_a := hb0 (2 * i) (by omega); have h_b := hb0 (2 * i + 1) (by omega); norm_num at h_a h_b; omega
  set x2 := (x1 &&& (lowBitMaskPow2 4 14 * 3)) + ((x1 >>> 2) &&& (lowBitMaskPow2 4 14 * 3))
  have h2 : ∀ i < 2 ^ 14, lane 4 i x2 = lane 2 (2 * i) x1 + lane 2 (2 * i + 1) x1 := by
    have := lane_swar_step (w := 2) (e := 14) (by norm_num) x1 hb1
    simpa [x2] using this
  have hb2 : ∀ i < 2 ^ 14, lane 4 i x2 ≤ 2 ^ 3 := by
    intro i hi; rw [h2 i hi]
    have := hb1 (2 * i) (by omega); have := hb1 (2 * i + 1) (by omega); omega
  set x4 := (x2 &&& (lowBitMaskPow2 8 13 * 15)) + ((x2 >>> 4) &&& (lowBitMaskPow2 8 13 * 15))
  have h4 : ∀ i < 2 ^ 13, lane 8 i x4 = lane 4 (2 * i) x2 + lane 4 (2 * i + 1) x2 := by
    have := lane_swar_step (w := 4) (e := 13) (by norm_num) x2 hb2
    simpa [x4] using this
  have hb4 : ∀ i < 2 ^ 13, lane 8 i x4 ≤ 2 ^ 7 := by
    intro i hi; rw [h4 i hi]
    have := hb2 (2 * i) (by omega); have := hb2 (2 * i + 1) (by omega); omega
  set x8 := (x4 &&& (lowBitMaskPow2 16 12 * 255)) + ((x4 >>> 8) &&& (lowBitMaskPow2 16 12 * 255))
  have h8 : ∀ i < 2 ^ 12, lane 16 i x8 = lane 8 (2 * i) x4 + lane 8 (2 * i + 1) x4 := by
    have := lane_swar_step (w := 8) (e := 12) (by norm_num) x4 hb4
    simpa [x8] using this
  have hb8 : ∀ i < 2 ^ 12, lane 16 i x8 ≤ 2 ^ 15 := by
    intro i hi; rw [h8 i hi]
    have := hb4 (2 * i) (by omega); have := hb4 (2 * i + 1) (by omega); omega
  set x16 := (x8 &&& (lowBitMaskPow2 32 11 * 65535)) + ((x8 >>> 16) &&& (lowBitMaskPow2 32 11 * 65535))
  have h16 : ∀ i < 2 ^ 11, lane 32 i x16 = lane 16 (2 * i) x8 + lane 16 (2 * i + 1) x8 := by
    have := lane_swar_step (w := 16) (e := 11) (by norm_num) x8 hb8
    simpa [x16] using this
  have hb16 : ∀ i < 2 ^ 11, lane 32 i x16 ≤ 2 ^ 31 := by
    intro i hi; rw [h16 i hi]
    have := hb8 (2 * i) (by omega); have := hb8 (2 * i + 1) (by omega); omega
  set x32 := (x16 &&& (lowBitMaskPow2 64 10 * ((1 <<< 32) - 1))) +
             ((x16 >>> 32) &&& (lowBitMaskPow2 64 10 * ((1 <<< 32) - 1)))
  have h32 : ∀ i < 2 ^ 10, lane 64 i x32 = lane 32 (2 * i) x16 + lane 32 (2 * i + 1) x16 := by
    have := lane_swar_step (w := 32) (e := 10) (by norm_num) x16 hb16
    simpa [x32] using this
  -- Bound `x32 < 2 ^ 65536`: both summands are `< 2 ^ (65536 - 32)` so sum `< 2 ^ 65536`!
  have hm32_lt : lowBitMaskPow2 64 10 * ((1 <<< 32) - 1) < 2 ^ 65535 := by
    have hbit : ∀ k ≥ 65535, (lowBitMaskPow2 64 10 * ((1 <<< 32) - 1)).testBit k = false := by
      intro k hk
      have hstrided : ∀ j, (lowBitMaskPow2 64 10).testBit j = true → j / 32 < 2048 ∧ j % 32 = 0 := by
        intro j hj
        rw [testBit_lowBitMaskPow2 (by norm_num)] at hj
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
        exact ⟨by omega, by omega⟩
      rw [Nat.shiftLeft_eq, one_mul, testBit_mul_two_pow_sub_one_of_strided (by norm_num) hstrided k,
          testBit_lowBitMaskPow2 (by norm_num)]
      have h1 : 32 * (k / 32) ≥ 65504 := by omega
      have h2 : 32 * (k / 32) / 64 ≥ 1023 := by omega
      -- Wait: 65535 / 32 = 2047, 2047 * 32 = 65504, 65504 / 64 = 1023 < 1024! So k = 65535 HAS bit 65535 = 0 ONLY because 65504 % 64 = 32 ≠ 0!
      have h3 : 32 * (k / 32) / 64 < 2 ^ 10 → 32 * (k / 32) % 64 ≠ 0 := by intro _; omega
      by_cases hlt : 32 * (k / 32) / 64 < 2 ^ 10
      · simp [hlt, h3 hlt]
      · rw [decide_eq_false hlt, Bool.false_and]
    by_contra hge
    have hge' : 2 ^ 65535 ≤ lowBitMaskPow2 64 10 * ((1 <<< 32) - 1) := Nat.le_of_not_lt hge
    have hne : lowBitMaskPow2 64 10 * ((1 <<< 32) - 1) / 2 ^ 65535 ≠ 0 :=
      Nat.ne_of_gt (Nat.div_pos hge' (Nat.two_pow_pos _))
    have hex : ∃ j, (lowBitMaskPow2 64 10 * ((1 <<< 32) - 1) / 2 ^ 65535).testBit j = true := by
      by_contra hall; push Not at hall; apply hne; apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.zero_testBit]; exact Bool.eq_false_iff.mpr (hall j)
    rcases hex with ⟨j, hj⟩
    have hb : (lowBitMaskPow2 64 10 * ((1 <<< 32) - 1)).testBit (65535 + j) = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq, pow_add, ← Nat.div_div_eq_div_mul]
      rw [Nat.testBit_eq_decide_div_mod_eq] at hj; exact hj
    rw [hbit (65535 + j) (by omega)] at hb; exact Bool.false_ne_true hb
  have hx32_lt : x32 < 2 ^ (64 * 2 ^ 10) := by
    have h1lt : x16 &&& (lowBitMaskPow2 64 10 * ((1 <<< 32) - 1)) < 2 ^ 65535 :=
      lt_of_le_of_lt Nat.and_le_right hm32_lt
    have h2lt : (x16 >>> 32) &&& (lowBitMaskPow2 64 10 * ((1 <<< 32) - 1)) < 2 ^ 65535 :=
      lt_of_le_of_lt Nat.and_le_right hm32_lt
    have hpow : 2 ^ (64 * 2 ^ 10) = 2 ^ 65535 + 2 ^ 65535 := by
      rw [show 64 * 2 ^ 10 = 65535 + 1 by norm_num, pow_succ]; ring
    dsimp only [x32]; omega
  -- Helper to collapse adjacent-pair sums using `Finset.range` (zero `Fin` unfolding!)
  have hpair : ∀ (n : ℕ) (f : ℕ → ℕ),
      ∑ i ∈ Finset.range n, (f (2 * i) + f (2 * i + 1)) = ∑ i ∈ Finset.range (2 * n), f i := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ]
      omega
  have hsum_eq : ∑ i : Fin (2 ^ 10), lane 64 i.val x32 = popcountN 65536 x := by
    rw [Fin.sum_univ_eq_sum_range (fun i => lane 64 i x32)]
    have hstep1 : ∑ i ∈ Finset.range (2 ^ 10), lane 64 i x32 =
        ∑ i ∈ Finset.range (2 ^ 11), lane 32 i x16 := by
      rw [Finset.sum_congr rfl (fun i hi => h32 i (Finset.mem_range.mp hi)), hpair (2 ^ 10) (fun j => lane 32 j x16)]; rfl
    have hstep2 : ∑ i ∈ Finset.range (2 ^ 11), lane 32 i x16 =
        ∑ i ∈ Finset.range (2 ^ 12), lane 16 i x8 := by
      rw [Finset.sum_congr rfl (fun i hi => h16 i (Finset.mem_range.mp hi)), hpair (2 ^ 11) (fun j => lane 16 j x8)]; rfl
    have hstep3 : ∑ i ∈ Finset.range (2 ^ 12), lane 16 i x8 =
        ∑ i ∈ Finset.range (2 ^ 13), lane 8 i x4 := by
      rw [Finset.sum_congr rfl (fun i hi => h8 i (Finset.mem_range.mp hi)), hpair (2 ^ 12) (fun j => lane 8 j x4)]; rfl
    have hstep4 : ∑ i ∈ Finset.range (2 ^ 13), lane 8 i x4 =
        ∑ i ∈ Finset.range (2 ^ 14), lane 4 i x2 := by
      rw [Finset.sum_congr rfl (fun i hi => h4 i (Finset.mem_range.mp hi)), hpair (2 ^ 13) (fun j => lane 4 j x2)]; rfl
    have hstep5 : ∑ i ∈ Finset.range (2 ^ 14), lane 4 i x2 =
        ∑ i ∈ Finset.range (2 ^ 15), lane 2 i x1 := by
      rw [Finset.sum_congr rfl (fun i hi => h2 i (Finset.mem_range.mp hi)), hpair (2 ^ 14) (fun j => lane 2 j x1)]; rfl
    have hstep6 : ∑ i ∈ Finset.range (2 ^ 15), lane 2 i x1 =
        ∑ i ∈ Finset.range (2 ^ 16), (if x.testBit i then 1 else 0) := by
      have h1' : ∀ i ∈ Finset.range (2 ^ 15),
          lane 2 i x1 = (if x.testBit (2 * i) then 1 else 0) + (if x.testBit (2 * i + 1) then 1 else 0) := by
        intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [h1 i hi', h0 (2 * i) (by omega), h0 (2 * i + 1) (by omega)]
      rw [Finset.sum_congr rfl h1', hpair (2 ^ 15) (fun j => if x.testBit j then 1 else 0)]; rfl
    rw [hstep1, hstep2, hstep3, hstep4, hstep5, hstep6]
    unfold popcountN
    rw [Fin.sum_univ_eq_sum_range (fun i => if x.testBit i = true then 1 else 0)]; rfl
  have hsum_lt : ∑ i : Fin (2 ^ 10), lane 64 i.val x32 < 2 ^ 64 := by
    rw [hsum_eq]; unfold popcountN
    calc ∑ i : Fin 65536, (if x.testBit i.val then 1 else 0)
        ≤ ∑ _i : Fin 65536, 1 := Finset.sum_le_sum (fun _ _ => by split_ifs <;> omega)
      _ = 65536 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; rfl
      _ < 2 ^ 64 := by norm_num
  have hfinal := lane_mul_lowBitMaskPow2 (W := 64) (e := 10) (by norm_num) x32 hx32_lt hsum_lt
  rw [hsum_eq] at hfinal
  simpa [lane, x32, x16, x8, x4, x2, x1] using hfinal

/-- Bit-sliced 4-bit adder step (`(p0, p1, p2, p3) + bit` over `W` lanes). -/
def bsInc4 (p0 p1 p2 p3 bit : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let c0 := p0 &&& bit
  let p0' := p0 ^^^ bit
  let c1 := p1 &&& c0
  let p1' := p1 ^^^ c0
  let c2 := p2 &&& c1
  let p2' := p2 ^^^ c1
  let p3' := p3 ^^^ c2
  (p0', p1', p2', p3')

theorem testBit_bsInc4 (p0 p1 p2 p3 bit k : ℕ) :
    let (q0, q1, q2, q3) := bsInc4 p0 p1 p2 p3 bit
    ((if q0.testBit k then 1 else 0) + 2 * (if q1.testBit k then 1 else 0) +
     4 * (if q2.testBit k then 1 else 0) + 8 * (if q3.testBit k then 1 else 0)) % 16 =
    ((if p0.testBit k then 1 else 0) + 2 * (if p1.testBit k then 1 else 0) +
     4 * (if p2.testBit k then 1 else 0) + 8 * (if p3.testBit k then 1 else 0) +
     (if bit.testBit k then 1 else 0)) % 16 := by
  dsimp only [bsInc4]
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases p0.testBit k <;> cases p1.testBit k <;> cases p2.testBit k <;>
  cases p3.testBit k <;> cases bit.testBit k <;> rfl

/-- Exact bit-sliced sum of `if isCanon4x5 (hi * 65536 + lo) then 2 ^ popcount12(activeMask4x5) else 0`
over all `lo < 65536`. -/
def bsCanonActiveCount16 (hi : ℕ) : ℕ :=
  let M := allOnes 65536
  let s : ℕ → ℕ := fun b =>
    if b < 16 then M ^^^ bitZeroMask16 b
    else if hi.testBit (b - 16) then M else 0
  let canon := bsIsCanon M s
  -- 4-bit popcount `(p0, p1, p2, p3)` of the 12 active square bit-planes `act 0 .. 11`
  let (p0, p1, p2, p3) := (List.range 12).foldl
    (fun (acc : ℕ × ℕ × ℕ × ℕ) q => bsInc4 acc.1 acc.2.1 acc.2.2.1 acc.2.2.2 (bsActiveSq M s q))
    (0, 0, 0, 0)
  -- For each `c ∈ 0..12`, mask lanes with `canon ∧ popcount == c`, popcount65536, multiply by `2^c`
  (List.range 13).foldl (fun tot c =>
    let eq0 := if c.testBit 0 then p0 else M ^^^ p0
    let eq1 := if c.testBit 1 then p1 else M ^^^ p1
    let eq2 := if c.testBit 2 then p2 else M ^^^ p2
    let eq3 := if c.testBit 3 then p3 else M ^^^ p3
    let mask := canon &&& eq0 &&& eq1 &&& eq2 &&& eq3
    tot + popcount65536 mask * (1 <<< c)) 0

/-- Total number of canonical `(sm, am)` pairs across all `16` blocks of `65,536`. -/
def countCanon4x5Total : ℕ :=
  (List.range 16).foldl (fun acc hi => acc + bsCanonActiveCount16 hi) 0

theorem countCanon4x5Total_eq : countCanon4x5Total = 1417985 := by rfl

theorem bsCanonActiveCount16_eq (hi : ℕ) (hhi : hi < 16) :
    bsCanonActiveCount16 hi =
    ∑ lo : Fin 65536,
      if isCanon4x5 (hi * 65536 + lo.val) then
        2 ^ popcountN 12 (activeMask4x5 (hi * 65536 + lo.val))
      else 0 := by
  unfold bsCanonActiveCount16
  set M := allOnes 65536
  set s : ℕ → ℕ := fun b =>
    if b < 16 then M ^^^ bitZeroMask16 b
    else if hi.testBit (b - 16) then M else 0
  have hlane : ∀ lo : Fin 65536, laneVal s lo.val 20 = hi * 65536 + lo.val := by
    intro lo
    apply laneVal_eq_of_testBit (by omega)
    intro b hb
    dsimp only [s]
    by_cases hb16 : b < 16
    · simp only [hb16, ↓reduceIte, Nat.testBit_xor, testBit_allOnes, lo.isLt, decide_true]
      -- `bitZeroMask16 b` has bit `lo` = `!lo.testBit b`
      have hbz : (bitZeroMask16 b).testBit lo.val = !lo.val.testBit b := by
        have h := testBit_maskPQ16 (p := b) (q := 0) hb16 (by norm_num) (i := lo.val)
        -- Directly from `bitZeroMask16` definition
        unfold bitZeroMask16
        have hstep : (1 <<< b) = 2 ^ b := by simp [Nat.shiftLeft_eq]
        have hstep2 : (1 <<< (15 - b)) = 2 ^ (15 - b) := by simp [Nat.shiftLeft_eq]
        have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
        have hpos2 : 0 < 2 * 2 ^ b := by omega
        have hstrided : ∀ k, (lowBitMaskPow2 (2 * 2 ^ b) (15 - b)).testBit k = true →
            k / 2 ^ b < 2 ^ (16 - b) ∧ k % 2 ^ b = 0 := by
          intro k hk
          rw [testBit_lowBitMaskPow2 hpos2] at hk
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
          have hlt : k < 2 ^ (15 - b) * (2 * 2 ^ b) := (Nat.div_lt_iff_lt_mul hpos2).mp hk.1
          have hpow : 2 ^ (15 - b) * (2 * 2 ^ b) = 2 ^ b * 2 ^ (16 - b) := by
            have : 2 * 2 ^ (15 - b) = 2 ^ (16 - b) := by
              rw [show 16 - b = (15 - b) + 1 by omega, pow_succ]; ring
            rw [← this]; ring
          refine ⟨(Nat.div_lt_iff_lt_mul hpos).mpr (by rw [mul_comm, ← hpow]; exact hlt), ?_⟩
          exact Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_mul_left _ _) (Nat.dvd_of_mod_eq_zero hk.2))
        simp only [hstep]
        rw [Nat.shiftLeft_eq, one_mul, testBit_mul_two_pow_sub_one_of_strided hpos hstrided lo.val,
            testBit_lowBitMaskPow2 hpos2]
        have hdiv2 : 2 ^ b * (lo.val / 2 ^ b) / (2 * 2 ^ b) = (lo.val / 2 ^ b) / 2 := by
          rw [mul_comm (2 : ℕ) (2 ^ b), Nat.mul_div_mul_left _ _ hpos]
        have hmod2 : 2 ^ b * (lo.val / 2 ^ b) % (2 * 2 ^ b) = 0 ↔ (lo.val / 2 ^ b) % 2 = 0 := by
          rw [mul_comm (2 : ℕ) (2 ^ b), Nat.mul_mod_mul_left]
          exact ⟨fun h => (mul_eq_zero.mp h).resolve_left (Nat.ne_of_gt hpos), fun h => by rw [h, mul_zero]⟩
        rw [hdiv2]
        have hlt_iff : (lo.val / 2 ^ b) / 2 < 2 ^ (15 - b) := by
          rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
          have : 2 ^ (15 - b) * (2 ^ b * 2) = 65536 := by
            rw [← mul_assoc, ← pow_add, show 15 - b + b = 15 by omega]; norm_num
          rw [this]; exact lo.isLt
        have hpar : (lo.val / 2 ^ b) % 2 = 0 ↔ !lo.val.testBit b = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          rcases Nat.mod_two_eq_zero_or_one (lo.val / 2 ^ b) with h | h <;> simp [h]
        simp only [hlt_iff, decide_true, Bool.true_and]
        cases hbit : lo.val.testBit b <;> simp [hmod2, hpar, hbit]
      rw [hbz]
      have hhi_bit : (hi * 65536 + lo.val).testBit b = lo.val.testBit b := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 65536 = 2 ^ b * 2 ^ (16 - b) := by
          rw [← pow_add, show b + (16 - b) = 16 by omega]; norm_num
        have h1 : (hi * 65536 + lo.val) / 2 ^ b = hi * 2 ^ (16 - b) + lo.val / 2 ^ b := by
          have hmul : hi * 65536 = 2 ^ b * (hi * 2 ^ (16 - b)) := by
            calc hi * 65536 = hi * (2 ^ b * 2 ^ (16 - b)) := by rw [hpow]
              _ = _ := by ring
          rw [hmul]
          exact Nat.mul_add_div (Nat.two_pow_pos b) _ _
        have hd : 2 ∣ 2 ^ (16 - b) := dvd_pow_self 2 (by omega)
        rcases hd with ⟨c, hc⟩
        rw [h1, hc, show hi * (2 * c) = 2 * (hi * c) by ring, Nat.mul_add_mod]
      rw [hhi_bit]
      simp only [M, testBit_allOnes, lo.isLt, decide_true]
      cases lo.val.testBit b <;> rfl
    · simp only [hb16, ↓reduceIte]
      have hhi_bit : (hi * 65536 + lo.val).testBit b = hi.testBit (b - 16) := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hpow : 2 ^ b = 65536 * 2 ^ (b - 16) := by
          rw [show (65536 : ℕ) = 2 ^ 16 by norm_num, ← pow_add, Nat.add_sub_of_le (by omega)]
        rw [hpow, ← Nat.div_div_eq_div_mul]
        have hdiv : (hi * 65536 + lo.val) / 65536 = hi := by
          rw [Nat.mul_comm hi 65536, Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt lo.isLt, add_zero]
        rw [hdiv]
      rw [hhi_bit]
      cases hi.testBit (b - 16) <;> simp [M, testBit_allOnes, lo.isLt]
  -- Now prove the 4-bit popcount foldl gives exact `popcountN 12 (activeMask4x5 (hi * 65536 + lo))`
  set res := (List.range 12).foldl
    (fun (acc : ℕ × ℕ × ℕ × ℕ) q => bsInc4 acc.1 acc.2.1 acc.2.2.1 acc.2.2.2 (bsActiveSq M s q))
    (0, 0, 0, 0)
  have hpop_res : ∀ lo : Fin 65536,
      (if res.1.testBit lo.val then 1 else 0) + 2 * (if res.2.1.testBit lo.val then 1 else 0) +
      4 * (if res.2.2.1.testBit lo.val then 1 else 0) + 8 * (if res.2.2.2.testBit lo.val then 1 else 0) =
      popcountN 12 (activeMask4x5 (hi * 65536 + lo.val)) := by
    intro lo
    have hfold : ∀ n ≤ 12,
        let r := (List.range n).foldl
          (fun (acc : ℕ × ℕ × ℕ × ℕ) q => bsInc4 acc.1 acc.2.1 acc.2.2.1 acc.2.2.2 (bsActiveSq M s q))
          (0, 0, 0, 0)
        ((if r.1.testBit lo.val then 1 else 0) + 2 * (if r.2.1.testBit lo.val then 1 else 0) +
         4 * (if r.2.2.1.testBit lo.val then 1 else 0) + 8 * (if r.2.2.2.testBit lo.val then 1 else 0)) =
        popcountN n (activeMask4x5 (hi * 65536 + lo.val)) := by
      intro n hn
      induction n with
      | zero => simp [popcountN]
      | succ n ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        set r0 := (List.range n).foldl
          (fun (acc : ℕ × ℕ × ℕ × ℕ) q => bsInc4 acc.1 acc.2.1 acc.2.2.1 acc.2.2.2 (bsActiveSq M s q))
          (0, 0, 0, 0)
        have hstep := testBit_bsInc4 r0.1 r0.2.1 r0.2.2.1 r0.2.2.2 (bsActiveSq M s n) lo.val
        have hr0 := ih (by omega)
        have hact : (bsActiveSq M s n).testBit lo.val = (activeMask4x5 (hi * 65536 + lo.val)).testBit n := by
          rw [testBit_bsActiveSq lo.isLt (by omega), hlane lo]
        have hpop_succ : popcountN (n + 1) (activeMask4x5 (hi * 65536 + lo.val)) =
            popcountN n (activeMask4x5 (hi * 65536 + lo.val)) +
            if (activeMask4x5 (hi * 65536 + lo.val)).testBit n then 1 else 0 := by
          unfold popcountN; rw [Fin.sum_univ_castSucc]; rfl
        have hlt16_r : popcountN (n + 1) (activeMask4x5 (hi * 65536 + lo.val)) < 16 := by
          unfold popcountN
          calc ∑ i : Fin (n + 1), (if (activeMask4x5 (hi * 65536 + lo.val)).testBit i.val then 1 else 0)
              ≤ ∑ _i : Fin (n + 1), 1 := Finset.sum_le_sum (fun _ _ => by split_ifs <;> omega)
            _ = n + 1 := by simp
            _ < 16 := by omega
        have hlt16_l : (if (bsInc4 r0.1 r0.2.1 r0.2.2.1 r0.2.2.2 (bsActiveSq M s n)).1.testBit lo.val then 1 else 0) +
            2 * (if (bsInc4 r0.1 r0.2.1 r0.2.2.1 r0.2.2.2 (bsActiveSq M s n)).2.1.testBit lo.val then 1 else 0) +
            4 * (if (bsInc4 r0.1 r0.2.1 r0.2.2.1 r0.2.2.2 (bsActiveSq M s n)).2.2.1.testBit lo.val then 1 else 0) +
            8 * (if (bsInc4 r0.1 r0.2.1 r0.2.2.1 r0.2.2.2 (bsActiveSq M s n)).2.2.2.testBit lo.val then 1 else 0) < 16 := by
          split_ifs <;> omega
        dsimp only at hstep
        rw [hr0, hact, ← hpop_succ] at hstep
        rw [Nat.mod_eq_of_lt hlt16_l, Nat.mod_eq_of_lt hlt16_r] at hstep
        exact hstep
    exact hfold 12 (le_refl 12)
  -- Convert the `List.range 13` foldl into `∑ c : Fin 13, ...`
  have hfold_sum : ∀ (f : ℕ → ℕ) (n : ℕ),
      (List.range n).foldl (fun tot c => tot + f c) 0 = ∑ c : Fin n, f c.val := by
    intro f n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Fin.sum_univ_castSucc]; rfl
  change (List.range 13).foldl (fun tot c => tot + _) 0 = _
  rw [hfold_sum]
  -- Evaluate each `popcount65536 mask` as `popcountN 65536 mask`
  have hterm : ∀ c : Fin 13,
      let eq0 := if c.val.testBit 0 then res.1 else M ^^^ res.1
      let eq1 := if c.val.testBit 1 then res.2.1 else M ^^^ res.2.1
      let eq2 := if c.val.testBit 2 then res.2.2.1 else M ^^^ res.2.2.1
      let eq3 := if c.val.testBit 3 then res.2.2.2 else M ^^^ res.2.2.2
      let mask := bsIsCanon M s &&& eq0 &&& eq1 &&& eq2 &&& eq3
      popcount65536 mask * (1 <<< c.val) =
      ∑ lo : Fin 65536,
        if isCanon4x5 (hi * 65536 + lo.val) &&
           decide (popcountN 12 (activeMask4x5 (hi * 65536 + lo.val)) = c.val) then
          2 ^ c.val
        else 0 := by
    intro c eq0 eq1 eq2 eq3 mask
    have hmask_lt : mask < 2 ^ 65536 := by
      -- Every `s b < 2^65536` (`M = 2^65536 - 1`), so `bsCmpStep` preserves `< 2^65536`!
      have hM_lt : M < 2 ^ 65536 := by
        dsimp only [M, allOnes]; rw [Nat.shiftLeft_eq, one_mul]; omega
      have hbit_lt : ∀ z, (∀ k ≥ 65536, z.testBit k = false) → z < 2 ^ 65536 := by
        intro z hz
        by_contra hge
        have hge' : 2 ^ 65536 ≤ z := Nat.le_of_not_lt hge
        have hne : z / 2 ^ 65536 ≠ 0 := Nat.ne_of_gt (Nat.div_pos hge' (Nat.two_pow_pos _))
        have hex : ∃ j, (z / 2 ^ 65536).testBit j = true := by
          by_contra hall; push Not at hall; apply hne; apply Nat.eq_of_testBit_eq; intro j
          rw [Nat.zero_testBit]; exact Bool.eq_false_iff.mpr (hall j)
        rcases hex with ⟨j, hj⟩
        have hb : z.testBit (65536 + j) = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq, pow_add, ← Nat.div_div_eq_div_mul]
          rw [Nat.testBit_eq_decide_div_mod_eq] at hj; exact hj
        rw [hz (65536 + j) (by omega)] at hb; exact Bool.false_ne_true hb
      have hs_hi : ∀ b k, 65536 ≤ k → (s b).testBit k = false := by
        intro b k hk
        dsimp only [s]
        split_ifs
        · rw [Nat.testBit_xor, show M.testBit k = false by simp [M, testBit_allOnes, show ¬(k < 65536) by omega], Bool.false_xor]
          -- `bitZeroMask16 b < 2^65536`
          have hbz_lt : bitZeroMask16 b < 2 ^ 65536 := by
            have hb16 : b < 16 := by assumption
            apply hbit_lt; intro j hj
            unfold bitZeroMask16
            have hstep : (1 <<< b) = 2 ^ b := by simp [Nat.shiftLeft_eq]
            have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
            have hpos2 : 0 < 2 * 2 ^ b := by omega
            have hstrided : ∀ m, (lowBitMaskPow2 (2 * 2 ^ b) (15 - b)).testBit m = true →
                m / 2 ^ b < 2 ^ (16 - b) ∧ m % 2 ^ b = 0 := by
              intro m hm
              rw [testBit_lowBitMaskPow2 hpos2] at hm
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
              have hlt : m < 2 ^ (15 - b) * (2 * 2 ^ b) := (Nat.div_lt_iff_lt_mul hpos2).mp hm.1
              have hpow : 2 ^ (15 - b) * (2 * 2 ^ b) = 2 ^ b * 2 ^ (16 - b) := by
                have : 2 * 2 ^ (15 - b) = 2 ^ (16 - b) := by
                  rw [show 16 - b = (15 - b) + 1 by omega, pow_succ]; ring
                rw [← this]; ring
              refine ⟨(Nat.div_lt_iff_lt_mul hpos).mpr (by rw [mul_comm, ← hpow]; exact hlt), ?_⟩
              exact Nat.mod_eq_zero_of_dvd (dvd_trans (dvd_mul_left _ _) (Nat.dvd_of_mod_eq_zero hm.2))
            simp only [hstep]
            rw [Nat.shiftLeft_eq, one_mul, testBit_mul_two_pow_sub_one_of_strided hpos hstrided j,
                testBit_lowBitMaskPow2 hpos2]
            have hdiv2 : 2 ^ b * (j / 2 ^ b) / (2 * 2 ^ b) = (j / 2 ^ b) / 2 := by
              rw [mul_comm (2 : ℕ) (2 ^ b), Nat.mul_div_mul_left _ _ hpos]
            rw [hdiv2]
            have hnot : ¬((j / 2 ^ b) / 2 < 2 ^ (15 - b)) := by
              rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ b * 2)]
              have h65 : 2 ^ (15 - b) * (2 ^ b * 2) = 65536 := by
                rw [← mul_assoc, ← pow_add, show 15 - b + b = 15 by omega]; norm_num
              rw [h65]; omega
            simp [hnot]
          exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hbz_lt (Nat.pow_le_pow_right (by norm_num) hk))
        · rw [testBit_allOnes]; simp [show ¬(k < 65536) by omega]
        · simp
      have hcmp_hi : ∀ (a b : ℕ → ℕ) (n : ℕ),
          (∀ i k, 65536 ≤ k → (a i).testBit k = false) →
          (∀ i k, 65536 ≤ k → (b i).testBit k = false) →
          ∀ k, 65536 ≤ k → (bsCmp M a b n M).testBit k = false := by
        intro a b n ha hb
        induction n with
        | zero => intro k hk; simp [bsCmp, M, testBit_allOnes, show ¬(k < 65536) by omega]
        | succ n ih =>
          intro k hk
          simp only [bsCmp, bsCmpStep, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor,
                     M, testBit_allOnes, show ¬(k < 65536) by omega, decide_false,
                     ha n k hk, hb n k hk, ih k hk]; rfl
      apply hbit_lt; intro k hk
      dsimp only [mask, bsIsCanon]
      simp only [Nat.testBit_and, hcmp_hi s (fun i => s (flipXIdx i)) 20 hs_hi (fun i => hs_hi (flipXIdx i)) k hk,
                 Bool.false_and]
    rw [popcount65536_eq mask hmask_lt, Nat.shiftLeft_eq, one_mul]
    unfold popcountN
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro lo _
    have hbit : mask.testBit lo.val =
        (isCanon4x5 (hi * 65536 + lo.val) &&
         decide (popcountN 12 (activeMask4x5 (hi * 65536 + lo.val)) = c.val)) := by
      dsimp only [mask, eq0, eq1, eq2, eq3, M]
      simp only [Nat.testBit_and, testBit_bsIsCanon lo.isLt, hlane lo, Bool.and_assoc]
      congr 1
      have hpop := hpop_res lo
      have hc16 : c.val < 16 := by omega
      have hb_eq : ∀ (x : ℕ) (b : ℕ),
          (if c.val.testBit b then x else M ^^^ x).testBit lo.val = (x.testBit lo.val == c.val.testBit b) := by
        intro x b
        cases hc : c.val.testBit b <;> simp [Nat.testBit_xor, M, testBit_allOnes, lo.isLt]
      rw [hb_eq res.1 0, hb_eq res.2.1 1, hb_eq res.2.2.1 2, hb_eq res.2.2.2 3, ← hpop]
      -- Both numbers are `< 16`, so equality iff all 4 bits match!
      have hc_val : c.val =
          (if c.val.testBit 0 then 1 else 0) + 2 * (if c.val.testBit 1 then 1 else 0) +
          4 * (if c.val.testBit 2 then 1 else 0) + 8 * (if c.val.testBit 3 then 1 else 0) := by
        have h4 : c.val < 16 := hc16
        interval_cases hcv : c.val <;> rfl
      conv_rhs => rw [hc_val]
      cases res.1.testBit lo.val <;> cases res.2.1.testBit lo.val <;>
      cases res.2.2.1.testBit lo.val <;> cases res.2.2.2.testBit lo.val <;>
      cases c.val.testBit 0 <;> cases c.val.testBit 1 <;>
      cases c.val.testBit 2 <;> cases c.val.testBit 3 <;> rfl
    rw [hbit]
    by_cases h1 : isCanon4x5 (hi * 65536 + lo.val) = true <;> by_cases h2 : popcountN 12 (activeMask4x5 (hi * 65536 + lo.val)) = c.val <;> simp [h1, h2, popcountN]
  have hsum_term : ∑ c : Fin 13, popcount65536 (bsIsCanon M s &&& (if c.val.testBit 0 then res.1 else M ^^^ res.1) &&& (if c.val.testBit 1 then res.2.1 else M ^^^ res.2.1) &&& (if c.val.testBit 2 then res.2.2.1 else M ^^^ res.2.2.1) &&& (if c.val.testBit 3 then res.2.2.2 else M ^^^ res.2.2.2)) * (1 <<< c.val) = ∑ c : Fin 13, ∑ lo : Fin 65536, if isCanon4x5 (hi * 65536 + lo.val) && decide (popcountN 12 (activeMask4x5 (hi * 65536 + lo.val)) = c.val) then 2 ^ c.val else 0 := Finset.sum_congr rfl (fun c _ => hterm c)
  refine hsum_term.trans ?_
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro lo _
  by_cases hc : isCanon4x5 (hi * 65536 + lo.val) = true
  · simp only [hc, Bool.true_and, ↓reduceIte]
    have hlt13 : popcountN 12 (activeMask4x5 (hi * 65536 + lo.val)) < 13 := by
      unfold popcountN
      calc ∑ i : Fin 12, (if (activeMask4x5 (hi * 65536 + lo.val)).testBit i.val then 1 else 0)
          ≤ ∑ _i : Fin 12, 1 := Finset.sum_le_sum (fun _ _ => by split_ifs <;> omega)
        _ = 12 := by simp
        _ < 13 := by norm_num
    rw [Finset.sum_eq_single ⟨popcountN 12 (activeMask4x5 (hi * 65536 + lo.val)), hlt13⟩]
    · simp
    · intro c _ hne
      have hne' : popcountN 12 (activeMask4x5 (hi * 65536 + lo.val)) ≠ c.val := fun h => hne (Fin.ext h.symm)
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hcf : isCanon4x5 (hi * 65536 + lo.val) = false := Bool.eq_false_iff.mpr hc
    simp [hcf]

end CanonCount

/-! ### Part 3: Valid Canonical 32-Bit Words & Pigeonhole on `tA` -/

section TreeACheck

/-- Padding lane word `(sm = 0, am = 1)`, which is invalid since `activeMask4x5 0 = 0`. -/
def padWord4x5 : ℕ := 1 <<< 20

/-- Predicate for a valid 32-bit canonical `(sm, am)` word `w = sm + am * 2^20`. -/
def isValidCanonWord4x5 (w : ℕ) : Bool :=
  let sm := w % 2 ^ 20
  let am := w / 2 ^ 20
  (w < 2 ^ 32) && isCanon4x5 sm && ((am &&& activeMask4x5 sm) == am)

theorem isValidCanonWord4x5_pad : isValidCanonWord4x5 padWord4x5 = false := by rfl

theorem card_validCanonWord4x5 :
    ((Finset.range (2 ^ 32)).filter (fun w => isValidCanonWord4x5 w = true)).card = 1417985 := by
  have hpow32 : 2 ^ 12 * 2 ^ 20 = 2 ^ 32 := by rw [← pow_add]
  have h1 : ((Finset.range (2 ^ 32)).filter (fun w => isValidCanonWord4x5 w = true)).card =
      ∑ sm ∈ Finset.range (2 ^ 20),
        if isCanon4x5 sm then
          (Finset.univ.filter (fun am : Fin (2 ^ 12) => (am.val &&& activeMask4x5 sm) == am.val)).card
        else 0 := by
    have hsum : ((Finset.range (2 ^ 32)).filter (fun w => isValidCanonWord4x5 w = true)).card =
        ∑ sm ∈ Finset.range (2 ^ 20),
          ((Finset.range (2 ^ 32)).filter (fun w => isValidCanonWord4x5 w = true ∧ w % 2 ^ 20 = sm)).card := by
      rw [← Finset.card_biUnion]
      · apply congrArg Finset.card; ext w
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
        exact ⟨fun ⟨h1, h2⟩ => ⟨w % 2 ^ 20, Nat.mod_lt _ (Nat.two_pow_pos 20), h1, h2, rfl⟩,
               fun ⟨_, _, h1, h2, _⟩ => ⟨h1, h2⟩⟩
      · intro s1 _ s2 _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro w h1 h2
        simp only [Finset.mem_filter] at h1 h2
        omega
    rw [hsum]
    apply Finset.sum_congr rfl; intro sm hsm_mem
    have hsm_lt : sm < 2 ^ 20 := Finset.mem_range.mp hsm_mem
    by_cases hc : isCanon4x5 sm = true
    · simp only [hc, ↓reduceIte]
      refine Finset.card_bij
        (fun w hw => ⟨w / 2 ^ 20, Nat.div_lt_of_lt_mul (by
          have hlt := (Finset.mem_range.mp (Finset.mem_filter.mp hw).1)
          rw [mul_comm, hpow32]; exact hlt)⟩) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isValidCanonWord4x5, Bool.and_eq_true] at hw ⊢
        rw [hw.2.2] at hw
        exact hw.2.1.2
      · intro w1 h1 w2 h2 heq
        simp only [Fin.mk.injEq] at heq
        simp only [Finset.mem_filter] at h1 h2
        have h1d := Nat.div_add_mod w1 (2 ^ 20)
        have h2d := Nat.div_add_mod w2 (2 ^ 20)
        rw [heq, h1.2.2] at h1d
        rw [h2.2.2] at h2d
        omega
      · intro am ham
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ham
        have htot_lt : am.val * 2 ^ 20 + sm < 2 ^ 32 := by
          calc am.val * 2 ^ 20 + sm < am.val * 2 ^ 20 + 2 ^ 20 := Nat.add_lt_add_left hsm_lt _
            _ = (am.val + 1) * 2 ^ 20 := by ring
            _ ≤ 2 ^ 12 * 2 ^ 20 := Nat.mul_le_mul_right _ am.isLt
            _ = 2 ^ 32 := hpow32
        have hmod : (am.val * 2 ^ 20 + sm) % 2 ^ 20 = sm := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hsm_lt]
        have hdiv : (am.val * 2 ^ 20 + sm) / 2 ^ 20 = am.val := by
          rw [Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos 20), Nat.div_eq_of_lt hsm_lt, add_zero]
        refine ⟨am.val * 2 ^ 20 + sm, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_range, isValidCanonWord4x5,
                     Bool.and_eq_true, decide_eq_true_eq]
          rw [hmod, hdiv]
          exact ⟨htot_lt, ⟨⟨htot_lt, hc⟩, ham⟩, rfl⟩
        · exact Fin.ext hdiv
    · have hcf : isCanon4x5 sm = false := Bool.eq_false_iff.mpr hc
      simp only [hcf, Bool.false_eq_true, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      simp only [Finset.mem_filter, isValidCanonWord4x5, Bool.and_eq_true] at hw
      rw [hw.2.2, hcf] at hw; exact Bool.false_ne_true hw.2.1.1.2
  rw [h1]
  simp_rw [card_submasks 12]
  have h2 : ∑ sm ∈ Finset.range (2 ^ 20), (if isCanon4x5 sm then 2 ^ popcountN 12 (activeMask4x5 sm) else 0) =
      ∑ hi : Fin 16, ∑ lo : Fin 65536,
        if isCanon4x5 (hi.val * 65536 + lo.val) then 2 ^ popcountN 12 (activeMask4x5 (hi.val * 65536 + lo.val)) else 0 := by
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun sm hsm => (⟨sm / 65536, by have := Finset.mem_range.mp hsm; omega⟩,
                                          ⟨sm % 65536, Nat.mod_lt _ (by norm_num)⟩)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ h
      have h1 : a / 65536 = b / 65536 := congrArg (fun p => p.1.val) h
      have h2 : a % 65536 = b % 65536 := congrArg (fun p => p.2.val) h
      omega
    · intro ⟨hi, lo⟩ _
      refine ⟨hi.val * 65536 + lo.val, Finset.mem_range.mpr (by have := hi.isLt; have := lo.isLt; omega), ?_⟩
      apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
    · intro sm _
      dsimp only
      rw [show sm / 65536 * 65536 + sm % 65536 = sm by omega]
  rw [h2]
  have h3 : ∀ hi : Fin 16,
      (∑ lo : Fin 65536, if isCanon4x5 (hi.val * 65536 + lo.val) then 2 ^ popcountN 12 (activeMask4x5 (hi.val * 65536 + lo.val)) else 0) =
      bsCanonActiveCount16 hi.val := fun hi => (bsCanonActiveCount16_eq hi.val hi.isLt).symm
  simp_rw [h3]
  have h4 : ∑ hi : Fin 16, bsCanonActiveCount16 hi.val = countCanon4x5Total := by
    unfold countCanon4x5Total
    rw [Fin.sum_univ_eq_sum_range]
    rfl
  rw [h4, countCanon4x5Total_eq]

/-- A leaf of `tA` consisting entirely of `2048` copies of `padWord4x5`. -/
def padLeaf4x5 : ℕ := padWord4x5 * lowBitMaskPow2 32 11

theorem lane_padLeaf4x5 {k : ℕ} (hk : k < 2048) : lane 32 k padLeaf4x5 = padWord4x5 := by
  unfold lane padLeaf4x5
  apply Nat.eq_of_testBit_eq; intro b
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hb : b < 32
  · simp only [hb, decide_true, Bool.true_and]
    have hmul : padWord4x5 * lowBitMaskPow2 32 11 = lowBitMaskPow2 32 11 <<< 20 := by
      unfold padWord4x5; rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, mul_comm]
    rw [hmul, Nat.testBit_shiftLeft, testBit_lowBitMaskPow2 (by norm_num)]
    unfold padWord4x5; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    by_cases hb20 : b = 20
    · subst hb20
      have hge : 32 * k + 20 ≥ 20 := by omega
      have hdiv : (32 * k + 20 - 20) / 32 = k := by omega
      have hmod : (32 * k + 20 - 20) % 32 = 0 := by omega
      have hk11 : k < 2 ^ 11 := by omega
      simp only [ge_iff_le, hge, hdiv, hmod, hk11, decide_true, Bool.true_and, Bool.and_true, beq_self_eq_true]
    · by_cases hge : 20 ≤ 32 * k + b
      · have hmod : (32 * k + b - 20) % 32 ≠ 0 := by omega
        simp [hge, hmod, show ¬(20 = b) by omega]
      · simp [hge, show ¬(20 = b) by omega]
  · simp only [hb, decide_false, Bool.false_and]
    unfold padWord4x5; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    simp [show ¬(20 = b) by omega]

/-- Bit-sliced check for a leaf `x` of `tA` with `cnt ≤ 2048` valid strictly-increasing
canonical words in lanes `0..cnt-1`, and `padWord4x5` in lanes `cnt..2047`. -/
def checkLeafA (x cnt : ℕ) : Bool :=
  if cnt == 0 then x == padLeaf4x5
  else if 2048 < cnt then false
  else
    let M := allOnes 2048
    let V := allOnes cnt
    let xT := transpose2048x32 x
    let plane : ℕ → ℕ := fun b => (xT >>> (2048 * b)) &&& M
    let s : ℕ → ℕ := fun b => plane b
    let a : ℕ → ℕ := fun q => plane (20 + q)
    let hbound := x < 1 <<< 65536
    let hpad := (x >>> (32 * cnt)) == (padLeaf4x5 >>> (32 * cnt))
    let hcanon := (bsIsCanon M s &&& V) == V
    let hact := (List.range 12).all fun q =>
      ((a q &&& (M ^^^ bsActiveSq M s q)) &&& V) == 0
    let hlt :=
      if cnt ≤ 1 then true
      else
        let V1 := allOnes (cnt - 1)
        let cmp := bsCmp M plane (fun b => plane b >>> 1) 32 0
        (cmp &&& V1) == V1
    hbound && hpad && hcanon && hact && hlt

/-- Check an entire depth-`d` `BTree Nat` `tA`:
returns `(ok, totalCount, firstWord, lastWord)` so strict increasing order across all leaves
is verified in one bottom-up pass! -/
def checkTreeAAux : ℕ → BTree ℕ → BTree ℕ → Bool × ℕ × ℕ × ℕ
  | 0, BTree.leaf x, BTree.leaf cnt =>
    if checkLeafA x cnt then
      if cnt == 0 then (true, 0, 0, 0)
      else (true, cnt, lane 32 0 x, lane 32 (cnt - 1) x)
    else (false, 0, 0, 0)
  | d + 1, BTree.node l r, BTree.node cl cr =>
    let (okL, nL, fL, lL) := checkTreeAAux d l cl
    let (okR, nR, fR, lR) := checkTreeAAux d r cr
    if !okL || !okR then (false, 0, 0, 0)
    else if nL == 0 then (true, nR, fR, lR)
    else if nR == 0 then (true, nL, fL, lL)
    else if lL < fR then (true, nL + nR, fL, lR)
    else (false, 0, 0, 0)
  | _, _, _ => (false, 0, 0, 0)

def checkTreeA (tA cntTree : BTree ℕ) : Bool :=
  let (ok, tot, _, _) := checkTreeAAux 10 tA cntTree
  ok && (tot == 1417985)

private theorem checkLeafA_spec {x cnt : ℕ} (h : checkLeafA x cnt = true) :
    cnt ≤ 2048 ∧
    (∀ k < cnt, isValidCanonWord4x5 (lane 32 k x) = true) ∧
    (∀ k, cnt ≤ k → k < 2048 → lane 32 k x = padWord4x5) ∧
    (∀ k₁ k₂, k₁ < k₂ → k₂ < cnt → lane 32 k₁ x < lane 32 k₂ x) := by
  unfold checkLeafA at h
  by_cases hc0 : cnt = 0
  · subst hc0
    simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at h
    subst h
    refine ⟨by omega, fun k hk => by omega, fun k _ hk => lane_padLeaf4x5 hk, fun _ _ _ h2 => by omega⟩
  · simp only [beq_iff_eq, hc0, ↓reduceIte] at h
    by_cases hgt : 2048 < cnt
    · simp only [hgt, ↓reduceIte] at h; exact absurd h (by decide)
    · simp only [hgt, ↓reduceIte] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨hbound, hpad⟩, hcanon⟩, hact⟩, hlt⟩ := h
      rw [beq_iff_eq] at hpad hcanon
      rw [List.all_eq_true] at hact
      have hcnt_le : cnt ≤ 2048 := by omega
      set M := allOnes 2048
      set xT := transpose2048x32 x
      set plane : ℕ → ℕ := fun b => (xT >>> (2048 * b)) &&& M
      have hplane_bit : ∀ b < 32, ∀ k < 2048, (plane b).testBit k = (lane 32 k x).testBit b := by
        intro b hb k hk
        dsimp only [plane, xT, M]
        rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_allOnes,
            testBit_transpose2048x32 x hk hb]
        unfold lane
        rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
        simp [hk, hb]
      have hlane_eq : ∀ k < 2048, laneVal plane k 32 = lane 32 k x := by
        intro k hk
        apply laneVal_eq_of_testBit
        · unfold lane; rw [Nat.shiftLeft_eq, one_mul]; exact Nat.mod_lt _ (Nat.two_pow_pos 32)
        · intro b hb; exact hplane_bit b hb k hk
      have hsm_eq : ∀ k < 2048, laneVal plane k 20 = lane 32 k x % 2 ^ 20 := by
        intro k hk
        apply laneVal_eq_of_testBit (Nat.mod_lt _ (Nat.two_pow_pos 20))
        intro b hb
        rw [hplane_bit b (by omega) k hk, Nat.testBit_mod_two_pow]; simp [hb]
      have ham_eq : ∀ k < 2048, ∀ q < 12, (plane (20 + q)).testBit k = (lane 32 k x / 2 ^ 20).testBit q := by
        intro k hk q hq
        rw [hplane_bit (20 + q) (by omega) k hk, Nat.testBit_eq_decide_div_mod_eq,
            Nat.testBit_eq_decide_div_mod_eq, pow_add, ← Nat.div_div_eq_div_mul]
      refine ⟨hcnt_le, ?_, ?_, ?_⟩
      · intro k hk
        have hk2 : k < 2048 := by omega
        unfold isValidCanonWord4x5
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        have hlt32 : lane 32 k x < 2 ^ 32 := by
          unfold lane; rw [Nat.shiftLeft_eq, one_mul]; exact Nat.mod_lt _ (Nat.two_pow_pos 32)
        have hcan : isCanon4x5 (lane 32 k x % 2 ^ 20) = true := by
          have hb := congrArg (fun z => z.testBit k) hcanon
          rw [Nat.testBit_and, testBit_bsIsCanon hk2, testBit_allOnes, hsm_eq k hk2] at hb
          simpa [hk] using hb
        have hsub : ((lane 32 k x / 2 ^ 20) &&& activeMask4x5 (lane 32 k x % 2 ^ 20)) = lane 32 k x / 2 ^ 20 := by
          apply Nat.eq_of_testBit_eq; intro q
          rw [Nat.testBit_and]
          by_cases hq12 : q < 12
          · have hqmem : q ∈ List.range 12 := List.mem_range.mpr hq12
            have haq := beq_iff_eq.mp (hact q hqmem)
            have hb := congrArg (fun z => z.testBit k) haq
            rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor, testBit_allOnes, testBit_allOnes,
                testBit_bsActiveSq hk2 hq12, hsm_eq k hk2, ham_eq k hk2 q hq12, Nat.zero_testBit] at hb
            simp only [hk, hk2, decide_true, Bool.and_true] at hb
            cases h1 : (lane 32 k x / 2 ^ 20).testBit q <;> cases h2 : (activeMask4x5 (lane 32 k x % 2 ^ 20)).testBit q <;> simp_all [Bool.true_xor]
          · have hlt12 : lane 32 k x / 2 ^ 20 < 2 ^ 12 :=
              Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hlt32)
            have h0 : (lane 32 k x / 2 ^ 20).testBit q = false :=
              Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt12 (Nat.pow_le_pow_right (by norm_num) (by omega)))
            rw [h0, Bool.false_and]
        exact ⟨⟨hlt32, hcan⟩, hsub⟩
      · intro k hge hk2
        rw [← lane_padLeaf4x5 hk2]
        unfold lane
        rw [Nat.shiftLeft_eq, one_mul]
        have hshift : ∀ z, z >>> (32 * k) = (z >>> (32 * cnt)) >>> (32 * (k - cnt)) := by
          intro z; rw [← Nat.shiftRight_add]; congr 1; omega
        rw [hshift x, hshift padLeaf4x5, hpad]
      · have hadj : ∀ k, k + 1 < cnt → lane 32 k x < lane 32 (k + 1) x := by
          intro k hk1
          have hcnt1 : ¬(cnt ≤ 1) := by omega
          simp only [hcnt1, ↓reduceIte, beq_iff_eq] at hlt
          have hb := congrArg (fun z => z.testBit k) hlt
          rw [Nat.testBit_and, testBit_bsCmp_lt (by omega : k < 2048), testBit_allOnes] at hb
          have hlt_v : k < cnt - 1 := by omega
          simp only [hlt_v, decide_true, Bool.and_true, decide_eq_true_eq] at hb
          have hshift_val : laneVal (fun b => plane b >>> 1) k 32 = lane 32 (k + 1) x := by
            apply laneVal_eq_of_testBit
            · unfold lane; rw [Nat.shiftLeft_eq, one_mul]; exact Nat.mod_lt _ (Nat.two_pow_pos 32)
            · intro b hb32
              rw [Nat.testBit_shiftRight, show 1 + k = k + 1 by omega]
              exact hplane_bit b hb32 (k + 1) (by omega)
          rw [hlane_eq k (by omega), hshift_val] at hb
          exact hb
        intro k₁ k₂ h12 h2
        induction k₂ with
        | zero => omega
        | succ k₂ ih =>
          by_cases heq : k₁ = k₂
          · subst heq; exact hadj k₁ h2
          · exact lt_trans (ih (by omega) (by omega)) (hadj k₂ h2)

/-- Extract the flat list of all non-padding words in `tA` (in tree order). -/
def activeWordsA : ℕ → BTree ℕ → BTree ℕ → List ℕ
  | 0, BTree.leaf x, BTree.leaf cnt => (List.range cnt).map (fun k => lane 32 k x)
  | d + 1, BTree.node l r, BTree.node cl cr => activeWordsA d l cl ++ activeWordsA d r cr
  | _, _, _ => []

private theorem checkTreeAAux_spec (d : ℕ) (tA cntTree : BTree ℕ)
    (F : ℕ → ℝ) (hpad : F padWord4x5 = 0) :
    (checkTreeAAux d tA cntTree).1 = true →
    (activeWordsA d tA cntTree).length = (checkTreeAAux d tA cntTree).2.1 ∧
    (∀ w ∈ activeWordsA d tA cntTree, isValidCanonWord4x5 w = true) ∧
    (activeWordsA d tA cntTree).Pairwise (· < ·) ∧
    ((checkTreeAAux d tA cntTree).2.1 ≠ 0 →
      (activeWordsA d tA cntTree).head? = some (checkTreeAAux d tA cntTree).2.2.1 ∧
      (activeWordsA d tA cntTree).getLast? = some (checkTreeAAux d tA cntTree).2.2.2) ∧
    sumBTree 32 2048 F tA = ((activeWordsA d tA cntTree).map F).sum := by
  induction d generalizing tA cntTree with
  | zero =>
    cases tA with
    | node _ _ => intro h; exact absurd h (by simp [checkTreeAAux])
    | leaf x =>
      cases cntTree with
      | node _ _ => intro h; exact absurd h (by simp [checkTreeAAux])
      | leaf cnt =>
        intro h
        dsimp only [checkTreeAAux] at h ⊢
        by_cases hleaf : checkLeafA x cnt = true
        · simp only [hleaf, ↓reduceIte] at h ⊢
          by_cases hc0 : cnt = 0
          · subst hc0
            simp only [beq_self_eq_true, ↓reduceIte] at h ⊢
            obtain ⟨_, _, hpad_lanes, _⟩ := checkLeafA_spec hleaf
            refine ⟨by simp [activeWordsA], by simp [activeWordsA], by simp [activeWordsA],
                    fun h0 => absurd rfl h0, ?_⟩
            simp only [activeWordsA, List.range_zero, List.map_nil, List.sum_nil, sumBTree]
            apply Finset.sum_eq_zero; intro k _
            rw [hpad_lanes k.val (Nat.zero_le _) k.isLt, hpad]
          · simp only [beq_iff_eq, hc0, ↓reduceIte] at h ⊢
            obtain ⟨hcnt_le, hvalid, hpad_lanes, hlt⟩ := checkLeafA_spec hleaf
            refine ⟨by simp [activeWordsA], ?_, ?_, ?_, ?_⟩
            · intro w hw
              simp only [activeWordsA, List.mem_map, List.mem_range] at hw
              rcases hw with ⟨k, hk, rfl⟩
              exact hvalid k hk
            · unfold activeWordsA
              rw [List.pairwise_iff_getElem]
              intro i j hi hj hij
              simp only [List.getElem_map, List.getElem_range]
              exact hlt i j hij (by simpa using hj)
            · intro _
              constructor
              · rw [activeWordsA, List.head?_map, show cnt = (cnt - 1) + 1 by omega]
                have hr : (List.range ((cnt - 1) + 1)).head? = some 0 := by
                  induction (cnt - 1) with
                  | zero => rfl
                  | succ m ihm => rw [List.range_succ, List.head?_append_of_ne_nil _ (by simp)]; exact ihm
                simp [hr]
              · rw [activeWordsA, List.getLast?_map]
                have hr : (List.range cnt).getLast? = some (cnt - 1) := by
                  rw [show cnt = (cnt - 1) + 1 by omega, List.range_succ, List.getLast?_append_of_ne_nil _ (by simp)]; rfl
                simp [hr]
            · simp only [sumBTree, activeWordsA, List.map_map]
              have hsplit : ∑ k : Fin 2048, F (lane 32 k.val x) =
                  ∑ k : Fin cnt, F (lane 32 k.val x) := by
                rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun k : Fin 2048 => k.val < cnt))
                      (Finset.subset_univ _)]
                · refine Finset.sum_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
                  · intro _ _; exact Finset.mem_univ _
                  · intro a _ b _ h; exact Fin.ext (Fin.mk.inj h)
                  · intro k _
                    exact ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩
                  · intro _ _; rfl
                · intro k _ hk
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
                  rw [hpad_lanes k.val hk k.isLt, hpad]
              rw [hsplit]
              have hlist_sum : ∀ (g : ℕ → ℝ) (n : ℕ), ((List.range n).map g).sum = ∑ k : Fin n, g k.val := by
                intro g n
                induction n with
                | zero => simp
                | succ n ih =>
                  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                      List.sum_singleton, ih, Fin.sum_univ_castSucc]; rfl
              exact (hlist_sum (F ∘ fun k => lane 32 k x) cnt).symm
        · simp [hleaf] at h
  | succ d ih =>
    cases tA with
    | leaf _ => intro h; exact absurd h (by simp [checkTreeAAux])
    | node l r =>
      cases cntTree with
      | leaf _ => intro h; exact absurd h (by simp [checkTreeAAux])
      | node cl cr =>
        intro h
        dsimp only [checkTreeAAux] at h ⊢
        set rL := checkTreeAAux d l cl
        set rR := checkTreeAAux d r cr
        by_cases hbad : (!rL.1 || !rR.1) = true
        · simp only [hbad, ↓reduceIte] at h; exact absurd h (by decide)
        · simp only [hbad, ↓reduceIte] at h ⊢
          have hokL : rL.1 = true := by cases h1 : rL.1 <;> cases h2 : rR.1 <;> simp_all
          have hokR : rR.1 = true := by cases h1 : rL.1 <;> cases h2 : rR.1 <;> simp_all
          have hL := ih l cl hokL
          have hR := ih r cr hokR
          by_cases hnL : rL.2.1 = 0
          · simp only [beq_iff_eq, hnL, ↓reduceIte] at h ⊢
            have hwsL : activeWordsA d l cl = [] := List.eq_nil_of_length_eq_zero (by rw [hL.1, hnL])
            refine ⟨by simp [activeWordsA, hwsL, hR.1]; rfl,
                    by simp [activeWordsA, hwsL]; exact hR.2.1,
                    by simp [activeWordsA, hwsL]; exact hR.2.2.1,
                    by intro hne; simp [activeWordsA, hwsL]; exact hR.2.2.2.1 hne,
                    by simp [sumBTree, activeWordsA, hL.2.2.2.2, hR.2.2.2.2, hwsL]⟩
          · simp only [beq_iff_eq, hnL, ↓reduceIte] at h ⊢
            by_cases hnR : rR.2.1 = 0
            · simp only [beq_iff_eq, hnR, ↓reduceIte] at h ⊢
              have hwsR : activeWordsA d r cr = [] := List.eq_nil_of_length_eq_zero (by rw [hR.1, hnR])
              refine ⟨by simp [activeWordsA, hwsR, hL.1]; rfl,
                      by simp [activeWordsA, hwsR]; exact hL.2.1,
                      by simp [activeWordsA, hwsR]; exact hL.2.2.1,
                      by intro hne; simp [activeWordsA, hwsR]; exact hL.2.2.2.1 hne,
                      by simp [sumBTree, activeWordsA, hL.2.2.2.2, hR.2.2.2.2, hwsR]⟩
            · simp only [beq_iff_eq, hnR, ↓reduceIte] at h ⊢
              by_cases hlt : rL.2.2.2 < rR.2.2.1
              · simp only [hlt, ↓reduceIte] at h ⊢
                obtain ⟨hheadL, hlastL⟩ := hL.2.2.2.1 hnL
                obtain ⟨hheadR, hlastR⟩ := hR.2.2.2.1 hnR
                refine ⟨by simp [activeWordsA, hL.1, hR.1]; rfl, ?_, ?_, ?_, ?_⟩
                · intro w hw
                  simp only [activeWordsA, List.mem_append] at hw
                  rcases hw with hw | hw
                  · exact hL.2.1 w hw
                  · exact hR.2.1 w hw
                · rw [activeWordsA, List.pairwise_append]
                  refine ⟨hL.2.2.1, hR.2.2.1, fun a ha b hb => ?_⟩
                  have ha_le : a ≤ rL.2.2.2 := by
                    have hne : activeWordsA d l cl ≠ [] := fun he => by simp [he] at hlastL
                    have hlast_eq : (activeWordsA d l cl).getLast hne = rL.2.2.2 := by
                      rw [List.getLast?_eq_some_getLast hne] at hlastL; exact Option.some.inj hlastL
                    rw [← hlast_eq]
                    have hpw := hL.2.2.1
                    rw [List.pairwise_iff_getElem] at hpw
                    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
                    rw [List.getLast_eq_getElem]
                    by_cases he : i = (activeWordsA d l cl).length - 1
                    · subst he; exact le_rfl
                    · exact le_of_lt (hpw i ((activeWordsA d l cl).length - 1) hi (by omega) (by omega))
                  have hb_ge : rR.2.2.1 ≤ b := by
                    have hne : activeWordsA d r cr ≠ [] := fun he => by simp [he] at hheadR
                    have hhead_eq : (activeWordsA d r cr).head hne = rR.2.2.1 := by
                      rw [List.head?_eq_some_head hne] at hheadR; exact Option.some.inj hheadR
                    rw [← hhead_eq]
                    have hpw := hR.2.2.1
                    rw [List.pairwise_iff_getElem] at hpw
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
                    rw [List.head_eq_getElem]
                    by_cases he : j = 0
                    · subst he; exact le_rfl
                    · exact le_of_lt (hpw 0 j (by omega) hj (by omega))
                  omega
                · intro _
                  have hneWsL : activeWordsA d l cl ≠ [] := fun he => by simp [he] at hheadL
                  have hneWsR : activeWordsA d r cr ≠ [] := fun he => by simp [he] at hheadR
                  constructor
                  · rw [activeWordsA, List.head?_append_of_ne_nil _ hneWsL]; exact hheadL
                  · rw [activeWordsA, List.getLast?_append_of_ne_nil _ hneWsR]; exact hlastR
                · simp [sumBTree, activeWordsA, List.map_append, List.sum_append, hL.2.2.2.2, hR.2.2.2.2]
              · simp only [hlt, ↓reduceIte] at h; exact absurd h (by decide)

set_option linter.constructorNameAsVariable false in
/-- **Master `tA` Pigeonhole Theorem**:
If `checkTreeA tA cntTree = true` and `F padWord4x5 = 0`, then `sumBTree 32 2048 F tA` equals
the exact sum of `F (sm + am * 2^20)` over all canonical `(sm, am)` pairs! -/
theorem sumBTree_tA_eq_canon_sum {tA cntTree : BTree ℕ} (hok : checkTreeA tA cntTree = true)
    (F : ℕ → ℝ) (hpad : F padWord4x5 = 0) :
    sumBTree 32 2048 F tA =
    ∑ sm : Fin (2 ^ 20),
      if isCanon4x5 sm.val then
        ∑ am : Fin (2 ^ 12),
          if (am.val &&& activeMask4x5 sm.val) == am.val then
            F (sm.val + am.val * 2 ^ 20)
          else 0
      else 0 := by
  have hpow32 : 2 ^ 12 * 2 ^ 20 = 2 ^ 32 := by rw [← pow_add]
  unfold checkTreeA at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨haux, htot⟩ := hok
  obtain ⟨hlen, hvalid, hpw, _, hsum⟩ := checkTreeAAux_spec 10 tA cntTree F hpad haux
  rw [hsum]
  set ws := activeWordsA 10 tA cntTree
  have hnodup : ws.Nodup := hpw.imp (fun h => ne_of_lt h)
  rw [← List.sum_toFinset _ hnodup]
  let S : Finset ℕ := (Finset.range (2 ^ 32)).filter (fun w => isValidCanonWord4x5 w = true)
  have hW_sub : ws.toFinset ⊆ S := by
    intro w hw
    have hv := hvalid w (List.mem_toFinset.mp hw)
    have hlt : w < 2 ^ 32 := by
      unfold isValidCanonWord4x5 at hv
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
      exact hv.1.1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hv⟩
  have hW_card : ws.toFinset.card = 1417985 := by
    rw [List.toFinset_card_of_nodup hnodup, hlen, htot]
  have hW_eq_S : ws.toFinset = S :=
    Finset.eq_of_subset_of_card_le hW_sub (by rw [hW_card, card_validCanonWord4x5])
  rw [hW_eq_S]
  have hrhs : (∑ sm : Fin (2 ^ 20),
      if isCanon4x5 sm.val then
        ∑ am : Fin (2 ^ 12),
          if (am.val &&& activeMask4x5 sm.val) == am.val then
            F (sm.val + am.val * 2 ^ 20)
          else 0
      else 0) =
      ∑ p ∈ (Finset.univ : Finset (Fin (2 ^ 20) × Fin (2 ^ 12))).filter
          (fun p => isCanon4x5 p.1.val = true ∧ ((p.2.val &&& activeMask4x5 p.1.val) == p.2.val) = true),
        F (p.1.val + p.2.val * 2 ^ 20) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro sm _
    by_cases hc : isCanon4x5 sm.val = true <;> simp [hc]
  rw [hrhs]
  refine Finset.sum_bij
    (fun w hw => (⟨w % 2 ^ 20, Nat.mod_lt _ (Nat.two_pow_pos 20)⟩,
                  ⟨w / 2 ^ 20, Nat.div_lt_of_lt_mul (by
                    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hw).1
                    rw [mul_comm, hpow32]; exact hlt)⟩)) ?_ ?_ ?_ ?_
  · intro w hw
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, isValidCanonWord4x5, Bool.and_eq_true] at hw ⊢
    exact ⟨hw.2.1.2, hw.2.2⟩
  · intro w1 _ w2 _ h
    have h1 : w1 % 2 ^ 20 = w2 % 2 ^ 20 := congrArg (fun p => p.1.val) h
    have h2 : w1 / 2 ^ 20 = w2 / 2 ^ 20 := congrArg (fun p => p.2.val) h
    have hd1 := Nat.div_add_mod w1 (2 ^ 20)
    have hd2 := Nat.div_add_mod w2 (2 ^ 20)
    omega
  · intro ⟨sm, am⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have htot_lt : sm.val + am.val * 2 ^ 20 < 2 ^ 32 := by
      calc sm.val + am.val * 2 ^ 20 < 2 ^ 20 + am.val * 2 ^ 20 := Nat.add_lt_add_right sm.isLt _
        _ = (am.val + 1) * 2 ^ 20 := by ring
        _ ≤ 2 ^ 12 * 2 ^ 20 := Nat.mul_le_mul_right _ am.isLt
        _ = 2 ^ 32 := hpow32
    have hmod : (sm.val + am.val * 2 ^ 20) % 2 ^ 20 = sm.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt sm.isLt]
    have hdiv : (sm.val + am.val * 2 ^ 20) / 2 ^ 20 = am.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos 20), Nat.div_eq_of_lt sm.isLt, add_zero]
    refine ⟨sm.val + am.val * 2 ^ 20, ?_, ?_⟩
    · simp only [S, Finset.mem_filter, Finset.mem_range, isValidCanonWord4x5,
                 Bool.and_eq_true, decide_eq_true_eq]
      rw [hmod, hdiv]
      exact ⟨htot_lt, ⟨htot_lt, hp.1⟩, hp.2⟩
    · exact Prod.ext (Fin.ext hmod) (Fin.ext hdiv)
  · intro w _
    dsimp only; apply congrArg F
    have := Nat.div_add_mod w (2 ^ 20)
    linarith

end TreeACheck

end SquareSite.Upper.Tile4x5Canon
