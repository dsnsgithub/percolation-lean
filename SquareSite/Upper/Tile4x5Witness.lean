import SquareSite.Upper.Tile4x5Canon
import SquareSite.Upper.TileCertBridge
import SquareSite.Upper.Tile4x5Engine

/-!
# 4×5 Tile Bit-Sliced Witness Verification & Prefix-Sum Histogram Aggregation

This module provides two fast, 100% kernel-verified checkers for each active leaf of the
sorted canonical state tree `tB` (`693` active leaves of up to `2048` 32-bit `(sm, am)` words,
plus `331` padding leaves):

1. **Bit-Sliced BFS-Free Witness Checker (`bsCheckWitness4x5`)**:
   Verifies `TileCertBridge.checkWitness 4 5 f sm am C L P = true` across all `cnt ≤ 2048`
   active lanes of a leaf simultaneously using 2048-bit GMP bitwise operations, yielding
   `g (cfgOfMasks 4 5 sm am) = orbitVal 4 5 g C` via `orbitVal_eq_g_of_witness`.
2. **Bit-Sliced Feature Extraction + 11-Step Prefix-Sum Histogram Check (`checkLeafB4x5`)**:
   Extracts `(n1, at_, dt)` and the 15 `mult4x5`-weighted orbit features
   `(mult, mult*c_0..5, mult*a_0..3, mult*d_0..3)` in bit-sliced form, packs them into
   8 `2048 × 32`-bit GMP words via `transpose2048x32`, computes exact running prefix sums
   in 11 shift-and-adds (`prefixSum11`), and checks all `(oid, n1, at_, dt)` histogram runs
   in `O(1)` per run.
-/

namespace SquareSite.Upper.Tile4x5Witness

open SquareSite.Upper.TorusRusso
open SquareSite.Upper.TileVerifier
open SquareSite.Upper.TilePartition
open SquareSite.Upper.TilePartitionSound
open SquareSite.Upper.TileMaster
open SquareSite.Upper.TileCertEngine
open SquareSite.Upper.TileCertBridge
open SquareSite.Upper.Tile4x5Engine
open SquareSite.Upper.Tile4x5Geom
open SquareSite.Upper.Tile4x5Canon

/-! ### Part 1: Bit-Sliced Primitives -/

section BitSlicePrims

/-- Bit-sliced equality of `n`-bit values `a` and `b` across `W` lanes (`M = allOnes W`). -/
def bsEqN (M : ℕ) (a b : ℕ → ℕ) : ℕ → ℕ
  | 0 => M
  | n + 1 => bsEqN M a b n &&& (M ^^^ (a n ^^^ b n))

theorem testBit_bsEqN {W k : ℕ} (hk : k < W) (a b : ℕ → ℕ) (n : ℕ) :
    (bsEqN (allOnes W) a b n).testBit k = decide (laneVal a k n = laneVal b k n) := by
  induction n with
  | zero => simp [bsEqN, laneVal, testBit_allOnes, hk]
  | succ n ih =>
    unfold bsEqN
    simp only [Nat.testBit_and, Nat.testBit_xor, testBit_allOnes, hk, decide_true, ih, laneVal]
    have ha := laneVal_lt a k n
    have hb := laneVal_lt b k n
    by_cases h1 : (a n).testBit k = true <;> by_cases h2 : (b n).testBit k = true <;>
      simp [h1, h2] <;> omega

/-- Bit-sliced equality of a 4-bit value `a` with a constant `c < 16`. -/
def bsConstEq4 (M : ℕ) (a : ℕ → ℕ) (c : ℕ) : ℕ :=
  let b0 := if c.testBit 0 then a 0 else M ^^^ a 0
  let b1 := if c.testBit 1 then a 1 else M ^^^ a 1
  let b2 := if c.testBit 2 then a 2 else M ^^^ a 2
  let b3 := if c.testBit 3 then a 3 else M ^^^ a 3
  b0 &&& b1 &&& b2 &&& b3

theorem testBit_bsConstEq4 {W k c : ℕ} (hk : k < W) (hc : c < 16) (a : ℕ → ℕ) :
    (bsConstEq4 (allOnes W) a c).testBit k = decide (laneVal a k 4 = c) := by
  unfold bsConstEq4
  simp only [Nat.testBit_and]
  have hbit : ∀ b, (if c.testBit b then a b else allOnes W ^^^ a b).testBit k =
      ((a b).testBit k == c.testBit b) := by
    intro b; cases c.testBit b <;> simp [Nat.testBit_xor, testBit_allOnes, hk]
  rw [hbit 0, hbit 1, hbit 2, hbit 3]
  have hlv : laneVal a k 4 =
      (if (a 0).testBit k then 1 else 0) + 2 * (if (a 1).testBit k then 1 else 0) +
      4 * (if (a 2).testBit k then 1 else 0) + 8 * (if (a 3).testBit k then 1 else 0) := by
    simp only [laneVal]; cases (a 0).testBit k <;> cases (a 1).testBit k <;>
    cases (a 2).testBit k <;> cases (a 3).testBit k <;> rfl
  have hcv : c = (if c.testBit 0 then 1 else 0) + 2 * (if c.testBit 1 then 1 else 0) +
      4 * (if c.testBit 2 then 1 else 0) + 8 * (if c.testBit 3 then 1 else 0) := by
    interval_cases c <;> rfl
  rw [hlv]; conv_rhs => rw [hcv]
  cases (a 0).testBit k <;> cases (a 1).testBit k <;>
  cases (a 2).testBit k <;> cases (a 3).testBit k <;>
  cases c.testBit 0 <;> cases c.testBit 1 <;>
  cases c.testBit 2 <;> cases c.testBit 3 <;> rfl

/-- Bit-sliced equality of a 3-bit value `a` with a constant `c < 8`. -/
def bsConstEq3 (M : ℕ) (a : ℕ → ℕ) (c : ℕ) : ℕ :=
  let b0 := if c.testBit 0 then a 0 else M ^^^ a 0
  let b1 := if c.testBit 1 then a 1 else M ^^^ a 1
  let b2 := if c.testBit 2 then a 2 else M ^^^ a 2
  b0 &&& b1 &&& b2

theorem testBit_bsConstEq3 {W k c : ℕ} (hk : k < W) (hc : c < 8) (a : ℕ → ℕ) :
    (bsConstEq3 (allOnes W) a c).testBit k = decide (laneVal a k 3 = c) := by
  unfold bsConstEq3
  simp only [Nat.testBit_and]
  have hbit : ∀ b, (if c.testBit b then a b else allOnes W ^^^ a b).testBit k =
      ((a b).testBit k == c.testBit b) := by
    intro b; cases c.testBit b <;> simp [Nat.testBit_xor, testBit_allOnes, hk]
  rw [hbit 0, hbit 1, hbit 2]
  have hlv : laneVal a k 3 =
      (if (a 0).testBit k then 1 else 0) + 2 * (if (a 1).testBit k then 1 else 0) +
      4 * (if (a 2).testBit k then 1 else 0) := by
    simp only [laneVal]; cases (a 0).testBit k <;> cases (a 1).testBit k <;>
    cases (a 2).testBit k <;> rfl
  have hcv : c = (if c.testBit 0 then 1 else 0) + 2 * (if c.testBit 1 then 1 else 0) +
      4 * (if c.testBit 2 then 1 else 0) := by
    interval_cases c <;> rfl
  rw [hlv]; conv_rhs => rw [hcv]
  cases (a 0).testBit k <;> cases (a 1).testBit k <;> cases (a 2).testBit k <;>
  cases c.testBit 0 <;> cases c.testBit 1 <;> cases c.testBit 2 <;> rfl

/-- Bit-sliced 4-way multiplexer selecting `v0, v1, v2, v3` based on 2-bit selector `(f0, f1)`. -/
def bsMux4 (M f0 f1 v0 v1 v2 v3 : ℕ) : ℕ :=
  let nf0 := M ^^^ f0
  let nf1 := M ^^^ f1
  (nf1 &&& nf0 &&& v0) ||| (nf1 &&& f0 &&& v1) ||| (f1 &&& nf0 &&& v2) ||| (f1 &&& f0 &&& v3)

theorem testBit_bsMux4 {W k : ℕ} (hk : k < W) (f0 f1 v0 v1 v2 v3 : ℕ) :
    (bsMux4 (allOnes W) f0 f1 v0 v1 v2 v3).testBit k =
      match (if f0.testBit k then 1 else 0) + 2 * (if f1.testBit k then 1 else 0) with
      | 0 => v0.testBit k
      | 1 => v1.testBit k
      | 2 => v2.testBit k
      | _ => v3.testBit k := by
  unfold bsMux4
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, testBit_allOnes, hk, decide_true]
  cases f0.testBit k <;> cases f1.testBit k <;> simp

/-- Bit-sliced 4-bit range check `1 ≤ x ≤ 14`: true iff `x ≠ 0 ∧ x ≠ 15`. -/
def bsIn1to14 (M : ℕ) (a : ℕ → ℕ) : ℕ :=
  let nonZero := a 0 ||| a 1 ||| a 2 ||| a 3
  let not15 := M ^^^ (a 0 &&& a 1 &&& a 2 &&& a 3)
  nonZero &&& not15

theorem testBit_bsIn1to14 {W k : ℕ} (hk : k < W) (a : ℕ → ℕ) :
    (bsIn1to14 (allOnes W) a).testBit k = decide (1 ≤ laneVal a k 4 ∧ laneVal a k 4 ≤ 14) := by
  unfold bsIn1to14
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, testBit_allOnes, hk, decide_true]
  have hlv : laneVal a k 4 =
      (if (a 0).testBit k then 1 else 0) + 2 * (if (a 1).testBit k then 1 else 0) +
      4 * (if (a 2).testBit k then 1 else 0) + 8 * (if (a 3).testBit k then 1 else 0) := by
    simp only [laneVal]; cases (a 0).testBit k <;> cases (a 1).testBit k <;>
    cases (a 2).testBit k <;> cases (a 3).testBit k <;> rfl
  rw [hlv]
  cases (a 0).testBit k <;> cases (a 1).testBit k <;>
  cases (a 2).testBit k <;> cases (a 3).testBit k <;> rfl

/-- Bit-sliced 2-bit increment `(p0, p1) + bit` (for counts ≤ 2). -/
def bsInc2 (p0 p1 bit : ℕ) : ℕ × ℕ :=
  (p0 ^^^ bit, p1 ^^^ (p0 &&& bit))

/-- Bit-sliced 3-bit increment `(p0, p1, p2) + bit` (for counts ≤ 4). -/
def bsInc3 (p0 p1 p2 bit : ℕ) : ℕ × ℕ × ℕ :=
  let c0 := p0 &&& bit
  let c1 := p1 &&& c0
  (p0 ^^^ bit, p1 ^^^ c0, p2 ^^^ c1)

/-- Bit-sliced 5-bit increment `(p0, p1, p2, p3, p4) + bit` (for counts ≤ 20). -/
def bsInc5 (p0 p1 p2 p3 p4 bit : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let c0 := p0 &&& bit
  let c1 := p1 &&& c0
  let c2 := p2 &&& c1
  let c3 := p3 &&& c2
  (p0 ^^^ bit, p1 ^^^ c0, p2 ^^^ c1, p3 ^^^ c2, p4 ^^^ c3)

theorem testBit_bsInc3 {k : ℕ} (p0 p1 p2 bit : ℕ)
    (hcarry : (p0.testBit k && p1.testBit k && p2.testBit k && bit.testBit k) = false) :
    let r := bsInc3 p0 p1 p2 bit
    (if r.1.testBit k then 1 else 0) + 2 * (if r.2.1.testBit k then 1 else 0) +
    4 * (if r.2.2.testBit k then 1 else 0) =
    (if p0.testBit k then 1 else 0) + 2 * (if p1.testBit k then 1 else 0) +
    4 * (if p2.testBit k then 1 else 0) + (if bit.testBit k then 1 else 0) := by
  dsimp only [bsInc3]
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases h0 : p0.testBit k <;> cases h1 : p1.testBit k <;>
  cases h2 : p2.testBit k <;> cases hb : bit.testBit k <;> simp_all

theorem testBit_bsInc5 {k : ℕ} (p0 p1 p2 p3 p4 bit : ℕ)
    (hcarry : (p0.testBit k && p1.testBit k && p2.testBit k && p3.testBit k && p4.testBit k && bit.testBit k) = false) :
    let r := bsInc5 p0 p1 p2 p3 p4 bit
    (if r.1.testBit k then 1 else 0) + 2 * (if r.2.1.testBit k then 1 else 0) +
    4 * (if r.2.2.1.testBit k then 1 else 0) + 8 * (if r.2.2.2.1.testBit k then 1 else 0) +
    16 * (if r.2.2.2.2.testBit k then 1 else 0) =
    (if p0.testBit k then 1 else 0) + 2 * (if p1.testBit k then 1 else 0) +
    4 * (if p2.testBit k then 1 else 0) + 8 * (if p3.testBit k then 1 else 0) +
    16 * (if p4.testBit k then 1 else 0) + (if bit.testBit k then 1 else 0) := by
  dsimp only [bsInc5]
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases h0 : p0.testBit k <;> cases h1 : p1.testBit k <;>
  cases h2 : p2.testBit k <;> cases h3 : p3.testBit k <;>
  cases h4 : p4.testBit k <;> cases hb : bit.testBit k <;> simp_all

end BitSlicePrims

/-! ### Part 2: Bit-Sliced BFS-Free Witness Checker for 4×5 -/

section Witness4x5

/-- The 14 boundary site indices of `4×5` (`bdyList 4 5`). -/
def bdySite4x5 : List ℕ := [0, 1, 2, 3, 4, 7, 8, 11, 12, 15, 16, 17, 18, 19]

/-- The 4 `flipPerm 4 5` tables (`f = 0, 1, 2, 3`). -/
def fp4x5_0 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
def fp4x5_1 : List ℕ := [3, 2, 1, 0, 5, 4, 7, 6, 9, 8, 13, 12, 11, 10]
def fp4x5_2 : List ℕ := [10, 11, 12, 13, 8, 9, 6, 7, 4, 5, 0, 1, 2, 3]
def fp4x5_3 : List ℕ := [13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]

/-- Reverse lookup: boundary index `0..13` of site `v < 20`, or `none` if interior. -/
def siteBdyIdx4x5 (v : ℕ) : Option ℕ :=
  match v with
  | 0 => some 0   | 1 => some 1   | 2 => some 2   | 3 => some 3
  | 4 => some 4   | 7 => some 5   | 8 => some 6   | 11 => some 7
  | 12 => some 8  | 15 => some 9  | 16 => some 10 | 17 => some 11
  | 18 => some 12 | 19 => some 13
  | _ => none

/-- Extract the 4 label bit-planes of site `v < 20` from `L : ℕ → ℕ`. -/
def lblPlanes (L : ℕ → ℕ) (v : ℕ) : ℕ → ℕ := fun b => L (4 * v + b)

/-- Extract the 3 direction bit-planes of site `v < 20` from `P : ℕ → ℕ`. -/
def dirPlanes (P : ℕ → ℕ) (v : ℕ) : ℕ → ℕ := fun b => P (8 * v + b)

/-- Extract the 5 depth bit-planes of site `v < 20` from `P : ℕ → ℕ`. -/
def depPlanes (P : ℕ → ℕ) (v : ℕ) : ℕ → ℕ := fun b => P (8 * v + 3 + b)

/-- Extract the 4 nibble bit-planes of boundary slot `pb < 14` from `code : ℕ → ℕ`. -/
def codeNibblePlanes (code : ℕ → ℕ) (pb : ℕ) : ℕ → ℕ := fun b => code (4 * pb + b)

/-- Bit-sliced cardinal + diagonal label-edge check on 4×5 across `cnt` active lanes. -/
def bsCheckEdges4x5 (M V : ℕ) (s a L : ℕ → ℕ) : Bool :=
  -- 1. Horizontal cardinal edges: `(x, y) — (x+1, y)` for `x < 3, y < 5`
  let hOk := (List.range 5).all fun y =>
    (List.range 3).all fun x =>
      let u := y * 4 + x
      let v := u + 1
      let bad := s u &&& s v &&& (M ^^^ bsEqN M (lblPlanes L u) (lblPlanes L v) 4)
      (bad &&& V) == 0
  -- 2. Vertical cardinal edges: `(x, y) — (x, y+1)` for `x < 4, y < 4`
  let vOk := (List.range 4).all fun y =>
    (List.range 4).all fun x =>
      let u := y * 4 + x
      let v := u + 4
      let bad := s u &&& s v &&& (M ^^^ bsEqN M (lblPlanes L u) (lblPlanes L v) 4)
      (bad &&& V) == 0
  -- 3. Diagonal edges across each square `q = y * 3 + x` (`x < 3, y < 4`)
  let dOk := (List.range 4).all fun y =>
    (List.range 3).all fun x =>
      let q := y * 3 + x
      let i00 := y * 4 + x
      let i10 := i00 + 1
      let i01 := i00 + 4
      let i11 := i00 + 5
      let bad1 := a q &&& s i00 &&& s i11 &&& (M ^^^ bsEqN M (lblPlanes L i00) (lblPlanes L i11) 4)
      let bad2 := a q &&& s i10 &&& s i01 &&& (M ^^^ bsEqN M (lblPlanes L i10) (lblPlanes L i01) 4)
      ((bad1 ||| bad2) &&& V) == 0
  hOk && vOk && dOk

/-- Bit-sliced boundary consistency check on 4×5 across `cnt` active lanes. -/
def bsCheckBdy4x5 (M V : ℕ) (s code L : ℕ → ℕ) (f0 f1 : ℕ) : Bool :=
  (List.range 14).all fun b =>
    let v := bdySite4x5.getD b 0
    let p0 := fp4x5_0.getD b 0
    let p1 := fp4x5_1.getD b 0
    let p2 := fp4x5_2.getD b 0
    let p3 := fp4x5_3.getD b 0
    let c : ℕ → ℕ := fun bit =>
      bsMux4 M f0 f1 (code (4 * p0 + bit)) (code (4 * p1 + bit))
                     (code (4 * p2 + bit)) (code (4 * p3 + bit))
    let sv := s v
    let lv := lblPlanes L v
    let openOk := bsIn1to14 M c &&& bsEqN M lv c 4
    let closedOk := bsConstEq4 M c 0 &&& bsConstEq4 M lv 0
    let ok := (sv &&& openOk) ||| ((M ^^^ sv) &&& closedOk)
    (ok &&& V) == V

/-- Neighbor `(u, optSq)` of site `v < 20` in direction `d ∈ 0..7` on `4×5`. -/
def neighbor4x5 (v d : ℕ) : Option (ℕ × Option ℕ) :=
  let x := v % 4
  let y := v / 4
  match d with
  | 0 => if x + 1 < 4 then some (v + 1, none) else none
  | 1 => if 0 < x then some (v - 1, none) else none
  | 2 => if y + 1 < 5 then some (v + 4, none) else none
  | 3 => if 0 < y then some (v - 4, none) else none
  | 4 => if x + 1 < 4 && y + 1 < 5 then some (v + 5, some (y * 3 + x)) else none
  | 5 => if 0 < x && y + 1 < 5 then some (v + 3, some (y * 3 + (x - 1))) else none
  | 6 => if x + 1 < 4 && 0 < y then some (v - 3, some ((y - 1) * 3 + x)) else none
  | 7 => if 0 < x && 0 < y then some (v - 5, some ((y - 1) * 3 + (x - 1))) else none
  | _ => none

/-- Bit-sliced spanning-forest check on 4×5 across `cnt` active lanes. -/
def bsCheckForest4x5 (M V : ℕ) (s a L P : ℕ → ℕ) (f0 f1 : ℕ) : Bool :=
  (List.range 20).all fun v =>
    let lv := lblPlanes L v
    let act := bsIn1to14 M lv
    let isRoot :=
      match siteBdyIdx4x5 v with
      | none => 0
      | some b =>
        let r0 := bsConstEq4 M lv (fp4x5_0.getD b 0 + 1)
        let r1 := bsConstEq4 M lv (fp4x5_1.getD b 0 + 1)
        let r2 := bsConstEq4 M lv (fp4x5_2.getD b 0 + 1)
        let r3 := bsConstEq4 M lv (fp4x5_3.getD b 0 + 1)
        bsMux4 M f0 f1 r0 r1 r2 r3
    let rootOk := s v
    let nonRootOk := (List.range 8).foldl (fun acc d =>
      match neighbor4x5 v d with
      | none => acc
      | some (u, optSq) =>
        let isD := bsConstEq3 M (dirPlanes P v) d
        let edgeOk :=
          match optSq with
          | none => s v &&& s u
          | some q => s v &&& s u &&& a q
        let lblOk := bsEqN M (lblPlanes L u) lv 4
        let depOk := bsCmp M (depPlanes P u) (depPlanes P v) 5 0
        acc ||| (isD &&& edgeOk &&& lblOk &&& depOk)) 0
    let ok := (M ^^^ act) ||| (isRoot &&& rootOk) ||| ((M ^^^ isRoot) &&& nonRootOk)
    (ok &&& V) == V

/-- Complete bit-sliced witness check for `cnt ≤ 2048` active lanes of a 4×5 leaf. -/
def bsCheckWitness4x5 (cnt : ℕ) (s a code L P : ℕ → ℕ) (f0 f1 : ℕ) : Bool :=
  let M := allOnes 2048
  let V := allOnes cnt
  bsCheckEdges4x5 M V s a L &&
  bsCheckBdy4x5 M V s code L f0 f1 &&
  bsCheckForest4x5 M V s a L P f0 f1

/-- Helper: reconstruct packed `L_k` from 80 bit-planes `L` at lane `k`. -/
def unpackL4x5 (L : ℕ → ℕ) (k : ℕ) : ℕ := laneVal L k 80

/-- Helper: reconstruct packed `P_k` from 160 bit-planes `P` at lane `k`. -/
def unpackP4x5 (P : ℕ → ℕ) (k : ℕ) : ℕ := laneVal P k 160

private theorem lblAt_unpackL4x5 (L : ℕ → ℕ) (k : ℕ) (v : TileSite 4 5) :
    lblAt (unpackL4x5 L k) v = laneVal (lblPlanes L (siteIdx v)) k 4 := by
  have hv : siteIdx v < 20 := by
    unfold siteIdx; have := v.1.isLt; have := v.2.isLt; omega
  apply Nat.eq_of_testBit_eq; intro b
  unfold lblAt unpackL4x5
  rw [show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, testBit_laneVal, testBit_laneVal]
  by_cases hb : b < 4
  · have hlt : 4 * siteIdx v + b < 80 := by omega
    simp [hb, hlt, lblPlanes]
  · simp [hb]

private theorem dirAt_unpackP4x5 (P : ℕ → ℕ) (k : ℕ) (v : TileSite 4 5) :
    dirAt (unpackP4x5 P k) v = laneVal (dirPlanes P (siteIdx v)) k 3 := by
  have hv : siteIdx v < 20 := by
    unfold siteIdx; have := v.1.isLt; have := v.2.isLt; omega
  apply Nat.eq_of_testBit_eq; intro b
  unfold dirAt unpackP4x5
  rw [show (8 : ℕ) = 2 ^ 3 by norm_num, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, testBit_laneVal, testBit_laneVal]
  by_cases hb : b < 3
  · have hlt : 8 * siteIdx v + b < 160 := by omega
    simp [hb, hlt, dirPlanes]
  · simp [hb]

private theorem depAt_unpackP4x5 (P : ℕ → ℕ) (k : ℕ) (v : TileSite 4 5) :
    depAt (unpackP4x5 P k) v = laneVal (depPlanes P (siteIdx v)) k 5 := by
  have hv : siteIdx v < 20 := by
    unfold siteIdx; have := v.1.isLt; have := v.2.isLt; omega
  apply Nat.eq_of_testBit_eq; intro b
  unfold depAt unpackP4x5
  rw [show (32 : ℕ) = 2 ^ 5 by norm_num, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, testBit_laneVal, testBit_laneVal]
  by_cases hb : b < 5
  · have hlt : 8 * siteIdx v + 3 + b < 160 := by omega
    simp [hb, hlt, depPlanes]
  · simp [hb]

private theorem nibble_unpackCode (code : ℕ → ℕ) (k pb : ℕ) (hpb : pb < 14) :
    nibble (laneVal code k 56) pb = laneVal (codeNibblePlanes code pb) k 4 := by
  apply Nat.eq_of_testBit_eq; intro b
  unfold nibble
  rw [show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, testBit_laneVal, testBit_laneVal]
  by_cases hb : b < 4
  · have hlt : 4 * pb + b < 56 := by omega
    simp [hb, hlt, codeNibblePlanes]
  · simp [hb]

private theorem bdyList4x5_len : (bdyList 4 5).length = 14 := by rfl

private theorem bdyList4x5_siteIdx :
    ∀ b : Fin 14, siteIdx ((bdyList 4 5)[b.val]'(by rw [bdyList4x5_len]; exact b.isLt)) =
      bdySite4x5.getD b.val 0 := by
  decide

private theorem flipPerm4x5_eq :
    ∀ (f : Fin 4) (b : Fin 14),
      (flipPerm 4 5 f)[b.val]'(by rw [flipPerm_length, bdyList4x5_len]; exact b.isLt) =
        match f.val with
        | 0 => fp4x5_0.getD b.val 0
        | 1 => fp4x5_1.getD b.val 0
        | 2 => fp4x5_2.getD b.val 0
        | _ => fp4x5_3.getD b.val 0 := by
  decide

private theorem flipPerm4x5_invol :
    ∀ (f : Fin 4) (b : Fin 14),
      let pb := (flipPerm 4 5 f)[b.val]'(by rw [flipPerm_length, bdyList4x5_len]; exact b.isLt)
      (flipPerm 4 5 f)[pb]? = some b.val := by
  decide

private theorem flipPerm4x5_lt :
    ∀ (f : Fin 4) (b : Fin 14),
      (flipPerm 4 5 f)[b.val]'(by rw [flipPerm_length, bdyList4x5_len]; exact b.isLt) < 14 := by
  decide

private theorem siteBdyIdx4x5_spec :
    ∀ (v : TileSite 4 5),
      match siteBdyIdx4x5 (siteIdx v) with
      | none => ∀ b : Fin 14, (bdyList 4 5)[b.val]'(by rw [bdyList4x5_len]; exact b.isLt) ≠ v
      | some b => if hb : b < 14 then (bdyList 4 5)[b]'(by rw [bdyList4x5_len]; exact hb) = v else False := by
  intro ⟨x, y⟩; fin_cases x <;> fin_cases y <;> (simp only [siteIdx, siteBdyIdx4x5]; decide)


private theorem neighbor4x5_bounds {uIdx d : ℕ} {optSq : Option ℕ} {v : TileSite 4 5}
    (hd8 : d < 8) (hnb : neighbor4x5 (siteIdx v) d = some (uIdx, optSq)) :
    uIdx < 20 ∧ match optSq with | none => True | some q => q < 12 := by
  have hx_lt := v.1.isLt
  have hy_lt := v.2.isLt
  have hx_eq : siteIdx v % 4 = v.1.val := by unfold siteIdx; omega
  have hy_eq : siteIdx v / 4 = v.2.val := by unfold siteIdx; omega
  have hvi : siteIdx v = v.2.val * 4 + v.1.val := rfl
  interval_cases d <;>
    (simp only [neighbor4x5, hx_eq, hy_eq] at hnb;
     split_ifs at hnb with hcond
     simp only [Option.some.injEq, Prod.mk.injEq] at hnb
     rcases hnb with ⟨rfl, rfl⟩
     try simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
     refine ⟨by omega, ?_⟩
     first | trivial | omega)

private theorem checkParentEdge_of_neighbor4x5 {sm am uIdx d : ℕ} {optSq : Option ℕ} {v : TileSite 4 5}
    (hd8 : d < 8) (hnb : neighbor4x5 (siteIdx v) d = some (uIdx, optSq))
    (hs_v : sm.testBit (siteIdx v) = true)
    (hs_u : sm.testBit uIdx = true)
    (ha_sq : match optSq with | none => True | some q => am.testBit q = true) :
    ∃ u : TileSite 4 5, siteIdx u = uIdx ∧ checkParentEdge sm am v d = some u := by
  have hx_lt := v.1.isLt
  have hy_lt := v.2.isLt
  have hx_eq : siteIdx v % 4 = v.1.val := by unfold siteIdx; omega
  have hy_eq : siteIdx v / 4 = v.2.val := by unfold siteIdx; omega
  have hvi : siteIdx v = v.2.val * 4 + v.1.val := rfl
  interval_cases d <;> simp only [neighbor4x5, hx_eq, hy_eq] at hnb
  · split_ifs at hnb with hcond
    simp only [Option.some.injEq, Prod.mk.injEq] at hnb; rcases hnb with ⟨rfl, rfl⟩
    refine ⟨(⟨v.1.val + 1, hcond⟩, v.2), by show v.2.val * 4 + (v.1.val + 1) = _; omega, ?_⟩
    unfold checkParentEdge; dsimp only
    have hu : siteIdx ((⟨v.1.val + 1, hcond⟩, v.2) : TileSite 4 5) = siteIdx v + 1 := by show v.2.val * 4 + (v.1.val + 1) = _; omega
    simp [hs_v, hcond, hu, hs_u]
  · split_ifs at hnb with hcond
    simp only [Option.some.injEq, Prod.mk.injEq] at hnb; rcases hnb with ⟨rfl, rfl⟩
    refine ⟨(⟨v.1.val - 1, by omega⟩, v.2), by show v.2.val * 4 + (v.1.val - 1) = _; omega, ?_⟩
    unfold checkParentEdge; dsimp only
    have hu : siteIdx ((⟨v.1.val - 1, by omega⟩, v.2) : TileSite 4 5) = siteIdx v - 1 := by show v.2.val * 4 + (v.1.val - 1) = _; omega
    simp [hs_v, hcond, hu, hs_u]
  · split_ifs at hnb with hcond
    simp only [Option.some.injEq, Prod.mk.injEq] at hnb; rcases hnb with ⟨rfl, rfl⟩
    refine ⟨(v.1, ⟨v.2.val + 1, hcond⟩), by show (v.2.val + 1) * 4 + v.1.val = _; omega, ?_⟩
    unfold checkParentEdge; dsimp only
    have hu : siteIdx ((v.1, ⟨v.2.val + 1, hcond⟩) : TileSite 4 5) = siteIdx v + 4 := by show (v.2.val + 1) * 4 + v.1.val = _; omega
    simp [hs_v, hcond, hu, hs_u]
  · split_ifs at hnb with hcond
    simp only [Option.some.injEq, Prod.mk.injEq] at hnb; rcases hnb with ⟨rfl, rfl⟩
    refine ⟨(v.1, ⟨v.2.val - 1, by omega⟩), by show (v.2.val - 1) * 4 + v.1.val = _; omega, ?_⟩
    unfold checkParentEdge; dsimp only
    have hu : siteIdx ((v.1, ⟨v.2.val - 1, by omega⟩) : TileSite 4 5) = siteIdx v - 4 := by show (v.2.val - 1) * 4 + v.1.val = _; omega
    simp [hs_v, hcond, hu, hs_u]
  · split_ifs at hnb with hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    simp only [Option.some.injEq, Prod.mk.injEq] at hnb; rcases hnb with ⟨rfl, rfl⟩
    refine ⟨(⟨v.1.val + 1, hcond.1⟩, ⟨v.2.val + 1, hcond.2⟩), by show (v.2.val + 1) * 4 + (v.1.val + 1) = _; omega, ?_⟩
    unfold checkParentEdge; dsimp only
    have hu : siteIdx ((⟨v.1.val + 1, hcond.1⟩, ⟨v.2.val + 1, hcond.2⟩) : TileSite 4 5) = siteIdx v + 5 := by show (v.2.val + 1) * 4 + (v.1.val + 1) = _; omega
    have hq : sqIdx ((⟨v.1.val, by omega⟩, ⟨v.2.val, by omega⟩) : TileSq 4 5) = v.2.val * 3 + v.1.val := rfl
    simp [hs_v, hcond.1, hcond.2, hu, hs_u, hq, ha_sq]
  · split_ifs at hnb with hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    simp only [Option.some.injEq, Prod.mk.injEq] at hnb; rcases hnb with ⟨rfl, rfl⟩
    refine ⟨(⟨v.1.val - 1, by omega⟩, ⟨v.2.val + 1, hcond.2⟩), by show (v.2.val + 1) * 4 + (v.1.val - 1) = _; omega, ?_⟩
    unfold checkParentEdge; dsimp only
    have hu : siteIdx ((⟨v.1.val - 1, by omega⟩, ⟨v.2.val + 1, hcond.2⟩) : TileSite 4 5) = siteIdx v + 3 := by show (v.2.val + 1) * 4 + (v.1.val - 1) = _; omega
    have hq : sqIdx ((⟨v.1.val - 1, by omega⟩, ⟨v.2.val, by omega⟩) : TileSq 4 5) = v.2.val * 3 + (v.1.val - 1) := rfl
    simp [hs_v, hcond.1, hcond.2, hu, hs_u, hq, ha_sq]
  · split_ifs at hnb with hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    simp only [Option.some.injEq, Prod.mk.injEq] at hnb; rcases hnb with ⟨rfl, rfl⟩
    refine ⟨(⟨v.1.val + 1, hcond.1⟩, ⟨v.2.val - 1, by omega⟩), by show (v.2.val - 1) * 4 + (v.1.val + 1) = _; omega, ?_⟩
    unfold checkParentEdge; dsimp only
    have hu : siteIdx ((⟨v.1.val + 1, hcond.1⟩, ⟨v.2.val - 1, by omega⟩) : TileSite 4 5) = siteIdx v - 3 := by show (v.2.val - 1) * 4 + (v.1.val + 1) = _; omega
    have hq : sqIdx ((⟨v.1.val, by omega⟩, ⟨v.2.val - 1, by omega⟩) : TileSq 4 5) = (v.2.val - 1) * 3 + v.1.val := rfl
    simp [hs_v, hcond.1, hcond.2, hu, hs_u, hq, ha_sq]
  · split_ifs at hnb with hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    simp only [Option.some.injEq, Prod.mk.injEq] at hnb; rcases hnb with ⟨rfl, rfl⟩
    refine ⟨(⟨v.1.val - 1, by omega⟩, ⟨v.2.val - 1, by omega⟩), by show (v.2.val - 1) * 4 + (v.1.val - 1) = _; omega, ?_⟩
    unfold checkParentEdge; dsimp only
    have hu : siteIdx ((⟨v.1.val - 1, by omega⟩, ⟨v.2.val - 1, by omega⟩) : TileSite 4 5) = siteIdx v - 5 := by show (v.2.val - 1) * 4 + (v.1.val - 1) = _; omega
    have hq : sqIdx ((⟨v.1.val - 1, by omega⟩, ⟨v.2.val - 1, by omega⟩) : TileSq 4 5) = (v.2.val - 1) * 3 + (v.1.val - 1) := rfl
    simp [hs_v, hcond.1, hcond.2, hu, hs_u, hq, ha_sq]


set_option maxHeartbeats 800000 in
/-- **Bit-Sliced Witness Soundness Theorem**:
If `bsCheckWitness4x5 cnt s a code L P f0 f1 = true`, then for every lane `k < cnt` (with `cnt ≤ 2048`),
`TileCertBridge.checkWitness 4 5 f_k sm_k am_k C_k L_k P_k = true`! -/
theorem checkWitness_of_bsCheckWitness4x5 {cnt k : ℕ} (hcnt : cnt ≤ 2048) (hk : k < cnt)
    (s a code L P : ℕ → ℕ) (f0 f1 : ℕ)
    (hok : bsCheckWitness4x5 cnt s a code L P f0 f1 = true) :
    let fVal := (if f0.testBit k then 1 else 0) + 2 * (if f1.testBit k then 1 else 0)
    have hf : fVal < 4 := by dsimp [fVal]; split_ifs <;> omega
    checkWitness 4 5 ⟨fVal, hf⟩ (laneVal s k 20) (laneVal a k 12) (laneVal code k 56)
      (unpackL4x5 L k) (unpackP4x5 P k) = true := by
  intro fVal hf
  have hk2 : k < 2048 := by omega
  unfold bsCheckWitness4x5 at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨hedges, hbdy⟩, hforest⟩ := hok
  set sm := laneVal s k 20
  set am := laneVal a k 12
  set C := laneVal code k 56
  set Lk := unpackL4x5 L k
  set Pk := unpackP4x5 P k
  have hs_bit : ∀ i < 20, sm.testBit i = (s i).testBit k := fun i hi => by
    simp [sm, testBit_laneVal, hi]
  have ha_bit : ∀ q < 12, am.testBit q = (a q).testBit k := fun q hq => by
    simp [am, testBit_laneVal, hq]
  unfold checkWitness
  simp only [Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- 1. `checkLabelEdges 4 5 sm am Lk = true`
    unfold bsCheckEdges4x5 at hedges
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hedges
    obtain ⟨⟨hhOk, hvOk⟩, hdOk⟩ := hedges
    unfold checkLabelEdges
    simp only [Bool.and_eq_true, List.all_eq_true]
    constructor
    · intro v _
      by_cases hsv : sm.testBit (siteIdx v) = true
      · simp only [hsv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
        constructor
        · by_cases hx : v.1.val + 1 < 4
          · simp only [hx, ↓reduceDIte]
            let u : TileSite 4 5 := (⟨v.1.val + 1, hx⟩, v.2)
            change (!sm.testBit (siteIdx u) || (lblAt Lk u == lblAt Lk v)) = true
            by_cases hsu : sm.testBit (siteIdx u) = true
            · simp only [hsu, Bool.not_true, Bool.false_or, beq_iff_eq]
              have hbad := congrArg (fun z => z.testBit k) (hhOk v.2.val v.2.isLt v.1.val (by omega))
              simp only [Nat.testBit_and, Nat.testBit_xor, testBit_allOnes, hk, hk2, decide_true,
                         testBit_bsEqN hk2, Nat.zero_testBit, Bool.and_true] at hbad
              have hi_v : siteIdx v = v.2.val * 4 + v.1.val := rfl
              have hi_u : siteIdx u = v.2.val * 4 + v.1.val + 1 := by show v.2.val * 4 + (v.1.val + 1) = _; omega
              rw [hs_bit (siteIdx v) (by rw [hi_v]; have := v.1.isLt; have := v.2.isLt; omega), hi_v] at hsv
              rw [hs_bit (siteIdx u) (by rw [hi_u]; have := v.1.isLt; have := v.2.isLt; omega), hi_u] at hsu
              rw [hsv, hsu] at hbad
              simp only [Bool.true_and, Bool.true_xor, Bool.not_eq_false', decide_eq_true_eq] at hbad
              rw [lblAt_unpackL4x5, lblAt_unpackL4x5, hi_v, hi_u]; exact hbad.symm
            · simp [Bool.eq_false_iff.mpr hsu]
          · simp [hx]
        · by_cases hy : v.2.val + 1 < 5
          · simp only [hy, ↓reduceDIte]
            let u : TileSite 4 5 := (v.1, ⟨v.2.val + 1, hy⟩)
            change (!sm.testBit (siteIdx u) || (lblAt Lk u == lblAt Lk v)) = true
            by_cases hsu : sm.testBit (siteIdx u) = true
            · simp only [hsu, Bool.not_true, Bool.false_or, beq_iff_eq]
              have hbad := congrArg (fun z => z.testBit k) (hvOk v.2.val (by omega) v.1.val v.1.isLt)
              simp only [Nat.testBit_and, Nat.testBit_xor, testBit_allOnes, hk, hk2, decide_true,
                         testBit_bsEqN hk2, Nat.zero_testBit, Bool.and_true] at hbad
              have hi_v : siteIdx v = v.2.val * 4 + v.1.val := rfl
              have hi_u : siteIdx u = v.2.val * 4 + v.1.val + 4 := by show (v.2.val + 1) * 4 + v.1.val = _; omega
              rw [hs_bit (siteIdx v) (by rw [hi_v]; have := v.1.isLt; have := v.2.isLt; omega), hi_v] at hsv
              rw [hs_bit (siteIdx u) (by rw [hi_u]; have := v.1.isLt; have := v.2.isLt; omega), hi_u] at hsu
              rw [hsv, hsu] at hbad
              simp only [Bool.true_and, Bool.true_xor, Bool.not_eq_false', decide_eq_true_eq] at hbad
              rw [lblAt_unpackL4x5, lblAt_unpackL4x5, hi_v, hi_u]; exact hbad.symm
            · simp [Bool.eq_false_iff.mpr hsu]
          · simp [hy]
      · simp [Bool.eq_false_iff.mpr hsv]
    · intro q _
      by_cases haq : am.testBit (sqIdx q) = true
      · simp only [haq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
        have hbad := congrArg (fun z => z.testBit k) (hdOk q.2.val q.2.isLt q.1.val q.1.isLt)
        simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, testBit_allOnes, hk, hk2, decide_true,
                   testBit_bsEqN hk2, Nat.zero_testBit, Bool.and_true] at hbad
        have hqi : sqIdx q = q.2.val * 3 + q.1.val := rfl
        have hqi_lt : sqIdx q < 12 := by rw [hqi]; have := q.1.isLt; have := q.2.isLt; omega
        rw [ha_bit (sqIdx q) hqi_lt, hqi] at haq
        rw [haq] at hbad
        simp only [Bool.true_and, Bool.or_eq_false_iff] at hbad
        let v00 : TileSite 4 5 := (⟨q.1.val, by have := q.1.isLt; omega⟩, ⟨q.2.val, by have := q.2.isLt; omega⟩)
        let v11 : TileSite 4 5 := (⟨q.1.val + 1, by have := q.1.isLt; omega⟩, ⟨q.2.val + 1, by have := q.2.isLt; omega⟩)
        let v10 : TileSite 4 5 := (⟨q.1.val + 1, by have := q.1.isLt; omega⟩, ⟨q.2.val, by have := q.2.isLt; omega⟩)
        let v01 : TileSite 4 5 := (⟨q.1.val, by have := q.1.isLt; omega⟩, ⟨q.2.val + 1, by have := q.2.isLt; omega⟩)
        have hi00 : siteIdx v00 = q.2.val * 4 + q.1.val := rfl
        have hi10 : siteIdx v10 = q.2.val * 4 + q.1.val + 1 := by show q.2.val * 4 + (q.1.val + 1) = _; omega
        have hi01 : siteIdx v01 = q.2.val * 4 + q.1.val + 4 := by show (q.2.val + 1) * 4 + q.1.val = _; omega
        have hi11 : siteIdx v11 = q.2.val * 4 + q.1.val + 5 := by show (q.2.val + 1) * 4 + (q.1.val + 1) = _; omega
        constructor
        · change (!(sm.testBit (siteIdx v00) && sm.testBit (siteIdx v11)) || (lblAt Lk v00 == lblAt Lk v11)) = true
          by_cases hs00 : sm.testBit (siteIdx v00) = true
          · by_cases hs11 : sm.testBit (siteIdx v11) = true
            · simp only [hs00, hs11, Bool.and_self, Bool.not_true, Bool.false_or, beq_iff_eq]
              have h1 := hbad.1
              rw [hs_bit _ (by rw [hi00]; have := q.1.isLt; have := q.2.isLt; omega), hi00] at hs00
              rw [hs_bit _ (by rw [hi11]; have := q.1.isLt; have := q.2.isLt; omega), hi11] at hs11
              rw [hs00, hs11] at h1
              simp only [Bool.true_and, Bool.true_xor, Bool.not_eq_false', decide_eq_true_eq] at h1
              rw [lblAt_unpackL4x5, lblAt_unpackL4x5, hi00, hi11]; exact h1
            · simp [Bool.eq_false_iff.mpr hs11]
          · simp [Bool.eq_false_iff.mpr hs00]
        · change (!(sm.testBit (siteIdx v10) && sm.testBit (siteIdx v01)) || (lblAt Lk v10 == lblAt Lk v01)) = true
          by_cases hs10 : sm.testBit (siteIdx v10) = true
          · by_cases hs01 : sm.testBit (siteIdx v01) = true
            · simp only [hs10, hs01, Bool.and_self, Bool.not_true, Bool.false_or, beq_iff_eq]
              have h2 := hbad.2
              rw [hs_bit _ (by rw [hi10]; have := q.1.isLt; have := q.2.isLt; omega), hi10] at hs10
              rw [hs_bit _ (by rw [hi01]; have := q.1.isLt; have := q.2.isLt; omega), hi01] at hs01
              rw [hs10, hs01] at h2
              simp only [Bool.true_and, Bool.true_xor, Bool.not_eq_false', decide_eq_true_eq] at h2
              rw [lblAt_unpackL4x5, lblAt_unpackL4x5, hi10, hi01]; exact h2
            · simp [Bool.eq_false_iff.mpr hs01]
          · simp [Bool.eq_false_iff.mpr hs10]
      · simp [Bool.eq_false_iff.mpr haq]
  · -- 2. `bdyOk = true`
    unfold bsCheckBdy4x5 at hbdy
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hbdy ⊢
    intro b hb
    rw [bdyList4x5_len] at hb
    have hb1 : (bdyList 4 5)[b]? = some ((bdyList 4 5)[b]'(by rw [bdyList4x5_len]; exact hb)) :=
      List.getElem?_eq_getElem (by rw [bdyList4x5_len]; exact hb)
    have hb2 : (flipPerm 4 5 ⟨fVal, hf⟩)[b]? =
        some ((flipPerm 4 5 ⟨fVal, hf⟩)[b]'(by rw [flipPerm_length, bdyList4x5_len]; exact hb)) :=
      List.getElem?_eq_getElem (by rw [flipPerm_length, bdyList4x5_len]; exact hb)
    rw [hb1, hb2]
    dsimp only
    set v := (bdyList 4 5)[b]'(by rw [bdyList4x5_len]; exact hb)
    set pb := (flipPerm 4 5 ⟨fVal, hf⟩)[b]'(by rw [flipPerm_length, bdyList4x5_len]; exact hb)
    have hvi : siteIdx v = bdySite4x5.getD b 0 := bdyList4x5_siteIdx ⟨b, hb⟩
    have hpb_eq : pb = match fVal with
      | 0 => fp4x5_0.getD b 0 | 1 => fp4x5_1.getD b 0
      | 2 => fp4x5_2.getD b 0 | _ => fp4x5_3.getD b 0 := flipPerm4x5_eq ⟨fVal, hf⟩ ⟨b, hb⟩
    have hpb_lt : pb < 14 := flipPerm4x5_lt ⟨fVal, hf⟩ ⟨b, hb⟩
    have hchk := congrArg (fun z => z.testBit k) (hbdy b hb)
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, testBit_allOnes, hk, hk2, decide_true,
               Bool.and_true, testBit_bsIn1to14 hk2, testBit_bsEqN hk2, testBit_bsConstEq4 hk2 (by norm_num : 0 < 16)] at hchk
    -- Match the bit-sliced nibble `c` with `nibble C pb`
    have hc_eq : laneVal (fun bit => bsMux4 (allOnes 2048) f0 f1
        (code (4 * fp4x5_0.getD b 0 + bit)) (code (4 * fp4x5_1.getD b 0 + bit))
        (code (4 * fp4x5_2.getD b 0 + bit)) (code (4 * fp4x5_3.getD b 0 + bit))) k 4 = nibble C pb := by
      rw [nibble_unpackCode code k pb hpb_lt]
      apply laneVal_eq_of_testBit (laneVal_lt _ k 4)
      intro bit hbit
      rw [testBit_bsMux4 hk2, testBit_laneVal]
      simp only [hbit, decide_true, Bool.true_and, codeNibblePlanes]
      change (match fVal with | 0 => _ | 1 => _ | 2 => _ | _ => _) = (code (4 * pb + bit)).testBit k
      rw [hpb_eq]
      generalize fVal = fv
      cases fv with | zero => rfl | succ fv => cases fv with | zero => rfl | succ fv => cases fv with | zero => rfl | succ _ => rfl
    rw [hc_eq, ← hvi, ← lblAt_unpackL4x5] at hchk
    have hvi_lt : siteIdx v < 20 := by unfold siteIdx; have := v.1.isLt; have := v.2.isLt; omega
    rw [← hs_bit (siteIdx v) hvi_lt] at hchk
    rw [bdyList4x5_len]
    by_cases hsv : sm.testBit (siteIdx v) = true
    · simp only [hsv, Bool.true_and, Bool.xor_self, Bool.false_and, Bool.or_false,
                 Bool.and_eq_true, decide_eq_true_eq] at hchk
      simp only [hsv, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; exact ⟨⟨hchk.1.1, hchk.1.2⟩, hchk.2⟩
    · have hsvf : sm.testBit (siteIdx v) = false := Bool.eq_false_iff.mpr hsv
      simp only [hsvf, Bool.false_and, Bool.false_or, Bool.true_xor, Bool.true_and,
                 Bool.and_eq_true, decide_eq_true_eq] at hchk
      simp only [hsvf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq]; exact ⟨hchk.2.1, hchk.2.2⟩
  · -- 3. `forestOk = true`
    unfold bsCheckForest4x5 at hforest
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hforest
    simp only [List.all_eq_true]
    intro v _
    have hvi_lt : siteIdx v < 20 := by unfold siteIdx; have := v.1.isLt; have := v.2.isLt; omega
    rw [bdyList4x5_len]
    set c := lblAt Lk v
    by_cases hc_act : 1 ≤ c ∧ c ≤ 14
    · have hnot0 : (c == 0 || 14 < c) = false := by simp; omega
      simp only [hnot0, Bool.false_eq_true, ↓reduceIte]
      have hcm1 : c - 1 < 14 := by omega
      have hπ1 : (flipPerm 4 5 ⟨fVal, hf⟩)[c - 1]? =
          some ((flipPerm 4 5 ⟨fVal, hf⟩)[c - 1]'(by rw [flipPerm_length, bdyList4x5_len]; exact hcm1)) :=
        List.getElem?_eq_getElem (by rw [flipPerm_length, bdyList4x5_len]; exact hcm1)
      rw [hπ1]; dsimp only
      set rootIdx := (flipPerm 4 5 ⟨fVal, hf⟩)[c - 1]'(by rw [flipPerm_length, bdyList4x5_len]; exact hcm1)
      have hroot_lt : rootIdx < 14 := flipPerm4x5_lt ⟨fVal, hf⟩ ⟨c - 1, hcm1⟩
      have hb1 : (bdyList 4 5)[rootIdx]? = some ((bdyList 4 5)[rootIdx]'(by rw [bdyList4x5_len]; exact hroot_lt)) :=
        List.getElem?_eq_getElem (by rw [bdyList4x5_len]; exact hroot_lt)
      rw [hb1]; dsimp only
      set rootV := (bdyList 4 5)[rootIdx]'(by rw [bdyList4x5_len]; exact hroot_lt)
      have hchk := congrArg (fun z => z.testBit k) (hforest (siteIdx v) hvi_lt)
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, testBit_allOnes, hk, hk2, decide_true,
                 Bool.and_true, testBit_bsIn1to14 hk2] at hchk
      have hlv_eq : laneVal (lblPlanes L (siteIdx v)) k 4 = c := (lblAt_unpackL4x5 L k v).symm
      rw [hlv_eq] at hchk
      simp only [hc_act.1, hc_act.2, and_self, decide_true, Bool.xor_self, Bool.false_or] at hchk
      -- Determine whether `isRoot.testBit k = decide (v = rootV)`!
      have hisRoot_eq :
          (match siteBdyIdx4x5 (siteIdx v) with
           | none => 0
           | some b => bsMux4 (allOnes 2048) f0 f1
               (bsConstEq4 (allOnes 2048) (lblPlanes L (siteIdx v)) (fp4x5_0.getD b 0 + 1))
               (bsConstEq4 (allOnes 2048) (lblPlanes L (siteIdx v)) (fp4x5_1.getD b 0 + 1))
               (bsConstEq4 (allOnes 2048) (lblPlanes L (siteIdx v)) (fp4x5_2.getD b 0 + 1))
               (bsConstEq4 (allOnes 2048) (lblPlanes L (siteIdx v)) (fp4x5_3.getD b 0 + 1))).testBit k =
          (v == rootV) := by
        have hsb := siteBdyIdx4x5_spec v
        cases hopt : siteBdyIdx4x5 (siteIdx v) with
        | none =>
          rw [hopt] at hsb
          have hne : v ≠ rootV := (hsb ⟨rootIdx, hroot_lt⟩).symm
          simp [hne]
        | some b =>
          rw [hopt] at hsb; dsimp only at hsb
          have hb14 : b < 14 := by by_contra h; rw [dif_neg h] at hsb; exact hsb
          have hv_bdy : (bdyList 4 5)[b]'(by rw [bdyList4x5_len]; exact hb14) = v := by rwa [dif_pos hb14] at hsb
          rw [testBit_bsMux4 hk2]
          have h0lt : fp4x5_0.getD b 0 + 1 < 16 := by
            have : ∀ j : Fin 14, fp4x5_0.getD j.val 0 + 1 < 16 := by decide
            exact this ⟨b, hb14⟩
          have h1lt : fp4x5_1.getD b 0 + 1 < 16 := by
            have : ∀ j : Fin 14, fp4x5_1.getD j.val 0 + 1 < 16 := by decide
            exact this ⟨b, hb14⟩
          have h2lt : fp4x5_2.getD b 0 + 1 < 16 := by
            have : ∀ j : Fin 14, fp4x5_2.getD j.val 0 + 1 < 16 := by decide
            exact this ⟨b, hb14⟩
          have h3lt : fp4x5_3.getD b 0 + 1 < 16 := by
            have : ∀ j : Fin 14, fp4x5_3.getD j.val 0 + 1 < 16 := by decide
            exact this ⟨b, hb14⟩
          have hpb_val : (match fVal with
              | 0 => fp4x5_0.getD b 0 | 1 => fp4x5_1.getD b 0
              | 2 => fp4x5_2.getD b 0 | _ => fp4x5_3.getD b 0) =
              (flipPerm 4 5 ⟨fVal, hf⟩)[b]'(by rw [flipPerm_length, bdyList4x5_len]; exact hb14) :=
            (flipPerm4x5_eq ⟨fVal, hf⟩ ⟨b, hb14⟩).symm
          have hmatch : (match fVal with
              | 0 => (bsConstEq4 (allOnes 2048) (lblPlanes L (siteIdx v)) (fp4x5_0.getD b 0 + 1)).testBit k
              | 1 => (bsConstEq4 (allOnes 2048) (lblPlanes L (siteIdx v)) (fp4x5_1.getD b 0 + 1)).testBit k
              | 2 => (bsConstEq4 (allOnes 2048) (lblPlanes L (siteIdx v)) (fp4x5_2.getD b 0 + 1)).testBit k
              | _ => (bsConstEq4 (allOnes 2048) (lblPlanes L (siteIdx v)) (fp4x5_3.getD b 0 + 1)).testBit k) =
              decide (c = (flipPerm 4 5 ⟨fVal, hf⟩)[b]'(by rw [flipPerm_length, bdyList4x5_len]; exact hb14) + 1) := by
            rw [← hpb_val]
            generalize fVal = fv
            cases fv with
            | zero => rw [testBit_bsConstEq4 hk2 h0lt, hlv_eq]; rfl
            | succ fv => cases fv with
              | zero => rw [testBit_bsConstEq4 hk2 h1lt, hlv_eq]; rfl
              | succ fv => cases fv with
                | zero => rw [testBit_bsConstEq4 hk2 h2lt, hlv_eq]; rfl
                | succ _ => rw [testBit_bsConstEq4 hk2 h3lt, hlv_eq]; rfl
          change (match fVal with | 0 => _ | 1 => _ | 2 => _ | _ => _) = (v == rootV)
          rw [hmatch]
          -- `c = π[b] + 1 ↔ b = π[c - 1]` by involution `flipPerm4x5_invol`, and `b = rootIdx ↔ v = rootV`!
          have hiff : c = (flipPerm 4 5 ⟨fVal, hf⟩)[b]'(by rw [flipPerm_length, bdyList4x5_len]; exact hb14) + 1 ↔ v = rootV := by
            constructor
            · intro hce
              have hinv := flipPerm4x5_invol ⟨fVal, hf⟩ ⟨b, hb14⟩
              dsimp only at hinv
              have hcm1_eq : c - 1 = (flipPerm 4 5 ⟨fVal, hf⟩)[b]'(by rw [flipPerm_length, bdyList4x5_len]; exact hb14) := by omega
              rw [← hcm1_eq, hπ1] at hinv
              have hrb : rootIdx = b := Option.some.inj hinv
              dsimp only [rootV]; rw [← hv_bdy]; simp [hrb]
            · intro hvr
              have hnodup : (bdyList 4 5).Nodup := by decide
              have hbr : b = rootIdx := by
                have h1 : (bdyList 4 5)[b]'(by rw [bdyList4x5_len]; exact hb14) =
                    (bdyList 4 5)[rootIdx]'(by rw [bdyList4x5_len]; exact hroot_lt) := hv_bdy.trans hvr
                exact (List.Nodup.getElem_inj_iff hnodup).mp h1
              have hinv := flipPerm4x5_invol ⟨fVal, hf⟩ ⟨c - 1, hcm1⟩
              dsimp only at hinv
              change (flipPerm 4 5 ⟨fVal, hf⟩)[rootIdx]? = some (c - 1) at hinv
              rw [← hbr, List.getElem?_eq_getElem (by rw [flipPerm_length, bdyList4x5_len]; exact hb14)] at hinv
              have := Option.some.inj hinv
              omega
          by_cases h : v = rootV <;> simp [h, hiff]
      rw [hisRoot_eq] at hchk
      by_cases hvr : (v == rootV) = true
      · simp only [hvr, Bool.true_and, Bool.xor_self, Bool.false_and, Bool.or_false, ↓reduceIte] at hchk ⊢
        rw [hs_bit (siteIdx v) hvi_lt]; exact hchk
      · have hvrf : (v == rootV) = false := Bool.eq_false_iff.mpr hvr
        simp only [hvrf, Bool.false_eq_true, Bool.false_and, Bool.false_or, Bool.true_xor, Bool.not_false, Bool.true_and, ↓reduceIte] at hchk ⊢
        -- Extract the unique direction `d < 8` where `dirAt Pk v = d` and `edgeOk ∧ lblOk ∧ depOk` holds!
        have hfold_or : ∀ (f : ℕ → ℕ) (n : ℕ),
            ((List.range n).foldl (fun acc d => acc ||| f d) 0).testBit k = true →
            ∃ d < n, (f d).testBit k = true := by
          intro f n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
                Nat.testBit_or, Bool.or_eq_true]
            rintro (h | h)
            · rcases ih h with ⟨d, hd, hfd⟩; exact ⟨d, by omega, hfd⟩
            · exact ⟨n, by omega, h⟩
        let fStep : ℕ → ℕ := fun d =>
          match neighbor4x5 (siteIdx v) d with
          | none => 0
          | some (u, optSq) =>
            let isD := bsConstEq3 (allOnes 2048) (dirPlanes P (siteIdx v)) d
            let edgeOk := match optSq with
              | none => s (siteIdx v) &&& s u
              | some q => s (siteIdx v) &&& s u &&& a q
            let lblOk := bsEqN (allOnes 2048) (lblPlanes L u) (lblPlanes L (siteIdx v)) 4
            let depOk := bsCmp (allOnes 2048) (depPlanes P u) (depPlanes P (siteIdx v)) 5 0
            isD &&& edgeOk &&& lblOk &&& depOk
        have hfold_eq : (List.range 8).foldl (fun acc d =>
            match neighbor4x5 (siteIdx v) d with
            | none => acc
            | some (u, optSq) =>
              acc ||| (bsConstEq3 (allOnes 2048) (dirPlanes P (siteIdx v)) d &&&
                (match optSq with | none => s (siteIdx v) &&& s u | some q => s (siteIdx v) &&& s u &&& a q) &&&
                bsEqN (allOnes 2048) (lblPlanes L u) (lblPlanes L (siteIdx v)) 4 &&&
                bsCmp (allOnes 2048) (depPlanes P u) (depPlanes P (siteIdx v)) 5 0)) 0 =
            (List.range 8).foldl (fun acc d => acc ||| fStep d) 0 := by
          have hgen : ∀ (l : List ℕ) (init : ℕ),
              l.foldl (fun acc d =>
                match neighbor4x5 (siteIdx v) d with
                | none => acc
                | some (u, optSq) =>
                  acc ||| (bsConstEq3 (allOnes 2048) (dirPlanes P (siteIdx v)) d &&&
                    (match optSq with | none => s (siteIdx v) &&& s u | some q => s (siteIdx v) &&& s u &&& a q) &&&
                    bsEqN (allOnes 2048) (lblPlanes L u) (lblPlanes L (siteIdx v)) 4 &&&
                    bsCmp (allOnes 2048) (depPlanes P u) (depPlanes P (siteIdx v)) 5 0)) init =
              l.foldl (fun acc d => acc ||| fStep d) init := by
            intro l
            induction l with
            | nil => intro _; rfl
            | cons d rest ih =>
              intro init; simp only [List.foldl_cons]
              rw [← ih]; congr 1
              dsimp only [fStep]; cases neighbor4x5 (siteIdx v) d with
              | none => simp
              | some p => rfl
          exact hgen _ 0
        rw [hfold_eq] at hchk
        rcases hfold_or fStep 8 hchk with ⟨d, hd8, hfd⟩
        dsimp only [fStep] at hfd
        cases hnb : neighbor4x5 (siteIdx v) d with
        | none => rw [hnb] at hfd; simp at hfd
        | some p =>
          rw [hnb] at hfd
          rcases p with ⟨uIdx, optSq⟩
          simp only [Nat.testBit_and, testBit_bsConstEq3 hk2 hd8, testBit_bsEqN hk2,
                     testBit_bsCmp_lt hk2, Bool.and_eq_true, decide_eq_true_eq] at hfd
          obtain ⟨⟨⟨hdir_eq, hedge⟩, hlbl_eq⟩, hdep_lt⟩ := hfd
          have hdir_val : dirAt Pk v = d := by rw [dirAt_unpackP4x5]; exact hdir_eq
          rw [hdir_val]
          -- Verify `checkParentEdge sm am v d = some u` with `siteIdx u = uIdx`!
          have hnb_bnds := neighbor4x5_bounds hd8 hnb
          have hpe : ∃ u : TileSite 4 5, siteIdx u = uIdx ∧ checkParentEdge sm am v d = some u := by
            apply checkParentEdge_of_neighbor4x5 hd8 hnb
            · rw [hs_bit _ hvi_lt]; cases optSq with
              | none => simp only [Nat.testBit_and, Bool.and_eq_true] at hedge; exact hedge.1
              | some q => simp only [Nat.testBit_and, Bool.and_eq_true] at hedge; exact hedge.1.1
            · rw [hs_bit _ hnb_bnds.1]; cases optSq with
              | none => simp only [Nat.testBit_and, Bool.and_eq_true] at hedge; exact hedge.2
              | some q => simp only [Nat.testBit_and, Bool.and_eq_true] at hedge; exact hedge.1.2
            · cases optSq with
              | none => trivial
              | some q =>
                dsimp only
                have hq_lt : q < 12 := hnb_bnds.2
                rw [ha_bit q hq_lt]
                simp only [Nat.testBit_and, Bool.and_eq_true] at hedge; exact hedge.2
          rcases hpe with ⟨u, huIdx, hpe_eq⟩
          rw [hpe_eq]; dsimp only
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
          rw [lblAt_unpackL4x5, depAt_unpackP4x5, depAt_unpackP4x5, huIdx]
          exact ⟨hlbl_eq.trans hlv_eq, hdep_lt⟩
    · have hskip : (c == 0 || 14 < c) = true := by simp; omega
      simp [hskip]

end Witness4x5

/-! ### Part 3: 11-Step GMP Prefix Sum on `2048 × 32`-Bit Words -/

section PrefixSum

/-- 11-step Kogge-Stone prefix sum on a `2048 × 32`-bit GMP word `X` (containing two
16-bit half-lanes per 32-bit lane). Runs in 11 shifts and 11 additions! -/
def prefixSum11 (X : ℕ) : ℕ :=
  let M := allOnes 65536
  let x1  := (X   + (X   <<< (32 * 2 ^ 0)))  &&& M
  let x2  := (x1  + (x1  <<< (32 * 2 ^ 1)))  &&& M
  let x3  := (x2  + (x2  <<< (32 * 2 ^ 2)))  &&& M
  let x4  := (x3  + (x3  <<< (32 * 2 ^ 3)))  &&& M
  let x5  := (x4  + (x4  <<< (32 * 2 ^ 4)))  &&& M
  let x6  := (x5  + (x5  <<< (32 * 2 ^ 5)))  &&& M
  let x7  := (x6  + (x6  <<< (32 * 2 ^ 6)))  &&& M
  let x8  := (x7  + (x7  <<< (32 * 2 ^ 7)))  &&& M
  let x9  := (x8  + (x8  <<< (32 * 2 ^ 8)))  &&& M
  let x10 := (x9  + (x9  <<< (32 * 2 ^ 9)))  &&& M
  (x10 + (x10 <<< (32 * 2 ^ 10))) &&& M

/-- One step of `prefixSum11`: adding `x` to `x <<< (32 * step)` modulo `2^65536` adds
each 16-bit half-lane `2*k + b` to `2*(k - step) + b` when no 16-bit carry occurs. -/
private theorem lane16_prefixStep {step : ℕ} (x : ℕ) (hx_lt : x < 2 ^ 65536)
    (hnoc : ∀ k < 2048, ∀ b < 2,
      lane 16 (2 * k + b) x + (if step ≤ k then lane 16 (2 * (k - step) + b) x else 0) < 2 ^ 16) :
    let y := (x + (x <<< (32 * step))) &&& allOnes 65536
    y < 2 ^ 65536 ∧
    ∀ k < 2048, ∀ b < 2,
      lane 16 (2 * k + b) y =
        lane 16 (2 * k + b) x + (if step ≤ k then lane 16 (2 * (k - step) + b) x else 0) := by
  intro y
  have hy_lt : y < 2 ^ 65536 := by
    dsimp only [y, allOnes]
    have h165 : (1 : ℕ) <<< 65536 = 2 ^ 65536 := by rw [Nat.shiftLeft_eq, one_mul]
    rw [h165]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (Nat.sub_lt (Nat.two_pow_pos 65536) Nat.zero_lt_one)
  refine ⟨hy_lt, ?_⟩
  -- Truncate `x <<< (32 * step)` to `< 2^65536` and apply `lane_add_no_carry` (B = 16, L = 4096)!
  set z := (x <<< (32 * step)) % 2 ^ 65536
  have hz_lt : z < 2 ^ 65536 := Nat.mod_lt _ (Nat.two_pow_pos 65536)
  have hlane_z : ∀ k < 2048, ∀ b < 2,
      lane 16 (2 * k + b) z = if step ≤ k then lane 16 (2 * (k - step) + b) x else 0 := by
    intro k hk b hb
    apply Nat.eq_of_testBit_eq; intro bit
    unfold lane z
    rw [show (1 <<< 16) = 2 ^ 16 from by rw [Nat.shiftLeft_eq, one_mul], Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
        Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    by_cases hbit : bit < 16
    · have hlt65 : 16 * (2 * k + b) + bit < 65536 := by omega
      simp only [hbit, hlt65, decide_true, Bool.true_and]
      by_cases hst : step ≤ k
      · have hge : 32 * step ≤ 16 * (2 * k + b) + bit := by omega
        have hsub : 16 * (2 * k + b) + bit - 32 * step = 16 * (2 * (k - step) + b) + bit := by omega
        simp only [hst, ↓reduceIte, hge, decide_true, Bool.true_and, hsub,
                   Nat.shiftLeft_eq, one_mul, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, hbit]
      · have hlt : ¬(32 * step ≤ 16 * (2 * k + b) + bit) := by omega
        simp [hst, hlt]
    · simp only [hbit, decide_false, Bool.false_and]
      split_ifs
      · rw [Nat.testBit_mod_two_pow]; simp [hbit]
      · simp
  have hnoc4096 : ∀ j < 4096, lane 16 j x + lane 16 j z < 2 ^ 16 := by
    intro j hj
    have hj_eq : j = 2 * (j / 2) + j % 2 := by omega
    rw [hj_eq, hlane_z (j / 2) (by omega) (j % 2) (by omega)]
    exact hnoc (j / 2) (by omega) (j % 2) (by omega)
  have hadd := lane_add_no_carry (B := 16) (L := 4096) (by simpa using hx_lt) (by simpa using hz_lt) hnoc4096
  have hy_eq : y = x + z := by
    dsimp only [y, allOnes]
    rw [show (1 <<< 65536) = 2 ^ 65536 from by rw [Nat.shiftLeft_eq, one_mul], Nat.and_two_pow_sub_one_eq_mod]
    have hmod_z : (x + (x <<< (32 * step))) % 2 ^ 65536 = (x + z) % 2 ^ 65536 := by
      dsimp only [z]; rw [Nat.add_mod x (x <<< (32 * step)), Nat.add_mod x ((x <<< (32 * step)) % 2 ^ 65536), Nat.mod_mod]
    rw [hmod_z, Nat.mod_eq_of_lt (by simpa using hadd.1)]
  intro k hk b hb
  rw [hy_eq, hadd.2 (2 * k + b) (by omega), hlane_z k hk b hb]

/-- **Exactness of `prefixSum11`**:
If `X < 2^65536` and every 16-bit half-lane of `X` is `≤ 16`, then for every `k < 2048` and `b ∈ {0, 1}`,
`lane 16 (2*k + b) (prefixSum11 X) = ∑ j ∈ Finset.range (k + 1), lane 16 (2*j + b) X`! -/
theorem lane16_prefixSum11 {X : ℕ} (hX_lt : X < 2 ^ 65536)
    (hX_le : ∀ k < 2048, ∀ b < 2, lane 16 (2 * k + b) X ≤ 16) :
    ∀ k < 2048, ∀ b < 2,
      lane 16 (2 * k + b) (prefixSum11 X) = ∑ j ∈ Finset.range (k + 1), lane 16 (2 * j + b) X := by
  -- Helper: prefix-window sum `W s k b = ∑ j ∈ [k + 1 - min(k+1, 2^s), k], f j`
  let f : ℕ → ℕ → ℕ := fun b j => lane 16 (2 * j + b) X
  let win : ℕ → ℕ → ℕ → ℕ := fun s b k =>
    ∑ j ∈ Finset.Ico (k + 1 - min (k + 1) (2 ^ s)) (k + 1), f b j
  have hwin0 : ∀ k < 2048, ∀ b < 2, win 0 b k = f b k := by
    intro k _ b _
    dsimp only [win]
    have hmin : min (k + 1) (2 ^ 0) = 1 := by omega
    rw [hmin, show k + 1 - 1 = k by omega, Nat.Ico_succ_singleton, Finset.sum_singleton]
  have hwin_step : ∀ s k b,
      win (s + 1) b k = win s b k + if 2 ^ s ≤ k then win s b (k - 2 ^ s) else 0 := by
    intro s k b
    dsimp only [win]
    by_cases hle : 2 ^ s ≤ k
    · rw [if_pos hle]
      have h1 : k + 1 - min (k + 1) (2 ^ s) = k + 1 - 2 ^ s := by
        have : min (k + 1) (2 ^ s) = 2 ^ s := Nat.min_eq_right (by omega)
        rw [this]
      have h2 : k - 2 ^ s + 1 = k + 1 - 2 ^ s := by omega
      have h3 : k - 2 ^ s + 1 - min (k - 2 ^ s + 1) (2 ^ s) = k + 1 - min (k + 1) (2 ^ (s + 1)) := by
        have hp : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [pow_succ]; ring
        have hpos : 0 < 2 ^ s := Nat.two_pow_pos s
        omega
      rw [h1, h3, h2]
      rw [add_comm (∑ j ∈ Finset.Ico (k + 1 - 2 ^ s) (k + 1), f b j)]
      have hle_min : 2 ^ s ≤ min (k + 1) (2 ^ (s + 1)) :=
        le_min (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
      exact (Finset.sum_Ico_consecutive (f b) (Nat.sub_le_sub_left hle_min (k + 1)) (Nat.sub_le _ _)).symm
    · rw [if_neg hle, add_zero]
      have h1 : min (k + 1) (2 ^ s) = k + 1 := Nat.min_eq_left (by omega)
      have h2 : min (k + 1) (2 ^ (s + 1)) = k + 1 := Nat.min_eq_left (by have : 2 ^ s ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega); omega)
      rw [h1, h2]
  have hwin_le : ∀ s ≤ 11, ∀ k < 2048, ∀ b < 2, win s b k ≤ 16 * 2 ^ s := by
    intro s _ k hk b hb
    dsimp only [win]
    calc ∑ j ∈ Finset.Ico (k + 1 - min (k + 1) (2 ^ s)) (k + 1), f b j
        ≤ ∑ _j ∈ Finset.Ico (k + 1 - min (k + 1) (2 ^ s)) (k + 1), 16 := by
          apply Finset.sum_le_sum; intro j hj
          have hj_lt : j < k + 1 := (Finset.mem_Ico.mp hj).2
          exact hX_le j (by omega) b hb
      _ = (k + 1 - (k + 1 - min (k + 1) (2 ^ s))) * 16 := by simp [Nat.card_Ico]
      _ ≤ 2 ^ s * 16 := Nat.mul_le_mul_right 16 (by rw [Nat.sub_sub_self (Nat.min_le_left _ _)]; exact Nat.min_le_right _ _)
      _ = 16 * 2 ^ s := mul_comm _ _
  -- Step inductively through `s = 0..10`!
  have hstep_gen : ∀ (s : ℕ) (hs : s < 11) (xs : ℕ),
      xs < 2 ^ 65536 →
      (∀ k < 2048, ∀ b < 2, lane 16 (2 * k + b) xs = win s b k) →
      let ys := (xs + (xs <<< (32 * 2 ^ s))) &&& allOnes 65536
      ys < 2 ^ 65536 ∧ ∀ k < 2048, ∀ b < 2, lane 16 (2 * k + b) ys = win (s + 1) b k := by
    intro s hs xs hxs_lt hxs_eq
    have hnoc : ∀ k < 2048, ∀ b < 2,
        lane 16 (2 * k + b) xs + (if 2 ^ s ≤ k then lane 16 (2 * (k - 2 ^ s) + b) xs else 0) < 2 ^ 16 := by
      intro k hk b hb
      rw [hxs_eq k hk b hb]
      by_cases hle : 2 ^ s ≤ k
      · rw [if_pos hle, hxs_eq (k - 2 ^ s) (by have := Nat.two_pow_pos s; omega) b hb]
        have h1 := hwin_le s (by omega) k hk b hb
        have h2 := hwin_le s (by omega) (k - 2 ^ s) (by have := Nat.two_pow_pos s; omega) b hb
        have hpow : 2 ^ s ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h210 : (2 : ℕ) ^ 10 = 1024 := by norm_num
        have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
        linarith
      · rw [if_neg hle, add_zero]
        have h1 := hwin_le s (by omega) k hk b hb
        have hpow : 2 ^ s ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h210 : (2 : ℕ) ^ 10 = 1024 := by norm_num
        have h16 : (2 : ℕ) ^ 16 = 65536 := by norm_num
        linarith
    obtain ⟨hylt, hyeq⟩ := lane16_prefixStep (step := 2 ^ s) xs hxs_lt hnoc
    refine ⟨hylt, fun k hk b hb => ?_⟩
    rw [hyeq k hk b hb, hxs_eq k hk b hb, hwin_step s k b]
    congr 1; split_ifs with hle
    · exact hxs_eq (k - 2 ^ s) (by have := Nat.two_pow_pos s; omega) b hb
    · rfl
  unfold prefixSum11
  dsimp only
  have h0 : X < 2 ^ 65536 ∧ ∀ k < 2048, ∀ b < 2, lane 16 (2 * k + b) X = win 0 b k :=
    ⟨hX_lt, fun k hk b hb => (hwin0 k hk b hb).symm⟩
  have h1  := hstep_gen 0  (by norm_num) _ h0.1  h0.2
  have h2  := hstep_gen 1  (by norm_num) _ h1.1  h1.2
  have h3  := hstep_gen 2  (by norm_num) _ h2.1  h2.2
  have h4  := hstep_gen 3  (by norm_num) _ h3.1  h3.2
  have h5  := hstep_gen 4  (by norm_num) _ h4.1  h4.2
  have h6  := hstep_gen 5  (by norm_num) _ h5.1  h5.2
  have h7  := hstep_gen 6  (by norm_num) _ h6.1  h6.2
  have h8  := hstep_gen 7  (by norm_num) _ h7.1  h7.2
  have h9  := hstep_gen 8  (by norm_num) _ h8.1  h8.2
  have h10 := hstep_gen 9  (by norm_num) _ h9.1  h9.2
  have h11 := hstep_gen 10 (by norm_num) _ h10.1 h10.2
  intro k hk b hb
  rw [h11.2 k hk b hb]
  dsimp only [win, f]
  have hmin : min (k + 1) (2 ^ 11) = k + 1 := Nat.min_eq_left (by omega)
  rw [hmin, Nat.sub_self, Nat.Ico_zero_eq_range]

end PrefixSum

/-! ### Part 4: `transpose32x2048`, Bit-Sliced Features & Leaf-B Histogram Checker -/

section LeafBChecker

/-- Inverse transpose: `32` 2048-bit planes (`2048*b + k`) to `2048` 32-bit lanes (`32*k + b`),
masked to `< 2^65536`. -/
def transpose32x2048 (x : ℕ) : ℕ :=
  transposeSwaps16.foldl (fun acc pq ↦ swapBitPos16 pq.1 pq.2 acc) x &&& allOnes 65536

theorem transpose32x2048_lt (x : ℕ) : transpose32x2048 x < 2 ^ 65536 := by
  unfold transpose32x2048 allOnes
  have h165 : (1 : ℕ) <<< 65536 = 2 ^ 65536 := by rw [Nat.shiftLeft_eq, one_mul]
  rw [h165]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (Nat.sub_lt (Nat.two_pow_pos 65536) Nat.zero_lt_one)

private theorem testBit_1_w (k : ℕ) : Nat.testBit 1 k = decide (k = 0) := by
  cases k with | zero => rfl | succ k => simp [Nat.testBit_succ]

private theorem testBit_add_mul_pow_lo_w {a b m k : ℕ} (ha : a < 2 ^ m) (hk : k < m) :
    (a + 2 ^ m * b).testBit k = a.testBit k := by
  have hdiv : (a + 2 ^ m * b) % 2 ^ m = a := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have h1 := congrArg (fun n ↦ n.testBit k) hdiv
  rw [Nat.testBit_mod_two_pow] at h1
  simpa [hk] using h1

private theorem testBit_add_mul_pow_hi_w {a b m k : ℕ} (ha : a < 2 ^ m) :
    (a + 2 ^ m * b).testBit (m + k) = b.testBit k := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
      pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos m),
      Nat.div_eq_of_lt ha, Nat.zero_add]

theorem testBit_transpose32x2048 (x : ℕ) {k b : ℕ} (hk : k < 2048) (hb : b < 32) :
    (transpose32x2048 x).testBit (32 * k + b) = x.testBit (2048 * b + k) := by
  unfold transpose32x2048
  rw [Nat.testBit_and, testBit_allOnes]
  simp only [show 32 * k + b < 65536 by omega, decide_true, Bool.and_true]
  have hrev : transposeSwaps16 = transposeSwaps16.reverse.reverse := (List.reverse_reverse _).symm
  conv_lhs => rw [hrev]
  have hsws : ∀ pq ∈ transposeSwaps16.reverse, pq.2 < pq.1 ∧ pq.1 < 16 := by decide
  rw [testBit_foldl_swapBitPos16 transposeSwaps16.reverse hsws x (by omega)]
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
            rw [testBit_1_w]; by_cases h : p ≤ r <;> simp [h]; omega
          have hq1 : (decide (q ≤ r) && Nat.testBit 1 (r - q)) = false := by
            rw [testBit_1_w]; by_cases h : q ≤ r <;> simp [h]; omega
          simp [hrp, hrq, hp1, hq1]
    · rw [if_neg (by simp), Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
      by_cases hrp : r = p
      · rw [hrp]; simp [show p ≠ q by omega, hp, hq]
      · by_cases hrq : r = q
        · rw [hrq]; simp [show q ≠ p by omega, show ¬(p ≤ q) by omega, hp, hq]
        · have hp1 : (decide (p ≤ r) && Nat.testBit 1 (r - p)) = false := by
            rw [testBit_1_w]; by_cases h : p ≤ r <;> simp [h]; omega
          have hq1 : (decide (q ≤ r) && Nat.testBit 1 (r - q)) = false := by
            rw [testBit_1_w]; by_cases h : q ≤ r <;> simp [h]; omega
          simp [hrp, hrq, hp1, hq1]
    · by_cases hrp : r = p <;> by_cases hrq : r = q <;> simp [hrp, hrq, hp, hq]
  apply Nat.eq_of_testBit_eq; intro j
  by_cases hj : j < 16
  · have hrot : ∀ r < 16,
        (transposeSwaps16.reverse.foldl (fun idx pq ↦ swapIdxBits pq.1 pq.2 idx) (32 * k + b)).testBit r =
        (32 * k + b).testBit ((r + 5) % 16) := by
      intro r hr
      interval_cases r <;> simp [transposeSwaps16, hstep]
    rw [hrot j hj]
    have h1 : (32 * k + b).testBit ((j + 5) % 16) =
        if j < 11 then k.testBit j else b.testBit (j - 11) := by
      have heq : 32 * k + b = b + 2 ^ 5 * k := by ring
      rw [heq]
      by_cases hj11 : j < 11
      · rw [show (j + 5) % 16 = 5 + j by omega, testBit_add_mul_pow_hi_w (by omega : b < 2 ^ 5)]; simp [hj11]
      · rw [show (j + 5) % 16 = j - 11 by omega, testBit_add_mul_pow_lo_w (by omega : b < 2 ^ 5) (by omega)]; simp [hj11]
    have h2 : (2048 * b + k).testBit j = if j < 11 then k.testBit j else b.testBit (j - 11) := by
      have heq : 2048 * b + k = k + 2 ^ 11 * b := by ring
      rw [heq]
      by_cases hj11 : j < 11
      · rw [testBit_add_mul_pow_lo_w (by omega : k < 2 ^ 11) hj11]; simp [hj11]
      · rw [show j = 11 + (j - 11) by omega, testBit_add_mul_pow_hi_w (by omega : k < 2 ^ 11)]; simp [hj11]
    rw [h1, h2]
  · have hlt1 : transposeSwaps16.reverse.foldl (fun idx pq ↦ swapIdxBits pq.1 pq.2 idx) (32 * k + b) < 65536 := by
      have hpres : ∀ (sws : List (ℕ × ℕ)) (i : ℕ), (∀ pq ∈ sws, pq.2 < pq.1 ∧ pq.1 < 16) → i < 65536 →
          sws.foldl (fun idx pq ↦ swapIdxBits pq.1 pq.2 idx) i < 65536 := by
        intro sws
        induction sws with
        | nil => intro i _ hi; exact hi
        | cons pq rest ih =>
          intro i h hi
          have hpq := h pq (List.mem_cons_self ..)
          exact ih _ (fun x hx ↦ h x (List.mem_cons_of_mem _ hx)) (swapIdxBits_lt_65536 hpq.2 (by omega) hi)
      exact hpres transposeSwaps16.reverse (32 * k + b) hsws (by omega)
    have hge : 16 ≤ j := Nat.le_of_not_lt hj
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show _ < 2 ^ 16 from hlt1) (Nat.pow_le_pow_right (by norm_num) hge)),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 2048 * b + k < 2 ^ 16 by omega) (Nat.pow_le_pow_right (by norm_num) hge))]

/-- Bit-sliced 3-bit sum of 2 bit-planes. -/
def bsSum2 (b0 b1 : ℕ) : ℕ × ℕ × ℕ :=
  (b0 ^^^ b1, b0 &&& b1, 0)

theorem val_bsSum2 (b0 b1 k : ℕ) :
    let r := bsSum2 b0 b1
    (if r.1.testBit k then 1 else 0) + 2 * (if r.2.1.testBit k then 1 else 0) +
    4 * (if r.2.2.testBit k then 1 else 0) =
    (if b0.testBit k then 1 else 0) + (if b1.testBit k then 1 else 0) := by
  dsimp only [bsSum2]
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.zero_testBit]
  cases b0.testBit k <;> cases b1.testBit k <;> rfl

/-- Bit-sliced 3-bit sum of 4 bit-planes. -/
def bsSum4 (b0 b1 b2 b3 : ℕ) : ℕ × ℕ × ℕ :=
  let s0 := b0 ^^^ b1
  let c0 := b0 &&& b1
  let s1 := b2 ^^^ b3
  let c1 := b2 &&& b3
  let p0 := s0 ^^^ s1
  let t  := s0 &&& s1
  let p1 := c0 ^^^ c1 ^^^ t
  let p2 := (c0 &&& c1) ||| (t &&& (c0 ^^^ c1))
  (p0, p1, p2)

theorem val_bsSum4 (b0 b1 b2 b3 k : ℕ) :
    let r := bsSum4 b0 b1 b2 b3
    (if r.1.testBit k then 1 else 0) + 2 * (if r.2.1.testBit k then 1 else 0) +
    4 * (if r.2.2.testBit k then 1 else 0) =
    (if b0.testBit k then 1 else 0) + (if b1.testBit k then 1 else 0) +
    (if b2.testBit k then 1 else 0) + (if b3.testBit k then 1 else 0) := by
  dsimp only [bsSum4]
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or]
  cases b0.testBit k <;> cases b1.testBit k <;> cases b2.testBit k <;> cases b3.testBit k <;> rfl

/-- Bit-sliced 5-bit popcount of a list of `≤ 20` bit-planes. -/
def bsPopcount5 (xs : List ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  xs.foldl (fun (p0, p1, p2, p3, p4) x => bsInc5 p0 p1 p2 p3 p4 x) (0, 0, 0, 0, 0)

theorem val_bsPopcount5 (xs : List ℕ) (hlen : xs.length ≤ 20) (k : ℕ) :
    let r := bsPopcount5 xs
    (if r.1.testBit k then 1 else 0) + 2 * (if r.2.1.testBit k then 1 else 0) +
    4 * (if r.2.2.1.testBit k then 1 else 0) + 8 * (if r.2.2.2.1.testBit k then 1 else 0) +
    16 * (if r.2.2.2.2.testBit k then 1 else 0) =
    (xs.map (fun x => if x.testBit k then 1 else 0)).sum := by
  let val5 : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun acc =>
    (if acc.1.testBit k then 1 else 0) + 2 * (if acc.2.1.testBit k then 1 else 0) +
    4 * (if acc.2.2.1.testBit k then 1 else 0) + 8 * (if acc.2.2.2.1.testBit k then 1 else 0) +
    16 * (if acc.2.2.2.2.testBit k then 1 else 0)
  have hgen : ∀ (l : List ℕ) (acc : ℕ × ℕ × ℕ × ℕ × ℕ),
      val5 acc + l.length ≤ 31 →
      val5 (l.foldl (fun (p0, p1, p2, p3, p4) x => bsInc5 p0 p1 p2 p3 p4 x) acc) =
      val5 acc + (l.map (fun x => if x.testBit k then 1 else 0)).sum := by
    intro l
    induction l with
    | nil => intro acc _; simp
    | cons x rest ih =>
      intro ⟨p0, p1, p2, p3, p4⟩ hle
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hcarry : (p0.testBit k && p1.testBit k && p2.testBit k && p3.testBit k && p4.testBit k && x.testBit k) = false := by
        by_contra h
        simp only [Bool.not_eq_false, Bool.and_eq_true] at h
        dsimp only [val5] at hle
        rw [h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2] at hle
        simp only [↓reduceIte, List.length_cons] at hle; omega
      have hinc : val5 (bsInc5 p0 p1 p2 p3 p4 x) = val5 (p0, p1, p2, p3, p4) + (if x.testBit k then 1 else 0) :=
        testBit_bsInc5 p0 p1 p2 p3 p4 x hcarry
      have hle' : val5 (bsInc5 p0 p1 p2 p3 p4 x) + rest.length ≤ 31 := by
        rw [hinc]; simp only [List.length_cons] at hle; cases x.testBit k <;> simp <;> omega
      rw [ih (bsInc5 p0 p1 p2 p3 p4 x) hle', hinc]; omega
  have h := hgen xs (0, 0, 0, 0, 0) (by simp [val5, Nat.zero_testBit]; omega)
  simp only [val5, Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero, zero_add] at h
  exact h

/-- Bit-sliced `D₂` orbit multiplicity masks `(m1, m2, m4)` for 4×5 site bit-planes `s`. -/
def bsMult4x5 (M : ℕ) (s : ℕ → ℕ) : ℕ × ℕ × ℕ :=
  let eqX  := bsEqN M s (fun i => s (flipXIdx i)) 20
  let eqY  := bsEqN M s (fun i => s (flipYIdx i)) 20
  let eqXY := bsEqN M s (fun i => s (flipXYIdx i)) 20
  let m1   := eqX &&& eqY
  let m2   := (M ^^^ m1) &&& (eqX ||| eqY ||| eqXY)
  let m4   := M ^^^ (m1 ||| m2)
  (m1, m2, m4)

private theorem mult4x5_bool_spec (sm fx fy fxy : ℕ) :
    let eqX := decide (sm = fx)
    let eqY := decide (sm = fy)
    let eqXY := decide (sm = fxy)
    let m1 := eqX && eqY
    let m2 := (true ^^ m1) && (eqX || eqY || eqXY)
    let m4 := true ^^ (m1 || m2)
    let m := if fx == sm && fy == sm then 1 else if fx == sm || fy == sm || fxy == sm then 2 else 4
    (m1 = decide (m = 1)) ∧ (m2 = decide (m = 2)) ∧ (m4 = decide (m = 4)) := by
  dsimp only
  have h1 : (fx == sm) = decide (sm = fx) := by
    by_cases h : sm = fx
    · subst h; rfl
    · rw [beq_false_of_ne (Ne.symm h), decide_eq_false h]
  have h2 : (fy == sm) = decide (sm = fy) := by
    by_cases h : sm = fy
    · subst h; rfl
    · rw [beq_false_of_ne (Ne.symm h), decide_eq_false h]
  have h3 : (fxy == sm) = decide (sm = fxy) := by
    by_cases h : sm = fxy
    · subst h; rfl
    · rw [beq_false_of_ne (Ne.symm h), decide_eq_false h]
  rw [h1, h2, h3]
  cases decide (sm = fx) <;> cases decide (sm = fy) <;> cases decide (sm = fxy) <;> decide

theorem bsMult4x5_spec {W k : ℕ} (hk : k < W) (s : ℕ → ℕ) :
    let m := bsMult4x5 (allOnes W) s
    let sm := laneVal s k 20
    (m.1.testBit k = decide (mult4x5 sm = 1)) ∧
    (m.2.1.testBit k = decide (mult4x5 sm = 2)) ∧
    (m.2.2.testBit k = decide (mult4x5 sm = 4)) := by
  dsimp only [bsMult4x5]
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, testBit_allOnes, hk, decide_true,
             testBit_bsEqN hk, laneVal_flipX, laneVal_flipY, laneVal_flipXY]
  unfold mult4x5; dsimp only
  exact mult4x5_bool_spec (laneVal s k 20) (flipX4x5 (laneVal s k 20))
    (flipY4x5 (laneVal s k 20)) (flipX4x5 (flipY4x5 (laneVal s k 20)))

/-- Multiply a 3-bit bit-sliced value `v = (v0, v1, v2)` (`≤ 4`) by `mult ∈ {1, 2, 4}`
represented by one-hot masks `(m1, m2, m4)`, yielding a 5-bit bit-sliced value (`≤ 16`). -/
def bsScaleMult (m1 m2 m4 : ℕ) (v : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  ( m1 &&& v.1,
    (m1 &&& v.2.1) ||| (m2 &&& v.1),
    (m1 &&& v.2.2) ||| (m2 &&& v.2.1) ||| (m4 &&& v.1),
    (m2 &&& v.2.2) ||| (m4 &&& v.2.1),
    m4 &&& v.2.2 )

theorem val_bsScaleMult {W k : ℕ} (hk : k < W) (s : ℕ → ℕ) (v : ℕ × ℕ × ℕ) :
    let m := bsMult4x5 (allOnes W) s
    let r := bsScaleMult m.1 m.2.1 m.2.2 v
    let val := (if v.1.testBit k then 1 else 0) + 2 * (if v.2.1.testBit k then 1 else 0) +
               4 * (if v.2.2.testBit k then 1 else 0)
    (if r.1.testBit k then 1 else 0) + 2 * (if r.2.1.testBit k then 1 else 0) +
    4 * (if r.2.2.1.testBit k then 1 else 0) + 8 * (if r.2.2.2.1.testBit k then 1 else 0) +
    16 * (if r.2.2.2.2.testBit k then 1 else 0) =
    mult4x5 (laneVal s k 20) * val := by
  have ⟨hm1, hm2, hm4⟩ := bsMult4x5_spec hk s
  dsimp only [bsScaleMult]
  simp only [Nat.testBit_and, Nat.testBit_or, hm1, hm2, hm4]
  have hmult_cases : mult4x5 (laneVal s k 20) = 1 ∨ mult4x5 (laneVal s k 20) = 2 ∨ mult4x5 (laneVal s k 20) = 4 := by
    dsimp only [mult4x5]; split_ifs <;> simp
  rcases hmult_cases with h | h | h <;> rw [h] <;>
    (cases v.1.testBit k <;> cases v.2.1.testBit k <;> cases v.2.2.testBit k <;> rfl)

/-- Pack two 5-bit bit-sliced features `(fLo, fHi)` (each plane masked to `2048` bits)
into a single `32 × 2048`-bit plane word with `fLo` in planes `0..4` and `fHi` in planes `16..20`. -/
def pack2Feat5 (M : ℕ) (fLo fHi : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  (fLo.1 &&& M) |||
  ((fLo.2.1 &&& M) <<< 2048) |||
  ((fLo.2.2.1 &&& M) <<< 4096) |||
  ((fLo.2.2.2.1 &&& M) <<< 6144) |||
  ((fLo.2.2.2.2 &&& M) <<< 8192) |||
  ((fHi.1 &&& M) <<< 32768) |||
  ((fHi.2.1 &&& M) <<< 34816) |||
  ((fHi.2.2.1 &&& M) <<< 36864) |||
  ((fHi.2.2.2.1 &&& M) <<< 38912) |||
  ((fHi.2.2.2.2 &&& M) <<< 40960)

private theorem testBit_pack2Feat5 {k b : ℕ} (hk : k < 2048) (hb : b < 32)
    (fLo fHi : ℕ × ℕ × ℕ × ℕ × ℕ) :
    (pack2Feat5 (allOnes 2048) fLo fHi).testBit (2048 * b + k) =
      match b with
      | 0 => fLo.1.testBit k
      | 1 => fLo.2.1.testBit k
      | 2 => fLo.2.2.1.testBit k
      | 3 => fLo.2.2.2.1.testBit k
      | 4 => fLo.2.2.2.2.testBit k
      | 16 => fHi.1.testBit k
      | 17 => fHi.2.1.testBit k
      | 18 => fHi.2.2.1.testBit k
      | 19 => fHi.2.2.2.1.testBit k
      | 20 => fHi.2.2.2.2.testBit k
      | _ => false := by
  have hplane : ∀ (p c : ℕ),
      ((p &&& allOnes 2048) <<< (2048 * c)).testBit (2048 * b + k) =
      if b = c then p.testBit k else false := by
    intro p c
    rw [Nat.testBit_shiftLeft, Nat.testBit_and, testBit_allOnes]
    by_cases hbc : b = c
    · subst hbc
      rw [if_pos rfl, show 2048 * b + k - 2048 * b = k by omega]
      simp [hk]
    · rw [if_neg hbc]
      by_cases hle : 2048 * c ≤ 2048 * b + k
      · have hgt : ¬(2048 * b + k - 2048 * c < 2048) := by omega
        simp [hle, hgt]
      · simp [hle]
  have h0 : (fLo.1 &&& allOnes 2048).testBit (2048 * b + k) = if b = 0 then fLo.1.testBit k else false := by
    simpa using hplane fLo.1 0
  unfold pack2Feat5
  simp only [Nat.testBit_or]
  rw [h0,
      show (2048 : ℕ) = 2048 * 1 from rfl, hplane _ 1,
      show (4096 : ℕ) = 2048 * 2 from rfl, hplane _ 2,
      show (6144 : ℕ) = 2048 * 3 from rfl, hplane _ 3,
      show (8192 : ℕ) = 2048 * 4 from rfl, hplane _ 4,
      show (32768 : ℕ) = 2048 * 16 from rfl, hplane _ 16,
      show (34816 : ℕ) = 2048 * 17 from rfl, hplane _ 17,
      show (36864 : ℕ) = 2048 * 18 from rfl, hplane _ 18,
      show (38912 : ℕ) = 2048 * 19 from rfl, hplane _ 19,
      show (40960 : ℕ) = 2048 * 20 from rfl, hplane _ 20]
  interval_cases b <;> simp

/-- Exact 16-bit half-lane extraction after `transpose32x2048 (pack2Feat5 ...)`. -/
theorem lane16_transpose_pack2Feat5 (fLo fHi : ℕ × ℕ × ℕ × ℕ × ℕ) {k : ℕ} (hk : k < 2048) :
    let X := transpose32x2048 (pack2Feat5 (allOnes 2048) fLo fHi)
    lane 16 (2 * k) X =
      (if fLo.1.testBit k then 1 else 0) + 2 * (if fLo.2.1.testBit k then 1 else 0) +
      4 * (if fLo.2.2.1.testBit k then 1 else 0) + 8 * (if fLo.2.2.2.1.testBit k then 1 else 0) +
      16 * (if fLo.2.2.2.2.testBit k then 1 else 0) ∧
    lane 16 (2 * k + 1) X =
      (if fHi.1.testBit k then 1 else 0) + 2 * (if fHi.2.1.testBit k then 1 else 0) +
      4 * (if fHi.2.2.1.testBit k then 1 else 0) + 8 * (if fHi.2.2.2.1.testBit k then 1 else 0) +
      16 * (if fHi.2.2.2.2.testBit k then 1 else 0) := by
  intro X
  constructor
  · apply Nat.eq_of_testBit_eq; intro bit
    unfold lane X
    rw [show (1 <<< 16) = 2 ^ 16 from by rw [Nat.shiftLeft_eq, one_mul],
        Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases hbit : bit < 16
    · have hidx : 16 * (2 * k) + bit = 32 * k + bit := by omega
      rw [hidx, testBit_transpose32x2048 _ hk (by omega), testBit_pack2Feat5 hk (by omega)]
      simp only [hbit, decide_true, Bool.true_and]
      interval_cases bit <;>
        (cases fLo.1.testBit k <;> cases fLo.2.1.testBit k <;> cases fLo.2.2.1.testBit k <;>
         cases fLo.2.2.2.1.testBit k <;> cases fLo.2.2.2.2.testBit k <;> rfl)
    · simp only [hbit, decide_false, Bool.false_and]
      symm; apply Nat.testBit_lt_two_pow
      have h32 : (if fLo.1.testBit k then 1 else 0) + 2 * (if fLo.2.1.testBit k then 1 else 0) +
        4 * (if fLo.2.2.1.testBit k then 1 else 0) + 8 * (if fLo.2.2.2.1.testBit k then 1 else 0) +
        16 * (if fLo.2.2.2.2.testBit k then 1 else 0) < 2 ^ 16 := by
        have hb1 : ∀ b : Bool, (if b = true then 1 else 0) ≤ 1 := fun b => by cases b <;> norm_num
        have := hb1 (fLo.1.testBit k); have := hb1 (fLo.2.1.testBit k)
        have := hb1 (fLo.2.2.1.testBit k); have := hb1 (fLo.2.2.2.1.testBit k); have := hb1 (fLo.2.2.2.2.testBit k)
        omega
      exact lt_of_lt_of_le h32 (Nat.pow_le_pow_right (by norm_num) (by omega))
  · apply Nat.eq_of_testBit_eq; intro bit
    unfold lane X
    rw [show (1 <<< 16) = 2 ^ 16 from by rw [Nat.shiftLeft_eq, one_mul],
        Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases hbit : bit < 16
    · have hidx : 16 * (2 * k + 1) + bit = 32 * k + (16 + bit) := by omega
      rw [hidx, testBit_transpose32x2048 _ hk (by omega), testBit_pack2Feat5 hk (by omega)]
      simp only [hbit, decide_true, Bool.true_and]
      interval_cases bit <;>
        (cases fHi.1.testBit k <;> cases fHi.2.1.testBit k <;> cases fHi.2.2.1.testBit k <;>
         cases fHi.2.2.2.1.testBit k <;> cases fHi.2.2.2.2.testBit k <;> rfl)
    · simp only [hbit, decide_false, Bool.false_and]
      symm; apply Nat.testBit_lt_two_pow
      have h32 : (if fHi.1.testBit k then 1 else 0) + 2 * (if fHi.2.1.testBit k then 1 else 0) +
        4 * (if fHi.2.2.1.testBit k then 1 else 0) + 8 * (if fHi.2.2.2.1.testBit k then 1 else 0) +
        16 * (if fHi.2.2.2.2.testBit k then 1 else 0) < 2 ^ 16 := by
        have hb1 : ∀ b : Bool, (if b = true then 1 else 0) ≤ 1 := fun b => by cases b <;> norm_num
        have := hb1 (fHi.1.testBit k); have := hb1 (fHi.2.1.testBit k)
        have := hb1 (fHi.2.2.1.testBit k); have := hb1 (fHi.2.2.2.1.testBit k); have := hb1 (fHi.2.2.2.2.testBit k)
        omega
      exact lt_of_lt_of_le h32 (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- Unpack the 4 key fields `(oid, n1, at_, dt)` from a packed histogram run key. -/
def runOid (key : ℕ) : ℕ := key &&& 0xFFFF
def runN1  (key : ℕ) : ℕ := (key >>> 16) &&& 0x1F
def runAt  (key : ℕ) : ℕ := (key >>> 21) &&& 0xF
def runDt  (key : ℕ) : ℕ := (key >>> 25) &&& 0xF

/-- Build the `startsMask` (1 at the start index of each run) and check total length = `cnt`
and every run has `len ≥ 1`. -/
def checkRunLayoutAux (runs : List (ℕ × ℕ × ℕ)) (pos mask : ℕ) : Option (ℕ × ℕ) :=
  match runs with
  | [] => some (pos, mask)
  | (_, len, _) :: rest =>
    if len == 0 then none
    else checkRunLayoutAux rest (pos + len) (mask ||| (1 <<< pos))

/-- Check that every plane `p` is constant across adjacent lanes inside each run
(i.e. whenever `sameRun.testBit k = true`, `p.testBit k = p.testBit (k - 1)`). -/
def checkSameRunPlanes (sameRun : ℕ) (ps : List ℕ) : Bool :=
  ps.all fun p => ((p ^^^ (p <<< 1)) &&& sameRun) == 0

/-- Pack 15 bit-planes `(n1P, atP, dtP)` (each masked to 2048 bits) into a `32 × 2048` bit matrix. -/
def packFeat15 (M : ℕ) (n1P atP dtP : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  (n1P.1 &&& M) |||
  ((n1P.2.1 &&& M) <<< 2048) |||
  ((n1P.2.2.1 &&& M) <<< 4096) |||
  ((n1P.2.2.2.1 &&& M) <<< 6144) |||
  ((n1P.2.2.2.2 &&& M) <<< 8192) |||
  ((atP.1 &&& M) <<< 10240) |||
  ((atP.2.1 &&& M) <<< 12288) |||
  ((atP.2.2.1 &&& M) <<< 14336) |||
  ((atP.2.2.2.1 &&& M) <<< 16384) |||
  ((atP.2.2.2.2 &&& M) <<< 18432) |||
  ((dtP.1 &&& M) <<< 20480) |||
  ((dtP.2.1 &&& M) <<< 22528) |||
  ((dtP.2.2.1 &&& M) <<< 24576) |||
  ((dtP.2.2.2.1 &&& M) <<< 26624) |||
  ((dtP.2.2.2.2 &&& M) <<< 28672)

/-- Check all runs' start-lane `(code, n1, at_, dt)` and 15 prefix-sum differences against `P0..P7`,
using pre-transposed `codeLoT/codeHiT/featT`, `prevOid/prevC` caching, and 32-bit paired `chk32`. -/
def checkRunsAux (orbCodeTree : BTree ℕ) (codeLoT codeHiT featT : ℕ)
    (P0 P1 P2 P3 P4 P5 P6 P7 : ℕ)
    (runs : List (ℕ × ℕ × ℕ)) (pos prevOid prevC : ℕ) : Bool :=
  match runs with
  | [] => true
  | (key, len, sums) :: rest =>
    let rStart := pos
    let rEnd := pos + len - 1
    let oid := runOid key
    let n1  := runN1 key
    let at_ := runAt key
    let dt  := runDt key
    let C   := if oid == prevOid then prevC else BTree.get 16 orbCodeTree oid
    let keyOk :=
      (lane 32 rStart codeLoT == (C &&& 0xFFFFFFFF)) &&
      (lane 32 rStart codeHiT == (C >>> 32)) &&
      (lane 32 rStart featT == (n1 ||| (at_ <<< 5) ||| (dt <<< 10)))
    let chk32 (P : ℕ) (idx2 : ℕ) : Bool :=
      let hi := lane 32 rEnd P
      let lo := if rStart == 0 then 0 else lane 32 (rStart - 1) P
      hi == lo + lane 32 idx2 sums
    let sumOk :=
      chk32 P0 0 && chk32 P1 1 && chk32 P2 2 && chk32 P3 3 &&
      chk32 P4 4 && chk32 P5 5 && chk32 P6 6 && chk32 P7 7
    keyOk && sumOk && checkRunsAux orbCodeTree codeLoT codeHiT featT P0 P1 P2 P3 P4 P5 P6 P7 rest (pos + len) oid C

/-- **Master Active-Leaf Checker (`checkLeafB4x5`)**:
Verifies in one pass over a single 65536-bit leaf of `tB`:
1. `cnt ≤ 2048`, padding lanes `cnt..2047` equal `padWord4x5`, and active lanes `0..cnt-1` have `am ⊆ activeMask4x5 sm`.
2. Bit-sliced BFS-free witness check `bsCheckWitness4x5` holds on all `cnt` active lanes (with packed `codeP lP pP`).
3. Bit-sliced `(code, n1, at_, dt)` is constant on every run in `runs`, and all 15 `mult4x5`-weighted
   orbit sums match `prefixSum11` on every run! -/
def checkLeafB4x5 (orbCodeTree : BTree ℕ) (leaf cnt : ℕ)
    (codeP lP pP f0 f1 : ℕ)
    (runs : List (ℕ × ℕ × ℕ)) : Bool :=
  let M := allOnes 2048
  let V := allOnes cnt
  let padMask := M ^^^ V
  let t := transpose2048x32 leaf
  let s : ℕ → ℕ := fun i => (t >>> (2048 * i)) &&& M
  let a : ℕ → ℕ := fun q => (t >>> (2048 * (20 + q))) &&& M
  let act : ℕ → ℕ := fun q => bsActiveSq M s q
  let code : ℕ → ℕ := fun i => (codeP >>> (2048 * i)) &&& M
  let L : ℕ → ℕ := fun i => (lP >>> (2048 * i)) &&& M
  let P : ℕ → ℕ := fun i => (pP >>> (2048 * i)) &&& M
  let padOk :=
    (List.range 20).all (fun i => (s i &&& padMask) == 0) &&
    ((a 0 &&& padMask) == padMask) &&
    (List.range 11).all (fun q => (a (q + 1) &&& padMask) == 0) &&
    (List.range 12).all (fun q => (a q &&& (M ^^^ act q) &&& V) == 0)
  decide (cnt ≤ 2048) && padOk && bsCheckWitness4x5 cnt s a code L P f0 f1 &&
    match checkRunLayoutAux runs 0 0 with
    | none => false
    | some (tot, startsMask) =>
      (tot == cnt) &&
      let n1P := bsPopcount5 ((List.range 20).map s)
      let atP := bsPopcount5 ((List.range 12).map act)
      let dtP := bsPopcount5 ((List.range 12).map a)
      let codeLoT := transpose32x2048 (codeP &&& allOnes 65536)
      let codeHiT := transpose32x2048 ((codeP >>> 65536) &&& allOnes 49152)
      let featT := transpose32x2048 (packFeat15 M n1P atP dtP)
      let (m1, m2, m4) := bsMult4x5 M s
      let fMult := bsScaleMult m1 m2 m4 (M, 0, 0)
      let fC0 := bsScaleMult m1 m2 m4 (bsSum2 (s 9) (s 10))
      let fC1 := bsScaleMult m1 m2 m4 (bsSum4 (s 5) (s 6) (s 13) (s 14))
      let fC2 := bsScaleMult m1 m2 m4 (bsSum2 (s 8) (s 11))
      let fC3 := bsScaleMult m1 m2 m4 (bsSum4 (s 4) (s 7) (s 12) (s 15))
      let fC4 := bsScaleMult m1 m2 m4 (bsSum4 (s 1) (s 2) (s 17) (s 18))
      let fC5 := bsScaleMult m1 m2 m4 (bsSum4 (s 0) (s 3) (s 16) (s 19))
      let fA0 := bsScaleMult m1 m2 m4 (bsSum2 (act 4) (act 7))
      let fA1 := bsScaleMult m1 m2 m4 (bsSum2 (act 1) (act 10))
      let fA2 := bsScaleMult m1 m2 m4 (bsSum4 (act 3) (act 5) (act 6) (act 8))
      let fA3 := bsScaleMult m1 m2 m4 (bsSum4 (act 0) (act 2) (act 9) (act 11))
      let fD0 := bsScaleMult m1 m2 m4 (bsSum2 (a 4) (a 7))
      let fD1 := bsScaleMult m1 m2 m4 (bsSum2 (a 1) (a 10))
      let fD2 := bsScaleMult m1 m2 m4 (bsSum4 (a 3) (a 5) (a 6) (a 8))
      let fD3 := bsScaleMult m1 m2 m4 (bsSum4 (a 0) (a 2) (a 9) (a 11))
      let fZero : ℕ × ℕ × ℕ × ℕ × ℕ := (0, 0, 0, 0, 0)
      let P0 := prefixSum11 (transpose32x2048 (pack2Feat5 M fMult fC0))
      let P1 := prefixSum11 (transpose32x2048 (pack2Feat5 M fC1 fC2))
      let P2 := prefixSum11 (transpose32x2048 (pack2Feat5 M fC3 fC4))
      let P3 := prefixSum11 (transpose32x2048 (pack2Feat5 M fC5 fA0))
      let P4 := prefixSum11 (transpose32x2048 (pack2Feat5 M fA1 fA2))
      let P5 := prefixSum11 (transpose32x2048 (pack2Feat5 M fA3 fD0))
      let P6 := prefixSum11 (transpose32x2048 (pack2Feat5 M fD1 fD2))
      let P7 := prefixSum11 (transpose32x2048 (pack2Feat5 M fD3 fZero))
      let sameRun := V ^^^ (startsMask &&& V)
      let constOk :=
        checkSameRunPlanes sameRun ((List.range 56).map code) &&
        checkSameRunPlanes sameRun [n1P.1, n1P.2.1, n1P.2.2.1, n1P.2.2.2.1, n1P.2.2.2.2,
                                    atP.1, atP.2.1, atP.2.2.1, atP.2.2.2.1, atP.2.2.2.2,
                                    dtP.1, dtP.2.1, dtP.2.2.1, dtP.2.2.2.1, dtP.2.2.2.2]
      constOk && checkRunsAux orbCodeTree codeLoT codeHiT featT P0 P1 P2 P3 P4 P5 P6 P7 runs 0 0 (BTree.get 16 orbCodeTree 0)

/-- Evaluation of a single 32-bit word `w` in `tA` or `tB` against linear orbit weights `(Φm, Φc, Φa, Φd)`. -/
noncomputable def wordEval4x5
    (g : TileCfg 4 5 → ℝ)
    (Φm : ℕ → ℕ → ℕ → ℝ)
    (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
    (Φa : ℕ → ℕ → ℕ → Fin 4 → ℝ)
    (Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ)
    (w : ℕ) : ℝ :=
  if w = padWord4x5 then 0
  else
    let sm := w &&& 0xFFFFF
    let am := (w >>> 20) &&& 0xFFF
    let n1  := ∑ v : TileSite 4 5, if siteOfMask 4 5 sm v then (1 : ℕ) else 0
    let at_ := ∑ q : TileSq 4 5, if isActiveSq (siteOfMask 4 5 sm) q then (1 : ℕ) else 0
    let dt  := ∑ q : TileSq 4 5, if am.testBit (sqIdx q) then (1 : ℕ) else 0
    let m   := (mult4x5 sm : ℝ)
    g (cfgOfMasks 4 5 sm am) *
      (m * Φm n1 at_ dt +
       ∑ r : Fin 6, (m * ((∑ v : TileSite 4 5, if siteOrb4x5 v = r ∧ siteOfMask 4 5 sm v then (1 : ℕ) else 0) : ℝ)) * Φc n1 at_ dt r +
       ∑ j : Fin 4, (m * ((∑ q : TileSq 4 5, if sqOrb4x5 q = j ∧ isActiveSq (siteOfMask 4 5 sm) q then (1 : ℕ) else 0) : ℝ)) * Φa n1 at_ dt j +
       ∑ j : Fin 4, (m * ((∑ q : TileSq 4 5, if sqOrb4x5 q = j ∧ am.testBit (sqIdx q) then (1 : ℕ) else 0) : ℝ)) * Φd n1 at_ dt j)

/-- Evaluation of a single packed histogram run `(key, len, sums)`. -/
noncomputable def runEval4x5
    (orbCodeTree : BTree ℕ) (g : TileCfg 4 5 → ℝ)
    (Φm : ℕ → ℕ → ℕ → ℝ)
    (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
    (Φa : ℕ → ℕ → ℕ → Fin 4 → ℝ)
    (Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ)
    (run : ℕ × ℕ × ℕ) : ℝ :=
  let (key, _, sums) := run
  let oid := runOid key
  let n1  := runN1 key
  let at_ := runAt key
  let dt  := runDt key
  orbitVal 4 5 g (BTree.get 16 orbCodeTree oid) *
    ((lane 16 0 sums : ℝ) * Φm n1 at_ dt +
     ∑ r : Fin 6, (lane 16 (1 + r.val) sums : ℝ) * Φc n1 at_ dt r +
     ∑ j : Fin 4, (lane 16 (7 + j.val) sums : ℝ) * Φa n1 at_ dt j +
     ∑ j : Fin 4, (lane 16 (11 + j.val) sums : ℝ) * Φd n1 at_ dt j)

theorem sum_padLeaf4x5_wordEval
    (g : TileCfg 4 5 → ℝ)
    (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
    (Φa : ℕ → ℕ → ℕ → Fin 4 → ℝ) (Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ) :
    ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k padLeaf4x5) = 0 := by
  apply Finset.sum_eq_zero; intro k hk
  rw [lane_padLeaf4x5 (Finset.mem_range.mp hk)]
  simp [wordEval4x5]

-- Helper: `siteOrb4x5` sums match explicit site index sums
private theorem fin3_sum (f : Fin 3 → ℕ) :
    ∑ x : Fin 3, f x = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := by
  rw [Fin.sum_univ_three]; rfl

private theorem fin4_sum (f : Fin 4 → ℕ) :
    ∑ x : Fin 4, f x = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ := by
  rw [Fin.sum_univ_four]; rfl

private theorem fin5_sum (f : Fin 5 → ℕ) :
    ∑ y : Fin 5, f y = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ + f ⟨4, by decide⟩ := by
  rw [Fin.sum_univ_five]; rfl

private theorem sum_range_20 (f : ℕ → ℕ) :
    ((List.range 20).map f).sum =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 +
      f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 := by
  have h : List.range 20 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19] := rfl
  rw [h]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; ac_rfl

private theorem sum_range_12 (f : ℕ → ℕ) :
    ((List.range 12).map f).sum =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  have h : List.range 12 = [0,1,2,3,4,5,6,7,8,9,10,11] := rfl
  rw [h]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; ac_rfl

private theorem add_perm20 (f : ℕ → ℕ) :
    (((((f 0 + f 4 + f 8 + f 12 + f 16) +
        (f 1 + f 5 + f 9 + f 13 + f 17)) +
        (f 2 + f 6 + f 10 + f 14 + f 18)) +
        (f 3 + f 7 + f 11 + f 15 + f 19))) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 +
      f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 := by ring

private theorem sum_site_eq_list (sm : ℕ) :
    (∑ v : TileSite 4 5, if siteOfMask 4 5 sm v then (1 : ℕ) else 0) =
    ((List.range 20).map (fun i => if sm.testBit i then 1 else 0)).sum := by
  rw [sum_range_20, Fintype.sum_prod_type]
  simp only [fin4_sum, fin5_sum, siteOfMask, siteIdx, Fin.val_mk, Nat.zero_mul, Nat.one_mul, Nat.reduceMul, Nat.reduceAdd, zero_add, add_zero]
  exact add_perm20 (fun i => if sm.testBit i = true then 1 else 0)

private theorem sum_sq_eq_list (am : ℕ) :
    (∑ q : TileSq 4 5, if am.testBit (sqIdx q) then (1 : ℕ) else 0) =
    ((List.range 12).map (fun q => if am.testBit q then 1 else 0)).sum := by
  have huniv : (Finset.univ : Finset (TileSq 4 5)) =
      {(⟨0, by decide⟩, ⟨0, by decide⟩), (⟨1, by decide⟩, ⟨0, by decide⟩), (⟨2, by decide⟩, ⟨0, by decide⟩),
       (⟨0, by decide⟩, ⟨1, by decide⟩), (⟨1, by decide⟩, ⟨1, by decide⟩), (⟨2, by decide⟩, ⟨1, by decide⟩),
       (⟨0, by decide⟩, ⟨2, by decide⟩), (⟨1, by decide⟩, ⟨2, by decide⟩), (⟨2, by decide⟩, ⟨2, by decide⟩),
       (⟨0, by decide⟩, ⟨3, by decide⟩), (⟨1, by decide⟩, ⟨3, by decide⟩), (⟨2, by decide⟩, ⟨3, by decide⟩)} := by decide
  rw [huniv]
  repeat (first | rw [Finset.sum_insert (by decide)] | rw [Finset.sum_singleton])
  rw [sum_range_12]
  simp only [sqIdx, Fin.val_mk, Nat.reduceSub, Nat.zero_mul, Nat.one_mul, Nat.reduceMul, Nat.reduceAdd, zero_add, add_zero, add_assoc]; rfl

private theorem sum_activeSq_eq_list (sm : ℕ) :
    (∑ q : TileSq 4 5, if isActiveSq (siteOfMask 4 5 sm) q then (1 : ℕ) else 0) =
    ((List.range 12).map (fun q => if (activeMask4x5 sm).testBit q then 1 else 0)).sum := by
  have hconv : ∀ q : TileSq 4 5, isActiveSq (siteOfMask 4 5 sm) q = (activeMask4x5 sm).testBit (sqIdx q) :=
    fun q => (testBit_activeMask4x5 sm q).symm
  simp_rw [hconv]
  exact sum_sq_eq_list (activeMask4x5 sm)

private theorem sum_pair_fin {α : Type*} [DecidableEq α] {a b : α} (h : a ≠ b) (f : α → ℕ) :
    ∑ x ∈ ({a, b} : Finset α), f x = f a + f b := Finset.sum_pair h

private theorem sum_quad_fin {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ∉ ({b, c, d} : Finset α)) (hbc : b ∉ ({c, d} : Finset α)) (hcd : c ≠ d) (f : α → ℕ) :
    ∑ x ∈ ({a, b, c, d} : Finset α), f x = f a + f b + f c + f d := by
  rw [Finset.sum_insert hab, Finset.sum_insert hbc, Finset.sum_pair hcd]; ring

private theorem sum_siteOrb_eq (sm : ℕ) (r : Fin 6) :
    (∑ v : TileSite 4 5, if siteOrb4x5 v = r ∧ siteOfMask 4 5 sm v then (1 : ℕ) else 0) =
    match r.val with
    | 0 => (if sm.testBit 9 then 1 else 0) + (if sm.testBit 10 then 1 else 0)
    | 1 => (if sm.testBit 5 then 1 else 0) + (if sm.testBit 6 then 1 else 0) +
           (if sm.testBit 13 then 1 else 0) + (if sm.testBit 14 then 1 else 0)
    | 2 => (if sm.testBit 8 then 1 else 0) + (if sm.testBit 11 then 1 else 0)
    | 3 => (if sm.testBit 4 then 1 else 0) + (if sm.testBit 7 then 1 else 0) +
           (if sm.testBit 12 then 1 else 0) + (if sm.testBit 15 then 1 else 0)
    | 4 => (if sm.testBit 1 then 1 else 0) + (if sm.testBit 2 then 1 else 0) +
           (if sm.testBit 17 then 1 else 0) + (if sm.testBit 18 then 1 else 0)
    | _ => (if sm.testBit 0 then 1 else 0) + (if sm.testBit 3 then 1 else 0) +
           (if sm.testBit 16 then 1 else 0) + (if sm.testBit 19 then 1 else 0) := by
  have hfilt : (∑ v : TileSite 4 5, if siteOrb4x5 v = r ∧ siteOfMask 4 5 sm v then (1 : ℕ) else 0) =
      ∑ v ∈ Finset.univ.filter (fun v : TileSite 4 5 => siteOrb4x5 v = r),
        (if sm.testBit (siteIdx v) then 1 else 0) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro v _
    by_cases h1 : siteOrb4x5 v = r <;> by_cases h2 : siteOfMask 4 5 sm v = true <;>
      simp [h1, h2, siteOfMask]
  rw [hfilt]
  fin_cases r
  · have hs : Finset.univ.filter (fun v : TileSite 4 5 => siteOrb4x5 v = ⟨0, by decide⟩) =
        {(⟨1, by decide⟩, ⟨2, by decide⟩), (⟨2, by decide⟩, ⟨2, by decide⟩)} := by decide
    rw [hs, sum_pair_fin (by decide)]; rfl
  · have hs : Finset.univ.filter (fun v : TileSite 4 5 => siteOrb4x5 v = ⟨1, by decide⟩) =
        {(⟨1, by decide⟩, ⟨1, by decide⟩), (⟨2, by decide⟩, ⟨1, by decide⟩),
         (⟨1, by decide⟩, ⟨3, by decide⟩), (⟨2, by decide⟩, ⟨3, by decide⟩)} := by decide
    rw [hs, sum_quad_fin (by decide) (by decide) (by decide)]; rfl
  · have hs : Finset.univ.filter (fun v : TileSite 4 5 => siteOrb4x5 v = ⟨2, by decide⟩) =
        {(⟨0, by decide⟩, ⟨2, by decide⟩), (⟨3, by decide⟩, ⟨2, by decide⟩)} := by decide
    rw [hs, sum_pair_fin (by decide)]; rfl
  · have hs : Finset.univ.filter (fun v : TileSite 4 5 => siteOrb4x5 v = ⟨3, by decide⟩) =
        {(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨3, by decide⟩, ⟨1, by decide⟩),
         (⟨0, by decide⟩, ⟨3, by decide⟩), (⟨3, by decide⟩, ⟨3, by decide⟩)} := by decide
    rw [hs, sum_quad_fin (by decide) (by decide) (by decide)]; rfl
  · have hs : Finset.univ.filter (fun v : TileSite 4 5 => siteOrb4x5 v = ⟨4, by decide⟩) =
        {(⟨1, by decide⟩, ⟨0, by decide⟩), (⟨2, by decide⟩, ⟨0, by decide⟩),
         (⟨1, by decide⟩, ⟨4, by decide⟩), (⟨2, by decide⟩, ⟨4, by decide⟩)} := by decide
    rw [hs, sum_quad_fin (by decide) (by decide) (by decide)]; rfl
  · have hs : Finset.univ.filter (fun v : TileSite 4 5 => siteOrb4x5 v = ⟨5, by decide⟩) =
        {(⟨0, by decide⟩, ⟨0, by decide⟩), (⟨3, by decide⟩, ⟨0, by decide⟩),
         (⟨0, by decide⟩, ⟨4, by decide⟩), (⟨3, by decide⟩, ⟨4, by decide⟩)} := by decide
    rw [hs, sum_quad_fin (by decide) (by decide) (by decide)]; rfl

private theorem sum_sqOrb_eq (m : ℕ) (j : Fin 4) :
    (∑ q : TileSq 4 5, if sqOrb4x5 q = j ∧ m.testBit (sqIdx q) then (1 : ℕ) else 0) =
    match j.val with
    | 0 => (if m.testBit 4 then 1 else 0) + (if m.testBit 7 then 1 else 0)
    | 1 => (if m.testBit 1 then 1 else 0) + (if m.testBit 10 then 1 else 0)
    | 2 => (if m.testBit 3 then 1 else 0) + (if m.testBit 5 then 1 else 0) +
           (if m.testBit 6 then 1 else 0) + (if m.testBit 8 then 1 else 0)
    | _ => (if m.testBit 0 then 1 else 0) + (if m.testBit 2 then 1 else 0) +
           (if m.testBit 9 then 1 else 0) + (if m.testBit 11 then 1 else 0) := by
  have hfilt : (∑ q : TileSq 4 5, if sqOrb4x5 q = j ∧ m.testBit (sqIdx q) then (1 : ℕ) else 0) =
      ∑ q ∈ Finset.univ.filter (fun q : TileSq 4 5 => sqOrb4x5 q = j),
        (if m.testBit (sqIdx q) then 1 else 0) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro q _
    by_cases h1 : sqOrb4x5 q = j <;> by_cases h2 : m.testBit (sqIdx q) = true <;>
      simp [h1, h2]
  rw [hfilt]
  fin_cases j
  · have hs : Finset.univ.filter (fun q : TileSq 4 5 => sqOrb4x5 q = ⟨0, by decide⟩) =
        {(⟨1, by decide⟩, ⟨1, by decide⟩), (⟨1, by decide⟩, ⟨2, by decide⟩)} := by decide
    rw [hs, sum_pair_fin (by decide)]; rfl
  · have hs : Finset.univ.filter (fun q : TileSq 4 5 => sqOrb4x5 q = ⟨1, by decide⟩) =
        {(⟨1, by decide⟩, ⟨0, by decide⟩), (⟨1, by decide⟩, ⟨3, by decide⟩)} := by decide
    rw [hs, sum_pair_fin (by decide)]; rfl
  · have hs : Finset.univ.filter (fun q : TileSq 4 5 => sqOrb4x5 q = ⟨2, by decide⟩) =
        {(⟨0, by decide⟩, ⟨1, by decide⟩), (⟨2, by decide⟩, ⟨1, by decide⟩),
         (⟨0, by decide⟩, ⟨2, by decide⟩), (⟨2, by decide⟩, ⟨2, by decide⟩)} := by decide
    rw [hs, sum_quad_fin (by decide) (by decide) (by decide)]; rfl
  · have hs : Finset.univ.filter (fun q : TileSq 4 5 => sqOrb4x5 q = ⟨3, by decide⟩) =
        {(⟨0, by decide⟩, ⟨0, by decide⟩), (⟨2, by decide⟩, ⟨0, by decide⟩),
         (⟨0, by decide⟩, ⟨3, by decide⟩), (⟨2, by decide⟩, ⟨3, by decide⟩)} := by decide
    rw [hs, sum_quad_fin (by decide) (by decide) (by decide)]; rfl

private theorem ite1_le1 (b : Bool) : (if b = true then (1 : ℕ) else 0) ≤ 1 := by
  cases b <;> decide

-- Helper: `checkRunLayoutAux` characterizes the exact `startsMask` bits
private theorem checkRunLayoutAux_spec (runs : List (ℕ × ℕ × ℕ)) (pos mask tot startsMask : ℕ)
    (h : checkRunLayoutAux runs pos mask = some (tot, startsMask)) :
    pos ≤ tot ∧ (∀ k < pos, startsMask.testBit k = mask.testBit k) := by
  induction runs generalizing pos mask with
  | nil =>
    simp only [checkRunLayoutAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨le_refl _, fun _ _ => rfl⟩
  | cons hd rest ih =>
    rcases hd with ⟨key, len, sums⟩
    simp only [checkRunLayoutAux] at h
    by_cases hlen : len == 0
    · simp [hlen] at h
    · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h
      have hlen_pos : 0 < len := by simp at hlen; omega
      obtain ⟨hle, hlt⟩ := ih (pos + len) (mask ||| (1 <<< pos)) h
      refine ⟨by omega, fun k hk => ?_⟩
      rw [hlt k (by omega), Nat.testBit_or, Nat.testBit_shiftLeft]
      simp [show ¬(pos ≤ k) by omega]

private theorem checkRunLayoutAux_not_start (runs : List (ℕ × ℕ × ℕ)) (pos mask tot startsMask : ℕ)
    (h : checkRunLayoutAux runs pos mask = some (tot, startsMask))
    (hmask : ∀ k ≥ pos, mask.testBit k = false) :
    ∀ {rStart len : ℕ},
      -- On the head run (when `runs = (key, len, sums) :: rest`), bits `pos + 1 .. pos + len - 1` are false!
      rStart = pos → (∃ key sums rest, runs = (key, len, sums) :: rest) →
      ∀ k, pos < k → k < pos + len → startsMask.testBit k = false := by
  rintro rStart len rfl ⟨key, sums, rest, rfl⟩ k hk1 hk2
  simp only [checkRunLayoutAux] at h
  by_cases hlen : len == 0
  · simp [hlen] at h
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨_, hlt⟩ := checkRunLayoutAux_spec rest (rStart + len) (mask ||| (1 <<< rStart)) tot startsMask h
    rw [hlt k hk2, Nat.testBit_or, Nat.testBit_shiftLeft, hmask k (by omega), Bool.false_or]
    rw [testBit_1_w]; simp [show rStart ≤ k by omega, show k - rStart ≠ 0 by omega]

private theorem testBit_const_of_sameRun {p sameRun rStart rEnd : ℕ}
    (hchk : ((p ^^^ (p <<< 1)) &&& sameRun) = 0)
    (hsame : ∀ k, rStart < k → k ≤ rEnd → sameRun.testBit k = true) :
    ∀ k, rStart ≤ k → k ≤ rEnd → p.testBit k = p.testBit rStart := by
  intro k hk1 hk2
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk1
  induction d with
  | zero => simp
  | succ d ih =>
    have hprev := ih (by omega) (by omega)
    have hbit := congrArg (fun z => z.testBit (rStart + d + 1)) hchk
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.zero_testBit,
               hsame (rStart + d + 1) (by omega) (by omega), Bool.and_true,
               show 1 ≤ rStart + d + 1 by omega, decide_true, Bool.true_and,
               show rStart + d + 1 - 1 = rStart + d by omega] at hbit
    have heq : p.testBit (rStart + d + 1) = p.testBit (rStart + d) := by
      cases h1 : p.testBit (rStart + d + 1) <;> cases h2 : p.testBit (rStart + d) <;> simp_all
    exact heq.trans hprev

/-- **Master Leaf-B Soundness Theorem**:
If `checkLeafB4x5 orbCodeTree leaf cnt codeArr lArr pArr f0 f1 runs = true`, then for any
`D₂`-invariant `g : TileCfg 4 5 → ℝ` and any linear orbit weights `(Φm, Φc, Φa, Φd)`,
the sum of `wordEval4x5` over all 2048 lanes of `leaf` equals the sum of `runEval4x5` over `runs`! -/
private theorem lane32_eq_lo_hi (x r : ℕ) :
    lane 32 r x = lane 16 (2 * r) x + 65536 * lane 16 (2 * r + 1) x := by
  unfold lane
  rw [show (1 <<< 32 : ℕ) = 65536 * 65536 from rfl,
      show (1 <<< 16 : ℕ) = 65536 from rfl,
      show 16 * (2 * r) = 32 * r by omega,
      show 16 * (2 * r + 1) = 32 * r + 16 by omega]
  simp only [Nat.shiftRight_eq_div_pow]
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, show (2 ^ 16 : ℕ) = 65536 from rfl]
  omega

private theorem lane16_lt_65536 (x k : ℕ) : lane 16 k x < 65536 := by
  unfold lane; rw [show (1 <<< 16 : ℕ) = 65536 from rfl]; exact Nat.mod_lt _ (by norm_num)

private theorem pair32_cancel {hi0 hi1 lo0 lo1 a0 a1 s0 s1 : ℕ}
    (h0 : hi0 = lo0 + a0) (h1 : hi1 = lo1 + a1)
    (hhi0 : hi0 < 65536) (hs0 : s0 < 65536)
    (h32 : hi0 + 65536 * hi1 = (lo0 + 65536 * lo1) + (s0 + 65536 * s1)) :
    a0 = s0 ∧ a1 = s1 := by
  omega

private theorem lane32_codeLo_hi_eq {codeP k C : ℕ} (hk : k < 2048)
    (hlo : lane 32 k (transpose32x2048 (codeP &&& allOnes 65536)) = C &&& 0xFFFFFFFF)
    (hhi : lane 32 k (transpose32x2048 ((codeP >>> 65536) &&& allOnes 49152)) = C >>> 32) :
    laneVal (fun i => (codeP >>> (2048 * i)) &&& allOnes 2048) k 56 = C := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [testBit_laneVal]
  by_cases hb32 : b < 32
  · have hb56 : b < 56 := by omega
    simp only [hb56, decide_true, Bool.true_and, Nat.testBit_and, testBit_allOnes, hk, Bool.and_true, Nat.testBit_shiftRight]
    have hbit := congrArg (fun z => z.testBit b) hlo
    unfold lane at hbit
    rw [show (1 <<< 32 : ℕ) = 2 ^ 32 from by rw [Nat.shiftLeft_eq, one_mul],
        Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, testBit_transpose32x2048 _ hk hb32,
        Nat.testBit_and, testBit_allOnes, Nat.testBit_and,
        show (0xFFFFFFFF : ℕ) = 2 ^ 32 - 1 from rfl, Nat.testBit_two_pow_sub_one] at hbit
    simp only [hb32, decide_true, Bool.true_and, Bool.and_true,
               show 2048 * b + k < 65536 by omega] at hbit
    exact hbit
  · by_cases hb56 : b < 56
    · simp only [hb56, decide_true, Bool.true_and, Nat.testBit_and, testBit_allOnes, hk, Bool.and_true, Nat.testBit_shiftRight]
      have hbit := congrArg (fun z => z.testBit (b - 32)) hhi
      unfold lane at hbit
      rw [show (1 <<< 32 : ℕ) = 2 ^ 32 from by rw [Nat.shiftLeft_eq, one_mul],
          Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, testBit_transpose32x2048 _ hk (by omega),
          Nat.testBit_and, testBit_allOnes, Nat.testBit_shiftRight, Nat.testBit_shiftRight] at hbit
      simp only [show b - 32 < 32 by omega, decide_true, Bool.true_and,
                 show 2048 * (b - 32) + k < 49152 by omega, Bool.and_true] at hbit
      have hidx : 65536 + (2048 * (b - 32) + k) = 2048 * b + k := by omega
      have hidx2 : 32 + (b - 32) = b := by omega
      rw [hidx, hidx2] at hbit
      exact hbit
    · simp only [hb56, decide_false, Bool.false_and]
      have hbit := congrArg (fun z => z.testBit (b - 32)) hhi
      rw [Nat.testBit_shiftRight, show 32 + (b - 32) = b by omega] at hbit
      rw [← hbit]
      by_cases hb64 : b < 64
      · unfold lane
        rw [show (1 <<< 32 : ℕ) = 2 ^ 32 from by rw [Nat.shiftLeft_eq, one_mul],
            Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, testBit_transpose32x2048 _ hk (by omega),
            Nat.testBit_and, testBit_allOnes]
        simp [show ¬(2048 * (b - 32) + k < 49152) by omega]
      · unfold lane
        rw [show (1 <<< 32 : ℕ) = 2 ^ 32 from by rw [Nat.shiftLeft_eq, one_mul], Nat.testBit_mod_two_pow]
        simp [show ¬(b - 32 < 32) by omega]

private theorem testBit_planeSlot {x k b m : ℕ} (hk : k < 2048) :
    (((x &&& allOnes 2048) <<< (2048 * m)).testBit (2048 * b + k)) =
    if b = m then x.testBit k else false := by
  rw [Nat.testBit_shiftLeft, Nat.testBit_and, testBit_allOnes]
  by_cases hbm : b = m
  · subst hbm
    have hge : 2048 * b ≤ 2048 * b + k := by omega
    have hsub : 2048 * b + k - 2048 * b = k := by omega
    simp [hge, hsub, hk]
  · by_cases hlt : b < m
    · simp [hbm, show ¬(2048 * m ≤ 2048 * b + k) by omega]
    · simp [hbm, show ¬(2048 * b + k - 2048 * m < 2048) by omega]

private theorem testBit_packFeat15 {n1P atP dtP : ℕ × ℕ × ℕ × ℕ × ℕ} {k b : ℕ}
    (hk : k < 2048) (hb : b < 15) :
    (packFeat15 (allOnes 2048) n1P atP dtP).testBit (2048 * b + k) =
    match b with
    | 0 => n1P.1.testBit k | 1 => n1P.2.1.testBit k | 2 => n1P.2.2.1.testBit k
    | 3 => n1P.2.2.2.1.testBit k | 4 => n1P.2.2.2.2.testBit k
    | 5 => atP.1.testBit k | 6 => atP.2.1.testBit k | 7 => atP.2.2.1.testBit k
    | 8 => atP.2.2.2.1.testBit k | 9 => atP.2.2.2.2.testBit k
    | 10 => dtP.1.testBit k | 11 => dtP.2.1.testBit k | 12 => dtP.2.2.1.testBit k
    | 13 => dtP.2.2.2.1.testBit k | 14 => dtP.2.2.2.2.testBit k
    | _ => false := by
  unfold packFeat15
  simp only [Nat.testBit_or]
  have h0 : (n1P.1 &&& allOnes 2048).testBit (2048 * b + k) = if b = 0 then n1P.1.testBit k else false := by
    have := testBit_planeSlot (x := n1P.1) (b := b) (m := 0) hk; simpa using this
  have h1 := testBit_planeSlot (x := n1P.2.1) (b := b) (m := 1) hk
  have h2 := testBit_planeSlot (x := n1P.2.2.1) (b := b) (m := 2) hk
  have h3 := testBit_planeSlot (x := n1P.2.2.2.1) (b := b) (m := 3) hk
  have h4 := testBit_planeSlot (x := n1P.2.2.2.2) (b := b) (m := 4) hk
  have h5 := testBit_planeSlot (x := atP.1) (b := b) (m := 5) hk
  have h6 := testBit_planeSlot (x := atP.2.1) (b := b) (m := 6) hk
  have h7 := testBit_planeSlot (x := atP.2.2.1) (b := b) (m := 7) hk
  have h8 := testBit_planeSlot (x := atP.2.2.2.1) (b := b) (m := 8) hk
  have h9 := testBit_planeSlot (x := atP.2.2.2.2) (b := b) (m := 9) hk
  have h10 := testBit_planeSlot (x := dtP.1) (b := b) (m := 10) hk
  have h11 := testBit_planeSlot (x := dtP.2.1) (b := b) (m := 11) hk
  have h12 := testBit_planeSlot (x := dtP.2.2.1) (b := b) (m := 12) hk
  have h13 := testBit_planeSlot (x := dtP.2.2.2.1) (b := b) (m := 13) hk
  have h14 := testBit_planeSlot (x := dtP.2.2.2.2) (b := b) (m := 14) hk
  simp only [Nat.reduceMul] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
  interval_cases b <;> simp

private theorem lane32_featT_eq {n1P atP dtP : ℕ × ℕ × ℕ × ℕ × ℕ} {k n1 at_ dt : ℕ}
    (hk : k < 2048) (hn1 : n1 < 32) (hat : at_ < 32) (hdt : dt < 32)
    (hfe : lane 32 k (transpose32x2048 (packFeat15 (allOnes 2048) n1P atP dtP)) =
           n1 ||| (at_ <<< 5) ||| (dt <<< 10)) :
    ((if n1P.1.testBit k then 1 else 0) + 2 * (if n1P.2.1.testBit k then 1 else 0) +
     4 * (if n1P.2.2.1.testBit k then 1 else 0) + 8 * (if n1P.2.2.2.1.testBit k then 1 else 0) +
     16 * (if n1P.2.2.2.2.testBit k then 1 else 0) = n1) ∧
    ((if atP.1.testBit k then 1 else 0) + 2 * (if atP.2.1.testBit k then 1 else 0) +
     4 * (if atP.2.2.1.testBit k then 1 else 0) + 8 * (if atP.2.2.2.1.testBit k then 1 else 0) +
     16 * (if atP.2.2.2.2.testBit k then 1 else 0) = at_) ∧
    ((if dtP.1.testBit k then 1 else 0) + 2 * (if dtP.2.1.testBit k then 1 else 0) +
     4 * (if dtP.2.2.1.testBit k then 1 else 0) + 8 * (if dtP.2.2.2.1.testBit k then 1 else 0) +
     16 * (if dtP.2.2.2.2.testBit k then 1 else 0) = dt) := by
  have hbit : ∀ b < 15, (packFeat15 (allOnes 2048) n1P atP dtP).testBit (2048 * b + k) =
      (n1 ||| (at_ <<< 5) ||| (dt <<< 10)).testBit b := by
    intro b hb
    have h := congrArg (fun z => z.testBit b) hfe
    unfold lane at h
    rw [show (1 <<< 32 : ℕ) = 2 ^ 32 from by rw [Nat.shiftLeft_eq, one_mul],
        Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, testBit_transpose32x2048 _ hk (by omega)] at h
    simpa [show b < 32 by omega] using h
  have hbit_rhs : ∀ b < 15, (n1 ||| (at_ <<< 5) ||| (dt <<< 10)).testBit b =
      if b < 5 then n1.testBit b else if b < 10 then at_.testBit (b - 5) else dt.testBit (b - 10) := by
    intro b hb
    simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases h5 : b < 5
    · simp [h5, show ¬(5 ≤ b) by omega, show ¬(10 ≤ b) by omega]
    · by_cases h10 : b < 10
      · have hn : n1.testBit b = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hn1 (show 2 ^ 5 ≤ 2 ^ b from Nat.pow_le_pow_right (by norm_num) (by omega)))
        simp [h5, h10, hn, show 5 ≤ b by omega, show ¬(10 ≤ b) by omega]
      · have hn : n1.testBit b = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hn1 (show 2 ^ 5 ≤ 2 ^ b from Nat.pow_le_pow_right (by norm_num) (by omega)))
        have ha : at_.testBit (b - 5) = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hat (show 2 ^ 5 ≤ 2 ^ (b - 5) from Nat.pow_le_pow_right (by norm_num) (by omega)))
        simp [h5, h10, hn, ha, show 5 ≤ b by omega, show 10 ≤ b by omega]
  have h5_eq : ∀ (x : ℕ) (p0 p1 p2 p3 p4 : Bool), x < 32 →
      p0 = x.testBit 0 → p1 = x.testBit 1 → p2 = x.testBit 2 → p3 = x.testBit 3 → p4 = x.testBit 4 →
      (if p0 then 1 else 0) + 2 * (if p1 then 1 else 0) + 4 * (if p2 then 1 else 0) +
      8 * (if p3 then 1 else 0) + 16 * (if p4 then 1 else 0) = x := by
    intro x p0 p1 p2 p3 p4 hx h0 h1 h2 h3 h4
    subst h0 h1 h2 h3 h4; interval_cases x <;> rfl
  refine ⟨h5_eq n1 _ _ _ _ _ hn1 ?_ ?_ ?_ ?_ ?_,
          h5_eq at_ _ _ _ _ _ hat ?_ ?_ ?_ ?_ ?_,
          h5_eq dt _ _ _ _ _ hdt ?_ ?_ ?_ ?_ ?_⟩
  all_goals
    first
    | (have := (testBit_packFeat15 (n1P := n1P) (atP := atP) (dtP := dtP) hk (b := 0) (by omega)).symm.trans ((hbit 0 (by omega)).trans (hbit_rhs 0 (by omega))); simpa using this)
    | (have := (testBit_packFeat15 (n1P := n1P) (atP := atP) (dtP := dtP) hk (b := 1) (by omega)).symm.trans ((hbit 1 (by omega)).trans (hbit_rhs 1 (by omega))); simpa using this)
    | (have := (testBit_packFeat15 (n1P := n1P) (atP := atP) (dtP := dtP) hk (b := 2) (by omega)).symm.trans ((hbit 2 (by omega)).trans (hbit_rhs 2 (by omega))); simpa using this)
    | (have := (testBit_packFeat15 (n1P := n1P) (atP := atP) (dtP := dtP) hk (b := 3) (by omega)).symm.trans ((hbit 3 (by omega)).trans (hbit_rhs 3 (by omega))); simpa using this)
    | (have := (testBit_packFeat15 (n1P := n1P) (atP := atP) (dtP := dtP) hk (b := 4) (by omega)).symm.trans ((hbit 4 (by omega)).trans (hbit_rhs 4 (by omega))); simpa using this)
    | (have := (testBit_packFeat15 (n1P := n1P) (atP := atP) (dtP := dtP) hk (b := 5) (by omega)).symm.trans ((hbit 5 (by omega)).trans (hbit_rhs 5 (by omega))); simpa using this)
    | (have := (testBit_packFeat15 (n1P := n1P) (atP := atP) (dtP := dtP) hk (b := 6) (by omega)).symm.trans ((hbit 6 (by omega)).trans (hbit_rhs 6 (by omega))); simpa using this)
    | (have := (testBit_packFeat15 (n1P := n1P) (atP := atP) (dtP := dtP) hk (b := 7) (by omega)).symm.trans ((hbit 7 (by omega)).trans (hbit_rhs 7 (by omega))); simpa using this)
    | (have := (testBit_packFeat15 (n1P := n1P) (atP := atP) (dtP := dtP) hk (b := 8) (by omega)).symm.trans ((hbit 8 (by omega)).trans (hbit_rhs 8 (by omega))); simpa using this)
    | (have := (testBit_packFeat15 (n1P := n1P) (atP := atP) (dtP := dtP) hk (b := 9) (by omega)).symm.trans ((hbit 9 (by omega)).trans (hbit_rhs 9 (by omega))); simpa using this)
    | (have := (testBit_packFeat15 (n1P := n1P) (atP := atP) (dtP := dtP) hk (b := 10) (by omega)).symm.trans ((hbit 10 (by omega)).trans (hbit_rhs 10 (by omega))); simpa using this)
    | (have := (testBit_packFeat15 (n1P := n1P) (atP := atP) (dtP := dtP) hk (b := 11) (by omega)).symm.trans ((hbit 11 (by omega)).trans (hbit_rhs 11 (by omega))); simpa using this)
    | (have := (testBit_packFeat15 (n1P := n1P) (atP := atP) (dtP := dtP) hk (b := 12) (by omega)).symm.trans ((hbit 12 (by omega)).trans (hbit_rhs 12 (by omega))); simpa using this)
    | (have := (testBit_packFeat15 (n1P := n1P) (atP := atP) (dtP := dtP) hk (b := 13) (by omega)).symm.trans ((hbit 13 (by omega)).trans (hbit_rhs 13 (by omega))); simpa using this)
    | (have := (testBit_packFeat15 (n1P := n1P) (atP := atP) (dtP := dtP) hk (b := 14) (by omega)).symm.trans ((hbit 14 (by omega)).trans (hbit_rhs 14 (by omega))); simpa using this)

set_option maxHeartbeats 1200000 in
theorem sumLeafB_eq_sumRuns4x5
    (orbCodeTree : BTree ℕ) (leaf cnt : ℕ)
    (codeP lP pP f0 f1 : ℕ)
    (runs : List (ℕ × ℕ × ℕ))
    (hok : checkLeafB4x5 orbCodeTree leaf cnt codeP lP pP f0 f1 runs = true)
    (g : TileCfg 4 5 → ℝ)
    (hg_mono : ∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂)
    (hgX : ∀ τ, g (tileFlipX τ) = g τ)
    (hgY : ∀ τ, g (tileFlipY τ) = g τ)
    (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
    (Φa : ℕ → ℕ → ℕ → Fin 4 → ℝ) (Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ) :
    ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k leaf) =
    (runs.map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  unfold checkLeafB4x5 at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hcnt, hpadOk⟩, hwit⟩, hmatch⟩ := hok
  set M := allOnes 2048
  set V := allOnes cnt
  set padMask := M ^^^ V
  set t := transpose2048x32 leaf
  set s : ℕ → ℕ := fun i => (t >>> (2048 * i)) &&& M
  set a : ℕ → ℕ := fun q => (t >>> (2048 * (20 + q))) &&& M
  set act : ℕ → ℕ := fun q => bsActiveSq M s q
  set code : ℕ → ℕ := fun i => (codeP >>> (2048 * i)) &&& M
  set L : ℕ → ℕ := fun i => (lP >>> (2048 * i)) &&& M
  set P : ℕ → ℕ := fun i => (pP >>> (2048 * i)) &&& M
  -- Extract layout and run checks
  cases hlay : checkRunLayoutAux runs 0 0 with
  | none => rw [hlay] at hmatch; simp at hmatch
  | some pLay =>
    rcases pLay with ⟨tot, startsMask⟩
    rw [hlay] at hmatch
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    obtain ⟨htot, ⟨hconstCode, hconstFeat⟩, hrunsOk⟩ := hmatch
    subst tot
    -- Relate `s` and `a` bit-planes to `lane 32 k leaf`
    have hs_lane : ∀ k < 2048, ∀ i < 20, (s i).testBit k = (lane 32 k leaf).testBit i := by
      intro k hk i hi
      dsimp only [s, t]
      rw [Nat.testBit_and, testBit_allOnes, Nat.testBit_shiftRight, testBit_transpose2048x32 _ hk (by omega)]
      unfold lane
      rw [show (1 <<< 32) = 2 ^ 32 from by rw [Nat.shiftLeft_eq, one_mul],
          Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      simp [hk, show i < 32 by omega]
    have ha_lane : ∀ k < 2048, ∀ q < 12, (a q).testBit k = (lane 32 k leaf).testBit (20 + q) := by
      intro k hk q hq
      dsimp only [a, t]
      rw [Nat.testBit_and, testBit_allOnes, Nat.testBit_shiftRight, testBit_transpose2048x32 _ hk (by omega)]
      unfold lane
      rw [show (1 <<< 32) = 2 ^ 32 from by rw [Nat.shiftLeft_eq, one_mul],
          Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      simp [hk, show 20 + q < 32 by omega]
    have hsm_eq : ∀ k < 2048, laneVal s k 20 = (lane 32 k leaf) &&& 0xFFFFF := by
      intro k hk
      apply laneVal_eq_of_testBit (by
        have : (lane 32 k leaf) &&& 0xFFFFF ≤ 0xFFFFF := Nat.and_le_right
        omega)
      intro i hi
      rw [hs_lane k hk i hi, Nat.testBit_and, show (0xFFFFF : ℕ) = 2 ^ 20 - 1 from rfl,
          Nat.testBit_two_pow_sub_one]; simp [hi]
    have ham_eq : ∀ k < 2048, laneVal a k 12 = ((lane 32 k leaf) >>> 20) &&& 0xFFF := by
      intro k hk
      apply laneVal_eq_of_testBit (by
        have : ((lane 32 k leaf) >>> 20) &&& 0xFFF ≤ 0xFFF := Nat.and_le_right
        omega)
      intro q hq
      rw [ha_lane k hk q hq, Nat.testBit_and, Nat.testBit_shiftRight,
          show (0xFFF : ℕ) = 2 ^ 12 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [hq]
    -- 1. Padding lanes `k ≥ cnt` equal `padWord4x5`, so their `wordEval4x5` is `0`!
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hpadOk
    obtain ⟨⟨⟨hpadS, hpadA0⟩, hpadA1⟩, hactSub⟩ := hpadOk
    have hpad_zero : ∀ k, cnt ≤ k → k < 2048 → lane 32 k leaf = padWord4x5 := by
      intro k hk1 hk2
      apply Nat.eq_of_testBit_eq; intro b
      by_cases hb20 : b < 20
      · rw [← hs_lane k hk2 b hb20]
        have h0 := congrArg (fun z => z.testBit k) (hpadS b hb20)
        dsimp only [padMask, M, V] at h0
        simp only [Nat.testBit_and, Nat.testBit_xor, testBit_allOnes, hk2, decide_true,
                   show ¬(k < cnt) by omega, decide_false, Bool.true_xor, Bool.not_false, Bool.and_true, Nat.zero_testBit] at h0
        dsimp only [s, M]; rw [Nat.testBit_and, testBit_allOnes]; simp only [hk2, decide_true, Bool.and_true, h0]
        unfold padWord4x5; rw [Nat.testBit_shiftLeft]; simp [show ¬(20 ≤ b) by omega]
      · by_cases hb_is20 : b = 20
        · subst hb_is20
          rw [show (20 : ℕ) = 20 + 0 from rfl, ← ha_lane k hk2 0 (by norm_num)]
          have h1 := congrArg (fun z => z.testBit k) hpadA0
          dsimp only [padMask, M, V] at h1
          simp only [Nat.testBit_and, Nat.testBit_xor, testBit_allOnes, hk2, decide_true,
                     show ¬(k < cnt) by omega, decide_false, Bool.true_xor, Bool.not_false, Bool.and_true] at h1
          dsimp only [a, M]; rw [Nat.testBit_and, testBit_allOnes]; simp only [hk2, decide_true, Bool.and_true, h1]
          unfold padWord4x5; rfl
        · by_cases hb32 : b < 32
          · have hq : b - 21 < 11 := by omega
            have hb_eq : b = 20 + (b - 21 + 1) := by omega
            rw [hb_eq, ← ha_lane k hk2 (b - 21 + 1) (by omega)]
            have h1 := congrArg (fun z => z.testBit k) (hpadA1 (b - 21) hq)
            dsimp only [padMask, M, V] at h1
            simp only [Nat.testBit_and, Nat.testBit_xor, testBit_allOnes, hk2, decide_true,
                       show ¬(k < cnt) by omega, decide_false, Bool.true_xor, Bool.not_false, Bool.and_true, Nat.zero_testBit] at h1
            dsimp only [a, M]; rw [Nat.testBit_and, testBit_allOnes]; simp only [hk2, decide_true, Bool.and_true, h1]
            unfold padWord4x5; rw [Nat.testBit_shiftLeft, testBit_1_w]; simp [show b - 21 + 1 ≠ 0 by omega]
          · have hlt : lane 32 k leaf < 2 ^ 32 := by
              unfold lane; rw [show (1 <<< 32) = 2 ^ 32 from by rw [Nat.shiftLeft_eq, one_mul]]
              exact Nat.mod_lt _ (by norm_num)
            have hltp : padWord4x5 < 2 ^ 32 := by unfold padWord4x5; norm_num
            rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega))),
                Nat.testBit_lt_two_pow (lt_of_lt_of_le hltp (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    -- Split `∑ k ∈ range 2048` into `∑ k ∈ range cnt` + `0`
    have hsplit2048 : ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k leaf) =
        ∑ k ∈ Finset.range cnt, wordEval4x5 g Φm Φc Φa Φd (lane 32 k leaf) := by
      rw [← Nat.Ico_zero_eq_range, ← Finset.sum_Ico_consecutive (fun k => wordEval4x5 g Φm Φc Φa Φd (lane 32 k leaf)) (Nat.zero_le cnt) hcnt]
      rw [Nat.Ico_zero_eq_range]
      have hzero : ∑ k ∈ Finset.Ico cnt 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k leaf) = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        rw [Finset.mem_Ico] at hk
        rw [hpad_zero k hk.1 hk.2]; simp [wordEval4x5]
      rw [hzero, add_zero]
    rw [hsplit2048]
    -- Active lanes `k < cnt` are never `padWord4x5`!
    have hne_pad : ∀ k < cnt, lane 32 k leaf ≠ padWord4x5 := by
      intro k hk heq
      have hsm0 : laneVal s k 20 = 0 := by
        rw [hsm_eq k (by omega), heq]; rfl
      have h0 := congrArg (fun z => z.testBit k) (hactSub 0 (by norm_num))
      dsimp only [M, V] at h0
      simp only [Nat.testBit_and, Nat.testBit_xor, testBit_allOnes, hk, show k < 2048 by omega,
                 decide_true, Bool.and_true, Nat.zero_testBit] at h0
      have ha0 : (t >>> (2048 * (20 + 0))).testBit k = true := by
        have := ha_lane k (by omega) 0 (by norm_num)
        dsimp only [a, M] at this
        rw [Nat.testBit_and, testBit_allOnes] at this
        simp only [show k < 2048 by omega, decide_true, Bool.and_true] at this
        rw [this, heq]; rfl
      have hact0 : (bsActiveSq (allOnes 2048) s 0).testBit k = false := by
        rw [testBit_bsActiveSq (by omega) (by norm_num), hsm0]; rfl
      rw [ha0, hact0] at h0; simp at h0
    -- Witness soundness on every active lane `k < cnt`
    have hgwit : ∀ k < cnt,
        g (cfgOfMasks 4 5 (lane 32 k leaf &&& 0xFFFFF) ((lane 32 k leaf >>> 20) &&& 0xFFF)) =
        orbitVal 4 5 g (laneVal code k 56) := by
      intro k hk
      have hcw := checkWitness_of_bsCheckWitness4x5 hcnt hk s a code L P f0 f1 hwit
      rw [hsm_eq k (by omega), ham_eq k (by omega)] at hcw
      have hsm_lt : (lane 32 k leaf &&& 0xFFFFF) < 2 ^ (4 * 5) := by
        have : (lane 32 k leaf &&& 0xFFFFF) ≤ 0xFFFFF := Nat.and_le_right; omega
      have ham_lt : ((lane 32 k leaf >>> 20) &&& 0xFFF) < 2 ^ ((4 - 1) * (5 - 1)) := by
        have : ((lane 32 k leaf >>> 20) &&& 0xFFF) ≤ 0xFFF := Nat.and_le_right; omega
      exact (orbitVal_eq_g_of_witness (Lx := 4) (Ly := 5) (by decide) hg_mono hgX hgY
        (sm := ⟨_, hsm_lt⟩) (qm := ⟨_, ham_lt⟩) hcw)
    -- Now evaluate all 8 prefix-sum words `P0..P7` via `lane16_prefixSum11`!
    set m := bsMult4x5 M s
    set fMult := bsScaleMult m.1 m.2.1 m.2.2 (M, 0, 0)
    set fC0 := bsScaleMult m.1 m.2.1 m.2.2 (bsSum2 (s 9) (s 10))
    set fC1 := bsScaleMult m.1 m.2.1 m.2.2 (bsSum4 (s 5) (s 6) (s 13) (s 14))
    set fC2 := bsScaleMult m.1 m.2.1 m.2.2 (bsSum2 (s 8) (s 11))
    set fC3 := bsScaleMult m.1 m.2.1 m.2.2 (bsSum4 (s 4) (s 7) (s 12) (s 15))
    set fC4 := bsScaleMult m.1 m.2.1 m.2.2 (bsSum4 (s 1) (s 2) (s 17) (s 18))
    set fC5 := bsScaleMult m.1 m.2.1 m.2.2 (bsSum4 (s 0) (s 3) (s 16) (s 19))
    set fA0 := bsScaleMult m.1 m.2.1 m.2.2 (bsSum2 (act 4) (act 7))
    set fA1 := bsScaleMult m.1 m.2.1 m.2.2 (bsSum2 (act 1) (act 10))
    set fA2 := bsScaleMult m.1 m.2.1 m.2.2 (bsSum4 (act 3) (act 5) (act 6) (act 8))
    set fA3 := bsScaleMult m.1 m.2.1 m.2.2 (bsSum4 (act 0) (act 2) (act 9) (act 11))
    set fD0 := bsScaleMult m.1 m.2.1 m.2.2 (bsSum2 (a 4) (a 7))
    set fD1 := bsScaleMult m.1 m.2.1 m.2.2 (bsSum2 (a 1) (a 10))
    set fD2 := bsScaleMult m.1 m.2.1 m.2.2 (bsSum4 (a 3) (a 5) (a 6) (a 8))
    set fD3 := bsScaleMult m.1 m.2.1 m.2.2 (bsSum4 (a 0) (a 2) (a 9) (a 11))
    set fZero : ℕ × ℕ × ℕ × ℕ × ℕ := (0, 0, 0, 0, 0)
    -- Generic helper: for any pair `(vLo, vHi)` with `vLo ≤ 4, vHi ≤ 4`, `prefixSum11` gives exact sums!
    have hP_diff : ∀ (fLo fHi : ℕ × ℕ × ℕ × ℕ × ℕ) (valLo valHi : ℕ → ℕ),
        (∀ k < 2048, lane 16 (2 * k) (transpose32x2048 (pack2Feat5 M fLo fHi)) = valLo k ∧ valLo k ≤ 16) →
        (∀ k < 2048, lane 16 (2 * k + 1) (transpose32x2048 (pack2Feat5 M fLo fHi)) = valHi k ∧ valHi k ≤ 16) →
        let P := prefixSum11 (transpose32x2048 (pack2Feat5 M fLo fHi))
        ∀ {rStart len : ℕ}, 0 < len → rStart + len ≤ 2048 →
          (∀ (b : ℕ) (val : ℕ → ℕ), (b = 0 ∧ val = valLo ∨ b = 1 ∧ val = valHi) →
            lane 16 (2 * (rStart + len - 1) + b) P =
              (if rStart == 0 then 0 else lane 16 (2 * (rStart - 1) + b) P) +
              ∑ k ∈ Finset.Ico rStart (rStart + len), val k) := by
      intro fLo fHi valLo valHi hlo hhi P rStart len hlen hle b val hbv
      have hX_le : ∀ k < 2048, ∀ b' < 2, lane 16 (2 * k + b') (transpose32x2048 (pack2Feat5 M fLo fHi)) ≤ 16 := by
        intro k hk b' hb'
        interval_cases b'
        · rw [add_zero, (hlo k hk).1]; exact (hlo k hk).2
        · rw [(hhi k hk).1]; exact (hhi k hk).2
      have hps := lane16_prefixSum11 (transpose32x2048_lt _) hX_le
      have hval_eq : ∀ k < 2048, lane 16 (2 * k + b) (transpose32x2048 (pack2Feat5 M fLo fHi)) = val k := by
        intro k hk; rcases hbv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hlo k hk).1
        · exact (hhi k hk).1
      have hb2 : b < 2 := by rcases hbv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
      rw [hps (rStart + len - 1) (by omega) b hb2]
      have hre : rStart + len - 1 + 1 = rStart + len := by omega
      rw [hre]
      by_cases hr0 : rStart = 0
      · subst hr0; simp only [beq_self_eq_true, ↓reduceIte, zero_add, Nat.Ico_zero_eq_range]
        apply Finset.sum_congr rfl; intro k hk; exact hval_eq k (by rw [Finset.mem_range] at hk; omega)
      · have hbeq : (rStart == 0) = false := beq_false_of_ne hr0
        rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hps (rStart - 1) (by omega) b hb2]
        have hrs : rStart - 1 + 1 = rStart := by omega
        rw [hrs]
        have h1 : ∑ j ∈ Finset.range (rStart + len), lane 16 (2 * j + b) (transpose32x2048 (pack2Feat5 M fLo fHi)) =
            ∑ j ∈ Finset.range (rStart + len), val j :=
          Finset.sum_congr rfl fun j hj => hval_eq j (by rw [Finset.mem_range] at hj; omega)
        have h2 : ∑ j ∈ Finset.range rStart, lane 16 (2 * j + b) (transpose32x2048 (pack2Feat5 M fLo fHi)) =
            ∑ j ∈ Finset.range rStart, val j :=
          Finset.sum_congr rfl fun j hj => hval_eq j (by rw [Finset.mem_range] at hj; omega)
        rw [h1, h2, ← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
        exact (Finset.sum_Ico_consecutive val (Nat.zero_le rStart) (by omega)).symm
    -- Exact per-lane values of all 15 features
    have hmult_le : ∀ sm, mult4x5 sm ≤ 4 := by intro sm; unfold mult4x5; dsimp only; split_ifs <;> omega
    have hval_m : ∀ k < 2048,
        lane 16 (2 * k) (transpose32x2048 (pack2Feat5 M fMult fC0)) = mult4x5 (lane 32 k leaf &&& 0xFFFFF) ∧
        mult4x5 (lane 32 k leaf &&& 0xFFFFF) ≤ 16 := by
      intro k hk
      rw [(lane16_transpose_pack2Feat5 fMult fC0 hk).1]; dsimp only [fMult, m]
      rw [val_bsScaleMult hk s (M, 0, 0), hsm_eq k hk]
      have hMk : M.testBit k = true := by dsimp only [M]; rw [testBit_allOnes]; simp [hk]
      simp only [hMk, Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero, mul_one]
      exact ⟨trivial, le_trans (hmult_le _) (by norm_num)⟩
    -- Helper for site-orbit feature values
    have hval_c : ∀ (r : Fin 6) (v : ℕ × ℕ × ℕ) (k : ℕ) (hk : k < 2048),
        ((if v.1.testBit k then 1 else 0) + 2 * (if v.2.1.testBit k then 1 else 0) +
         4 * (if v.2.2.testBit k then 1 else 0) =
         ∑ u : TileSite 4 5, if siteOrb4x5 u = r ∧ siteOfMask 4 5 (lane 32 k leaf &&& 0xFFFFF) u then 1 else 0) →
        (∑ u : TileSite 4 5, if siteOrb4x5 u = r ∧ siteOfMask 4 5 (lane 32 k leaf &&& 0xFFFFF) u then 1 else 0) ≤ 4 →
        let f := bsScaleMult m.1 m.2.1 m.2.2 v
        (if f.1.testBit k then 1 else 0) + 2 * (if f.2.1.testBit k then 1 else 0) +
        4 * (if f.2.2.1.testBit k then 1 else 0) + 8 * (if f.2.2.2.1.testBit k then 1 else 0) +
        16 * (if f.2.2.2.2.testBit k then 1 else 0) =
        mult4x5 (lane 32 k leaf &&& 0xFFFFF) *
          (∑ u : TileSite 4 5, if siteOrb4x5 u = r ∧ siteOfMask 4 5 (lane 32 k leaf &&& 0xFFFFF) u then 1 else 0) ∧
        mult4x5 (lane 32 k leaf &&& 0xFFFFF) *
          (∑ u : TileSite 4 5, if siteOrb4x5 u = r ∧ siteOfMask 4 5 (lane 32 k leaf &&& 0xFFFFF) u then 1 else 0) ≤ 16 := by
      intro r v k hk hv hle4
      dsimp only [m]; rw [val_bsScaleMult hk s v, hsm_eq k hk, hv]
      exact ⟨rfl, Nat.mul_le_mul (hmult_le _) hle4⟩
    -- Helper for `s i`, `act q`, `a q` bit equality at `k < 2048`
    have hsm_bit : ∀ k < 2048, ∀ i < 20, (s i).testBit k = (lane 32 k leaf &&& 0xFFFFF).testBit i := by
      intro k hk i hi; rw [← hsm_eq k hk, testBit_laneVal]; simp [hi]
    have hact_bit : ∀ k < 2048, ∀ q < 12, (act q).testBit k = (activeMask4x5 (lane 32 k leaf &&& 0xFFFFF)).testBit q := by
      intro k hk q hq; dsimp only [act]; rw [testBit_bsActiveSq hk hq, hsm_eq k hk]
    have ham_bit : ∀ k < 2048, ∀ q < 12, (a q).testBit k = (((lane 32 k leaf) >>> 20) &&& 0xFFF).testBit q := by
      intro k hk q hq; rw [← ham_eq k hk, testBit_laneVal]; simp [hq]
    -- Now prove the 15 per-lane value specs concisely!
    let cVal (r : Fin 6) (k : ℕ) : ℕ :=
      mult4x5 (lane 32 k leaf &&& 0xFFFFF) *
        (∑ u : TileSite 4 5, if siteOrb4x5 u = r ∧ siteOfMask 4 5 (lane 32 k leaf &&& 0xFFFFF) u then 1 else 0)
    let aVal (j : Fin 4) (k : ℕ) : ℕ :=
      mult4x5 (lane 32 k leaf &&& 0xFFFFF) *
        (∑ q : TileSq 4 5, if sqOrb4x5 q = j ∧ isActiveSq (siteOfMask 4 5 (lane 32 k leaf &&& 0xFFFFF)) q then 1 else 0)
    let dVal (j : Fin 4) (k : ℕ) : ℕ :=
      mult4x5 (lane 32 k leaf &&& 0xFFFFF) *
        (∑ q : TileSq 4 5, if sqOrb4x5 q = j ∧ (((lane 32 k leaf >>> 20) &&& 0xFFF).testBit (sqIdx q)) then 1 else 0)
    have hle4_2 : ∀ b1 b2 : Bool, (if b1 = true then 1 else 0) + (if b2 = true then 1 else 0) ≤ 4 := by
      intro b1 b2; have := ite1_le1 b1; have := ite1_le1 b2; omega
    have hle4_4 : ∀ b1 b2 b3 b4 : Bool,
        (if b1 = true then 1 else 0) + (if b2 = true then 1 else 0) +
        (if b3 = true then 1 else 0) + (if b4 = true then 1 else 0) ≤ 4 := by
      intro b1 b2 b3 b4; have := ite1_le1 b1; have := ite1_le1 b2; have := ite1_le1 b3; have := ite1_le1 b4; omega
    have hc0 : ∀ k < 2048, lane 16 (2 * k + 1) (transpose32x2048 (pack2Feat5 M fMult fC0)) = cVal 0 k ∧ cVal 0 k ≤ 16 := fun k hk => by
      rw [(lane16_transpose_pack2Feat5 fMult fC0 hk).2]
      exact hval_c 0 _ k hk (by rw [val_bsSum2, sum_siteOrb_eq, hsm_bit k hk 9 (by omega), hsm_bit k hk 10 (by omega)]; rfl)
        (by rw [sum_siteOrb_eq]; exact hle4_2 _ _)
    have hc1 : ∀ k < 2048, lane 16 (2 * k) (transpose32x2048 (pack2Feat5 M fC1 fC2)) = cVal 1 k ∧ cVal 1 k ≤ 16 := fun k hk => by
      rw [(lane16_transpose_pack2Feat5 fC1 fC2 hk).1]
      exact hval_c 1 _ k hk (by rw [val_bsSum4, sum_siteOrb_eq, hsm_bit k hk 5 (by omega), hsm_bit k hk 6 (by omega), hsm_bit k hk 13 (by omega), hsm_bit k hk 14 (by omega)]; rfl)
        (by rw [sum_siteOrb_eq]; exact hle4_4 _ _ _ _)
    have hc2 : ∀ k < 2048, lane 16 (2 * k + 1) (transpose32x2048 (pack2Feat5 M fC1 fC2)) = cVal 2 k ∧ cVal 2 k ≤ 16 := fun k hk => by
      rw [(lane16_transpose_pack2Feat5 fC1 fC2 hk).2]
      exact hval_c 2 _ k hk (by rw [val_bsSum2, sum_siteOrb_eq, hsm_bit k hk 8 (by omega), hsm_bit k hk 11 (by omega)]; rfl)
        (by rw [sum_siteOrb_eq]; exact hle4_2 _ _)
    have hc3 : ∀ k < 2048, lane 16 (2 * k) (transpose32x2048 (pack2Feat5 M fC3 fC4)) = cVal 3 k ∧ cVal 3 k ≤ 16 := fun k hk => by
      rw [(lane16_transpose_pack2Feat5 fC3 fC4 hk).1]
      exact hval_c 3 _ k hk (by rw [val_bsSum4, sum_siteOrb_eq, hsm_bit k hk 4 (by omega), hsm_bit k hk 7 (by omega), hsm_bit k hk 12 (by omega), hsm_bit k hk 15 (by omega)]; rfl)
        (by rw [sum_siteOrb_eq]; exact hle4_4 _ _ _ _)
    have hc4 : ∀ k < 2048, lane 16 (2 * k + 1) (transpose32x2048 (pack2Feat5 M fC3 fC4)) = cVal 4 k ∧ cVal 4 k ≤ 16 := fun k hk => by
      rw [(lane16_transpose_pack2Feat5 fC3 fC4 hk).2]
      exact hval_c 4 _ k hk (by rw [val_bsSum4, sum_siteOrb_eq, hsm_bit k hk 1 (by omega), hsm_bit k hk 2 (by omega), hsm_bit k hk 17 (by omega), hsm_bit k hk 18 (by omega)]; rfl)
        (by rw [sum_siteOrb_eq]; exact hle4_4 _ _ _ _)
    have hc5 : ∀ k < 2048, lane 16 (2 * k) (transpose32x2048 (pack2Feat5 M fC5 fA0)) = cVal 5 k ∧ cVal 5 k ≤ 16 := fun k hk => by
      rw [(lane16_transpose_pack2Feat5 fC5 fA0 hk).1]
      exact hval_c 5 _ k hk (by rw [val_bsSum4, sum_siteOrb_eq, hsm_bit k hk 0 (by omega), hsm_bit k hk 3 (by omega), hsm_bit k hk 16 (by omega), hsm_bit k hk 19 (by omega)]; rfl)
        (by rw [sum_siteOrb_eq]; exact hle4_4 _ _ _ _)
    have ha_eq_sum : ∀ (j : Fin 4) (sm : ℕ),
        (∑ q : TileSq 4 5, if sqOrb4x5 q = j ∧ isActiveSq (siteOfMask 4 5 sm) q then (1 : ℕ) else 0) =
        (∑ q : TileSq 4 5, if sqOrb4x5 q = j ∧ (activeMask4x5 sm).testBit (sqIdx q) then (1 : ℕ) else 0) := by
      intro j sm; apply Finset.sum_congr rfl; intro q _; rw [testBit_activeMask4x5]
    have ha0 : ∀ k < 2048, lane 16 (2 * k + 1) (transpose32x2048 (pack2Feat5 M fC5 fA0)) = aVal 0 k ∧ aVal 0 k ≤ 16 := fun k hk => by
      rw [(lane16_transpose_pack2Feat5 fC5 fA0 hk).2]; dsimp only [fA0, m]
      rw [val_bsScaleMult hk s, hsm_eq k hk, val_bsSum2, hact_bit k hk 4 (by omega), hact_bit k hk 7 (by omega)]
      dsimp only [aVal]; rw [ha_eq_sum 0, sum_sqOrb_eq]
      exact ⟨rfl, Nat.mul_le_mul (hmult_le _) (hle4_2 _ _)⟩
    have ha1 : ∀ k < 2048, lane 16 (2 * k) (transpose32x2048 (pack2Feat5 M fA1 fA2)) = aVal 1 k ∧ aVal 1 k ≤ 16 := fun k hk => by
      rw [(lane16_transpose_pack2Feat5 fA1 fA2 hk).1]; dsimp only [fA1, m]
      rw [val_bsScaleMult hk s, hsm_eq k hk, val_bsSum2, hact_bit k hk 1 (by omega), hact_bit k hk 10 (by omega)]
      dsimp only [aVal]; rw [ha_eq_sum 1, sum_sqOrb_eq]
      exact ⟨rfl, Nat.mul_le_mul (hmult_le _) (hle4_2 _ _)⟩
    have ha2 : ∀ k < 2048, lane 16 (2 * k + 1) (transpose32x2048 (pack2Feat5 M fA1 fA2)) = aVal 2 k ∧ aVal 2 k ≤ 16 := fun k hk => by
      rw [(lane16_transpose_pack2Feat5 fA1 fA2 hk).2]; dsimp only [fA2, m]
      rw [val_bsScaleMult hk s, hsm_eq k hk, val_bsSum4,
          hact_bit k hk 3 (by omega), hact_bit k hk 5 (by omega), hact_bit k hk 6 (by omega), hact_bit k hk 8 (by omega)]
      dsimp only [aVal]; rw [ha_eq_sum 2, sum_sqOrb_eq]
      exact ⟨rfl, Nat.mul_le_mul (hmult_le _) (hle4_4 _ _ _ _)⟩
    have ha3 : ∀ k < 2048, lane 16 (2 * k) (transpose32x2048 (pack2Feat5 M fA3 fD0)) = aVal 3 k ∧ aVal 3 k ≤ 16 := fun k hk => by
      rw [(lane16_transpose_pack2Feat5 fA3 fD0 hk).1]; dsimp only [fA3, m]
      rw [val_bsScaleMult hk s, hsm_eq k hk, val_bsSum4,
          hact_bit k hk 0 (by omega), hact_bit k hk 2 (by omega), hact_bit k hk 9 (by omega), hact_bit k hk 11 (by omega)]
      dsimp only [aVal]; rw [ha_eq_sum 3, sum_sqOrb_eq]
      exact ⟨rfl, Nat.mul_le_mul (hmult_le _) (hle4_4 _ _ _ _)⟩
    have hd0 : ∀ k < 2048, lane 16 (2 * k + 1) (transpose32x2048 (pack2Feat5 M fA3 fD0)) = dVal 0 k ∧ dVal 0 k ≤ 16 := fun k hk => by
      rw [(lane16_transpose_pack2Feat5 fA3 fD0 hk).2]; dsimp only [fD0, m]
      rw [val_bsScaleMult hk s, hsm_eq k hk, val_bsSum2, ham_bit k hk 4 (by omega), ham_bit k hk 7 (by omega)]
      dsimp only [dVal]; rw [sum_sqOrb_eq]
      exact ⟨rfl, Nat.mul_le_mul (hmult_le _) (hle4_2 _ _)⟩
    have hd1 : ∀ k < 2048, lane 16 (2 * k) (transpose32x2048 (pack2Feat5 M fD1 fD2)) = dVal 1 k ∧ dVal 1 k ≤ 16 := fun k hk => by
      rw [(lane16_transpose_pack2Feat5 fD1 fD2 hk).1]; dsimp only [fD1, m]
      rw [val_bsScaleMult hk s, hsm_eq k hk, val_bsSum2, ham_bit k hk 1 (by omega), ham_bit k hk 10 (by omega)]
      dsimp only [dVal]; rw [sum_sqOrb_eq]
      exact ⟨rfl, Nat.mul_le_mul (hmult_le _) (hle4_2 _ _)⟩
    have hd2 : ∀ k < 2048, lane 16 (2 * k + 1) (transpose32x2048 (pack2Feat5 M fD1 fD2)) = dVal 2 k ∧ dVal 2 k ≤ 16 := fun k hk => by
      rw [(lane16_transpose_pack2Feat5 fD1 fD2 hk).2]; dsimp only [fD2, m]
      rw [val_bsScaleMult hk s, hsm_eq k hk, val_bsSum4,
          ham_bit k hk 3 (by omega), ham_bit k hk 5 (by omega), ham_bit k hk 6 (by omega), ham_bit k hk 8 (by omega)]
      dsimp only [dVal]; rw [sum_sqOrb_eq]
      exact ⟨rfl, Nat.mul_le_mul (hmult_le _) (hle4_4 _ _ _ _)⟩
    have hd3 : ∀ k < 2048, lane 16 (2 * k) (transpose32x2048 (pack2Feat5 M fD3 fZero)) = dVal 3 k ∧ dVal 3 k ≤ 16 := fun k hk => by
      rw [(lane16_transpose_pack2Feat5 fD3 fZero hk).1]; dsimp only [fD3, m]
      rw [val_bsScaleMult hk s, hsm_eq k hk, val_bsSum4,
          ham_bit k hk 0 (by omega), ham_bit k hk 2 (by omega), ham_bit k hk 9 (by omega), ham_bit k hk 11 (by omega)]
      dsimp only [dVal]; rw [sum_sqOrb_eq]
      exact ⟨rfl, Nat.mul_le_mul (hmult_le _) (hle4_4 _ _ _ _)⟩
    have hzero_f : ∀ k < 2048, lane 16 (2 * k + 1) (transpose32x2048 (pack2Feat5 M fD3 fZero)) = 0 ∧ (0 : ℕ) ≤ 16 := fun k hk => by
      rw [(lane16_transpose_pack2Feat5 fD3 fZero hk).2]; simp [fZero]
    -- Extract `sameRun` constancy facts
    set sameRun := V ^^^ (startsMask &&& V)
    unfold checkSameRunPlanes at hconstCode hconstFeat
    simp only [List.all_eq_true, List.mem_map, List.mem_range, beq_iff_eq] at hconstCode
    simp only [List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq] at hconstFeat
    set n1P := bsPopcount5 ((List.range 20).map s)
    set atP := bsPopcount5 ((List.range 12).map act)
    set dtP := bsPopcount5 ((List.range 12).map a)
    -- Popcount values at any lane `k < 2048`
    have hn1_val : ∀ k < 2048,
        (if n1P.1.testBit k then 1 else 0) + 2 * (if n1P.2.1.testBit k then 1 else 0) +
        4 * (if n1P.2.2.1.testBit k then 1 else 0) + 8 * (if n1P.2.2.2.1.testBit k then 1 else 0) +
        16 * (if n1P.2.2.2.2.testBit k then 1 else 0) =
        ∑ v : TileSite 4 5, if siteOfMask 4 5 (lane 32 k leaf &&& 0xFFFFF) v then (1 : ℕ) else 0 := by
      intro k hk
      rw [val_bsPopcount5 _ (by simp) k, List.map_map, sum_site_eq_list]
      exact congrArg List.sum (List.map_congr_left fun i hi => by
        rw [List.mem_range] at hi; dsimp only [Function.comp]; rw [hsm_bit k hk i hi])
    have hat_val : ∀ k < 2048,
        (if atP.1.testBit k then 1 else 0) + 2 * (if atP.2.1.testBit k then 1 else 0) +
        4 * (if atP.2.2.1.testBit k then 1 else 0) + 8 * (if atP.2.2.2.1.testBit k then 1 else 0) +
        16 * (if atP.2.2.2.2.testBit k then 1 else 0) =
        ∑ q : TileSq 4 5, if isActiveSq (siteOfMask 4 5 (lane 32 k leaf &&& 0xFFFFF)) q then (1 : ℕ) else 0 := by
      intro k hk
      rw [val_bsPopcount5 _ (by simp) k, List.map_map, sum_activeSq_eq_list]
      exact congrArg List.sum (List.map_congr_left fun q hq => by
        rw [List.mem_range] at hq; dsimp only [Function.comp]; rw [hact_bit k hk q hq])
    have hdt_val : ∀ k < 2048,
        (if dtP.1.testBit k then 1 else 0) + 2 * (if dtP.2.1.testBit k then 1 else 0) +
        4 * (if dtP.2.2.1.testBit k then 1 else 0) + 8 * (if dtP.2.2.2.1.testBit k then 1 else 0) +
        16 * (if dtP.2.2.2.2.testBit k then 1 else 0) =
        ∑ q : TileSq 4 5, if (((lane 32 k leaf >>> 20) &&& 0xFFF).testBit (sqIdx q)) then (1 : ℕ) else 0 := by
      intro k hk
      rw [val_bsPopcount5 _ (by simp) k, List.map_map, sum_sq_eq_list]
      exact congrArg List.sum (List.map_congr_left fun q hq => by
        rw [List.mem_range] at hq; dsimp only [Function.comp]; rw [ham_bit k hk q hq])
    -- General induction over `runs` starting at `pos`, with `mask` having 0 for all `k ≥ pos`!
    set codeLoT := transpose32x2048 (codeP &&& allOnes 65536)
    set codeHiT := transpose32x2048 ((codeP >>> 65536) &&& allOnes 49152)
    set featT := transpose32x2048 (packFeat15 M n1P atP dtP)
    have hP_pair : ∀ (fLo fHi : ℕ × ℕ × ℕ × ℕ × ℕ) (valLo valHi : ℕ → ℕ),
        (∀ k < 2048, lane 16 (2 * k) (transpose32x2048 (pack2Feat5 M fLo fHi)) = valLo k ∧ valLo k ≤ 16) →
        (∀ k < 2048, lane 16 (2 * k + 1) (transpose32x2048 (pack2Feat5 M fLo fHi)) = valHi k ∧ valHi k ≤ 16) →
        let P := prefixSum11 (transpose32x2048 (pack2Feat5 M fLo fHi))
        ∀ {rStart len idx2 sums : ℕ}, 0 < len → rStart + len ≤ 2048 →
          (lane 32 (rStart + len - 1) P =
            (if rStart = 0 then 0 else lane 32 (rStart - 1) P) + lane 32 idx2 sums) →
          (∑ k ∈ Finset.Ico rStart (rStart + len), valLo k = lane 16 (2 * idx2) sums) ∧
          (∑ k ∈ Finset.Ico rStart (rStart + len), valHi k = lane 16 (2 * idx2 + 1) sums) := by
      intro fLo fHi valLo valHi hlo hhi P rStart len idx2 sums hlen hle h32
      have hd0 := hP_diff fLo fHi valLo valHi hlo hhi hlen hle 0 valLo (Or.inl ⟨rfl, rfl⟩)
      have hd1 := hP_diff fLo fHi valLo valHi hlo hhi hlen hle 1 valHi (Or.inr ⟨rfl, rfl⟩)
      rw [lane32_eq_lo_hi P (rStart + len - 1), lane32_eq_lo_hi sums idx2] at h32
      by_cases hr0 : rStart = 0
      · subst hr0
        simp only [beq_self_eq_true, ↓reduceIte, zero_add] at hd0 hd1
        simp only [↓reduceIte, zero_add] at h32
        exact pair32_cancel (lo0 := 0) (lo1 := 0) (by simpa using hd0) (by simpa using hd1)
          (lane16_lt_65536 _ _) (lane16_lt_65536 _ _) (by simpa using h32)
      · have hbeq : (rStart == 0) = false := beq_false_of_ne hr0
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hd0 hd1
        simp only [hr0, ↓reduceIte] at h32
        rw [lane32_eq_lo_hi P (rStart - 1)] at h32
        exact pair32_cancel hd0 hd1 (lane16_lt_65536 _ _) (lane16_lt_65536 _ _) h32
    have hInd : ∀ (rs : List (ℕ × ℕ × ℕ)) (pos mask prevOid prevC : ℕ),
        prevC = BTree.get 16 orbCodeTree prevOid →
        checkRunLayoutAux rs pos mask = some (cnt, startsMask) →
        (∀ k ≥ pos, mask.testBit k = false) →
        checkRunsAux orbCodeTree codeLoT codeHiT featT
          (prefixSum11 (transpose32x2048 (pack2Feat5 M fMult fC0)))
          (prefixSum11 (transpose32x2048 (pack2Feat5 M fC1 fC2)))
          (prefixSum11 (transpose32x2048 (pack2Feat5 M fC3 fC4)))
          (prefixSum11 (transpose32x2048 (pack2Feat5 M fC5 fA0)))
          (prefixSum11 (transpose32x2048 (pack2Feat5 M fA1 fA2)))
          (prefixSum11 (transpose32x2048 (pack2Feat5 M fA3 fD0)))
          (prefixSum11 (transpose32x2048 (pack2Feat5 M fD1 fD2)))
          (prefixSum11 (transpose32x2048 (pack2Feat5 M fD3 fZero)))
          rs pos prevOid prevC = true →
        ∑ k ∈ Finset.Ico pos cnt, wordEval4x5 g Φm Φc Φa Φd (lane 32 k leaf) =
        (rs.map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
      intro rs
      induction rs with
      | nil =>
        intro pos mask _ _ _ hlay' _ _
        simp only [checkRunLayoutAux, Option.some.injEq, Prod.mk.injEq] at hlay'
        rcases hlay' with ⟨rfl, _⟩
        simp
      | cons hd rest ih =>
        rcases hd with ⟨key, len, sums⟩
        intro pos mask prevOid prevC hprev hlay' hmask' hchk'
        have hlay_orig := hlay'
        simp only [checkRunLayoutAux] at hlay'
        by_cases hlen0 : len == 0
        · simp [hlen0] at hlay'
        · simp only [hlen0, Bool.false_eq_true, ↓reduceIte] at hlay'
          have hlen_pos : 0 < len := by simp at hlen0; omega
          have hpos_le : pos + len ≤ cnt := (checkRunLayoutAux_spec rest (pos + len) _ cnt startsMask hlay').1
          have hC_eq : (if runOid key = prevOid then prevC else BTree.get 16 orbCodeTree (runOid key)) =
              BTree.get 16 orbCodeTree (runOid key) := by
            split_ifs with hoid
            · rw [hoid, hprev]
            · rfl
          simp only [checkRunsAux, Bool.and_eq_true, beq_iff_eq] at hchk'
          rw [hC_eq] at hchk'
          obtain ⟨⟨⟨⟨hkeyLo, hkeyHi⟩, hkeyFeat⟩, hsums⟩, hrestChk⟩ := hchk'
          have hmask_next : ∀ k ≥ pos + len, (mask ||| (1 <<< pos)).testBit k = false := by
            intro k hk
            rw [Nat.testBit_or, Nat.testBit_shiftLeft, hmask' k (by omega), Bool.false_or, testBit_1_w]
            simp [show pos ≤ k by omega, show k - pos ≠ 0 by omega]
          rw [← Finset.sum_Ico_consecutive (fun k => wordEval4x5 g Φm Φc Φa Φd (lane 32 k leaf))
                (Nat.le_add_right pos len) hpos_le]
          rw [List.map_cons, List.sum_cons, ih (pos + len) (mask ||| (1 <<< pos)) (runOid key)
              (BTree.get 16 orbCodeTree (runOid key)) rfl hlay' hmask_next hrestChk]
          apply congrArg (· + _)
          have hsame : ∀ k, pos < k → k ≤ pos + len - 1 → sameRun.testBit k = true := by
            intro k hk1 hk2
            have hns := checkRunLayoutAux_not_start ((key, len, sums) :: rest) pos mask cnt startsMask
              hlay_orig hmask' rfl ⟨key, sums, rest, rfl⟩ k hk1 (by omega)
            dsimp only [sameRun, V]
            rw [Nat.testBit_xor, Nat.testBit_and, testBit_allOnes, hns]
            simp [show k < cnt by omega]
          have hkeyC : laneVal code pos 56 = BTree.get 16 orbCodeTree (runOid key) :=
            lane32_codeLo_hi_eq (by omega) hkeyLo hkeyHi
          have hrunN1_lt : runN1 key < 32 := by unfold runN1; have : (key >>> 16) &&& 0x1F ≤ 0x1F := Nat.and_le_right; omega
          have hrunAt_lt : runAt key < 32 := by unfold runAt; have : (key >>> 21) &&& 0xF ≤ 0xF := Nat.and_le_right; omega
          have hrunDt_lt : runDt key < 32 := by unfold runDt; have : (key >>> 25) &&& 0xF ≤ 0xF := Nat.and_le_right; omega
          obtain ⟨hkeyN1, hkeyAt, hkeyDt⟩ := lane32_featT_eq (by omega) hrunN1_lt hrunAt_lt hrunDt_lt hkeyFeat
          have hcode_c : ∀ k, pos ≤ k → k < pos + len → laneVal code k 56 = BTree.get 16 orbCodeTree (runOid key) := by
            intro k hk1 hk2
            rw [← hkeyC]
            apply laneVal_eq_of_testBit (laneVal_lt code pos 56)
            intro b hb
            rw [testBit_laneVal]; simp only [hb, decide_true, Bool.true_and]
            exact testBit_const_of_sameRun (hconstCode (code b) ⟨b, hb, rfl⟩) hsame k hk1 (by omega)
          have hn1_c : ∀ k, pos ≤ k → k < pos + len →
              (∑ v : TileSite 4 5, if siteOfMask 4 5 (lane 32 k leaf &&& 0xFFFFF) v then (1 : ℕ) else 0) = runN1 key := by
            intro k hk1 hk2
            rw [← hn1_val k (by omega), ← hkeyN1]
            have c0 := testBit_const_of_sameRun (hconstFeat n1P.1 (by simp)) hsame k hk1 (by omega)
            have c1 := testBit_const_of_sameRun (hconstFeat n1P.2.1 (by simp)) hsame k hk1 (by omega)
            have c2 := testBit_const_of_sameRun (hconstFeat n1P.2.2.1 (by simp)) hsame k hk1 (by omega)
            have c3 := testBit_const_of_sameRun (hconstFeat n1P.2.2.2.1 (by simp)) hsame k hk1 (by omega)
            have c4 := testBit_const_of_sameRun (hconstFeat n1P.2.2.2.2 (by simp)) hsame k hk1 (by omega)
            rw [c0, c1, c2, c3, c4]
          have hat_c : ∀ k, pos ≤ k → k < pos + len →
              (∑ q : TileSq 4 5, if isActiveSq (siteOfMask 4 5 (lane 32 k leaf &&& 0xFFFFF)) q then (1 : ℕ) else 0) = runAt key := by
            intro k hk1 hk2
            rw [← hat_val k (by omega), ← hkeyAt]
            have c0 := testBit_const_of_sameRun (hconstFeat atP.1 (by simp)) hsame k hk1 (by omega)
            have c1 := testBit_const_of_sameRun (hconstFeat atP.2.1 (by simp)) hsame k hk1 (by omega)
            have c2 := testBit_const_of_sameRun (hconstFeat atP.2.2.1 (by simp)) hsame k hk1 (by omega)
            have c3 := testBit_const_of_sameRun (hconstFeat atP.2.2.2.1 (by simp)) hsame k hk1 (by omega)
            have c4 := testBit_const_of_sameRun (hconstFeat atP.2.2.2.2 (by simp)) hsame k hk1 (by omega)
            rw [c0, c1, c2, c3, c4]
          have hdt_c : ∀ k, pos ≤ k → k < pos + len →
              (∑ q : TileSq 4 5, if (((lane 32 k leaf >>> 20) &&& 0xFFF).testBit (sqIdx q)) then (1 : ℕ) else 0) = runDt key := by
            intro k hk1 hk2
            rw [← hdt_val k (by omega), ← hkeyDt]
            have c0 := testBit_const_of_sameRun (hconstFeat dtP.1 (by simp)) hsame k hk1 (by omega)
            have c1 := testBit_const_of_sameRun (hconstFeat dtP.2.1 (by simp)) hsame k hk1 (by omega)
            have c2 := testBit_const_of_sameRun (hconstFeat dtP.2.2.1 (by simp)) hsame k hk1 (by omega)
            have c3 := testBit_const_of_sameRun (hconstFeat dtP.2.2.2.1 (by simp)) hsame k hk1 (by omega)
            have c4 := testBit_const_of_sameRun (hconstFeat dtP.2.2.2.2 (by simp)) hsame k hk1 (by omega)
            rw [c0, c1, c2, c3, c4]
          -- Extract all 15 sum equalities from 8 `chk32` checks + `hP_pair`!
          obtain ⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, hp4⟩, hp5⟩, hp6⟩, hp7⟩ := hsums
          obtain ⟨hm_sum, hc0_sum⟩ := hP_pair fMult fC0 _ (cVal 0) hval_m hc0 (rStart := pos) hlen_pos (by omega) hp0
          obtain ⟨hc1_sum, hc2_sum⟩ := hP_pair fC1 fC2 (cVal 1) (cVal 2) hc1 hc2 (rStart := pos) hlen_pos (by omega) hp1
          obtain ⟨hc3_sum, hc4_sum⟩ := hP_pair fC3 fC4 (cVal 3) (cVal 4) hc3 hc4 (rStart := pos) hlen_pos (by omega) hp2
          obtain ⟨hc5_sum, ha0_sum⟩ := hP_pair fC5 fA0 (cVal 5) (aVal 0) hc5 ha0 (rStart := pos) hlen_pos (by omega) hp3
          obtain ⟨ha1_sum, ha2_sum⟩ := hP_pair fA1 fA2 (aVal 1) (aVal 2) ha1 ha2 (rStart := pos) hlen_pos (by omega) hp4
          obtain ⟨ha3_sum, hd0_sum⟩ := hP_pair fA3 fD0 (aVal 3) (dVal 0) ha3 hd0 (rStart := pos) hlen_pos (by omega) hp5
          obtain ⟨hd1_sum, hd2_sum⟩ := hP_pair fD1 fD2 (dVal 1) (dVal 2) hd1 hd2 (rStart := pos) hlen_pos (by omega) hp6
          obtain ⟨hd3_sum, _⟩ := hP_pair fD3 fZero (dVal 3) (fun _ => 0) hd3 hzero_f (rStart := pos) hlen_pos (by omega) hp7
          have hc_sum : ∀ r : Fin 6, ∑ k ∈ Finset.Ico pos (pos + len), cVal r k = lane 16 (1 + r.val) sums := by
            intro r; fin_cases r
            · exact hc0_sum
            · exact hc1_sum
            · exact hc2_sum
            · exact hc3_sum
            · exact hc4_sum
            · exact hc5_sum
          have ha_sum : ∀ j : Fin 4, ∑ k ∈ Finset.Ico pos (pos + len), aVal j k = lane 16 (7 + j.val) sums := by
            intro j; fin_cases j
            · exact ha0_sum
            · exact ha1_sum
            · exact ha2_sum
            · exact ha3_sum
          have hd_sum : ∀ j : Fin 4, ∑ k ∈ Finset.Ico pos (pos + len), dVal j k = lane 16 (11 + j.val) sums := by
            intro j; fin_cases j
            · exact hd0_sum
            · exact hd1_sum
            · exact hd2_sum
            · exact hd3_sum
          have hterm : ∀ k ∈ Finset.Ico pos (pos + len),
              wordEval4x5 g Φm Φc Φa Φd (lane 32 k leaf) =
              orbitVal 4 5 g (BTree.get 16 orbCodeTree (runOid key)) *
                ((mult4x5 (lane 32 k leaf &&& 0xFFFFF) : ℝ) * Φm (runN1 key) (runAt key) (runDt key) +
                 ∑ r : Fin 6, (cVal r k : ℝ) * Φc (runN1 key) (runAt key) (runDt key) r +
                 ∑ j : Fin 4, (aVal j k : ℝ) * Φa (runN1 key) (runAt key) (runDt key) j +
                 ∑ j : Fin 4, (dVal j k : ℝ) * Φd (runN1 key) (runAt key) (runDt key) j) := by
            intro k hk
            rw [Finset.mem_Ico] at hk
            unfold wordEval4x5; dsimp only
            rw [if_neg (hne_pad k (by omega))]
            rw [hgwit k (by omega), hcode_c k hk.1 hk.2, hn1_c k hk.1 hk.2, hat_c k hk.1 hk.2, hdt_c k hk.1 hk.2]
            dsimp only [cVal, aVal, dVal]
            simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
          unfold runEval4x5; dsimp only
          apply congrArg (orbitVal 4 5 g (BTree.get 16 orbCodeTree (runOid key)) * ·)
          simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
          have hmR : ∑ k ∈ Finset.Ico pos (pos + len), (mult4x5 (lane 32 k leaf &&& 0xFFFFF) : ℝ) =
              (lane 16 0 sums : ℝ) := by rw [← Nat.cast_sum, hm_sum]
          have hcR : ∑ k ∈ Finset.Ico pos (pos + len), ∑ r : Fin 6, (cVal r k : ℝ) * Φc (runN1 key) (runAt key) (runDt key) r =
              ∑ r : Fin 6, (lane 16 (1 + r.val) sums : ℝ) * Φc (runN1 key) (runAt key) (runDt key) r := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro r _
            rw [← Finset.sum_mul, ← Nat.cast_sum, hc_sum r]
          have haR : ∑ k ∈ Finset.Ico pos (pos + len), ∑ j : Fin 4, (aVal j k : ℝ) * Φa (runN1 key) (runAt key) (runDt key) j =
              ∑ j : Fin 4, (lane 16 (7 + j.val) sums : ℝ) * Φa (runN1 key) (runAt key) (runDt key) j := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro j _
            rw [← Finset.sum_mul, ← Nat.cast_sum, ha_sum j]
          have hdR : ∑ k ∈ Finset.Ico pos (pos + len), ∑ j : Fin 4, (dVal j k : ℝ) * Φd (runN1 key) (runAt key) (runDt key) j =
              ∑ j : Fin 4, (lane 16 (11 + j.val) sums : ℝ) * Φd (runN1 key) (runAt key) (runDt key) j := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro j _
            rw [← Finset.sum_mul, ← Nat.cast_sum, hd_sum j]
          rw [hmR, hcR, haR, hdR]
    rw [← Nat.Ico_zero_eq_range]
    exact hInd runs 0 0 0 (BTree.get 16 orbCodeTree 0) rfl hlay (fun _ _ => Nat.zero_testBit _) hrunsOk

end LeafBChecker

end SquareSite.Upper.Tile4x5Witness

