module

public import SquareSite.Upper.Block4x4
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Kernel-Verified `{1, τ}`-Orbit Transport Engine for 4×4 Tiles

Provides:
1. Bitwise boundary-partition computation `partTile` and dominance checker `partLe` on 16-bit
   4×4 tile masks, with full soundness proofs connecting `partLe` to `Block4x4.dom4`.
2. Fast 8-ary tree data structures (`Tree4K`, `Tree16K`, `PartTree`) for O(1) kernel lookup
   and accumulation of orbit masses and flow marginals.
3. The reflection theorem `validMaskCoupling_of_cert`, lifting a kernel-verified `{1, τ}`-orbit
   integer transport to a `Block4x4.ValidMaskCoupling` on `Fin 65536 × Fin 65536`.
-/

@[expose] public section

open Classical BigOperators
open SquareSite.Upper.Block4x4

namespace SquareSite.Upper.OrbitTransport

/-! ### Bitwise 4×4 mask operations and `partTile` soundness -/

/-- Test bit `i` of a natural number `n`. -/
def bitNat (n i : ℕ) : Bool := ((n >>> i) &&& 1) == 1

/-- Transpose a 16-bit 4×4 mask under `(x, y) ↦ (y, x)`. -/
def tauMask (m : ℕ) : ℕ :=
  (m &&& 0x8421) |||
  (((m &&& 0x0002) <<< 3) ||| ((m &&& 0x0004) <<< 6) ||| ((m &&& 0x0008) <<< 9)) |||
  (((m &&& 0x0040) <<< 3) ||| ((m &&& 0x0080) <<< 6) ||| ((m &&& 0x0800) <<< 3)) |||
  (((m &&& 0x0010) >>> 3) ||| ((m &&& 0x0100) >>> 6) ||| ((m &&& 0x1000) >>> 9)) |||
  (((m &&& 0x0200) >>> 3) ||| ((m &&& 0x2000) >>> 6) ||| ((m &&& 0x4000) >>> 3))

/-- Transpose a `Fin 65536` mask. -/
def tauFin (m : Fin 65536) : Fin 65536 :=
  ⟨tauMask m.val &&& 0xFFFF, by
    have h : (tauMask m.val &&& 0xFFFF) < 2 ^ 16 := by
      have h1 : (tauMask m.val &&& 0xFFFF) ≤ 0xFFFF := Nat.and_le_right
      omega
    exact h⟩

theorem testBit_tauMask (n : ℕ) (i : Fin 16) :
    (tauMask n).testBit i.val = n.testBit (tauIdx i).val := by
  fin_cases i <;>
    (simp only [tauMask, tauIdx, Fin.val_mk, Nat.testBit_and, Nat.testBit_or,
      Nat.testBit_shiftLeft, Nat.testBit_shiftRight];
     simp [Nat.testBit_eq_decide_div_mod_eq])

theorem bit16_tauFin (m : Fin 65536) (i : Fin 16) :
    bit16 (tauFin m) i = bit16 m (tauIdx i) := by
  have htb : ∀ x k, (((x >>> k) &&& 1) == 1) = x.testBit k := fun x k ↦ by
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq]
    cases (x / 2 ^ k) % 2 with | zero => rfl | succ n => cases n <;> rfl
  simp only [bit16, tauFin, htb, Nat.testBit_and, testBit_tauMask]
  have hmask : (0xFFFF : ℕ).testBit i.val = true := by fin_cases i <;> decide
  rw [hmask, Bool.and_true]

theorem tauFin_invol (m : Fin 65536) : tauFin (tauFin m) = m := by
  apply mask16Equiv.injective
  funext i
  change bit16 (tauFin (tauFin m)) i = bit16 m i
  rw [bit16_tauFin, bit16_tauFin, tauIdx_invol]

/-- One step of bitwise connected-component expansion inside mask `m` for `kind`. -/
def stepTile (kind : TileKind) (m c : ℕ) : ℕ :=
  let orth := ((c &&& 0x7777) <<< 1) ||| ((c &&& 0xEEEE) >>> 1) |||
              ((c &&& 0x0FFF) <<< 4) ||| (c >>> 4)
  let diag := match kind with
    | .S  => 0
    | .H1 => ((c &&& 0x0020) <<< 5) ||| ((c &&& 0x0400) >>> 5) |||
             ((c &&& 0x0040) <<< 3) ||| ((c &&& 0x0200) >>> 3)
    | .H2 => ((c &&& 0x0505) <<< 5) ||| ((c &&& 0xA0A0) >>> 5) |||
             ((c &&& 0x0A0A) <<< 3) ||| ((c &&& 0x5050) >>> 3)
    | .J  => ((c &&& 0x0525) <<< 5) ||| ((c &&& 0xA4A0) >>> 5) |||
             ((c &&& 0x0A4A) <<< 3) ||| ((c &&& 0x5250) >>> 3)
  (c ||| orth ||| diag) &&& m

/-- Flood-fill inside mask `m` starting from bitmask `c` with early exit. -/
def floodTile (fuel : ℕ) (kind : TileKind) (m c : ℕ) : ℕ :=
  match fuel with
  | 0 => c
  | f + 1 =>
    let c' := stepTile kind m c
    if c' == c then c else floodTile f kind m c'

/-- Bitmask of the 12 boundary sites of `{0,1,2,3}²`. -/
def bMask16 : ℕ := 0xF99F

/-- Bitmask of multi-port boundary sites for `kind`. -/
def multiMask16 (kind : TileKind) : ℕ :=
  match kind with
  | .J | .H1 => 0xF99F
  | .H2 | .S => 0x9009

/-- List of single-bit masks for the 12 boundary sites. -/
def bBits16 : List ℕ := [1, 2, 4, 8, 16, 128, 256, 2048, 4096, 8192, 16384, 32768]

def partTileGo (kind : TileKind) (m bm mm visited : ℕ) : List ℕ → List ℕ
  | [] => []
  | bit :: rest =>
    if ((bm &&& bit) == 0) || ((visited &&& bit) != 0) then
      partTileGo kind m bm mm visited rest
    else
      let comp := floodTile 16 kind m bit
      let bcomp := comp &&& bMask16
      let vis' := visited ||| bcomp
      if ((bcomp &&& mm) == 0) && ((bcomp &&& (bcomp - 1)) == 0) then
        partTileGo kind m bm mm vis' rest
      else
        bcomp :: partTileGo kind m bm mm vis' rest

/-- Compute the active boundary partition of mask `m` in `kind` as a list of 16-bit block masks. -/
def partTile (kind : TileKind) (m : ℕ) : List ℕ :=
  partTileGo kind m (m &&& bMask16) (multiMask16 kind) 0 bBits16

/-- Transpose every block mask in a boundary partition. -/
def tauPart (p : List ℕ) : List ℕ := p.map tauMask

/-- Check whether block `b1` is contained in some block of `p2`. -/
def blockLe (b1 : ℕ) : List ℕ → Bool
  | [] => false
  | b2 :: rest => ((b1 &&& b2) == b1) || blockLe b1 rest

/-- Check partition refinement `p1 ⪯ p2` on block-mask lists. -/
def partLe : List ℕ → List ℕ → Bool
  | [], _ => true
  | b1 :: rest, p2 => blockLe b1 p2 && partLe rest p2

/-- Partition equivalence (same set of blocks, independent of ordering). -/
def partEq (p1 p2 : List ℕ) : Bool := partLe p1 p2 && partLe p2 p1

/-! ### Soundness proofs for `stepTile`, `floodTile`, `partTile`, and `partLe` -/

private theorem bitNat_eq_testBit (n i : ℕ) : bitNat n i = n.testBit i := by
  unfold bitNat
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq]
  cases (n / 2 ^ i) % 2 with | zero => rfl | succ m => cases m <;> rfl

private theorem bit16_eq_testBit (m : Fin 65536) (i : Fin 16) :
    bit16 m i = m.val.testBit i.val := by
  simpa [bit16, bitNat] using bitNat_eq_testBit m.val i.val

private theorem testBit_shiftL_and (c mask sh i : ℕ) :
    (((c &&& mask) <<< sh).testBit i = true) ↔
      sh ≤ i ∧ mask.testBit (i - sh) = true ∧ c.testBit (i - sh) = true := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_and, Bool.and_eq_true]
  tauto

private theorem testBit_shiftR_and (c mask sh i : ℕ) :
    (((c &&& mask) >>> sh).testBit i = true) ↔
      mask.testBit (i + sh) = true ∧ c.testBit (i + sh) = true := by
  rw [Nat.testBit_shiftRight, add_comm, Nat.testBit_and, Bool.and_eq_true]
  tauto

private theorem tileAdj_iff_shifts (kind : TileKind) (j i : Fin 16) :
    tileAdj kind j i = true ↔
      (1 ≤ i.val ∧ (0x7777 : ℕ).testBit (i.val - 1) = true ∧ j.val = i.val - 1) ∨
      ((0xEEEE : ℕ).testBit (i.val + 1) = true ∧ j.val = i.val + 1) ∨
      (4 ≤ i.val ∧ (0x0FFF : ℕ).testBit (i.val - 4) = true ∧ j.val = i.val - 4) ∨
      (j.val = i.val + 4) ∨
      match kind with
      | .S  => False
      | .H1 => (5 ≤ i.val ∧ (0x0020 : ℕ).testBit (i.val - 5) = true ∧ j.val = i.val - 5) ∨
               ((0x0400 : ℕ).testBit (i.val + 5) = true ∧ j.val = i.val + 5) ∨
               (3 ≤ i.val ∧ (0x0040 : ℕ).testBit (i.val - 3) = true ∧ j.val = i.val - 3) ∨
               ((0x0200 : ℕ).testBit (i.val + 3) = true ∧ j.val = i.val + 3)
      | .H2 => (5 ≤ i.val ∧ (0x0505 : ℕ).testBit (i.val - 5) = true ∧ j.val = i.val - 5) ∨
               ((0xA0A0 : ℕ).testBit (i.val + 5) = true ∧ j.val = i.val + 5) ∨
               (3 ≤ i.val ∧ (0x0A0A : ℕ).testBit (i.val - 3) = true ∧ j.val = i.val - 3) ∨
               ((0x5050 : ℕ).testBit (i.val + 3) = true ∧ j.val = i.val + 3)
      | .J  => (5 ≤ i.val ∧ (0x0525 : ℕ).testBit (i.val - 5) = true ∧ j.val = i.val - 5) ∨
               ((0xA4A0 : ℕ).testBit (i.val + 5) = true ∧ j.val = i.val + 5) ∨
               (3 ≤ i.val ∧ (0x0A4A : ℕ).testBit (i.val - 3) = true ∧ j.val = i.val - 3) ∨
               ((0x5250 : ℕ).testBit (i.val + 3) = true ∧ j.val = i.val + 3) := by
  cases kind <;> decide +revert

/-- Exact bitwise characterization of `stepTile`: bit `i` is set in `stepTile kind m c` iff
`i` is open in `m` and either `i` is in `c` or some `tileAdj kind`-neighbor `j` is in `c`. -/
theorem testBit_stepTile (kind : TileKind) (m : Fin 65536) (c : ℕ) (hc : c < 65536) (i : Fin 16) :
    (stepTile kind m.val c).testBit i.val = true ↔
      bit16 m i = true ∧ (c.testBit i.val = true ∨ ∃ j : Fin 16, c.testBit j.val = true ∧ tileAdj kind j i = true) := by
  have hlt : ∀ k : ℕ, 16 ≤ k → c.testBit k = false := fun k hk ↦
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega : 0 < 2) hk))
  have hc_lt : ∀ k : ℕ, c.testBit k = true → k < 16 := fun k hk ↦ by
    by_contra hge; rw [hlt k (by omega)] at hk; cases hk
  rw [bit16_eq_testBit]
  unfold stepTile
  rw [Nat.testBit_and, Bool.and_eq_true, and_comm]
  refine and_congr_right fun _ ↦ ?_
  cases kind
  all_goals
    simp only [Nat.testBit_or, Bool.or_eq_true, testBit_shiftL_and, testBit_shiftR_and]
    simp only [Nat.testBit_shiftRight, add_comm 4, Nat.zero_testBit, Bool.false_eq_true]
    constructor
  · rintro ((hc0 | (((⟨h1, h2, h3⟩ | ⟨h1, h2⟩) | ⟨h1, h2, h3⟩) | h1)) |
        (((⟨h1, h2, h3⟩ | ⟨h1, h2⟩) | ⟨h1, h2, h3⟩) | ⟨h1, h2⟩))
    · exact Or.inl hc0
    · exact Or.inr ⟨⟨i.val - 1, by omega⟩, h3, (tileAdj_iff_shifts .J _ i).mpr (Or.inl ⟨h1, h2, rfl⟩)⟩
    · exact Or.inr ⟨⟨i.val + 1, hc_lt _ h2⟩, h2, (tileAdj_iff_shifts .J _ i).mpr (Or.inr (Or.inl ⟨h1, rfl⟩))⟩
    · exact Or.inr ⟨⟨i.val - 4, by omega⟩, h3, (tileAdj_iff_shifts .J _ i).mpr (Or.inr (Or.inr (Or.inl ⟨h1, h2, rfl⟩)))⟩
    · exact Or.inr ⟨⟨i.val + 4, hc_lt _ h1⟩, h1, (tileAdj_iff_shifts .J _ i).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
    · exact Or.inr ⟨⟨i.val - 5, by omega⟩, h3, (tileAdj_iff_shifts .J _ i).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, rfl⟩)))))⟩
    · exact Or.inr ⟨⟨i.val + 5, hc_lt _ h2⟩, h2, (tileAdj_iff_shifts .J _ i).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))))))⟩
    · exact Or.inr ⟨⟨i.val - 3, by omega⟩, h3, (tileAdj_iff_shifts .J _ i).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, rfl⟩)))))))⟩
    · exact Or.inr ⟨⟨i.val + 3, hc_lt _ h2⟩, h2, (tileAdj_iff_shifts .J _ i).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, rfl⟩)))))))⟩
  · rintro (hc0 | ⟨j, hj, hadj⟩)
    · exact Or.inl (Or.inl hc0)
    · rcases (tileAdj_iff_shifts .J j i).mp hadj with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | h1 |
          (⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
      · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl ⟨h1, h2, h3 ▸ hj⟩))))
      · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr ⟨h1, h2 ▸ hj⟩))))
      · exact Or.inl (Or.inr (Or.inl (Or.inr ⟨h1, h2, h3 ▸ hj⟩)))
      · exact Or.inl (Or.inr (Or.inr (h1 ▸ hj)))
      · exact Or.inr (Or.inl (Or.inl (Or.inl ⟨h1, h2, h3 ▸ hj⟩)))
      · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨h1, h2 ▸ hj⟩)))
      · exact Or.inr (Or.inl (Or.inr ⟨h1, h2, h3 ▸ hj⟩))
      · exact Or.inr (Or.inr ⟨h1, h2 ▸ hj⟩)
  · rintro ((hc0 | (((⟨h1, h2, h3⟩ | ⟨h1, h2⟩) | ⟨h1, h2, h3⟩) | h1)) |
        (((⟨h1, h2, h3⟩ | ⟨h1, h2⟩) | ⟨h1, h2, h3⟩) | ⟨h1, h2⟩))
    · exact Or.inl hc0
    · exact Or.inr ⟨⟨i.val - 1, by omega⟩, h3, (tileAdj_iff_shifts .H1 _ i).mpr (Or.inl ⟨h1, h2, rfl⟩)⟩
    · exact Or.inr ⟨⟨i.val + 1, hc_lt _ h2⟩, h2, (tileAdj_iff_shifts .H1 _ i).mpr (Or.inr (Or.inl ⟨h1, rfl⟩))⟩
    · exact Or.inr ⟨⟨i.val - 4, by omega⟩, h3, (tileAdj_iff_shifts .H1 _ i).mpr (Or.inr (Or.inr (Or.inl ⟨h1, h2, rfl⟩)))⟩
    · exact Or.inr ⟨⟨i.val + 4, hc_lt _ h1⟩, h1, (tileAdj_iff_shifts .H1 _ i).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
    · exact Or.inr ⟨⟨i.val - 5, by omega⟩, h3, (tileAdj_iff_shifts .H1 _ i).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, rfl⟩)))))⟩
    · exact Or.inr ⟨⟨i.val + 5, hc_lt _ h2⟩, h2, (tileAdj_iff_shifts .H1 _ i).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))))))⟩
    · exact Or.inr ⟨⟨i.val - 3, by omega⟩, h3, (tileAdj_iff_shifts .H1 _ i).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, rfl⟩)))))))⟩
    · exact Or.inr ⟨⟨i.val + 3, hc_lt _ h2⟩, h2, (tileAdj_iff_shifts .H1 _ i).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, rfl⟩)))))))⟩
  · rintro (hc0 | ⟨j, hj, hadj⟩)
    · exact Or.inl (Or.inl hc0)
    · rcases (tileAdj_iff_shifts .H1 j i).mp hadj with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | h1 |
          (⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
      · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl ⟨h1, h2, h3 ▸ hj⟩))))
      · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr ⟨h1, h2 ▸ hj⟩))))
      · exact Or.inl (Or.inr (Or.inl (Or.inr ⟨h1, h2, h3 ▸ hj⟩)))
      · exact Or.inl (Or.inr (Or.inr (h1 ▸ hj)))
      · exact Or.inr (Or.inl (Or.inl (Or.inl ⟨h1, h2, h3 ▸ hj⟩)))
      · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨h1, h2 ▸ hj⟩)))
      · exact Or.inr (Or.inl (Or.inr ⟨h1, h2, h3 ▸ hj⟩))
      · exact Or.inr (Or.inr ⟨h1, h2 ▸ hj⟩)
  · rintro ((hc0 | (((⟨h1, h2, h3⟩ | ⟨h1, h2⟩) | ⟨h1, h2, h3⟩) | h1)) |
        (((⟨h1, h2, h3⟩ | ⟨h1, h2⟩) | ⟨h1, h2, h3⟩) | ⟨h1, h2⟩))
    · exact Or.inl hc0
    · exact Or.inr ⟨⟨i.val - 1, by omega⟩, h3, (tileAdj_iff_shifts .H2 _ i).mpr (Or.inl ⟨h1, h2, rfl⟩)⟩
    · exact Or.inr ⟨⟨i.val + 1, hc_lt _ h2⟩, h2, (tileAdj_iff_shifts .H2 _ i).mpr (Or.inr (Or.inl ⟨h1, rfl⟩))⟩
    · exact Or.inr ⟨⟨i.val - 4, by omega⟩, h3, (tileAdj_iff_shifts .H2 _ i).mpr (Or.inr (Or.inr (Or.inl ⟨h1, h2, rfl⟩)))⟩
    · exact Or.inr ⟨⟨i.val + 4, hc_lt _ h1⟩, h1, (tileAdj_iff_shifts .H2 _ i).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
    · exact Or.inr ⟨⟨i.val - 5, by omega⟩, h3, (tileAdj_iff_shifts .H2 _ i).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, rfl⟩)))))⟩
    · exact Or.inr ⟨⟨i.val + 5, hc_lt _ h2⟩, h2, (tileAdj_iff_shifts .H2 _ i).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))))))⟩
    · exact Or.inr ⟨⟨i.val - 3, by omega⟩, h3, (tileAdj_iff_shifts .H2 _ i).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, rfl⟩)))))))⟩
    · exact Or.inr ⟨⟨i.val + 3, hc_lt _ h2⟩, h2, (tileAdj_iff_shifts .H2 _ i).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, rfl⟩)))))))⟩
  · rintro (hc0 | ⟨j, hj, hadj⟩)
    · exact Or.inl (Or.inl hc0)
    · rcases (tileAdj_iff_shifts .H2 j i).mp hadj with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | h1 |
          (⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
      · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl ⟨h1, h2, h3 ▸ hj⟩))))
      · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr ⟨h1, h2 ▸ hj⟩))))
      · exact Or.inl (Or.inr (Or.inl (Or.inr ⟨h1, h2, h3 ▸ hj⟩)))
      · exact Or.inl (Or.inr (Or.inr (h1 ▸ hj)))
      · exact Or.inr (Or.inl (Or.inl (Or.inl ⟨h1, h2, h3 ▸ hj⟩)))
      · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨h1, h2 ▸ hj⟩)))
      · exact Or.inr (Or.inl (Or.inr ⟨h1, h2, h3 ▸ hj⟩))
      · exact Or.inr (Or.inr ⟨h1, h2 ▸ hj⟩)
  · rintro ((hc0 | (((⟨h1, h2, h3⟩ | ⟨h1, h2⟩) | ⟨h1, h2, h3⟩) | h1)) | hfalse)
    · exact Or.inl hc0
    · exact Or.inr ⟨⟨i.val - 1, by omega⟩, h3, (tileAdj_iff_shifts .S _ i).mpr (Or.inl ⟨h1, h2, rfl⟩)⟩
    · exact Or.inr ⟨⟨i.val + 1, hc_lt _ h2⟩, h2, (tileAdj_iff_shifts .S _ i).mpr (Or.inr (Or.inl ⟨h1, rfl⟩))⟩
    · exact Or.inr ⟨⟨i.val - 4, by omega⟩, h3, (tileAdj_iff_shifts .S _ i).mpr (Or.inr (Or.inr (Or.inl ⟨h1, h2, rfl⟩)))⟩
    · exact Or.inr ⟨⟨i.val + 4, hc_lt _ h1⟩, h1, (tileAdj_iff_shifts .S _ i).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩
    · exact False.elim hfalse
  · rintro (hc0 | ⟨j, hj, hadj⟩)
    · exact Or.inl (Or.inl hc0)
    · rcases (tileAdj_iff_shifts .S j i).mp hadj with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | h1 | hfalse
      · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl ⟨h1, h2, h3 ▸ hj⟩))))
      · exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inr ⟨h1, h2 ▸ hj⟩))))
      · exact Or.inl (Or.inr (Or.inl (Or.inr ⟨h1, h2, h3 ▸ hj⟩)))
      · exact Or.inl (Or.inr (Or.inr (h1 ▸ hj)))
      · exact False.elim hfalse

private theorem stepTile_lt (kind : TileKind) (m : Fin 65536) (c : ℕ) :
    stepTile kind m.val c < 65536 := by
  unfold stepTile
  exact lt_of_le_of_lt Nat.and_le_right m.isLt

/-- Every bit set in `floodTile fuel kind m c` is reachable from some bit in `c` via `TilePath`. -/
private theorem floodTile_sound (fuel : ℕ) (kind : TileKind) (m : Fin 65536) (c : ℕ)
    (hc : c < 65536) (hsub : ∀ j : Fin 16, c.testBit j.val = true → bit16 m j = true)
    (j : Fin 16) (hj : (floodTile fuel kind m.val c).testBit j.val = true) :
    ∃ i : Fin 16, c.testBit i.val = true ∧ TilePath kind m i j := by
  induction fuel generalizing c with
  | zero => exact ⟨j, hj, .refl (hsub j hj)⟩
  | succ f ih =>
    dsimp only [floodTile] at hj
    split_ifs at hj with heq
    · exact ⟨j, hj, .refl (hsub j hj)⟩
    · have hc' : stepTile kind m.val c < 65536 := stepTile_lt kind m c
      have hsub' : ∀ k : Fin 16, (stepTile kind m.val c).testBit k.val = true → bit16 m k = true :=
        fun k hk ↦ ((testBit_stepTile kind m c hc k).mp hk).1
      obtain ⟨k, hk, hpath⟩ := ih (stepTile kind m.val c) hc' hsub' hj
      obtain ⟨hmk, hkc | ⟨i, hi, hadj⟩⟩ := (testBit_stepTile kind m c hc k).mp hk
      · exact ⟨k, hkc, hpath⟩
      · refine ⟨i, hi, ?_⟩
        -- Prepend step `i → k` to `TilePath kind m k j`
        have htrans : ∀ a b d, TilePath kind m a b → TilePath kind m b d → TilePath kind m a d := by
          intro a b d h1 h2; induction h2 with
          | refl _ => exact h1
          | step _ he ho ih2 => exact .step ih2 he ho
        exact htrans i k j (.step (.refl (hsub i hi)) hadj hmk) hpath

/-- `c` is a bitwise subset of `stepTile kind m c` whenever `c ⊆ m`. -/
private theorem testBit_le_stepTile (kind : TileKind) (m : Fin 65536) (c : ℕ) (hc : c < 65536)
    (hsub : ∀ j : Fin 16, c.testBit j.val = true → bit16 m j = true)
    (j : Fin 16) (hj : c.testBit j.val = true) :
    (stepTile kind m.val c).testBit j.val = true :=
  (testBit_stepTile kind m c hc j).mpr ⟨hsub j hj, Or.inl hj⟩

/-- `c` is a bitwise subset of `floodTile fuel kind m c` whenever `c ⊆ m`. -/
private theorem testBit_le_floodTile (fuel : ℕ) (kind : TileKind) (m : Fin 65536) (c : ℕ)
    (hc : c < 65536) (hsub : ∀ j : Fin 16, c.testBit j.val = true → bit16 m j = true)
    (j : Fin 16) (hj : c.testBit j.val = true) :
    (floodTile fuel kind m.val c).testBit j.val = true := by
  induction fuel generalizing c with
  | zero => exact hj
  | succ f ih =>
    dsimp only [floodTile]
    split_ifs with heq
    · exact hj
    · exact ih (stepTile kind m.val c) (stepTile_lt kind m c)
        (fun k hk ↦ ((testBit_stepTile kind m c hc k).mp hk).1)
        (testBit_le_stepTile kind m c hc hsub j hj)

/-- Number of set bits among `0..15` in `c`. -/
private def pop16Nat (c : ℕ) : ℕ :=
  ∑ i : Fin 16, (c.testBit i.val).toNat

private theorem pop16Nat_le (c : ℕ) : pop16Nat c ≤ 16 := by
  calc pop16Nat c = ∑ i : Fin 16, (c.testBit i.val).toNat := rfl
    _ ≤ ∑ _i : Fin 16, 1 := Finset.sum_le_sum fun i _ ↦ by cases c.testBit i.val <;> simp
    _ = 16 := by simp

private theorem pop16Nat_lt_of_ne (kind : TileKind) (m : Fin 65536) (c : ℕ) (hc : c < 65536)
    (hsub : ∀ j : Fin 16, c.testBit j.val = true → bit16 m j = true)
    (hne : stepTile kind m.val c ≠ c) :
    pop16Nat c < pop16Nat (stepTile kind m.val c) := by
  have hle : ∀ i : Fin 16, (c.testBit i.val).toNat ≤ ((stepTile kind m.val c).testBit i.val).toNat := by
    intro i
    cases h : c.testBit i.val
    · simp
    · simp [testBit_le_stepTile kind m c hc hsub i h]
  have hex : ∃ i : Fin 16, c.testBit i.val = false ∧ (stepTile kind m.val c).testBit i.val = true := by
    by_contra hall
    push Not at hall
    apply hne
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < 16
    · cases h1 : c.testBit k
      · exact Bool.eq_false_iff.mpr (hall ⟨k, hk⟩ h1)
      · exact testBit_le_stepTile kind m c hc hsub ⟨k, hk⟩ h1
    · have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (stepTile_lt kind m c) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 16 ≤ k)))
      have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 16 ≤ k)))
      rw [h1, h2]
  obtain ⟨i0, hi0_f, hi0_t⟩ := hex
  exact Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨i0, Finset.mem_univ _, by simp [hi0_f, hi0_t]⟩

/-- After `fuel ≥ 16 - pop16Nat c` steps, `floodTile` reaches a fixed point closed under `stepTile`. -/
private theorem floodTile_fixed (fuel : ℕ) (kind : TileKind) (m : Fin 65536) (c : ℕ)
    (hc : c < 65536) (hsub : ∀ j : Fin 16, c.testBit j.val = true → bit16 m j = true)
    (hfuel : 16 - pop16Nat c ≤ fuel) :
    stepTile kind m.val (floodTile fuel kind m.val c) = floodTile fuel kind m.val c := by
  induction fuel generalizing c with
  | zero =>
    have h16 : pop16Nat c = 16 := by have := pop16Nat_le c; omega
    by_contra hne
    have hlt := pop16Nat_lt_of_ne kind m c hc hsub hne
    have hle := pop16Nat_le (stepTile kind m.val c)
    omega
  | succ f ih =>
    dsimp only [floodTile]
    split_ifs with heq
    · exact beq_iff_eq.mp heq
    · have hne : stepTile kind m.val c ≠ c := fun h ↦ heq (beq_iff_eq.mpr h)
      have hlt := pop16Nat_lt_of_ne kind m c hc hsub hne
      exact ih (stepTile kind m.val c) (stepTile_lt kind m c)
        (fun k hk ↦ ((testBit_stepTile kind m c hc k).mp hk).1) (by omega)

/-- Exact characterization of `floodTile 16 kind m (1 <<< i)` for an open site `i`:
bit `j` is set iff `TilePath kind m i j`. -/
theorem testBit_floodTile_iff (kind : TileKind) (m : Fin 65536) (i : Fin 16)
    (hi : bit16 m i = true) (j : Fin 16) :
    (floodTile 16 kind m.val (1 <<< i.val)).testBit j.val = true ↔ TilePath kind m i j := by
  have hc : (1 <<< i.val) < 65536 := by
    rw [Nat.shiftLeft_eq, one_mul]
    exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) i.isLt) (by norm_num)
  have hbit1 : ∀ k : Fin 16, (1 <<< i.val).testBit k.val = (k == i) := by
    intro k
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    by_cases h : k = i
    · subst h; simp
    · have hne : i.val ≠ k.val := fun hv ↦ h (Fin.ext hv.symm)
      simp [hne, h]
  have hsub : ∀ k : Fin 16, (1 <<< i.val).testBit k.val = true → bit16 m k = true := by
    intro k hk; rw [hbit1] at hk; simp only [beq_iff_eq] at hk; subst hk; exact hi
  constructor
  · intro hj
    obtain ⟨i', hi', hp⟩ := floodTile_sound 16 kind m (1 <<< i.val) hc hsub j hj
    rw [hbit1] at hi'; simp only [beq_iff_eq] at hi'; subst hi'; exact hp
  · intro hp
    have hfix := floodTile_fixed 16 kind m (1 <<< i.val) hc hsub (by omega)
    have hlt : floodTile 16 kind m.val (1 <<< i.val) < 65536 := by
      have haux : ∀ f x, x < 65536 → floodTile f kind m.val x < 65536 := by
        intro f; induction f with
        | zero => intro x hx; exact hx
        | succ f ih =>
          intro x hx; dsimp only [floodTile]; split_ifs; exact hx; exact ih _ (stepTile_lt kind m x)
      exact haux 16 _ hc
    induction hp with
    | refl _ =>
      exact testBit_le_floodTile 16 kind m (1 <<< i.val) hc hsub i (by rw [hbit1]; simp)
    | @step a b _ he ho ih =>
      rw [← hfix]
      exact (testBit_stepTile kind m _ hlt b).mpr ⟨ho, Or.inr ⟨a, ih, he⟩⟩

private theorem testBit_bMask16 (i : Fin 16) : bMask16.testBit i.val = isBoundary16 i := by
  fin_cases i <;> decide

private theorem testBit_multiMask16 (kind : TileKind) (i : Fin 16) :
    (multiMask16 kind).testBit i.val = isMultiPort kind i := by
  cases kind <;> fin_cases i <;> decide

private theorem tileAdj_symm (kind : TileKind) (i j : Fin 16) :
    tileAdj kind i j = tileAdj kind j i := by
  cases kind <;> fin_cases i <;> fin_cases j <;> decide

private theorem tilePath_symm {kind m i j} (h : TilePath kind m i j) : TilePath kind m j i := by
  induction h with
  | refl ho => exact .refl ho
  | @step a b _ he ho ih =>
    have htrans : ∀ x y z, TilePath kind m x y → TilePath kind m y z → TilePath kind m x z := by
      intro x y z h1 h2; induction h2 with
      | refl _ => exact h1
      | step _ he' ho' ih2 => exact .step ih2 he' ho'
    exact htrans b a i (.step (.refl ho) (by rw [tileAdj_symm]; exact he) ih.left_open) ih

private theorem tilePath_trans {kind m i j k} (h1 : TilePath kind m i j) (h2 : TilePath kind m j k) :
    TilePath kind m i k := by
  induction h2 with
  | refl _ => exact h1
  | step _ he ho ih => exact .step ih he ho

/-- Every block `b ∈ partTile kind m` is the boundary restriction `comp &&& bMask16` of some
open boundary site's connected component, and every active open boundary site appears in some block. -/
private theorem partTileGo_spec (kind : TileKind) (m : Fin 65536) (visited : ℕ) (bits : List ℕ)
    (hbits : ∀ b ∈ bits, ∃ i : Fin 16, isBoundary16 i = true ∧ b = 1 <<< i.val) :
    (∀ b ∈ partTileGo kind m.val (m.val &&& bMask16) (multiMask16 kind) visited bits,
      ∃ r : Fin 16, isBoundary16 r = true ∧ bit16 m r = true ∧
        b = (floodTile 16 kind m.val (1 <<< r.val)) &&& bMask16) ∧
    (∀ i : Fin 16, (1 <<< i.val) ∈ bits → isBoundary16 i = true → bit16 m i = true →
      visited.testBit i.val = false →
      (isMultiPort kind i = true ∨ ∃ j : Fin 16, isBoundary16 j = true ∧ j ≠ i ∧ TilePath kind m i j) →
      ∃ b ∈ partTileGo kind m.val (m.val &&& bMask16) (multiMask16 kind) visited bits,
        b.testBit i.val = true) := by
  induction bits generalizing visited with
  | nil => simp [partTileGo]
  | cons bit rest ih =>
    obtain ⟨r, hr_bdy, rfl⟩ := hbits bit (by simp)
    have hrest : ∀ b ∈ rest, ∃ i : Fin 16, isBoundary16 i = true ∧ b = 1 <<< i.val :=
      fun b hb ↦ hbits b (by simp [hb])
    have hbit_and : ((m.val &&& bMask16) &&& (1 <<< r.val) == 0) = !bit16 m r := by
      have htb : (((m.val &&& bMask16) &&& (1 <<< r.val)).testBit r.val) = bit16 m r := by
        rw [Nat.testBit_and, Nat.testBit_and, testBit_bMask16, hr_bdy, Bool.and_true,
            Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_self, Bool.and_true, bit16_eq_testBit]
      cases hm : bit16 m r
      · simp only [Bool.not_false, beq_iff_eq]
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.zero_testBit, Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
        by_cases hk : r.val = k
        · subst hk; rw [Nat.testBit_and, ← bit16_eq_testBit, hm]; simp
        · simp [hk]
      · simp only [Bool.not_true, beq_eq_false_iff_ne]
        intro h0; rw [h0, Nat.zero_testBit] at htb; exact absurd (htb.trans hm) Bool.false_ne_true
    have hvis_and : ((visited &&& (1 <<< r.val)) != 0) = visited.testBit r.val := by
      cases hv : visited.testBit r.val
      · simp only [bne_eq_false_iff_eq]
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.zero_testBit, Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
        by_cases hk : r.val = k
        · subst hk; simp [hv]
        · simp [hk]
      · simp only [bne_iff_ne, ne_eq]
        intro h0
        have := congrArg (fun x ↦ x.testBit r.val) h0
        rw [Nat.zero_testBit, Nat.testBit_and, Nat.shiftLeft_eq, one_mul,
            Nat.testBit_two_pow_self, hv] at this
        exact Bool.false_ne_true.symm this
    by_cases hskip : (((m.val &&& bMask16) &&& (1 <<< r.val) == 0) || ((visited &&& (1 <<< r.val)) != 0)) = true
    · have hgo_eq : partTileGo kind m.val (m.val &&& bMask16) (multiMask16 kind) visited ((1 <<< r.val) :: rest) =
          partTileGo kind m.val (m.val &&& bMask16) (multiMask16 kind) visited rest := by
        simp [partTileGo, hskip]
      rw [hgo_eq]
      obtain ⟨ih1, ih2⟩ := ih visited hrest
      refine ⟨ih1, fun i hi hi_bdy hi_open hi_vis hi_act ↦ ?_⟩
      simp only [List.mem_cons] at hi
      rcases hi with hEq | hmem
      · have hir : i = r := by
          have := congrArg (fun x ↦ x.testBit i.val) hEq
          rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul,
              Nat.testBit_two_pow_self, Nat.testBit_two_pow] at this
          have hEq_val : r.val = i.val := (by simpa using this)
          exact Fin.ext hEq_val.symm
        subst hir
        rw [hbit_and, hvis_and, hi_open, hi_vis] at hskip; simp at hskip
      · exact ih2 i hmem hi_bdy hi_open hi_vis hi_act
    · by_cases hdrop : (((floodTile 16 kind m.val (1 <<< r.val) &&& bMask16) &&& multiMask16 kind == 0) &&
          ((floodTile 16 kind m.val (1 <<< r.val) &&& bMask16) &&& ((floodTile 16 kind m.val (1 <<< r.val) &&& bMask16) - 1) == 0)) = true
      · have hgo_eq : partTileGo kind m.val (m.val &&& bMask16) (multiMask16 kind) visited ((1 <<< r.val) :: rest) =
            partTileGo kind m.val (m.val &&& bMask16) (multiMask16 kind)
              (visited ||| (floodTile 16 kind m.val (1 <<< r.val) &&& bMask16)) rest := by
          simp [partTileGo, hskip, hdrop]
        rw [hgo_eq]
        -- `r` is open and unvisited, and dropped because `bcomp &&& mm == 0` and `bcomp` is a single bit!
        have hr_open : bit16 m r = true := by
          rw [hbit_and, hvis_and] at hskip
          cases h : bit16 m r <;> simp_all
        let bcomp := floodTile 16 kind m.val (1 <<< r.val) &&& bMask16
        have hbcomp_r : bcomp.testBit r.val = true := by
          simp only [bcomp, Nat.testBit_and, testBit_bMask16, hr_bdy, Bool.and_true]
          exact (testBit_floodTile_iff kind m r hr_open r).mpr (.refl hr_open)
        -- Since `bcomp &&& (bcomp - 1) == 0`, `bcomp` has ONLY bit `r` set!
        have hbcomp_only : ∀ j : Fin 16, bcomp.testBit j.val = true → j = r := by
          intro j hj
          have hpow : bcomp &&& (bcomp - 1) = 0 := by
            simp only [Bool.and_eq_true, beq_iff_eq] at hdrop; exact hdrop.2
          have hpos : 0 < bcomp := by
            by_contra h0; have : bcomp = 0 := by omega
            rw [this, Nat.zero_testBit] at hbcomp_r; cases hbcomp_r
          -- If `bcomp` had two distinct bits `j ≠ r`, then `bcomp > 2 ^ (min j r)` and `bcomp` is not a power of 2.
          by_contra hne

          -- If bit `a < b` are both set in `bcomp`, then bit `b` is still set in `bcomp - 1`!
          have htwo : ∀ a b : ℕ, a < b → bcomp.testBit a = true → bcomp.testBit b = true → False := by
            intro a b hab ha hb
            have hdiv : (bcomp - 1) / 2 ^ b = bcomp / 2 ^ b := by
              have hrem : 1 ≤ bcomp % 2 ^ b := by
                have hmod_tb : (bcomp % 2 ^ b).testBit a = true := by
                  rw [Nat.testBit_mod_two_pow]; simp [hab, ha]
                by_contra h0; have : bcomp % 2 ^ b = 0 := by omega
                rw [this, Nat.zero_testBit] at hmod_tb; cases hmod_tb
              have hda := Nat.div_add_mod bcomp (2 ^ b)
              have hlt_m : bcomp % 2 ^ b - 1 < 2 ^ b := by have := Nat.mod_lt bcomp (by positivity : 0 < 2 ^ b); omega
              have heq : bcomp - 1 = 2 ^ b * (bcomp / 2 ^ b) + (bcomp % 2 ^ b - 1) := by omega
              conv_lhs => rw [heq]
              rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hlt_m, add_zero]
            have htb1 : (bcomp - 1).testBit b = true := by
              rw [Nat.testBit_eq_decide_div_mod_eq, hdiv, ← Nat.testBit_eq_decide_div_mod_eq]; exact hb
            have h0 := congrArg (fun x ↦ x.testBit b) hpow
            rw [Nat.zero_testBit, Nat.testBit_and, hb, htb1] at h0
            exact Bool.false_ne_true.symm h0
          rcases lt_or_gt_of_ne (fun hv ↦ hne (Fin.ext hv)) with hlt | hgt
          · exact htwo j.val r.val hlt hj hbcomp_r
          · exact htwo r.val j.val hgt hbcomp_r hj
        have hnot_multi : isMultiPort kind r = false := by
          have hmm : bcomp &&& multiMask16 kind = 0 := by
            simp only [Bool.and_eq_true, beq_iff_eq] at hdrop; exact hdrop.1
          have h0 := congrArg (fun x ↦ x.testBit r.val) hmm
          rw [Nat.zero_testBit, Nat.testBit_and, hbcomp_r, testBit_multiMask16] at h0
          simpa using h0
        obtain ⟨ih1, ih2⟩ := ih (visited ||| bcomp) hrest
        refine ⟨ih1, fun i hi hi_bdy hi_open hi_vis hi_act ↦ ?_⟩
        have hi_ne_r : i ≠ r := by
          intro hir; subst hir
          rcases hi_act with hm | ⟨j, hj_bdy, hj_ne, hp⟩
          · rw [hnot_multi] at hm; cases hm
          · have hj_tb : bcomp.testBit j.val = true := by
              simp only [bcomp, Nat.testBit_and, testBit_bMask16, hj_bdy, Bool.and_true]
              exact (testBit_floodTile_iff kind m i hr_open j).mpr hp
            exact hj_ne (hbcomp_only j hj_tb)
        have hi_mem : (1 <<< i.val) ∈ rest := by
          simp only [List.mem_cons] at hi
          rcases hi with hEq | hmem
          · exfalso; apply hi_ne_r
            have := congrArg (fun x ↦ x.testBit i.val) hEq
            rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul,
                Nat.testBit_two_pow_self, Nat.testBit_two_pow] at this
            have hEq_val : r.val = i.val := by simpa using this
            exact Fin.ext hEq_val.symm
          · exact hmem
        have hi_vis' : (visited ||| bcomp).testBit i.val = false := by
          rw [Nat.testBit_or, hi_vis, Bool.false_or]
          cases h : bcomp.testBit i.val
          · rfl
          · exact absurd (hbcomp_only i h) hi_ne_r
        exact ih2 i hi_mem hi_bdy hi_open hi_vis' hi_act
      · have hgo_eq : partTileGo kind m.val (m.val &&& bMask16) (multiMask16 kind) visited ((1 <<< r.val) :: rest) =
            (floodTile 16 kind m.val (1 <<< r.val) &&& bMask16) ::
            partTileGo kind m.val (m.val &&& bMask16) (multiMask16 kind)
              (visited ||| (floodTile 16 kind m.val (1 <<< r.val) &&& bMask16)) rest := by
          simp [partTileGo, hskip, hdrop]
        rw [hgo_eq]
        -- `r` is open, unvisited, and kept as a block `bcomp`!
        have hr_open : bit16 m r = true := by
          rw [hbit_and, hvis_and] at hskip
          cases h : bit16 m r <;> simp_all
        let bcomp := floodTile 16 kind m.val (1 <<< r.val) &&& bMask16
        obtain ⟨ih1, ih2⟩ := ih (visited ||| bcomp) hrest
        constructor
        · intro b hb
          simp only [List.mem_cons] at hb
          rcases hb with rfl | hb'
          · exact ⟨r, hr_bdy, hr_open, rfl⟩
          · exact ih1 b hb'
        · intro i hi hi_bdy hi_open hi_vis hi_act
          by_cases hbi : bcomp.testBit i.val = true
          · exact ⟨bcomp, List.mem_cons_self, hbi⟩
          · have hbi_f : bcomp.testBit i.val = false := Bool.eq_false_iff.mpr hbi
            have hi_ne_r : i ≠ r := by
              intro hir; subst hir
              have : bcomp.testBit i.val = true := by
                simp only [bcomp, Nat.testBit_and, testBit_bMask16, hr_bdy, Bool.and_true]
                exact (testBit_floodTile_iff kind m i hr_open i).mpr (.refl hr_open)
              exact hbi this
            have hi_mem : (1 <<< i.val) ∈ rest := by
              simp only [List.mem_cons] at hi
              rcases hi with hEq | hmem
              · exfalso; apply hi_ne_r
                have := congrArg (fun x ↦ x.testBit i.val) hEq
                rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul,
                    Nat.testBit_two_pow_self, Nat.testBit_two_pow] at this
                have hEq_val : r.val = i.val := by simpa using this
                exact Fin.ext hEq_val.symm
              · exact hmem
            obtain ⟨b, hb, hbt⟩ := ih2 i hi_mem hi_bdy hi_open (by rw [Nat.testBit_or, hi_vis, hbi_f]; rfl) hi_act
            exact ⟨b, List.mem_cons_of_mem _ hb, hbt⟩

private theorem bBits16_spec :
    (∀ b ∈ bBits16, ∃ i : Fin 16, isBoundary16 i = true ∧ b = 1 <<< i.val) ∧
    (∀ i : Fin 16, isBoundary16 i = true → (1 <<< i.val) ∈ bBits16) := by
  constructor
  · intro b hb
    simp only [bBits16, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by decide, rfl⟩
    · exact ⟨1, by decide, rfl⟩
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨3, by decide, rfl⟩
    · exact ⟨4, by decide, rfl⟩
    · exact ⟨7, by decide, rfl⟩
    · exact ⟨8, by decide, rfl⟩
    · exact ⟨11, by decide, rfl⟩
    · exact ⟨12, by decide, rfl⟩
    · exact ⟨13, by decide, rfl⟩
    · exact ⟨14, by decide, rfl⟩
    · exact ⟨15, by decide, rfl⟩
  · intro i hi; fin_cases i <;> revert hi <;> decide

private theorem blockLe_iff (b1 : ℕ) (p2 : List ℕ) :
    blockLe b1 p2 = true ↔ ∃ b2 ∈ p2, (b1 &&& b2) = b1 := by
  induction p2 with
  | nil => simp [blockLe]
  | cons b2 rest ih => simp [blockLe, ih]

theorem partLe_iff (p1 p2 : List ℕ) :
    partLe p1 p2 = true ↔ ∀ b1 ∈ p1, ∃ b2 ∈ p2, (b1 &&& b2) = b1 := by
  induction p1 with
  | nil => simp [partLe]
  | cons b1 rest ih => simp [partLe, blockLe_iff, ih]

theorem partLe_trans {p1 p2 p3 : List ℕ} (h12 : partLe p1 p2 = true) (h23 : partLe p2 p3 = true) :
    partLe p1 p3 = true := by
  rw [partLe_iff] at h12 h23 ⊢
  intro b1 hb1
  obtain ⟨b2, hb2, h1⟩ := h12 b1 hb1
  obtain ⟨b3, hb3, h2⟩ := h23 b2 hb2
  refine ⟨b3, hb3, ?_⟩
  apply Nat.eq_of_testBit_eq; intro k
  have e1 := congrArg (fun x ↦ x.testBit k) h1
  have e2 := congrArg (fun x ↦ x.testBit k) h2
  simp only [Nat.testBit_and] at e1 e2 ⊢
  cases h : b1.testBit k <;> simp_all

theorem tauMask_lt (n : ℕ) (_hn : n < 65536) : tauMask n < 65536 := by
  unfold tauMask
  have h1 : n &&& 0x8421 < 65536 := lt_of_le_of_lt Nat.and_le_right (by norm_num)
  have h2 : (n &&& 0x0002) <<< 3 < 65536 := by
    have : n &&& 0x0002 ≤ 2 := Nat.and_le_right; rw [Nat.shiftLeft_eq]; norm_num at *; omega
  have h3 : (n &&& 0x0004) <<< 6 < 65536 := by
    have : n &&& 0x0004 ≤ 4 := Nat.and_le_right; rw [Nat.shiftLeft_eq]; norm_num at *; omega
  have h4 : (n &&& 0x0008) <<< 9 < 65536 := by
    have : n &&& 0x0008 ≤ 8 := Nat.and_le_right; rw [Nat.shiftLeft_eq]; norm_num at *; omega
  have h5 : (n &&& 0x0040) <<< 3 < 65536 := by
    have : n &&& 0x0040 ≤ 64 := Nat.and_le_right; rw [Nat.shiftLeft_eq]; norm_num at *; omega
  have h6 : (n &&& 0x0080) <<< 6 < 65536 := by
    have : n &&& 0x0080 ≤ 128 := Nat.and_le_right; rw [Nat.shiftLeft_eq]; norm_num at *; omega
  have h7 : (n &&& 0x0800) <<< 3 < 65536 := by
    have : n &&& 0x0800 ≤ 2048 := Nat.and_le_right; rw [Nat.shiftLeft_eq]; norm_num at *; omega
  have h8 : (n &&& 0x0010) >>> 3 < 65536 := by
    have : n &&& 0x0010 ≤ 16 := Nat.and_le_right; rw [Nat.shiftRight_eq_div_pow]; norm_num at *; omega
  have h9 : (n &&& 0x0100) >>> 6 < 65536 := by
    have : n &&& 0x0100 ≤ 256 := Nat.and_le_right; rw [Nat.shiftRight_eq_div_pow]; norm_num at *; omega
  have h10 : (n &&& 0x1000) >>> 9 < 65536 := by
    have : n &&& 0x1000 ≤ 4096 := Nat.and_le_right; rw [Nat.shiftRight_eq_div_pow]; norm_num at *; omega
  have h11 : (n &&& 0x0200) >>> 3 < 65536 := by
    have : n &&& 0x0200 ≤ 512 := Nat.and_le_right; rw [Nat.shiftRight_eq_div_pow]; norm_num at *; omega
  have h12 : (n &&& 0x2000) >>> 6 < 65536 := by
    have : n &&& 0x2000 ≤ 8192 := Nat.and_le_right; rw [Nat.shiftRight_eq_div_pow]; norm_num at *; omega
  have h13 : (n &&& 0x4000) >>> 3 < 65536 := by
    have : n &&& 0x4000 ≤ 16384 := Nat.and_le_right; rw [Nat.shiftRight_eq_div_pow]; norm_num at *; omega
  have hor : ∀ a b, a < 65536 → b < 65536 → (a ||| b) < 65536 := fun a b ha hb ↦
    Nat.or_lt_two_pow (n := 16) ha hb
  exact hor _ _ (hor _ _ (hor _ _ (hor _ _ h1 (hor _ _ (hor _ _ h2 h3) h4))
    (hor _ _ (hor _ _ h5 h6) h7)) (hor _ _ (hor _ _ h8 h9) h10)) (hor _ _ (hor _ _ h11 h12) h13)

theorem tauMask_invol {n : ℕ} (hn : n < 65536) : tauMask (tauMask n) = n := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 16
  · have h1 := testBit_tauMask (tauMask n) ⟨k, hk⟩
    have h2 := testBit_tauMask n (tauIdx ⟨k, hk⟩)
    rw [tauIdx_invol] at h2
    exact h1.trans h2
  · have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le (tauMask_lt _ (tauMask_lt n hn)) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 16 ≤ k)))
    have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 16 ≤ k)))
    rw [h1, h2]

theorem tauPart_invol {p : List ℕ} (hp : ∀ b ∈ p, b < 65536) : tauPart (tauPart p) = p := by
  induction p with
  | nil => rfl
  | cons b rest ih =>
    change tauMask (tauMask b) :: tauPart (tauPart rest) = b :: rest
    rw [tauMask_invol (hp b (by simp)), ih (fun x hx ↦ hp x (by simp [hx]))]

theorem partLe_tauPart {p1 p2 : List ℕ}
    (h1 : ∀ b ∈ p1, b < 65536) (_h2 : ∀ b ∈ p2, b < 65536)
    (hle : partLe p1 p2 = true) :
    partLe (tauPart p1) (tauPart p2) = true := by
  rw [partLe_iff] at hle ⊢
  intro b1' hb1'
  simp only [tauPart, List.mem_map] at hb1'
  obtain ⟨b1, hb1, rfl⟩ := hb1'
  obtain ⟨b2, hb2, hand⟩ := hle b1 hb1
  refine ⟨tauMask b2, List.mem_map_of_mem hb2, ?_⟩
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 16
  · rw [Nat.testBit_and, testBit_tauMask b1 ⟨k, hk⟩, testBit_tauMask b2 ⟨k, hk⟩]
    have e := congrArg (fun x ↦ x.testBit (tauIdx ⟨k, hk⟩).val) hand
    simpa [Nat.testBit_and] using e
  · have ha := Nat.testBit_lt_two_pow (lt_of_lt_of_le (tauMask_lt b1 (h1 b1 hb1)) (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 16 ≤ k)))
    rw [Nat.testBit_and, ha]; simp

private theorem tileAdj_tauIdx (kind : TileKind) (i j : Fin 16) :
    tileAdj kind (tauIdx i) (tauIdx j) = tileAdj kind i j := by
  cases kind <;> fin_cases i <;> fin_cases j <;> decide

private theorem isBoundary16_tauIdx (i : Fin 16) : isBoundary16 (tauIdx i) = isBoundary16 i := by
  fin_cases i <;> decide

private theorem isMultiPort_tauIdx (kind : TileKind) (i : Fin 16) :
    isMultiPort kind (tauIdx i) = isMultiPort kind i := by
  cases kind <;> fin_cases i <;> decide

private theorem tilePath_tauFin {kind m i j} (h : TilePath kind m i j) :
    TilePath kind (tauFin m) (tauIdx i) (tauIdx j) := by
  induction h with
  | refl ho => exact .refl (by rw [bit16_tauFin, tauIdx_invol]; exact ho)
  | @step a b _ he ho ih =>
    exact .step ih (by rw [tileAdj_tauIdx]; exact he) (by rw [bit16_tauFin, tauIdx_invol]; exact ho)

theorem partTile_lt (kind : TileKind) (m : Fin 65536) (b : ℕ) (hb : b ∈ partTile kind m.val) :
    b < 65536 := by
  obtain ⟨r, _, _, rfl⟩ := (partTileGo_spec kind m 0 bBits16 bBits16_spec.1).1 b hb
  exact lt_of_le_of_lt Nat.and_le_right (by decide : bMask16 < 65536)

private theorem partLe_partTile_tauFin (kind : TileKind) (m : Fin 65536) :
    partLe (partTile kind (tauFin m).val) (tauPart (partTile kind m.val)) = true := by
    rw [partLe_iff]
    intro b hb
    obtain ⟨r, hr_bdy, hr_open, rfl⟩ := (partTileGo_spec kind (tauFin m) 0 bBits16 bBits16_spec.1).1 b hb
    -- Check if `r` is active in `tauFin m`: since `b` was kept in `partTile`, `b` is active!
    -- Even better: `tauIdx r` is open in `m`. Check if `tauIdx r` is multi-port or has another boundary site in `b`.
    let r' := tauIdx r
    have hr'_bdy : isBoundary16 r' = true := by rw [isBoundary16_tauIdx]; exact hr_bdy
    have hr'_open : bit16 m r' = true := by rw [← bit16_tauFin]; exact hr_open
    -- Wait: is `r'` active in `m`? Let's show `b` is active because `partTileGo` only emits active blocks!
    -- Even simpler: prove directly from `partTileGo` that `b` has either a multi-port bit or ≥2 bits!
    have hb_act : (isMultiPort kind r = true ∨ ∃ j : Fin 16, isBoundary16 j = true ∧ j ≠ r ∧ TilePath kind (tauFin m) r j) := by
      -- We know `b ∈ partTile kind (tauFin m).val`! Every block in `partTileGo` satisfies `¬((b &&& mm == 0) && (b &&& (b - 1) == 0))`.
      have hne_drop : ∀ vis bits, ∀ x ∈ partTileGo kind (tauFin m).val ((tauFin m).val &&& bMask16) (multiMask16 kind) vis bits,
          ¬(((x &&& multiMask16 kind) == 0) && ((x &&& (x - 1)) == 0) = true) := by
        intro vis bits; induction bits generalizing vis with
        | nil => simp [partTileGo]
        | cons bit rest ih =>
          dsimp only [partTileGo]
          split_ifs with h1 h2
          · exact ih vis
          · exact ih _
          · intro x hx; simp only [List.mem_cons] at hx
            rcases hx with rfl | hx'
            · exact h2
            · exact ih _ x hx'
      have hnd := hne_drop 0 bBits16 _ hb
      by_cases hm : isMultiPort kind r = true
      · exact Or.inl hm
      · right
        have htb_r : (floodTile 16 kind (tauFin m).val (1 <<< r.val) &&& bMask16).testBit r.val = true := by
          rw [Nat.testBit_and, testBit_bMask16, hr_bdy, Bool.and_true]
          exact (testBit_floodTile_iff kind (tauFin m) r hr_open r).mpr (.refl hr_open)
        -- If no `j ≠ r` had testBit true, then `b = 1 <<< r.val`, contradicting `hnd`!
        by_contra hno; push Not at hno
        have hbeq : (floodTile 16 kind (tauFin m).val (1 <<< r.val) &&& bMask16) = 1 <<< r.val := by
          apply Nat.eq_of_testBit_eq; intro k
          by_cases hk : k < 16
          · rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
            by_cases hkr : r.val = k
            · subst hkr; simp only [decide_true]; simpa [Nat.shiftLeft_eq] using htb_r
            · simp only [hkr, decide_false]
              rw [Nat.testBit_and, testBit_bMask16 ⟨k, hk⟩]
              cases hbdy : isBoundary16 ⟨k, hk⟩
              · simp
              · simp only [Bool.and_true]
                cases hp : (floodTile 16 kind (tauFin m).val (1 <<< r.val)).testBit k
                · simpa [Nat.shiftLeft_eq] using hp
                · exfalso
                  exact hno ⟨k, hk⟩ hbdy (fun h ↦ hkr (congrArg Fin.val h).symm)
                    ((testBit_floodTile_iff kind (tauFin m) r hr_open ⟨k, hk⟩).mp hp)
          · have h1_lt : (floodTile 16 kind (tauFin m).val (1 <<< r.val) &&& bMask16) < 2 ^ 16 := lt_of_le_of_lt Nat.and_le_right (by decide : bMask16 < 2 ^ 16)
            have h1 := Nat.testBit_lt_two_pow (lt_of_lt_of_le h1_lt (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 16 ≤ k)))
            have h2_lt : (1 <<< r.val) < 65536 := by rw [Nat.shiftLeft_eq, one_mul]; exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega : 1 < 2) r.isLt) (by norm_num)
            have h2 := Nat.testBit_lt_two_pow (lt_of_lt_of_le h2_lt (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 16 ≤ k)))
            rw [h1, h2]
        rw [hbeq] at hnd
        have h1 : (1 <<< r.val) &&& multiMask16 kind = 0 := by
          apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.zero_testBit, Nat.testBit_and, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
          by_cases hkr : r.val = k
          · subst hkr; rw [testBit_multiMask16]; simp [hm]
          · simp [hkr]
        have h2 : (1 <<< r.val) &&& ((1 <<< r.val) - 1) = 0 := by
          fin_cases r <;> decide
        exact hnd (by simp [h1, h2])
    have hr'_act : isMultiPort kind r' = true ∨ ∃ j' : Fin 16, isBoundary16 j' = true ∧ j' ≠ r' ∧ TilePath kind m r' j' := by
      rcases hb_act with hm | ⟨j, hj_bdy, hj_ne, hp⟩
      · exact Or.inl (by rw [isMultiPort_tauIdx]; exact hm)
      · refine Or.inr ⟨tauIdx j, by rw [isBoundary16_tauIdx]; exact hj_bdy,
          fun h ↦ hj_ne (by simpa [r', tauIdx_invol] using congrArg tauIdx h), ?_⟩
        simpa [tauFin_invol] using tilePath_tauFin hp
    obtain ⟨b2, hb2, hb2_r'⟩ := (partTileGo_spec kind m 0 bBits16 bBits16_spec.1).2 r'
      (bBits16_spec.2 r' hr'_bdy) hr'_bdy hr'_open (Nat.zero_testBit _) hr'_act
    obtain ⟨r2, hr2_bdy, hr2_open, rfl⟩ := (partTileGo_spec kind m 0 bBits16 bBits16_spec.1).1 b2 hb2
    refine ⟨tauMask (floodTile 16 kind m.val (1 <<< r2.val) &&& bMask16),
      List.mem_map_of_mem hb2, ?_⟩
    have hr2_to_r' : TilePath kind m r2 r' :=
      (testBit_floodTile_iff kind m r2 hr2_open r').mp (by simp only [Nat.testBit_and, Bool.and_eq_true] at hb2_r'; exact hb2_r'.1)
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 16
    · rw [Nat.testBit_and, testBit_tauMask _ ⟨k, hk⟩]
      cases hL : (floodTile 16 kind (tauFin m).val (1 <<< r.val) &&& bMask16).testBit k
      · simp
      · simp only [Bool.true_and]
        rw [Nat.testBit_and, Bool.and_eq_true, testBit_bMask16 ⟨k, hk⟩] at hL
        have hp1 : TilePath kind (tauFin m) r ⟨k, hk⟩ :=
          (testBit_floodTile_iff kind (tauFin m) r hr_open ⟨k, hk⟩).mp hL.1
        have hp2 : TilePath kind m r' (tauIdx ⟨k, hk⟩) := by
          simpa [tauFin_invol] using tilePath_tauFin hp1
        rw [Nat.testBit_and, testBit_bMask16, isBoundary16_tauIdx, hL.2, Bool.and_true]
        exact (testBit_floodTile_iff kind m r2 hr2_open (tauIdx ⟨k, hk⟩)).mpr (tilePath_trans hr2_to_r' hp2)
    · have hlt0 : (floodTile 16 kind (tauFin m).val (1 <<< r.val) &&& bMask16) < 2 ^ 16 := lt_of_le_of_lt Nat.and_le_right (by decide : bMask16 < 2 ^ 16)
      have hlt := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt0 (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 16 ≤ k)))
      rw [Nat.testBit_and, hlt]; simp
/-- Transpose equivariance of `partTile`: `partTile kind (tauFin m)` is partition-equivalent to
`tauPart (partTile kind m)`. -/
theorem partEq_partTile_tauFin (kind : TileKind) (m : Fin 65536) :
    partEq (partTile kind (tauFin m).val) (tauPart (partTile kind m.val)) = true := by
  have h1 := partLe_partTile_tauFin kind m
  have h1' : partLe (partTile kind m.val) (tauPart (partTile kind (tauFin m).val)) = true := by
    simpa [tauFin_invol] using partLe_partTile_tauFin kind (tauFin m)
  have h2 : partLe (tauPart (partTile kind m.val)) (partTile kind (tauFin m).val) = true := by
    have hlt_tau : ∀ b ∈ tauPart (partTile kind (tauFin m).val), b < 65536 := by
      intro b hb; simp only [tauPart, List.mem_map] at hb
      obtain ⟨b0, hb0, rfl⟩ := hb; exact tauMask_lt b0 (partTile_lt kind (tauFin m) b0 hb0)
    have h := partLe_tauPart (partTile_lt kind m) hlt_tau h1'
    rwa [tauPart_invol (partTile_lt kind (tauFin m))] at h
  exact Bool.and_eq_true_iff.mpr ⟨h1, h2⟩

/-- **Main Soundness Theorem**: if `kS` and `kT` share the same multi-port sites and
`partLe (partTile kS m₁) (partTile kT m₂) = true`, then `dom4 kS kT m₁ m₂`. -/
theorem dom4_of_partLe {kS kT : TileKind}
    (hmp : ∀ i : Fin 16, isMultiPort kS i = isMultiPort kT i)
    {m₁ m₂ : Fin 65536} (hle : partLe (partTile kS m₁.val) (partTile kT m₂.val) = true) :
    dom4 kS kT m₁ m₂ := by
  rw [partLe_iff] at hle
  constructor
  · intro i hi_mp hi_open
    have hi_bdy : isBoundary16 i = true := by
      cases kS <;> fin_cases i <;> revert hi_mp <;> decide
    obtain ⟨b1, hb1, hb1_i⟩ := (partTileGo_spec kS m₁ 0 bBits16 bBits16_spec.1).2 i
      (bBits16_spec.2 i hi_bdy) hi_bdy hi_open (Nat.zero_testBit _) (Or.inl hi_mp)
    obtain ⟨b2, hb2, hand⟩ := hle b1 hb1
    have hb2_i : b2.testBit i.val = true := by
      have e := congrArg (fun x ↦ x.testBit i.val) hand
      rw [Nat.testBit_and, hb1_i] at e; simpa using e
    obtain ⟨r2, _, hr2_open, rfl⟩ := (partTileGo_spec kT m₂ 0 bBits16 bBits16_spec.1).1 b2 hb2
    rw [Nat.testBit_and, Bool.and_eq_true] at hb2_i
    exact ((testBit_floodTile_iff kT m₂ r2 hr2_open i).mp hb2_i.1).right_open
  · intro i j hi_bdy hj_bdy hne hp
    have hi_open : bit16 m₁ i = true := hp.left_open
    obtain ⟨b1, hb1, hb1_i⟩ := (partTileGo_spec kS m₁ 0 bBits16 bBits16_spec.1).2 i
      (bBits16_spec.2 i hi_bdy) hi_bdy hi_open (Nat.zero_testBit _) (Or.inr ⟨j, hj_bdy, hne.symm, hp⟩)
    obtain ⟨r1, _, hr1_open, rfl⟩ := (partTileGo_spec kS m₁ 0 bBits16 bBits16_spec.1).1 b1 hb1
    have hr1_i : TilePath kS m₁ r1 i :=
      (testBit_floodTile_iff kS m₁ r1 hr1_open i).mp (by rw [Nat.testBit_and, Bool.and_eq_true] at hb1_i; exact hb1_i.1)
    have hb1_j : (floodTile 16 kS m₁.val (1 <<< r1.val) &&& bMask16).testBit j.val = true := by
      rw [Nat.testBit_and, testBit_bMask16, hj_bdy, Bool.and_true]
      exact (testBit_floodTile_iff kS m₁ r1 hr1_open j).mpr (tilePath_trans hr1_i hp)
    obtain ⟨b2, hb2, hand⟩ := hle _ hb1
    have hb2_i : b2.testBit i.val = true := by
      have e := congrArg (fun x ↦ x.testBit i.val) hand
      rw [Nat.testBit_and, hb1_i] at e; simpa using e
    have hb2_j : b2.testBit j.val = true := by
      have e := congrArg (fun x ↦ x.testBit j.val) hand
      rw [Nat.testBit_and, hb1_j] at e; simpa using e
    obtain ⟨r2, _, hr2_open, rfl⟩ := (partTileGo_spec kT m₂ 0 bBits16 bBits16_spec.1).1 b2 hb2
    rw [Nat.testBit_and, Bool.and_eq_true] at hb2_i hb2_j
    have hr2_i : TilePath kT m₂ r2 i := (testBit_floodTile_iff kT m₂ r2 hr2_open i).mp hb2_i.1
    have hr2_j : TilePath kT m₂ r2 j := (testBit_floodTile_iff kT m₂ r2 hr2_open j).mp hb2_j.1
    exact tilePath_trans (tilePath_symm hr2_i) hr2_j

/-! ### Fast 8-ary trees (`Tree4K`, `Tree16K`, `PartTree`) for kernel reduction -/

inductive N8 (α : Type)
  | mk (a0 a1 a2 a3 a4 a5 a6 a7 : α)

inductive N4 (α : Type)
  | mk (a0 a1 a2 a3 : α)

def N8.get {α : Type} (t : N8 α) (i : ℕ) : α :=
  match t with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
    match i with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3
    | 4 => a4 | 5 => a5 | 6 => a6 | _ => a7

def N8.modify {α : Type} (t : N8 α) (i : ℕ) (f : α → α) : N8 α :=
  match t with
  | .mk a0 a1 a2 a3 a4 a5 a6 a7 =>
    match i with
    | 0 => .mk (f a0) a1 a2 a3 a4 a5 a6 a7
    | 1 => .mk a0 (f a1) a2 a3 a4 a5 a6 a7
    | 2 => .mk a0 a1 (f a2) a3 a4 a5 a6 a7
    | 3 => .mk a0 a1 a2 (f a3) a4 a5 a6 a7
    | 4 => .mk a0 a1 a2 a3 (f a4) a5 a6 a7
    | 5 => .mk a0 a1 a2 a3 a4 (f a5) a6 a7
    | 6 => .mk a0 a1 a2 a3 a4 a5 (f a6) a7
    | _ => .mk a0 a1 a2 a3 a4 a5 a6 (f a7)

def N8.all2 {α : Type} (p : α → α → Bool) : N8 α → N8 α → Bool
  | .mk a0 a1 a2 a3 a4 a5 a6 a7, .mk b0 b1 b2 b3 b4 b5 b6 b7 =>
    p a0 b0 && p a1 b1 && p a2 b2 && p a3 b3 &&
    p a4 b4 && p a5 b5 && p a6 b6 && p a7 b7

def N8.fill {α : Type} (v : α) : N8 α := .mk v v v v v v v v

def N4.get {α : Type} (t : N4 α) (i : ℕ) : α :=
  match t with
  | .mk a0 a1 a2 a3 => match i with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3

def N4.modify {α : Type} (t : N4 α) (i : ℕ) (f : α → α) : N4 α :=
  match t with
  | .mk a0 a1 a2 a3 =>
    match i with
    | 0 => .mk (f a0) a1 a2 a3
    | 1 => .mk a0 (f a1) a2 a3
    | 2 => .mk a0 a1 (f a2) a3
    | _ => .mk a0 a1 a2 (f a3)

def N4.all2 {α : Type} (p : α → α → Bool) : N4 α → N4 α → Bool
  | .mk a0 a1 a2 a3, .mk b0 b1 b2 b3 => p a0 b0 && p a1 b1 && p a2 b2 && p a3 b3

/-- Capacity-4096 8-ary tree of `Nat`s (used to store 65,536 packed 14-bit orbit indices: 16 per leaf). -/
abbrev Tree4K := N8 (N8 (N8 (N8 ℕ)))

def Tree4K.get (t : Tree4K) (i : ℕ) : ℕ :=
  N8.get (N8.get (N8.get (N8.get t (i >>> 9)) ((i >>> 6) &&& 7)) ((i >>> 3) &&& 7)) (i &&& 7)

/-- Lookup the 14-bit orbit index of mask `m ∈ 0..65535` from a packed `Tree4K`. -/
def orbLookup (tbl : Tree4K) (m : ℕ) : ℕ :=
  (tbl.get (m >>> 4) >>> ((m &&& 15) * 14)) &&& 0x3FFF

/-- Capacity-16384 tree of `Nat`s for O(1) orbit mass accumulation. -/
abbrev Tree16K := N4 (N8 (N8 (N8 (N8 ℕ))))

def Tree16K.zero : Tree16K :=
  let z1 := N8.fill (0 : ℕ)
  let z2 := N8.fill z1
  let z3 := N8.fill z2
  let z4 := N8.fill z3
  .mk z4 z4 z4 z4

def Tree16K.get (t : Tree16K) (i : ℕ) : ℕ :=
  N8.get (N8.get (N8.get (N8.get (N4.get t (i >>> 12)) ((i >>> 9) &&& 7)) ((i >>> 6) &&& 7)) ((i >>> 3) &&& 7)) (i &&& 7)

def Tree16K.addAt (t : Tree16K) (i v : ℕ) : Tree16K :=
  N4.modify t (i >>> 12) fun t1 ↦
    N8.modify t1 ((i >>> 9) &&& 7) fun t2 ↦
      N8.modify t2 ((i >>> 6) &&& 7) fun t3 ↦
        N8.modify t3 ((i >>> 3) &&& 7) fun t4 ↦
          N8.modify t4 (i &&& 7) (· + v)

def Tree16K.beq (t1 t2 : Tree16K) : Bool :=
  N4.all2 (N8.all2 (N8.all2 (N8.all2 (N8.all2 (· == ·))))) t1 t2

/-- Capacity-16384 tree of `List Nat`s for O(1) orbit representative lookup. -/
abbrev PartTree := N4 (N8 (N8 (N8 (N8 (List ℕ)))))

def PartTree.get (t : PartTree) (i : ℕ) : List ℕ :=
  N8.get (N8.get (N8.get (N8.get (N4.get t (i >>> 12)) ((i >>> 9) &&& 7)) ((i >>> 6) &&& 7)) ((i >>> 3) &&& 7)) (i &&& 7)

/-- Build a `Tree4K` from a list of 4096 `Nat`s (padding with 0). -/
def Tree4K.ofList (xs : List ℕ) : Tree4K :=
  let a := xs.toArray
  let g (idx : ℕ) : ℕ := a.getD idx 0
  let mk1 (base : ℕ) : N8 ℕ :=
    .mk (g base) (g (base + 1)) (g (base + 2)) (g (base + 3))
        (g (base + 4)) (g (base + 5)) (g (base + 6)) (g (base + 7))
  let mk2 (base : ℕ) : N8 (N8 ℕ) :=
    .mk (mk1 base) (mk1 (base + 8)) (mk1 (base + 16)) (mk1 (base + 24))
        (mk1 (base + 32)) (mk1 (base + 40)) (mk1 (base + 48)) (mk1 (base + 56))
  let mk3 (base : ℕ) : N8 (N8 (N8 ℕ)) :=
    .mk (mk2 base) (mk2 (base + 64)) (mk2 (base + 128)) (mk2 (base + 192))
        (mk2 (base + 256)) (mk2 (base + 320)) (mk2 (base + 384)) (mk2 (base + 448))
  .mk (mk3 0) (mk3 512) (mk3 1024) (mk3 1536) (mk3 2048) (mk3 2560) (mk3 3072) (mk3 3584)

/-- Build a `PartTree` from a list of partition representatives (padding with `[]`). -/
def PartTree.ofList (xs : List (List ℕ)) : PartTree :=
  let a := xs.toArray
  let g (idx : ℕ) : List ℕ := a.getD idx []
  let mk1 (base : ℕ) : N8 (List ℕ) :=
    .mk (g base) (g (base + 1)) (g (base + 2)) (g (base + 3))
        (g (base + 4)) (g (base + 5)) (g (base + 6)) (g (base + 7))
  let mk2 (base : ℕ) : N8 (N8 (List ℕ)) :=
    .mk (mk1 base) (mk1 (base + 8)) (mk1 (base + 16)) (mk1 (base + 24))
        (mk1 (base + 32)) (mk1 (base + 40)) (mk1 (base + 48)) (mk1 (base + 56))
  let mk3 (base : ℕ) : N8 (N8 (N8 (List ℕ))) :=
    .mk (mk2 base) (mk2 (base + 64)) (mk2 (base + 128)) (mk2 (base + 192))
        (mk2 (base + 256)) (mk2 (base + 320)) (mk2 (base + 384)) (mk2 (base + 448))
  let mk4 (base : ℕ) : N8 (N8 (N8 (N8 (List ℕ)))) :=
    .mk (mk3 base) (mk3 (base + 512)) (mk3 (base + 1024)) (mk3 (base + 1536))
        (mk3 (base + 2048)) (mk3 (base + 2560)) (mk3 (base + 3072)) (mk3 (base + 3584))
  .mk (mk4 0) (mk4 4096) (mk4 8192) (mk4 12288)

/-! ### `Tree16K` algebraic lemmas -/

private theorem N8_get_fill {α : Type} (v : α) (i : ℕ) : (N8.fill v).get i = v := by
  unfold N8.fill N8.get; rcases i with _ | _ | _ | _ | _ | _ | _ | _ <;> rfl

private theorem N8_get_modify {α : Type} (t : N8 α) (i j : ℕ) (hi : i < 8) (hj : j < 8) (f : α → α) :
    (t.modify i f).get j = if i = j then f (t.get j) else t.get j := by
  rcases t with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  interval_cases i <;> interval_cases j <;> rfl

private theorem N4_get_modify {α : Type} (t : N4 α) (i j : ℕ) (hi : i < 4) (hj : j < 4) (f : α → α) :
    (t.modify i f).get j = if i = j then f (t.get j) else t.get j := by
  rcases t with ⟨a0, a1, a2, a3⟩
  interval_cases i <;> interval_cases j <;> rfl

private theorem N8_all2_spec {α : Type} {p : α → α → Bool} {t1 t2 : N8 α}
    (h : N8.all2 p t1 t2 = true) (i : ℕ) (hi : i < 8) : p (t1.get i) (t2.get i) = true := by
  rcases t1 with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases t2 with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  simp only [N8.all2, Bool.and_eq_true] at h
  interval_cases i <;> simp only [N8.get] <;> tauto

private theorem N4_all2_spec {α : Type} {p : α → α → Bool} {t1 t2 : N4 α}
    (h : N4.all2 p t1 t2 = true) (i : ℕ) (hi : i < 4) : p (t1.get i) (t2.get i) = true := by
  rcases t1 with ⟨a0, a1, a2, a3⟩; rcases t2 with ⟨b0, b1, b2, b3⟩
  simp only [N4.all2, Bool.and_eq_true] at h
  interval_cases i <;> simp only [N4.get] <;> tauto

theorem Tree16K.get_zero (i : ℕ) : Tree16K.zero.get i = 0 := by
  unfold Tree16K.zero Tree16K.get N4.get
  rcases (i >>> 12) with _ | _ | _ | _ <;> simp [N8_get_fill]

theorem Tree16K.get_addAt (t : Tree16K) (i j v : ℕ) (hi : i < 16384) (hj : j < 16384) :
    (t.addAt i v).get j = if i = j then t.get j + v else t.get j := by
  have hi4 : i >>> 12 < 4 := by rw [Nat.shiftRight_eq_div_pow]; norm_num; omega
  have hj4 : j >>> 12 < 4 := by rw [Nat.shiftRight_eq_div_pow]; norm_num; omega
  have hand7 : ∀ x, x &&& 7 < 8 := fun x ↦ by
    have : x &&& 7 ≤ 7 := Nat.and_le_right; omega
  unfold Tree16K.get Tree16K.addAt
  rw [N4_get_modify _ _ _ hi4 hj4]
  by_cases h4 : i >>> 12 = j >>> 12
  · rw [ite_eq_left h4, N8_get_modify _ _ _ (hand7 _) (hand7 _)]
    by_cases h3 : ((i >>> 9) &&& 7) = ((j >>> 9) &&& 7)
    · rw [ite_eq_left h3, N8_get_modify _ _ _ (hand7 _) (hand7 _)]
      by_cases h2 : ((i >>> 6) &&& 7) = ((j >>> 6) &&& 7)
      · rw [ite_eq_left h2, N8_get_modify _ _ _ (hand7 _) (hand7 _)]
        by_cases h1 : ((i >>> 3) &&& 7) = ((j >>> 3) &&& 7)
        · rw [ite_eq_left h1, N8_get_modify _ _ _ (hand7 _) (hand7 _)]
          by_cases h0 : (i &&& 7) = (j &&& 7)
          · have hij : i = j := by
              have hb : ∀ x, x < 16384 →
                  x = (x >>> 12) * 4096 + ((x >>> 9) &&& 7) * 512 +
                      ((x >>> 6) &&& 7) * 64 + ((x >>> 3) &&& 7) * 8 + (x &&& 7) := by
                intro x hx
                have hm : ∀ y, y &&& 7 = y % 8 := fun y ↦ by
                  simpa using Nat.and_two_pow_sub_one_eq_mod y 3
                simp only [hm, Nat.shiftRight_eq_div_pow]; norm_num; omega
              rw [hb i hi, hb j hj, h4, h3, h2, h1, h0]
            rw [ite_eq_left h0, ite_eq_left hij]
          · have hne : i ≠ j := fun h ↦ h0 (by rw [h])
            rw [ite_eq_right h0, ite_eq_right hne]
        · have hne : i ≠ j := fun h ↦ h1 (by rw [h])
          rw [ite_eq_right h1, ite_eq_right hne]
      · have hne : i ≠ j := fun h ↦ h2 (by rw [h])
        rw [ite_eq_right h2, ite_eq_right hne]
    · have hne : i ≠ j := fun h ↦ h3 (by rw [h])
      rw [ite_eq_right h3, ite_eq_right hne]
  · have hne : i ≠ j := fun h ↦ h4 (by rw [h])
    rw [ite_eq_right h4, ite_eq_right hne]

theorem Tree16K.eq_of_beq {t1 t2 : Tree16K} (h : Tree16K.beq t1 t2 = true)
    (i : ℕ) (hi : i < 16384) : t1.get i = t2.get i := by
  have hi4 : i >>> 12 < 4 := by rw [Nat.shiftRight_eq_div_pow]; norm_num; omega
  have hand7 : ∀ x, x &&& 7 < 8 := fun x ↦ by
    have : x &&& 7 ≤ 7 := Nat.and_le_right; omega
  have h1 := N4_all2_spec h (i >>> 12) hi4
  have h2 := N8_all2_spec h1 ((i >>> 9) &&& 7) (hand7 _)
  have h3 := N8_all2_spec h2 ((i >>> 6) &&& 7) (hand7 _)
  have h4 := N8_all2_spec h3 ((i >>> 3) &&& 7) (hand7 _)
  have h5 := N8_all2_spec h4 (i &&& 7) (hand7 _)
  exact beq_iff_eq.mp h5

/-! ### Chunked orbit-table verification and flow-certificate checker -/

/-- Check a chunk of masks `[start, start + count)` against `(orbTbl, repTbl)` for `kind`,
skipping `partTile` whenever `tauMask m < m` and `orbLookup orbTbl m == orbLookup orbTbl (tauMask m)`. -/
def checkOrbitsChunk (kind : TileKind) (nOrbs : ℕ) (orbTbl : Tree4K) (repTbl : PartTree)
    (start count : ℕ) : Bool :=
  let rec go (m rem : ℕ) : Bool :=
    match rem with
    | 0 => true
    | r + 1 =>
      let i := orbLookup orbTbl m
      if !(i < nOrbs) then false
      else
        let tm := tauMask m
        if tm < m then
          if orbLookup orbTbl tm == i then go (m + 1) r else false
        else
          let p := partTile kind m
          let rep := repTbl.get i
          if partEq p rep || partEq p (tauPart rep) then go (m + 1) r else false
  go start count

/-- Soundness of `checkOrbitsChunk` across all 65,536 masks: if all 16 chunks of 4,096 pass
and every `repTbl.get i` has blocks `< 65536`, then every `m : Fin 65536` satisfies
`orbLookup orbTbl m.val < nOrbs` and `partEq (partTile kind m.val) (repTbl.get i) ∨ partEq ... (tauPart ...)`. -/
def OrbitTableValid (kind : TileKind) (nOrbs : ℕ) (orbTbl : Tree4K) (repTbl : PartTree) : Prop :=
  (∀ i < nOrbs, ∀ b ∈ repTbl.get i, b < 65536) ∧
  (∀ m : Fin 65536, orbLookup orbTbl (tauFin m).val = orbLookup orbTbl m.val) ∧
  (∀ m : Fin 65536,
    let i := orbLookup orbTbl m.val
    i < nOrbs ∧
    (partEq (partTile kind m.val) (repTbl.get i) = true ∨
     partEq (partTile kind m.val) (tauPart (repTbl.get i)) = true))

/-- Check that all blocks of `repTbl.get i` for `i < nOrbs` are `< 65536`. -/
def checkRepBounds (nOrbs : ℕ) (repTbl : PartTree) : Bool :=
  let rec go (i rem : ℕ) : Bool :=
    match rem with
    | 0 => true
    | r + 1 => if (repTbl.get i).all (fun b ↦ b < 65536) then go (i + 1) r else false
  go 0 nOrbs

private theorem tauFin_val_eq (m : Fin 65536) : (tauFin m).val = tauMask m.val := by
  have hlt := tauMask_lt m.val m.isLt
  simp only [tauFin]
  exact Nat.and_two_pow_sub_one_eq_mod (tauMask m.val) 16 |>.trans (Nat.mod_eq_of_lt hlt)

theorem orbitTableValid_of_all_chunks {kind : TileKind} {nOrbs : ℕ}
    {orbTbl : Tree4K} {repTbl : PartTree}
    (hrep : checkRepBounds nOrbs repTbl = true)
    (hchunks : ∀ c : Fin 16, checkOrbitsChunk kind nOrbs orbTbl repTbl (c.val * 4096) 4096 = true) :
    OrbitTableValid kind nOrbs orbTbl repTbl := by
  have hrep_spec : ∀ i < nOrbs, ∀ b ∈ repTbl.get i, b < 65536 := by
    have hgo : ∀ start rem, checkRepBounds.go repTbl start rem = true →
        ∀ i, start ≤ i → i < start + rem → ∀ b ∈ repTbl.get i, b < 65536 := by
      intro start rem; induction rem generalizing start with
      | zero => intro _ i h1 h2; omega
      | succ r ih =>
        intro h i h1 h2
        unfold checkRepBounds.go at h
        by_cases hall : (repTbl.get start).all (fun b ↦ b < 65536) = true
        · rw [ite_eq_left hall] at h
          by_cases hi : i = start
          · subst hi; intro b hb; exact of_decide_eq_true (List.all_eq_true.mp hall b hb)
          · exact ih (start + 1) h i (by omega) (by omega)
        · rw [ite_eq_right hall] at h; cases h
    intro i hi; exact hgo 0 nOrbs hrep i (Nat.zero_le _) (by omega)
  have hchunk_spec : ∀ m : Fin 65536,
      let i := orbLookup orbTbl m.val
      i < nOrbs ∧
      (if tauMask m.val < m.val then orbLookup orbTbl (tauMask m.val) = i
       else partEq (partTile kind m.val) (repTbl.get i) = true ∨
            partEq (partTile kind m.val) (tauPart (repTbl.get i)) = true) := by
    have hgo : ∀ start rem, checkOrbitsChunk.go kind nOrbs orbTbl repTbl start rem = true →
        ∀ k, start ≤ k → k < start + rem →
          let i := orbLookup orbTbl k
          i < nOrbs ∧
          (if tauMask k < k then orbLookup orbTbl (tauMask k) = i
           else partEq (partTile kind k) (repTbl.get i) = true ∨
                partEq (partTile kind k) (tauPart (repTbl.get i)) = true) := by
      intro start rem; induction rem generalizing start with
      | zero => intro _ k h1 h2; omega
      | succ r ih =>
        intro h k h1 h2
        unfold checkOrbitsChunk.go at h
        dsimp only at h
        by_cases hi : (!(decide (orbLookup orbTbl start < nOrbs))) = true
        · rw [ite_eq_left hi] at h; cases h
        · rw [ite_eq_right hi] at h
          have hi_lt : orbLookup orbTbl start < nOrbs := of_decide_eq_true (by simpa using hi)
          by_cases hlt : tauMask start < start
          · rw [ite_eq_left hlt] at h
            by_cases heq : (orbLookup orbTbl (tauMask start) == orbLookup orbTbl start) = true
            · rw [ite_eq_left heq] at h
              by_cases hk : k = start
              · subst hk; exact ⟨hi_lt, by simp [hlt, beq_iff_eq.mp heq]⟩
              · exact ih (start + 1) h k (by omega) (by omega)
            · rw [ite_eq_right heq] at h; cases h
          · rw [ite_eq_right hlt] at h
            by_cases hpe : (partEq (partTile kind start) (repTbl.get (orbLookup orbTbl start)) ||
                partEq (partTile kind start) (tauPart (repTbl.get (orbLookup orbTbl start)))) = true
            · rw [ite_eq_left hpe] at h
              by_cases hk : k = start
              · subst hk
                simp only [Bool.or_eq_true] at hpe
                exact ⟨hi_lt, by simp [hlt, hpe]⟩
              · exact ih (start + 1) h k (by omega) (by omega)
            · rw [ite_eq_right hpe] at h; cases h
    intro m
    let c : Fin 16 := ⟨m.val / 4096, by omega⟩
    exact hgo (c.val * 4096) 4096 (hchunks c) m.val (by dsimp [c]; omega) (by dsimp [c]; omega)
  have htau_orb : ∀ m : Fin 65536, orbLookup orbTbl (tauFin m).val = orbLookup orbTbl m.val := by
    intro m
    rw [tauFin_val_eq]
    rcases lt_trichotomy (tauMask m.val) m.val with hlt | heq | hgt
    · have h := (hchunk_spec m).2; simp [hlt] at h; exact h
    · rw [heq]
    · have h := (hchunk_spec (tauFin m)).2
      rw [tauFin_val_eq, tauMask_invol m.isLt] at h
      simp [hgt] at h
      exact h.symm
  refine ⟨hrep_spec, htau_orb, fun m ↦ ?_⟩
  refine ⟨(hchunk_spec m).1, ?_⟩
  by_cases hlt : tauMask m.val < m.val
  · have htm := (hchunk_spec (tauFin m)).2
    have hnot : ¬(tauMask (tauFin m).val < (tauFin m).val) := by
      rw [tauFin_val_eq, tauMask_invol m.isLt]; omega
    simp only [hnot, ↓reduceIte, htau_orb m] at htm
    have hpe_tau := partEq_partTile_tauFin kind m
    have hpartEq_symm : ∀ p q, partEq p q = true → partEq q p = true := fun p q h ↦ by
      simp only [partEq, Bool.and_eq_true] at h ⊢; exact ⟨h.2, h.1⟩
    have hpartEq_trans : ∀ p q r, partEq p q = true → partEq q r = true → partEq p r = true := fun p q r h1 h2 ↦ by
      simp only [partEq, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨partLe_trans h1.1 h2.1, partLe_trans h2.2 h1.2⟩
    have hpartEq_tau : ∀ p q, (∀ b ∈ p, b < 65536) → (∀ b ∈ q, b < 65536) →
        partEq p q = true → partEq (tauPart p) (tauPart q) = true := fun p q hp hq h ↦ by
      simp only [partEq, Bool.and_eq_true] at h ⊢
      exact ⟨partLe_tauPart hp hq h.1, partLe_tauPart hq hp h.2⟩
    have hlt_rep : ∀ b ∈ repTbl.get (orbLookup orbTbl m.val), b < 65536 :=
      hrep_spec _ (hchunk_spec m).1
    have hlt_tau_rep : ∀ b ∈ tauPart (repTbl.get (orbLookup orbTbl m.val)), b < 65536 := by
      intro b hb; simp only [tauPart, List.mem_map] at hb
      obtain ⟨b0, hb0, rfl⟩ := hb; exact tauMask_lt b0 (hlt_rep b0 hb0)
    have hlt_pt : ∀ b ∈ partTile kind (tauFin m).val, b < 65536 := partTile_lt kind (tauFin m)
    have hlt_ptm : ∀ b ∈ partTile kind m.val, b < 65536 := partTile_lt kind m
    have hback : partEq (partTile kind m.val) (tauPart (partTile kind (tauFin m).val)) = true := by
      have := hpartEq_tau _ _ hlt_pt (by
        intro b hb; simp only [tauPart, List.mem_map] at hb
        obtain ⟨b0, hb0, rfl⟩ := hb; exact tauMask_lt b0 (hlt_ptm b0 hb0)) hpe_tau
      rw [tauPart_invol hlt_ptm] at this
      exact hpartEq_symm _ _ this
    rcases htm with hpos | hneg
    · exact Or.inr (hpartEq_trans _ _ _ hback (hpartEq_tau _ _ hlt_pt hlt_rep hpos))
    · have h1 := hpartEq_trans _ _ _ hback (hpartEq_tau _ _ hlt_pt hlt_tau_rep hneg)
      rw [tauPart_invol hlt_rep] at h1
      exact Or.inl h1
  · have h := (hchunk_spec m).2; simp [hlt] at h; exact h

/-- Accumulate `w_int m` into orbit `orbLookup orbTbl m` for `m ∈ [0, count)`. -/
def accumOrbitsGo (orbTbl : Tree4K) (w_int : ℕ → ℕ) (m rem : ℕ) (acc : Tree16K) : Tree16K :=
  match rem with
  | 0 => acc
  | r + 1 => accumOrbitsGo orbTbl w_int (m + 1) r (acc.addAt (orbLookup orbTbl m) (w_int m))

def accumOrbits (orbTbl : Tree4K) (w_int : ℕ → ℕ) : Tree16K :=
  accumOrbitsGo orbTbl w_int 0 65536 Tree16K.zero

/-- Check a single chunk of flow arcs `(srcOrb, tgtOrb, flip, weight)`, updating `(srcAcc, tgtAcc)`. -/
def checkFlowList (nS nT : ℕ) (repS repT : PartTree)
    (srcAcc tgtAcc : Tree16K) : List (ℕ × ℕ × Bool × ℕ) → Option (Tree16K × Tree16K)
  | [] => some (srcAcc, tgtAcc)
  | (i, j, flip, w) :: rest =>
    if (i < nS) && (j < nT) &&
       partLe (repS.get i) (if flip then tauPart (repT.get j) else repT.get j) then
      checkFlowList nS nT repS repT (srcAcc.addAt i w) (tgtAcc.addAt j w) rest
    else
      none

def checkFlowChunks (nS nT : ℕ) (repS repT : PartTree)
    (srcAcc tgtAcc : Tree16K) : List (List (ℕ × ℕ × Bool × ℕ)) → Option (Tree16K × Tree16K)
  | [] => some (srcAcc, tgtAcc)
  | c :: cs =>
    match checkFlowList nS nT repS repT srcAcc tgtAcc c with
    | none => none
    | some (s', t') => checkFlowChunks nS nT repS repT s' t' cs

/-- Complete kernel-computable certificate check for one 4×4 substitution step. -/
def checkStepCert (nS nT : ℕ) (orbS orbT : Tree4K) (repS repT : PartTree)
    (wS_int wT_int : ℕ → ℕ) (flowChunks : List (List (ℕ × ℕ × Bool × ℕ))) : Bool :=
  let aTree := accumOrbits orbS wS_int
  let bTree := accumOrbits orbT wT_int
  match checkFlowChunks nS nT repS repT Tree16K.zero Tree16K.zero flowChunks with
  | none => false
  | some (sFlow, tFlow) => Tree16K.beq sFlow aTree && Tree16K.beq tFlow bTree

/-! ### Reflection theorem: `{1, τ}`-orbit transport → `ValidMaskCoupling` -/

private theorem accumOrbitsGo_get (orbTbl : Tree4K) (w_int : ℕ → ℕ)
    (hbound : ∀ m < 65536, orbLookup orbTbl m < 16384)
    (m rem : ℕ) (hm : m + rem ≤ 65536) (acc : Tree16K) (i : ℕ) (hi : i < 16384) :
    (accumOrbitsGo orbTbl w_int m rem acc).get i =
      acc.get i + ∑ k ∈ Finset.Ico m (m + rem), if orbLookup orbTbl k = i then w_int k else 0 := by
  induction rem generalizing m acc with
  | zero => simp [accumOrbitsGo]
  | succ r ih =>
    unfold accumOrbitsGo
    rw [ih (m + 1) (by omega) (acc.addAt (orbLookup orbTbl m) (w_int m))]
    rw [Tree16K.get_addAt acc (orbLookup orbTbl m) i (w_int m) (hbound m (by omega)) hi]
    have hico : Finset.Ico m (m + (r + 1)) = insert m (Finset.Ico (m + 1) (m + 1 + r)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hico, Finset.sum_insert (by simp)]
    split_ifs <;> omega

private theorem accumOrbits_get (orbTbl : Tree4K) (w_int : ℕ → ℕ)
    (hbound : ∀ m < 65536, orbLookup orbTbl m < 16384) (i : ℕ) (hi : i < 16384) :
    (accumOrbits orbTbl w_int).get i =
      ∑ m : Fin 65536, if orbLookup orbTbl m.val = i then w_int m.val else 0 := by
  unfold accumOrbits
  rw [accumOrbitsGo_get orbTbl w_int hbound 0 65536 (by omega) Tree16K.zero i hi,
      Tree16K.get_zero, zero_add]
  refine Finset.sum_bij (fun k hk ↦ ⟨k, (Finset.mem_Ico.mp hk).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Fin.val h)
    (fun m _ ↦ ⟨m.val, Finset.mem_Ico.mpr ⟨Nat.zero_le _, m.isLt⟩, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

private theorem checkFlowList_spec {nS nT : ℕ} (hnS : nS ≤ 16384) (hnT : nT ≤ 16384)
    {repS repT : PartTree} {srcAcc tgtAcc sOut tOut : Tree16K} {arcs : List (ℕ × ℕ × Bool × ℕ)}
    (h : checkFlowList nS nT repS repT srcAcc tgtAcc arcs = some (sOut, tOut)) :
    (∀ a ∈ arcs, a.1 < nS ∧ a.2.1 < nT ∧
      partLe (repS.get a.1) (if a.2.2.1 then tauPart (repT.get a.2.1) else repT.get a.2.1) = true) ∧
    (∀ i < 16384, sOut.get i = srcAcc.get i + (arcs.filter (fun a ↦ a.1 == i)).foldl (fun acc a ↦ acc + a.2.2.2) 0) ∧
    (∀ j < 16384, tOut.get j = tgtAcc.get j + (arcs.filter (fun a ↦ a.2.1 == j)).foldl (fun acc a ↦ acc + a.2.2.2) 0) := by
  induction arcs generalizing srcAcc tgtAcc with
  | nil =>
    simp only [checkFlowList, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | cons a rest ih =>
    rcases a with ⟨ai, aj, aflip, aw⟩
    dsimp only [checkFlowList] at h
    by_cases hcond : ((decide (ai < nS) && decide (aj < nT)) &&
        partLe (repS.get ai) (if aflip then tauPart (repT.get aj) else repT.get aj)) = true
    · rw [ite_eq_left hcond] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨⟨hai, haj⟩, hple⟩ := hcond
      obtain ⟨hrest, hs, ht⟩ := ih h
      refine ⟨?_, ?_, ?_⟩
      · intro x hx; simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'; exact ⟨hai, haj, hple⟩; exact hrest x hx'
      · intro i hi
        rw [hs i hi, Tree16K.get_addAt srcAcc ai i aw (by omega) hi]
        have hfold : ∀ (l : List (ℕ × ℕ × Bool × ℕ)) (init : ℕ),
            l.foldl (fun acc x ↦ acc + x.2.2.2) init = init + l.foldl (fun acc x ↦ acc + x.2.2.2) 0 := by
          intro l; induction l with
          | nil => intro init; simp
          | cons y ys ihl =>
            intro init; simp only [List.foldl_cons, zero_add]
            rw [ihl (init + y.2.2.2), ihl y.2.2.2]; omega
        by_cases hEq : ai = i
        · subst hEq; simp only [↓reduceIte, List.filter_cons, beq_self_eq_true, List.foldl_cons, zero_add]
          rw [hfold _ aw]; omega
        · simp only [hEq, ↓reduceIte, List.filter_cons, beq_eq_false_iff_ne.mpr hEq, Bool.false_eq_true]
      · intro j hj
        rw [ht j hj, Tree16K.get_addAt tgtAcc aj j aw (by omega) hj]
        have hfold : ∀ (l : List (ℕ × ℕ × Bool × ℕ)) (init : ℕ),
            l.foldl (fun acc x ↦ acc + x.2.2.2) init = init + l.foldl (fun acc x ↦ acc + x.2.2.2) 0 := by
          intro l; induction l with
          | nil => intro init; simp
          | cons y ys ihl =>
            intro init; simp only [List.foldl_cons, zero_add]
            rw [ihl (init + y.2.2.2), ihl y.2.2.2]; omega
        by_cases hEq : aj = j
        · subst hEq; simp only [↓reduceIte, List.filter_cons, beq_self_eq_true, List.foldl_cons, zero_add]
          rw [hfold _ aw]; omega
        · simp only [hEq, ↓reduceIte, List.filter_cons, beq_eq_false_iff_ne.mpr hEq, Bool.false_eq_true]
    · rw [ite_eq_right hcond] at h; cases h

private theorem checkFlowChunks_spec {nS nT : ℕ} (hnS : nS ≤ 16384) (hnT : nT ≤ 16384)
    {repS repT : PartTree} {srcAcc tgtAcc sOut tOut : Tree16K} {chunks : List (List (ℕ × ℕ × Bool × ℕ))}
    (h : checkFlowChunks nS nT repS repT srcAcc tgtAcc chunks = some (sOut, tOut)) :
    (∀ a ∈ chunks.flatten, a.1 < nS ∧ a.2.1 < nT ∧
      partLe (repS.get a.1) (if a.2.2.1 then tauPart (repT.get a.2.1) else repT.get a.2.1) = true) ∧
    (∀ i < 16384, sOut.get i = srcAcc.get i + (chunks.flatten.filter (fun a ↦ a.1 == i)).foldl (fun acc a ↦ acc + a.2.2.2) 0) ∧
    (∀ j < 16384, tOut.get j = tgtAcc.get j + (chunks.flatten.filter (fun a ↦ a.2.1 == j)).foldl (fun acc a ↦ acc + a.2.2.2) 0) := by
  induction chunks generalizing srcAcc tgtAcc with
  | nil =>
    simp only [checkFlowChunks, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | cons c cs ih =>
    unfold checkFlowChunks at h
    cases hc : checkFlowList nS nT repS repT srcAcc tgtAcc c with
    | none => rw [hc] at h; cases h
    | some st =>
      rcases st with ⟨s', t'⟩
      simp only [hc] at h
      obtain ⟨hc_arcs, hc_s, hc_t⟩ := checkFlowList_spec hnS hnT hc
      obtain ⟨hcs_arcs, hcs_s, hcs_t⟩ := ih h
      have hfold_app : ∀ (l1 l2 : List (ℕ × ℕ × Bool × ℕ)),
          (l1 ++ l2).foldl (fun acc x ↦ acc + x.2.2.2) 0 =
            l1.foldl (fun acc x ↦ acc + x.2.2.2) 0 + l2.foldl (fun acc x ↦ acc + x.2.2.2) 0 := by
        intro l1 l2
        rw [List.foldl_append]
        have hfold : ∀ (l : List (ℕ × ℕ × Bool × ℕ)) (init : ℕ),
            l.foldl (fun acc x ↦ acc + x.2.2.2) init = init + l.foldl (fun acc x ↦ acc + x.2.2.2) 0 := by
          intro l; induction l with
          | nil => intro init; simp
          | cons y ys ihl =>
            intro init; simp only [List.foldl_cons, zero_add]
            rw [ihl (init + y.2.2.2), ihl y.2.2.2]; omega
        exact hfold l2 _
      refine ⟨?_, ?_, ?_⟩
      · intro a ha; simp only [List.flatten_cons, List.mem_append] at ha
        rcases ha with ha1 | ha2; exact hc_arcs a ha1; exact hcs_arcs a ha2
      · intro i hi
        rw [hcs_s i hi, hc_s i hi, List.flatten_cons, List.filter_append, hfold_app]; omega
      · intro j hj
        rw [hcs_t j hj, hc_t j hj, List.flatten_cons, List.filter_append, hfold_app]; omega

/-- **Reflection Theorem**: if `checkStepCert` returns `true` for a step with valid orbit tables
and `τ`-invariant integer weights `wS_int`, `wT_int` summing to `D > 0`, then there exists a
valid mask-level coupling `ValidMaskCoupling kS kT wS wT`. -/
theorem validMaskCoupling_of_cert
    {kS kT : TileKind} (hmp : ∀ i : Fin 16, isMultiPort kS i = isMultiPort kT i)
    {nS nT : ℕ} (hnS : nS ≤ 16384) (hnT : nT ≤ 16384)
    {orbS orbT : Tree4K} {repS repT : PartTree}
    (hOrbS : OrbitTableValid kS nS orbS repS)
    (hOrbT : OrbitTableValid kT nT orbT repT)
    {D : ℕ} (hD : 0 < D)
    {wS_int wT_int : ℕ → ℕ}
    (hS_tau : ∀ m : Fin 65536, wS_int (tauFin m).val = wS_int m.val)
    (hT_tau : ∀ m : Fin 65536, wT_int (tauFin m).val = wT_int m.val)
    (hS_tot : (∑ m : Fin 65536, wS_int m.val) = D)
    (hT_tot : (∑ m : Fin 65536, wT_int m.val) = D)
    {wS wT : Fin 65536 → ℝ}
    (hwS : ∀ m : Fin 65536, wS m = (wS_int m.val : ℝ) / (D : ℝ))
    (hwT : ∀ m : Fin 65536, wT m = (wT_int m.val : ℝ) / (D : ℝ))
    {flowChunks : List (List (ℕ × ℕ × Bool × ℕ))}
    (hcert : checkStepCert nS nT orbS orbT repS repT wS_int wT_int flowChunks = true) :
    ValidMaskCoupling kS kT wS wT := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hSnn : ∀ m, 0 ≤ wS m := fun m ↦ by rw [hwS]; positivity
  have hTnn : ∀ m, 0 ≤ wT m := fun m ↦ by rw [hwT]; positivity
  have hSs : ∑ m, wS m = 1 := by
    simp_rw [hwS, ← Finset.sum_div]
    rw [show (∑ m : Fin 65536, (wS_int m.val : ℝ)) = (D : ℝ) by exact_mod_cast hS_tot, div_self hDpos.ne']
  have hTs : ∑ m, wT m = 1 := by
    simp_rw [hwT, ← Finset.sum_div]
    rw [show (∑ m : Fin 65536, (wT_int m.val : ℝ)) = (D : ℝ) by exact_mod_cast hT_tot, div_self hDpos.ne']
  -- Unpack `checkStepCert`
  unfold checkStepCert at hcert
  cases hfc : checkFlowChunks nS nT repS repT Tree16K.zero Tree16K.zero flowChunks with
  | none => simp [hfc] at hcert
  | some st =>
    rcases st with ⟨sFlow, tFlow⟩
    simp only [hfc, Bool.and_eq_true] at hcert
    obtain ⟨hbeqS, hbeqT⟩ := hcert
    obtain ⟨harcs, hsOut, htOut⟩ := checkFlowChunks_spec hnS hnT hfc
    let arcs := flowChunks.flatten
    have hboundS : ∀ m < 65536, orbLookup orbS m < 16384 := fun m hm ↦
      lt_of_lt_of_le (hOrbS.2.2 ⟨m, hm⟩).1 hnS
    have hboundT : ∀ m < 65536, orbLookup orbT m < 16384 := fun m hm ↦
      lt_of_lt_of_le (hOrbT.2.2 ⟨m, hm⟩).1 hnT
    -- Orbit mass sums (in ℝ, scaled by 1/D)
    let aMass (i : ℕ) : ℝ := ∑ m : Fin 65536, if orbLookup orbS m.val = i then wS m else 0
    let bMass (j : ℕ) : ℝ := ∑ m : Fin 65536, if orbLookup orbT m.val = j then wT m else 0
    -- Plus / minus orientation indicator sets within each orbit
    let isSrcPos (i : ℕ) (m : Fin 65536) : Prop :=
      orbLookup orbS m.val = i ∧ partEq (partTile kS m.val) (repS.get i) = true
    let isSrcNeg (i : ℕ) (m : Fin 65536) : Prop :=
      orbLookup orbS m.val = i ∧ partEq (partTile kS m.val) (tauPart (repS.get i)) = true
    let isTgtPos (j : ℕ) (m : Fin 65536) : Prop :=
      orbLookup orbT m.val = j ∧ partEq (partTile kT m.val) (repT.get j) = true
    let isTgtNeg (j : ℕ) (m : Fin 65536) : Prop :=
      orbLookup orbT m.val = j ∧ partEq (partTile kT m.val) (tauPart (repT.get j)) = true
    let aPos (i : ℕ) : ℝ := ∑ m : Fin 65536, if isSrcPos i m then wS m else 0
    let aNeg (i : ℕ) : ℝ := ∑ m : Fin 65536, if isSrcNeg i m then wS m else 0
    let bPos (j : ℕ) : ℝ := ∑ m : Fin 65536, if isTgtPos j m then wT m else 0
    let bNeg (j : ℕ) : ℝ := ∑ m : Fin 65536, if isTgtNeg j m then wT m else 0
    -- Helper: `partEq` is symmetric and transitive
    have hpartEq_symm : ∀ p q, partEq p q = true → partEq q p = true := fun p q h ↦ by
      simp only [partEq, Bool.and_eq_true] at h ⊢; exact ⟨h.2, h.1⟩
    have hpartEq_trans : ∀ p q r, partEq p q = true → partEq q r = true → partEq p r = true := fun p q r h1 h2 ↦ by
      simp only [partEq, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨partLe_trans h1.1 h2.1, partLe_trans h2.2 h1.2⟩
    have hpartEq_tau : ∀ p q, (∀ b ∈ p, b < 65536) → (∀ b ∈ q, b < 65536) →
        partEq p q = true → partEq (tauPart p) (tauPart q) = true := fun p q hp hq h ↦ by
      simp only [partEq, Bool.and_eq_true] at h ⊢
      exact ⟨partLe_tauPart hp hq h.1, partLe_tauPart hq hp h.2⟩
    have htau_src_iff : ∀ i < nS, ∀ m : Fin 65536,
        (isSrcPos i (tauFin m) ↔ isSrcNeg i m) ∧ (isSrcNeg i (tauFin m) ↔ isSrcPos i m) := by
      intro i hi m
      have hlt_r : ∀ b ∈ repS.get i, b < 65536 := hOrbS.1 i hi
      have hlt_tr : ∀ b ∈ tauPart (repS.get i), b < 65536 := by
        intro b hb; simp only [tauPart, List.mem_map] at hb
        obtain ⟨b0, hb0, rfl⟩ := hb; exact tauMask_lt b0 (hlt_r b0 hb0)
      have hlt_pm := partTile_lt kS m
      have hlt_tpm : ∀ b ∈ tauPart (partTile kS m.val), b < 65536 := by
        intro b hb; simp only [tauPart, List.mem_map] at hb
        obtain ⟨b0, hb0, rfl⟩ := hb; exact tauMask_lt b0 (hlt_pm b0 hb0)
      have hpe := partEq_partTile_tauFin kS m
      constructor
      · simp only [isSrcPos, isSrcNeg, hOrbS.2.1 m]
        refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have h1 := hpartEq_trans _ _ _ (hpartEq_symm _ _ hpe) h
          have h2 := hpartEq_tau _ _ hlt_tpm hlt_r h1
          rwa [tauPart_invol hlt_pm] at h2
        · have h1 := hpartEq_tau _ _ hlt_pm hlt_tr h
          rw [tauPart_invol hlt_r] at h1
          exact hpartEq_trans _ _ _ hpe h1
      · simp only [isSrcPos, isSrcNeg, hOrbS.2.1 m]
        refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have h1 := hpartEq_trans _ _ _ (hpartEq_symm _ _ hpe) h
          have h2 := hpartEq_tau _ _ hlt_tpm hlt_tr h1
          rwa [tauPart_invol hlt_pm, tauPart_invol hlt_r] at h2
        · simpa [Nat.shiftLeft_eq] using hpartEq_trans _ _ _ hpe (hpartEq_tau _ _ hlt_pm hlt_r h)
    have htau_tgt_iff : ∀ j < nT, ∀ m : Fin 65536,
        (isTgtPos j (tauFin m) ↔ isTgtNeg j m) ∧ (isTgtNeg j (tauFin m) ↔ isTgtPos j m) := by
      intro j hj m
      have hlt_r : ∀ b ∈ repT.get j, b < 65536 := hOrbT.1 j hj
      have hlt_tr : ∀ b ∈ tauPart (repT.get j), b < 65536 := by
        intro b hb; simp only [tauPart, List.mem_map] at hb
        obtain ⟨b0, hb0, rfl⟩ := hb; exact tauMask_lt b0 (hlt_r b0 hb0)
      have hlt_pm := partTile_lt kT m
      have hlt_tpm : ∀ b ∈ tauPart (partTile kT m.val), b < 65536 := by
        intro b hb; simp only [tauPart, List.mem_map] at hb
        obtain ⟨b0, hb0, rfl⟩ := hb; exact tauMask_lt b0 (hlt_pm b0 hb0)
      have hpe := partEq_partTile_tauFin kT m
      constructor
      · simp only [isTgtPos, isTgtNeg, hOrbT.2.1 m]
        refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have h1 := hpartEq_trans _ _ _ (hpartEq_symm _ _ hpe) h
          have h2 := hpartEq_tau _ _ hlt_tpm hlt_r h1
          rwa [tauPart_invol hlt_pm] at h2
        · have h1 := hpartEq_tau _ _ hlt_pm hlt_tr h
          rw [tauPart_invol hlt_r] at h1
          exact hpartEq_trans _ _ _ hpe h1
      · simp only [isTgtPos, isTgtNeg, hOrbT.2.1 m]
        refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · have h1 := hpartEq_trans _ _ _ (hpartEq_symm _ _ hpe) h
          have h2 := hpartEq_tau _ _ hlt_tpm hlt_tr h1
          rwa [tauPart_invol hlt_pm, tauPart_invol hlt_r] at h2
        · simpa [Nat.shiftLeft_eq] using hpartEq_trans _ _ _ hpe (hpartEq_tau _ _ hlt_pm hlt_r h)
    let eTau : Fin 65536 ≃ Fin 65536 := ⟨tauFin, tauFin, tauFin_invol, tauFin_invol⟩
    have haPos_eq_Neg : ∀ i < nS, aPos i = aNeg i := by
      intro i hi
      dsimp only [aPos, aNeg]
      rw [← Equiv.sum_comp eTau]
      apply Finset.sum_congr rfl
      intro m _
      simp only [eTau, Equiv.coe_fn_mk, (htau_src_iff i hi m).1, hwS, hS_tau m]
    have hbPos_eq_Neg : ∀ j < nT, bPos j = bNeg j := by
      intro j hj
      dsimp only [bPos, bNeg]
      rw [← Equiv.sum_comp eTau]
      apply Finset.sum_congr rfl
      intro m _
      simp only [eTau, Equiv.coe_fn_mk, (htau_tgt_iff j hj m).1, hwT, hT_tau m]
    -- Mass identity: for every `m` with `orbLookup orbS m = i`, the two half-weights sum to `wS m / aMass i`!
    have hsrc_half_sum : ∀ i < nS, ∀ m : Fin 65536,
        ((if isSrcPos i m then wS m / (2 * aPos i) else 0) +
         (if isSrcNeg i m then wS m / (2 * aNeg i) else 0)) =
        if orbLookup orbS m.val = i then wS m / aMass i else 0 := by
      intro i hi m
      by_cases horb : orbLookup orbS m.val = i
      · simp only [horb, ↓reduceIte]
        by_cases hsym : partEq (repS.get i) (tauPart (repS.get i)) = true
        · have hpos_iff : ∀ x : Fin 65536, isSrcPos i x ↔ orbLookup orbS x.val = i := fun x ↦ by
            refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, ?_⟩⟩
            rcases (hOrbS.2.2 x).2 with h1 | h2
            · rwa [hx] at h1
            · rw [hx] at h2; exact hpartEq_trans _ _ _ h2 (hpartEq_symm _ _ hsym)
          have hneg_iff : ∀ x : Fin 65536, isSrcNeg i x ↔ orbLookup orbS x.val = i := fun x ↦ by
            refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, ?_⟩⟩
            exact hpartEq_trans _ _ _ ((hpos_iff x).mpr hx).2 hsym
          have haP : aPos i = aMass i := Finset.sum_congr rfl fun x _ ↦ by simp [hpos_iff x]
          have haN : aNeg i = aMass i := Finset.sum_congr rfl fun x _ ↦ by simp [hneg_iff x]
          simp only [(hpos_iff m).mpr horb, (hneg_iff m).mpr horb, ↓reduceIte, haP, haN]
          ring
        · have hdisj : ∀ x : Fin 65536, ¬(isSrcPos i x ∧ isSrcNeg i x) := fun x ⟨h1, h2⟩ ↦
            hsym (hpartEq_trans _ _ _ (hpartEq_symm _ _ h1.2) h2.2)
          have hcov : ∀ x : Fin 65536, orbLookup orbS x.val = i → isSrcPos i x ∨ isSrcNeg i x := fun x hx ↦ by
            rcases (hOrbS.2.2 x).2 with h1 | h2
            · exact Or.inl ⟨hx, hx ▸ h1⟩
            · exact Or.inr ⟨hx, hx ▸ h2⟩
          have hsum_eq : aPos i + aNeg i = aMass i := by
            dsimp only [aPos, aNeg, aMass]
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro x _
            by_cases hx : orbLookup orbS x.val = i
            · rcases hcov x hx with hp | hn
              · have hnn : ¬ isSrcNeg i x := fun h ↦ hdisj x ⟨hp, h⟩
                simp [hx, hp, hnn]
              · have hnp : ¬ isSrcPos i x := fun h ↦ hdisj x ⟨h, hn⟩
                simp [hx, hn, hnp]
            · simp [isSrcPos, isSrcNeg, hx]
          have h2P : 2 * aPos i = aMass i := by linarith [haPos_eq_Neg i hi]
          have h2N : 2 * aNeg i = aMass i := by linarith [haPos_eq_Neg i hi]
          rcases hcov m horb with hp | hn
          · have hnn : ¬ isSrcNeg i m := fun h ↦ hdisj m ⟨hp, h⟩
            simp [hp, hnn, h2P]
          · have hnp : ¬ isSrcPos i m := fun h ↦ hdisj m ⟨h, hn⟩
            simp [hn, hnp, h2N]
      · simp [isSrcPos, isSrcNeg, horb]
    have htgt_half_sum : ∀ j < nT, ∀ m : Fin 65536,
        ((if isTgtPos j m then wT m / (2 * bPos j) else 0) +
         (if isTgtNeg j m then wT m / (2 * bNeg j) else 0)) =
        if orbLookup orbT m.val = j then wT m / bMass j else 0 := by
      intro j hj m
      by_cases horb : orbLookup orbT m.val = j
      · simp only [horb, ↓reduceIte]
        by_cases hsym : partEq (repT.get j) (tauPart (repT.get j)) = true
        · have hpos_iff : ∀ x : Fin 65536, isTgtPos j x ↔ orbLookup orbT x.val = j := fun x ↦ by
            refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, ?_⟩⟩
            rcases (hOrbT.2.2 x).2 with h1 | h2
            · rwa [hx] at h1
            · rw [hx] at h2; exact hpartEq_trans _ _ _ h2 (hpartEq_symm _ _ hsym)
          have hneg_iff : ∀ x : Fin 65536, isTgtNeg j x ↔ orbLookup orbT x.val = j := fun x ↦ by
            refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, ?_⟩⟩
            exact hpartEq_trans _ _ _ ((hpos_iff x).mpr hx).2 hsym
          have hbP : bPos j = bMass j := Finset.sum_congr rfl fun x _ ↦ by simp [hpos_iff x]
          have hbN : bNeg j = bMass j := Finset.sum_congr rfl fun x _ ↦ by simp [hneg_iff x]
          simp only [(hpos_iff m).mpr horb, (hneg_iff m).mpr horb, ↓reduceIte, hbP, hbN]
          ring
        · have hdisj : ∀ x : Fin 65536, ¬(isTgtPos j x ∧ isTgtNeg j x) := fun x ⟨h1, h2⟩ ↦
            hsym (hpartEq_trans _ _ _ (hpartEq_symm _ _ h1.2) h2.2)
          have hcov : ∀ x : Fin 65536, orbLookup orbT x.val = j → isTgtPos j x ∨ isTgtNeg j x := fun x hx ↦ by
            rcases (hOrbT.2.2 x).2 with h1 | h2
            · exact Or.inl ⟨hx, hx ▸ h1⟩
            · exact Or.inr ⟨hx, hx ▸ h2⟩
          have hsum_eq : bPos j + bNeg j = bMass j := by
            dsimp only [bPos, bNeg, bMass]
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro x _
            by_cases hx : orbLookup orbT x.val = j
            · rcases hcov x hx with hp | hn
              · have hnn : ¬ isTgtNeg j x := fun h ↦ hdisj x ⟨hp, h⟩
                simp [hx, hp, hnn]
              · have hnp : ¬ isTgtPos j x := fun h ↦ hdisj x ⟨h, hn⟩
                simp [hx, hn, hnp]
            · simp [isTgtPos, isTgtNeg, hx]
          have h2P : 2 * bPos j = bMass j := by linarith [hbPos_eq_Neg j hj]
          have h2N : 2 * bNeg j = bMass j := by linarith [hbPos_eq_Neg j hj]
          rcases hcov m horb with hp | hn
          · have hnn : ¬ isTgtNeg j m := fun h ↦ hdisj m ⟨hp, h⟩
            simp [hp, hnn, h2P]
          · have hnp : ¬ isTgtPos j m := fun h ↦ hdisj m ⟨h, hn⟩
            simp [hn, hnp, h2N]
      · simp [isTgtPos, isTgtNeg, horb]
    -- Helper: sum of `f` over a list via `foldl`
    let arcPi (a : ℕ × ℕ × Bool × ℕ) (m₁ m₂ : Fin 65536) : ℝ :=
      let i := a.1; let j := a.2.1; let flip := a.2.2.1; let w := (a.2.2.2 : ℝ) / (D : ℝ)
      let p1 := if isSrcPos i m₁ then wS m₁ / aPos i else 0
      let n1 := if isSrcNeg i m₁ then wS m₁ / aNeg i else 0
      let p2 := if flip then (if isTgtNeg j m₂ then wT m₂ / bNeg j else 0)
                else (if isTgtPos j m₂ then wT m₂ / bPos j else 0)
      let n2 := if flip then (if isTgtPos j m₂ then wT m₂ / bPos j else 0)
                else (if isTgtNeg j m₂ then wT m₂ / bNeg j else 0)
      (w / 2) * (p1 * p2 + n1 * n2)
    let π (m₁ m₂ : Fin 65536) : ℝ := (arcs.map (fun a ↦ arcPi a m₁ m₂)).sum
    -- Helper: `aPos i = 0 → ∀ m, isSrcPos i m → wS m = 0`
    have haPos_zero : ∀ i m, aPos i = 0 → isSrcPos i m → wS m = 0 := fun i m h0 hm ↦ by
      have hle : (if isSrcPos i m then wS m else 0) ≤ aPos i :=
        Finset.single_le_sum (f := fun x ↦ if isSrcPos i x then wS x else 0)
          (fun x _ ↦ by split_ifs; exact hSnn x; exact le_rfl) (Finset.mem_univ m)
      simp only [hm, ↓reduceIte, h0] at hle
      exact le_antisymm hle (hSnn m)
    have haNeg_zero : ∀ i m, aNeg i = 0 → isSrcNeg i m → wS m = 0 := fun i m h0 hm ↦ by
      have hle : (if isSrcNeg i m then wS m else 0) ≤ aNeg i :=
        Finset.single_le_sum (f := fun x ↦ if isSrcNeg i x then wS x else 0)
          (fun x _ ↦ by split_ifs; exact hSnn x; exact le_rfl) (Finset.mem_univ m)
      simp only [hm, ↓reduceIte, h0] at hle
      exact le_antisymm hle (hSnn m)
    have hbPos_zero : ∀ j m, bPos j = 0 → isTgtPos j m → wT m = 0 := fun j m h0 hm ↦ by
      have hle : (if isTgtPos j m then wT m else 0) ≤ bPos j :=
        Finset.single_le_sum (f := fun x ↦ if isTgtPos j x then wT x else 0)
          (fun x _ ↦ by split_ifs; exact hTnn x; exact le_rfl) (Finset.mem_univ m)
      simp only [hm, ↓reduceIte, h0] at hle
      exact le_antisymm hle (hTnn m)
    have hbNeg_zero : ∀ j m, bNeg j = 0 → isTgtNeg j m → wT m = 0 := fun j m h0 hm ↦ by
      have hle : (if isTgtNeg j m then wT m else 0) ≤ bNeg j :=
        Finset.single_le_sum (f := fun x ↦ if isTgtNeg j x then wT x else 0)
          (fun x _ ↦ by split_ifs; exact hTnn x; exact le_rfl) (Finset.mem_univ m)
      simp only [hm, ↓reduceIte, h0] at hle
      exact le_antisymm hle (hTnn m)
    -- Flow conservation in ℝ
    have hfold_eq_sum : ∀ (l : List (ℕ × ℕ × Bool × ℕ)),
        ((l.foldl (fun acc x ↦ acc + x.2.2.2) 0 : ℕ) : ℝ) = (l.map (fun x ↦ (x.2.2.2 : ℝ))).sum := by
      intro l
      have haux : ∀ (l : List (ℕ × ℕ × Bool × ℕ)) (init : ℕ),
          ((l.foldl (fun acc x ↦ acc + x.2.2.2) init : ℕ) : ℝ) =
            (init : ℝ) + (l.map (fun x ↦ (x.2.2.2 : ℝ))).sum := by
        intro l; induction l with
        | nil => intro init; simp
        | cons x xs ih =>
          intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Nat.cast_add]; ring
      simpa using haux l 0
    have hsrc_bal : ∀ i < nS, (arcs.map (fun a ↦ if a.1 = i then (a.2.2.2 : ℝ) / (D : ℝ) else 0)).sum = aMass i := by
      intro i hi
      have hnat : (arcs.filter (fun a ↦ a.1 == i)).foldl (fun acc a ↦ acc + a.2.2.2) 0 =
          ∑ m : Fin 65536, if orbLookup orbS m.val = i then wS_int m.val else 0 := by
        have h1 := Tree16K.eq_of_beq hbeqS i (by omega)
        rw [hsOut i (by omega), Tree16K.get_zero, zero_add,
            accumOrbits_get orbS wS_int hboundS i (by omega)] at h1
        exact h1
      have hfilt_map : (arcs.map (fun a ↦ if a.1 = i then (a.2.2.2 : ℝ) / (D : ℝ) else 0)).sum =
          ((arcs.filter (fun a ↦ a.1 == i)).map (fun a ↦ (a.2.2.2 : ℝ))).sum / (D : ℝ) := by
        clear hnat
        induction arcs with
        | nil => simp
        | cons a rest ih =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
          by_cases h : a.1 = i
          · simp [h, add_div]
          · simp [h, beq_eq_false_iff_ne.mpr h]
      rw [hfilt_map, ← hfold_eq_sum, hnat]
      dsimp only [aMass]
      push_cast
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro m _; split_ifs <;> simp [hwS]
    have htgt_bal : ∀ j < nT, (arcs.map (fun a ↦ if a.2.1 = j then (a.2.2.2 : ℝ) / (D : ℝ) else 0)).sum = bMass j := by
      intro j hj
      have hnat : (arcs.filter (fun a ↦ a.2.1 == j)).foldl (fun acc a ↦ acc + a.2.2.2) 0 =
          ∑ m : Fin 65536, if orbLookup orbT m.val = j then wT_int m.val else 0 := by
        have h1 := Tree16K.eq_of_beq hbeqT j (by omega)
        rw [htOut j (by omega), Tree16K.get_zero, zero_add,
            accumOrbits_get orbT wT_int hboundT j (by omega)] at h1
        exact h1
      have hfilt_map : (arcs.map (fun a ↦ if a.2.1 = j then (a.2.2.2 : ℝ) / (D : ℝ) else 0)).sum =
          ((arcs.filter (fun a ↦ a.2.1 == j)).map (fun a ↦ (a.2.2.2 : ℝ))).sum / (D : ℝ) := by
        clear hnat
        induction arcs with
        | nil => simp
        | cons a rest ih =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons, ih]
          by_cases h : a.2.1 = j
          · simp [h, add_div]
          · simp [h, beq_eq_false_iff_ne.mpr h]
      rw [hfilt_map, ← hfold_eq_sum, hnat]
      dsimp only [bMass]
      push_cast
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl; intro m _; split_ifs <;> simp [hwT]
    refine ⟨hSnn, hSs, hTnn, hTs, π, ?_, ?_, ?_, ?_⟩
    · -- 1. `0 ≤ π m₁ m₂`
      intro m₁ m₂
      apply List.sum_nonneg
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨a, _, rfl⟩ := hx
      dsimp only [arcPi]
      have haP : 0 ≤ aPos a.1 := Finset.sum_nonneg fun x _ ↦ by split_ifs; exact hSnn x; exact le_rfl
      have haN : 0 ≤ aNeg a.1 := Finset.sum_nonneg fun x _ ↦ by split_ifs; exact hSnn x; exact le_rfl
      have hbP : 0 ≤ bPos a.2.1 := Finset.sum_nonneg fun x _ ↦ by split_ifs; exact hTnn x; exact le_rfl
      have hbN : 0 ≤ bNeg a.2.1 := Finset.sum_nonneg fun x _ ↦ by split_ifs; exact hTnn x; exact le_rfl
      have hp1 : 0 ≤ (if isSrcPos a.1 m₁ then wS m₁ / aPos a.1 else 0) := by
        split_ifs; exact div_nonneg (hSnn m₁) haP; exact le_rfl
      have hn1 : 0 ≤ (if isSrcNeg a.1 m₁ then wS m₁ / aNeg a.1 else 0) := by
        split_ifs; exact div_nonneg (hSnn m₁) haN; exact le_rfl
      have hp2 : 0 ≤ (if a.2.2.1 then if isTgtNeg a.2.1 m₂ then wT m₂ / bNeg a.2.1 else 0
                      else if isTgtPos a.2.1 m₂ then wT m₂ / bPos a.2.1 else 0) := by
        split_ifs; exact div_nonneg (hTnn m₂) hbN; exact le_rfl; exact div_nonneg (hTnn m₂) hbP; exact le_rfl
      have hn2 : 0 ≤ (if a.2.2.1 then if isTgtPos a.2.1 m₂ then wT m₂ / bPos a.2.1 else 0
                      else if isTgtNeg a.2.1 m₂ then wT m₂ / bNeg a.2.1 else 0) := by
        split_ifs; exact div_nonneg (hTnn m₂) hbP; exact le_rfl; exact div_nonneg (hTnn m₂) hbN; exact le_rfl
      exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg hp1 hp2) (mul_nonneg hn1 hn2))
    · -- 2. `π m₁ m₂ ≠ 0 → dom4 kS kT m₁ m₂`
      intro m₁ m₂ hne
      have hex : ∃ a ∈ arcs, arcPi a m₁ m₂ ≠ 0 := by
        by_contra hall; push Not at hall
        apply hne; dsimp only [π]
        exact List.sum_eq_zero fun x hx ↦ by
          simp only [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx; exact hall a ha
      obtain ⟨a, ha, hanz⟩ := hex
      obtain ⟨hai, haj, hple⟩ := harcs a ha
      apply dom4_of_partLe hmp
      dsimp only [arcPi] at hanz
      have hlt_rS : ∀ b ∈ repS.get a.1, b < 65536 := hOrbS.1 a.1 hai
      have hlt_rT : ∀ b ∈ repT.get a.2.1, b < 65536 := hOrbT.1 a.2.1 haj
      have hlt_trT : ∀ b ∈ tauPart (repT.get a.2.1), b < 65536 := by
        intro b hb; simp only [tauPart, List.mem_map] at hb
        obtain ⟨b0, hb0, rfl⟩ := hb; exact tauMask_lt b0 (hlt_rT b0 hb0)
      cases hfl : a.2.2.1
      · simp only [hfl, Bool.false_eq_true, ↓reduceIte] at hple hanz
        by_cases hp : isSrcPos a.1 m₁ ∧ isTgtPos a.2.1 m₂
        · have h1 := (Bool.and_eq_true_iff.mp hp.1.2).1
          have h2 := (Bool.and_eq_true_iff.mp hp.2.2).2
          exact partLe_trans (partLe_trans h1 hple) h2
        · by_cases hn : isSrcNeg a.1 m₁ ∧ isTgtNeg a.2.1 m₂
          · have h1 := (Bool.and_eq_true_iff.mp hn.1.2).1
            have h2 := (Bool.and_eq_true_iff.mp hn.2.2).2
            exact partLe_trans (partLe_trans h1 (partLe_tauPart hlt_rS hlt_rT hple)) h2
          · exfalso; apply hanz
            have h1 : (if isSrcPos a.1 m₁ then wS m₁ / aPos a.1 else 0) *
                (if isTgtPos a.2.1 m₂ then wT m₂ / bPos a.2.1 else 0) = 0 := by
              by_cases h : isSrcPos a.1 m₁
              · have h' : ¬ isTgtPos a.2.1 m₂ := fun h2 ↦ hp ⟨h, h2⟩
                simp [h, h']
              · simp [h]
            have h2 : (if isSrcNeg a.1 m₁ then wS m₁ / aNeg a.1 else 0) *
                (if isTgtNeg a.2.1 m₂ then wT m₂ / bNeg a.2.1 else 0) = 0 := by
              by_cases h : isSrcNeg a.1 m₁
              · have h' : ¬ isTgtNeg a.2.1 m₂ := fun h2 ↦ hn ⟨h, h2⟩
                simp [h, h']
              · simp [h]
            rw [h1, h2, add_zero, mul_zero]
      · simp only [hfl, ↓reduceIte] at hple hanz
        by_cases hp : isSrcPos a.1 m₁ ∧ isTgtNeg a.2.1 m₂
        · have h1 := (Bool.and_eq_true_iff.mp hp.1.2).1
          have h2 := (Bool.and_eq_true_iff.mp hp.2.2).2
          exact partLe_trans (partLe_trans h1 hple) h2
        · by_cases hn : isSrcNeg a.1 m₁ ∧ isTgtPos a.2.1 m₂
          · have h1 := (Bool.and_eq_true_iff.mp hn.1.2).1
            have h2 := (Bool.and_eq_true_iff.mp hn.2.2).2
            have hple' := partLe_tauPart hlt_rS hlt_trT hple
            rw [tauPart_invol hlt_rT] at hple'
            exact partLe_trans (partLe_trans h1 hple') h2
          · exfalso; apply hanz
            have h1 : (if isSrcPos a.1 m₁ then wS m₁ / aPos a.1 else 0) *
                (if isTgtNeg a.2.1 m₂ then wT m₂ / bNeg a.2.1 else 0) = 0 := by
              by_cases h : isSrcPos a.1 m₁
              · have h' : ¬ isTgtNeg a.2.1 m₂ := fun h2 ↦ hp ⟨h, h2⟩
                simp [h, h']
              · simp [h]
            have h2 : (if isSrcNeg a.1 m₁ then wS m₁ / aNeg a.1 else 0) *
                (if isTgtPos a.2.1 m₂ then wT m₂ / bPos a.2.1 else 0) = 0 := by
              by_cases h : isSrcNeg a.1 m₁
              · have h' : ¬ isTgtPos a.2.1 m₂ := fun h2 ↦ hn ⟨h, h2⟩
                simp [h, h']
              · simp [h]
            rw [h1, h2, add_zero, mul_zero]
    · -- 3. Source marginal `∑ m₂, π m₁ m₂ = wS m₁`
      intro m₁
      have hswap : ∑ m₂ : Fin 65536, π m₁ m₂ = (arcs.map (fun a ↦ ∑ m₂ : Fin 65536, arcPi a m₁ m₂)).sum := by
        dsimp only [π]
        induction arcs with
        | nil => simp
        | cons a rest ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
      rw [hswap]
      have harc_sum : ∀ a ∈ arcs, ∑ m₂ : Fin 65536, arcPi a m₁ m₂ =
          if a.1 = orbLookup orbS m₁.val then ((a.2.2.2 : ℝ) / (D : ℝ)) * (wS m₁ / aMass a.1) else 0 := by
        intro a ha
        obtain ⟨hai, haj, _⟩ := harcs a ha
        by_cases hbm : bMass a.2.1 = 0
        · -- If `bMass a.2.1 = 0`, then `a.2.2.2 = 0` because all arc weights are ≥ 0 and sum to `bMass a.2.1 = 0`!
          have h0 : (a.2.2.2 : ℝ) / (D : ℝ) = 0 := by
            have hle : (a.2.2.2 : ℝ) / (D : ℝ) ≤
                (arcs.map (fun x ↦ if x.2.1 = a.2.1 then (x.2.2.2 : ℝ) / (D : ℝ) else 0)).sum := by
              have hmem : (a.2.2.2 : ℝ) / (D : ℝ) ∈ arcs.map (fun x ↦ if x.2.1 = a.2.1 then (x.2.2.2 : ℝ) / (D : ℝ) else 0) :=
                List.mem_map.mpr ⟨a, ha, by simp⟩
              exact List.single_le_sum (fun y hy ↦ by
                simp only [List.mem_map] at hy; obtain ⟨x, _, rfl⟩ := hy; split_ifs <;> positivity) _ hmem
            rw [htgt_bal a.2.1 haj, hbm] at hle
            exact le_antisymm hle (by positivity)
          simp [arcPi, h0]
        · have hbP_ne : bPos a.2.1 ≠ 0 := by
            intro h0
            have hbN0 : bNeg a.2.1 = 0 := (hbPos_eq_Neg a.2.1 haj).symm.trans h0
            apply hbm; dsimp only [bMass]
            apply Finset.sum_eq_zero; intro x _
            split_ifs with hx
            · rcases (hOrbT.2.2 x).2 with h1 | h2
              · exact hbPos_zero a.2.1 x h0 ⟨hx, hx ▸ h1⟩
              · exact hbNeg_zero a.2.1 x hbN0 ⟨hx, hx ▸ h2⟩
            · rfl
          have hbN_ne : bNeg a.2.1 ≠ 0 := by rwa [← hbPos_eq_Neg a.2.1 haj]
          have hsumP : (∑ m₂ : Fin 65536, if isTgtPos a.2.1 m₂ then wT m₂ / bPos a.2.1 else 0) = 1 := by
            have : (∑ m₂ : Fin 65536, if isTgtPos a.2.1 m₂ then wT m₂ / bPos a.2.1 else 0) = bPos a.2.1 / bPos a.2.1 := by
              dsimp only [bPos]; rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro x _; split_ifs <;> simp
            rw [this, div_self hbP_ne]
          have hsumN : (∑ m₂ : Fin 65536, if isTgtNeg a.2.1 m₂ then wT m₂ / bNeg a.2.1 else 0) = 1 := by
            have : (∑ m₂ : Fin 65536, if isTgtNeg a.2.1 m₂ then wT m₂ / bNeg a.2.1 else 0) = bNeg a.2.1 / bNeg a.2.1 := by
              dsimp only [bNeg]; rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro x _; split_ifs <;> simp
            rw [this, div_self hbN_ne]
          dsimp only [arcPi]
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          have h1 : (∑ m₂ : Fin 65536, if a.2.2.1 = true then if isTgtNeg a.2.1 m₂ then wT m₂ / bNeg a.2.1 else 0
              else if isTgtPos a.2.1 m₂ then wT m₂ / bPos a.2.1 else 0) = 1 := by
            cases a.2.2.1 <;> simp [hsumP, hsumN]
          have h2 : (∑ m₂ : Fin 65536, if a.2.2.1 = true then if isTgtPos a.2.1 m₂ then wT m₂ / bPos a.2.1 else 0
              else if isTgtNeg a.2.1 m₂ then wT m₂ / bNeg a.2.1 else 0) = 1 := by
            cases a.2.2.1 <;> simp [hsumP, hsumN]
          rw [h1, h2, mul_one, mul_one]
          have hcomb := hsrc_half_sum a.1 hai m₁
          have hcalc : ((a.2.2.2 : ℝ) / (D : ℝ) / 2) *
              ((if isSrcPos a.1 m₁ then wS m₁ / aPos a.1 else 0) +
               (if isSrcNeg a.1 m₁ then wS m₁ / aNeg a.1 else 0)) =
              ((a.2.2.2 : ℝ) / (D : ℝ)) *
              ((if isSrcPos a.1 m₁ then wS m₁ / (2 * aPos a.1) else 0) +
               (if isSrcNeg a.1 m₁ then wS m₁ / (2 * aNeg a.1) else 0)) := by
            split_ifs <;> ring
          rw [hcalc, hcomb]
          by_cases hEq : a.1 = orbLookup orbS m₁.val
          · simp only [hEq, ↓reduceIte]
          · simp only [hEq, ↓reduceIte, Ne.symm hEq, mul_zero]
      have hmap_eq : arcs.map (fun a ↦ ∑ m₂ : Fin 65536, arcPi a m₁ m₂) =
          arcs.map (fun a ↦ (if a.1 = orbLookup orbS m₁.val then (a.2.2.2 : ℝ) / (D : ℝ) else 0) *
            (wS m₁ / aMass (orbLookup orbS m₁.val))) := by
        apply List.map_congr_left
        intro a ha
        rw [harc_sum a ha]
        by_cases hEq : a.1 = orbLookup orbS m₁.val
        · simp [hEq]
        · simp [hEq]
      rw [hmap_eq]
      have hmul_sum : ∀ (l : List (ℕ × ℕ × Bool × ℕ)) (c : ℝ),
          (l.map (fun a ↦ (if a.1 = orbLookup orbS m₁.val then (a.2.2.2 : ℝ) / (D : ℝ) else 0) * c)).sum =
            (l.map (fun a ↦ if a.1 = orbLookup orbS m₁.val then (a.2.2.2 : ℝ) / (D : ℝ) else 0)).sum * c := by
        intro l c; induction l with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      rw [hmul_sum, hsrc_bal _ (hOrbS.2.2 m₁).1]
      by_cases ha0 : aMass (orbLookup orbS m₁.val) = 0
      · have hw0 : wS m₁ = 0 := by
          have hle : wS m₁ ≤ aMass (orbLookup orbS m₁.val) := by
            have := Finset.single_le_sum (f := fun x ↦ if orbLookup orbS x.val = orbLookup orbS m₁.val then wS x else 0)
              (fun x _ ↦ by split_ifs; exact hSnn x; exact le_rfl) (Finset.mem_univ m₁)
            simpa using this
          linarith [hSnn m₁]
        simp [ha0, hw0]
      · exact mul_div_cancel₀ _ ha0
    · -- 4. Target marginal `∑ m₁, π m₁ m₂ = wT m₂`
      intro m₂
      have hswap : ∑ m₁ : Fin 65536, π m₁ m₂ = (arcs.map (fun a ↦ ∑ m₁ : Fin 65536, arcPi a m₁ m₂)).sum := by
        dsimp only [π]
        induction arcs with
        | nil => simp
        | cons a rest ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
      rw [hswap]
      have harc_sum : ∀ a ∈ arcs, ∑ m₁ : Fin 65536, arcPi a m₁ m₂ =
          if a.2.1 = orbLookup orbT m₂.val then ((a.2.2.2 : ℝ) / (D : ℝ)) * (wT m₂ / bMass a.2.1) else 0 := by
        intro a ha
        obtain ⟨hai, haj, _⟩ := harcs a ha
        by_cases ham : aMass a.1 = 0
        · have h0 : (a.2.2.2 : ℝ) / (D : ℝ) = 0 := by
            have hle : (a.2.2.2 : ℝ) / (D : ℝ) ≤
                (arcs.map (fun x ↦ if x.1 = a.1 then (x.2.2.2 : ℝ) / (D : ℝ) else 0)).sum := by
              have hmem : (a.2.2.2 : ℝ) / (D : ℝ) ∈ arcs.map (fun x ↦ if x.1 = a.1 then (x.2.2.2 : ℝ) / (D : ℝ) else 0) :=
                List.mem_map.mpr ⟨a, ha, by simp⟩
              exact List.single_le_sum (fun y hy ↦ by
                simp only [List.mem_map] at hy; obtain ⟨x, _, rfl⟩ := hy; split_ifs <;> positivity) _ hmem
            rw [hsrc_bal a.1 hai, ham] at hle
            exact le_antisymm hle (by positivity)
          simp [arcPi, h0]
        · have haP_ne : aPos a.1 ≠ 0 := by
            intro h0
            have haN0 : aNeg a.1 = 0 := (haPos_eq_Neg a.1 hai).symm.trans h0
            apply ham; dsimp only [aMass]
            apply Finset.sum_eq_zero; intro x _
            split_ifs with hx
            · rcases (hOrbS.2.2 x).2 with h1 | h2
              · exact haPos_zero a.1 x h0 ⟨hx, hx ▸ h1⟩
              · exact haNeg_zero a.1 x haN0 ⟨hx, hx ▸ h2⟩
            · rfl
          have haN_ne : aNeg a.1 ≠ 0 := by rwa [← haPos_eq_Neg a.1 hai]
          have hsumP : (∑ m₁ : Fin 65536, if isSrcPos a.1 m₁ then wS m₁ / aPos a.1 else 0) = 1 := by
            have : (∑ m₁ : Fin 65536, if isSrcPos a.1 m₁ then wS m₁ / aPos a.1 else 0) = aPos a.1 / aPos a.1 := by
              dsimp only [aPos]; rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro x _; split_ifs <;> simp
            rw [this, div_self haP_ne]
          have hsumN : (∑ m₁ : Fin 65536, if isSrcNeg a.1 m₁ then wS m₁ / aNeg a.1 else 0) = 1 := by
            have : (∑ m₁ : Fin 65536, if isSrcNeg a.1 m₁ then wS m₁ / aNeg a.1 else 0) = aNeg a.1 / aNeg a.1 := by
              dsimp only [aNeg]; rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro x _; split_ifs <;> simp
            rw [this, div_self haN_ne]
          dsimp only [arcPi]
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
              hsumP, hsumN, one_mul, one_mul]
          have hcomb := htgt_half_sum a.2.1 haj m₂
          have hcalc : ((a.2.2.2 : ℝ) / (D : ℝ) / 2) *
              ((if a.2.2.1 = true then if isTgtNeg a.2.1 m₂ then wT m₂ / bNeg a.2.1 else 0
                else if isTgtPos a.2.1 m₂ then wT m₂ / bPos a.2.1 else 0) +
               (if a.2.2.1 = true then if isTgtPos a.2.1 m₂ then wT m₂ / bPos a.2.1 else 0
                else if isTgtNeg a.2.1 m₂ then wT m₂ / bNeg a.2.1 else 0)) =
              ((a.2.2.2 : ℝ) / (D : ℝ)) *
              ((if isTgtPos a.2.1 m₂ then wT m₂ / (2 * bPos a.2.1) else 0) +
               (if isTgtNeg a.2.1 m₂ then wT m₂ / (2 * bNeg a.2.1) else 0)) := by
            cases a.2.2.1 <;> split_ifs <;> ring
          rw [hcalc, hcomb]
          by_cases hEq : a.2.1 = orbLookup orbT m₂.val
          · simp only [hEq, ↓reduceIte]
          · simp only [hEq, ↓reduceIte, Ne.symm hEq, mul_zero]
      have hmap_eq : arcs.map (fun a ↦ ∑ m₁ : Fin 65536, arcPi a m₁ m₂) =
          arcs.map (fun a ↦ (if a.2.1 = orbLookup orbT m₂.val then (a.2.2.2 : ℝ) / (D : ℝ) else 0) *
            (wT m₂ / bMass (orbLookup orbT m₂.val))) := by
        apply List.map_congr_left
        intro a ha
        rw [harc_sum a ha]
        by_cases hEq : a.2.1 = orbLookup orbT m₂.val
        · simp [hEq]
        · simp [hEq]
      rw [hmap_eq]
      have hmul_sum : ∀ (l : List (ℕ × ℕ × Bool × ℕ)) (c : ℝ),
          (l.map (fun a ↦ (if a.2.1 = orbLookup orbT m₂.val then (a.2.2.2 : ℝ) / (D : ℝ) else 0) * c)).sum =
            (l.map (fun a ↦ if a.2.1 = orbLookup orbT m₂.val then (a.2.2.2 : ℝ) / (D : ℝ) else 0)).sum * c := by
        intro l c; induction l with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
      rw [hmul_sum, htgt_bal _ (hOrbT.2.2 m₂).1]
      by_cases hb0 : bMass (orbLookup orbT m₂.val) = 0
      · have hw0 : wT m₂ = 0 := by
          have hle : wT m₂ ≤ bMass (orbLookup orbT m₂.val) := by
            have := Finset.single_le_sum (f := fun x ↦ if orbLookup orbT x.val = orbLookup orbT m₂.val then wT x else 0)
              (fun x _ ↦ by split_ifs; exact hTnn x; exact le_rfl) (Finset.mem_univ m₂)
            simpa using this
          linarith [hTnn m₂]
        simp [hb0, hw0]
      · exact mul_div_cancel₀ _ hb0

end SquareSite.Upper.OrbitTransport
