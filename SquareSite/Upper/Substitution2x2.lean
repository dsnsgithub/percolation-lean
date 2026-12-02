module

public import SquareSite.Upper.JSharpness
public import SquareSite.Core.Cylinder
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Two-step 2×2 substitution upper bound `p_c(S) ≤ 679493 / 1000000`

Implements Wierman's 2-step 2×2 tile substitution chain:
  `J(5000001 / 10000000) → H(146667 / 250000) → S(679493 / 1000000)`
using an explicit closed-form symmetric rational transport on the 16 configurations of a
2×2 tile `{0, 1}²`, verified in exact rational arithmetic via `decide +kernel`.

Combined with `jTheta_pos_of_gt_half` (`p_c(J) ≤ 1/2`), this proves
`(criticalProbability : ℝ) ≤ 679493 / 1000000`.
-/

@[expose] public section

open Set MeasureTheory Filter
open scoped Topology unitInterval BigOperators ENNReal

namespace SquareSite.Upper

/-! ### 2×2 tile masks and the `K₄ ⪯ C₄` connection order -/

/-- Bit `i` of a 4-bit mask `m : Fin 16`.
Corners of a 2×2 tile are ordered counter-clockwise: `0=(0,0), 1=(1,0), 2=(1,1), 3=(0,1)`. -/
def bit4 (m : Fin 16) (i : Fin 4) : Bool :=
  ((m.val >>> i.val) &&& 1) == 1

/-- Number of open sites in a 4-bit mask. -/
def pop4 (m : Fin 16) : ℕ :=
  (bit4 m 0).toNat + (bit4 m 1).toNat + (bit4 m 2).toNat + (bit4 m 3).toNat

/-- `K4_le_C4 m1 m2` holds iff every open site in `m1` is open in `m2` and every pair of
open sites in `m1` (adjacent in `K₄`) lies in the same open `C₄`-component of `m2`. -/
def K4_le_C4 (m1 m2 : Fin 16) : Bool :=
  ((m1.val &&& m2.val) == m1.val) &&
  (!(bit4 m1 0 && bit4 m1 2) || (bit4 m2 1 || bit4 m2 3)) &&
  (!(bit4 m1 1 && bit4 m1 3) || (bit4 m2 0 || bit4 m2 2))

/-- Exact i.i.d. Bernoulli(p) probability of a 4-bit mask `m`. -/
def bern4 (p : ℚ) (m : Fin 16) : ℚ :=
  p ^ (pop4 m) * (1 - p) ^ (4 - pop4 m)

/-- Exact closed-form symmetric rational transport from `K₄(p)` to `C₄(u)` on a 2×2 tile. -/
def tileTransport (p u : ℚ) (m1 m2 : Fin 16) : ℚ :=
  let R3 := u ^ 3 * (1 - u) - p ^ 3 * (1 - p)
  let M2opp := p ^ 2 * (1 - p) ^ 2
  let a := min R3 (M2opp / 2)
  let b := M2opp - 2 * a
  let R3p := R3 - a
  let E2 := p ^ 2 * (1 - p) ^ 2 - u ^ 2 * (1 - u) ^ 2
  let c := min (R3p / 2) (E2 / 2)
  let d := E2 - 2 * c
  let R3pp := R3p - 2 * c
  let E1 := p * (1 - p) ^ 3 - u * (1 - u) ^ 3
  let cap2opp := u ^ 2 * (1 - u) ^ 2 / 2
  let e1 := min E1 cap2opp
  let rem1 := E1 - e1
  let e3 := min (rem1 / 3) (R3pp / 4)
  let e4 := rem1 - 3 * e3
  let nz (x y : Fin 16) : ℚ :=
    match x.val with
    | 15 => if y.val = 15 then p ^ 4 else 0
    | 7 | 11 | 13 | 14 => if y.val = x.val then p ^ 3 * (1 - p) else 0
    | 5 => if y.val = 7 ∨ y.val = 13 then a else if y.val = 15 then b else 0
    | 10 => if y.val = 11 ∨ y.val = 14 then a else if y.val = 15 then b else 0
    | 3 | 6 | 12 | 9 =>
        if y.val = x.val then u ^ 2 * (1 - u) ^ 2
        else if (y.val = 7 ∨ y.val = 11 ∨ y.val = 13 ∨ y.val = 14) ∧ (x.val &&& y.val = x.val) then c
        else if y.val = 15 then d
        else 0
    | 1 | 2 | 4 | 8 =>
        let opp := if x.val = 1 ∨ x.val = 4 then 5 else 10
        if y.val = x.val then u * (1 - u) ^ 3
        else if y.val = opp then e1
        else if (y.val = 7 ∨ y.val = 11 ∨ y.val = 13 ∨ y.val = 14) ∧ (x.val &&& y.val = x.val) then e3
        else if y.val = 15 then e4
        else 0
    | _ => 0
  if m1.val = 0 then
    bern4 u m2 - ∑ x : Fin 16, if x.val = 0 then 0 else nz x m2
  else
    nz m1 m2

/-- Certificate that `tileTransport p u` is a valid coupling from `K₄(p)` to `C₄(u)`. -/
abbrev ValidTransport (p u : ℚ) : Prop :=
  (∀ m1 m2 : Fin 16, 0 ≤ tileTransport p u m1 m2 ∧
    (tileTransport p u m1 m2 = 0 ∨ K4_le_C4 m1 m2 = true)) ∧
  (∀ m1 : Fin 16, ∑ m2 : Fin 16, tileTransport p u m1 m2 = bern4 p m1) ∧
  (∀ m2 : Fin 16, ∑ m1 : Fin 16, tileTransport p u m1 m2 = bern4 u m2)

abbrev P_rat : ℚ := 5000001 / 10000000
abbrev u1_rat : ℚ := 146667 / 250000
abbrev u2_rat : ℚ := 679493 / 1000000

theorem validTransport_step1 : ValidTransport P_rat u1_rat := by
  decide +kernel

theorem validTransport_step2 : ValidTransport u1_rat u2_rat := by
  decide +kernel

/-! ### 2×2 tiling of `ℤ²` and single-step path lifting -/

/-- The 4 corners of tile `k : Site` with offset `sh : Site`. -/
def tileCoord (sh : Site) (k : Site) (i : Fin 4) : Site :=
  match i with
  | 0 => (2 * k.1 + sh.1, 2 * k.2 + sh.2)
  | 1 => (2 * k.1 + 1 + sh.1, 2 * k.2 + sh.2)
  | 2 => (2 * k.1 + 1 + sh.1, 2 * k.2 + 1 + sh.2)
  | 3 => (2 * k.1 + sh.1, 2 * k.2 + 1 + sh.2)

/-- Inverse of `tileCoord sh`: recover the tile index and corner index of `z`. -/
def invTile (sh : Site) (z : Site) : Site × Fin 4 :=
  let dx := z.1 - sh.1
  let dy := z.2 - sh.2
  let k : Site := (dx / 2, dy / 2)
  let i : Fin 4 :=
    if dx % 2 = 0 then (if dy % 2 = 0 then 0 else 3)
    else (if dy % 2 = 0 then 1 else 2)
  (k, i)

theorem tileCoord_invTile (sh z : Site) :
    tileCoord sh (invTile sh z).1 (invTile sh z).2 = z := by
  rcases sh with ⟨sx, sy⟩; rcases z with ⟨x, y⟩
  unfold invTile
  dsimp only
  split_ifs <;> simp [tileCoord] <;> omega

theorem invTile_tileCoord (sh k : Site) (i : Fin 4) :
    invTile sh (tileCoord sh k i) = (k, i) := by
  rcases sh with ⟨sx, sy⟩; rcases k with ⟨kx, ky⟩
  match i with
  | 0 | 1 | 2 | 3 =>
    simp only [tileCoord, invTile]
    split_ifs <;> simp <;> omega

/-- Equivalence `Site × Fin 4 ≃ Site` given by the 2×2 tiling at offset `sh`. -/
def tileEquiv (sh : Site) : Site × Fin 4 ≃ Site where
  toFun ki := tileCoord sh ki.1 ki.2
  invFun := invTile sh
  left_inv ki := invTile_tileCoord sh ki.1 ki.2
  right_inv z := tileCoord_invTile sh z

/-- Projection of a coupled tile configuration onto the source occupation field. -/
def projSrc (sh : Site) (ω : Site → Fin 16 × Fin 16) (z : Site) : Bool :=
  bit4 (ω (invTile sh z).1).1 (invTile sh z).2

/-- Projection of a coupled tile configuration onto the target occupation field. -/
def projTgt (sh : Site) (ω : Site → Fin 16 × Fin 16) (z : Site) : Bool :=
  bit4 (ω (invTile sh z).1).2 (invTile sh z).2

private theorem bit4_imp_of_K4_le_C4 :
    ∀ m1 m2 : Fin 16, K4_le_C4 m1 m2 = true → ∀ i : Fin 4, bit4 m1 i = true → bit4 m2 i = true := by
  decide

private theorem diag02_of_K4_le_C4 :
    ∀ m1 m2 : Fin 16, K4_le_C4 m1 m2 = true → bit4 m1 0 = true → bit4 m1 2 = true →
      bit4 m2 1 = true ∨ bit4 m2 3 = true := by
  decide

private theorem diag13_of_K4_le_C4 :
    ∀ m1 m2 : Fin 16, K4_le_C4 m1 m2 = true → bit4 m1 1 = true → bit4 m1 3 = true →
      bit4 m2 0 = true ∨ bit4 m2 2 = true := by
  decide

private theorem j_diff_h {x y u t : ℤ}
    (he : (u, t) ∈ jNeighbors (x, y)) (hH : (u, t) ∉ hNeighbors (x, y)) :
    (x % 2 = 0 ∧ y % 2 = 0 ∧ u = x + 1 ∧ t = y + 1) ∨
    (x % 2 = 1 ∧ y % 2 = 1 ∧ u = x - 1 ∧ t = y - 1) ∨
    (x % 2 = 1 ∧ y % 2 = 0 ∧ u = x - 1 ∧ t = y + 1) ∨
    (x % 2 = 0 ∧ y % 2 = 1 ∧ u = x + 1 ∧ t = y - 1) := by
  have hnb : (u, t) ∉ neighbors (x, y) := fun h ↦ hH (neighbors_subset_hNeighbors _ h)
  have hdiag : (u, t) = (x + 1, y + 1) ∧ (x + y) % 2 = 0 ∨
               (u, t) = (x - 1, y - 1) ∧ (x + y) % 2 = 0 ∨
               (u, t) = (x - 1, y + 1) ∧ (x + y) % 2 ≠ 0 ∨
               (u, t) = (x + 1, y - 1) ∧ (x + y) % 2 ≠ 0 := by
    unfold jNeighbors at he
    split_ifs at he with hp
    · simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with h | h | h | h | h | h
      · exact absurd (by rw [h]; simp [neighbors]) hnb
      · exact absurd (by rw [h]; simp [neighbors]) hnb
      · exact absurd (by rw [h]; simp [neighbors]) hnb
      · exact absurd (by rw [h]; simp [neighbors]) hnb
      · exact Or.inl ⟨h, hp⟩
      · exact Or.inr (Or.inl ⟨h, hp⟩)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with h | h | h | h | h | h
      · exact absurd (by rw [h]; simp [neighbors]) hnb
      · exact absurd (by rw [h]; simp [neighbors]) hnb
      · exact absurd (by rw [h]; simp [neighbors]) hnb
      · exact absurd (by rw [h]; simp [neighbors]) hnb
      · exact Or.inr (Or.inr (Or.inl ⟨h, hp⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h, hp⟩))
  rcases hdiag with ⟨h, hp⟩ | ⟨h, hp⟩ | ⟨h, hp⟩ | ⟨h, hp⟩
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    by_cases hx : x % 2 = 0
    · exact Or.inl ⟨hx, by omega, rfl, rfl⟩
    · exfalso; apply hH; unfold hNeighbors; apply Finset.mem_union_right
      rw [ite_eq_left ⟨by omega, by omega⟩]; simp
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    by_cases hx : x % 2 = 1
    · exact Or.inr (Or.inl ⟨hx, by omega, rfl, rfl⟩)
    · exfalso; apply hH; unfold hNeighbors; apply Finset.mem_union_right
      rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩]; simp
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    by_cases hx : x % 2 = 1
    · exact Or.inr (Or.inr (Or.inl ⟨hx, by omega, rfl, rfl⟩))
    · exfalso; apply hH; unfold hNeighbors; apply Finset.mem_union_right
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩]; simp
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    by_cases hx : x % 2 = 0
    · exact Or.inr (Or.inr (Or.inr ⟨hx, by omega, rfl, rfl⟩))
    · exfalso; apply hH; unfold hNeighbors; apply Finset.mem_union_right
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; simp

/-- If `K4_le_C4` holds on every even–even 2×2 tile (`sh = (0,0)`), then every open `J`-path
from `(0,0)` yields an open `H`-path from `(0,0)` to the same vertex. -/
theorem jPath_to_hPath {ω : Site → Fin 16 × Fin 16}
    (hgood : ∀ k : Site, K4_le_C4 (ω k).1 (ω k).2 = true)
    {z : Site} (h : FiniteRange.Path jNeighbors (projSrc (0, 0) ω) z) :
    FiniteRange.Path hNeighbors (projTgt (0, 0) ω) z := by
  have hopen : ∀ v, projSrc (0, 0) ω v = true → projTgt (0, 0) ω v = true := fun v hv ↦
    bit4_imp_of_K4_le_C4 _ _ (hgood _) _ hv
  induction h with
  | origin ho => exact .origin (hopen _ ho)
  | @step v w hprev he ho ih =>
    by_cases hH : w ∈ hNeighbors v
    · exact .step ih hH (hopen w ho)
    · have hv_open : projSrc (0, 0) ω v = true := hprev.isOpen
      rcases v with ⟨x, y⟩; rcases w with ⟨u, t⟩
      rcases j_diff_h he hH with ⟨hx, hy, rfl, rfl⟩ | ⟨hx, hy, rfl, rfl⟩ |
          ⟨hx, hy, rfl, rfl⟩ | ⟨hx, hy, rfl, rfl⟩
      · let k : Site := (x / 2, y / 2)
        have h0 : invTile (0, 0) (x, y) = (k, 0) := by simp [invTile, k, hx, hy]
        have h2 : invTile (0, 0) (x + 1, y + 1) = (k, 2) := by
          simp [invTile, k]; split_ifs <;> simp <;> omega
        have hb0 : bit4 (ω k).1 0 = true := by simpa [projSrc, h0] using hv_open
        have hb2 : bit4 (ω k).1 2 = true := by simpa [projSrc, h2] using ho
        rcases diag02_of_K4_le_C4 _ _ (hgood k) hb0 hb2 with hb1 | hb3
        · have h1 : invTile (0, 0) (x + 1, y) = (k, 1) := by
            simp [invTile, k]; split_ifs <;> simp <;> omega
          have hm1 : projTgt (0, 0) ω (x + 1, y) = true := by simpa [projTgt, h1] using hb1
          exact .step (.step ih (neighbors_subset_hNeighbors _ (by simp [neighbors])) hm1)
            (neighbors_subset_hNeighbors _ (by simp [neighbors])) (hopen _ ho)
        · have h3 : invTile (0, 0) (x, y + 1) = (k, 3) := by
            simp [invTile, k]; split_ifs <;> simp <;> omega
          have hm3 : projTgt (0, 0) ω (x, y + 1) = true := by simpa [projTgt, h3] using hb3
          exact .step (.step ih (neighbors_subset_hNeighbors _ (by simp [neighbors])) hm3)
            (neighbors_subset_hNeighbors _ (by simp [neighbors])) (hopen _ ho)
      · let k : Site := (x / 2, y / 2)
        have h2 : invTile (0, 0) (x, y) = (k, 2) := by
          simp [invTile, k]; split_ifs <;> simp <;> omega
        have h0 : invTile (0, 0) (x - 1, y - 1) = (k, 0) := by
          simp [invTile, k]; split_ifs <;> simp <;> omega
        have hb2 : bit4 (ω k).1 2 = true := by simpa [projSrc, h2] using hv_open
        have hb0 : bit4 (ω k).1 0 = true := by simpa [projSrc, h0] using ho
        rcases diag02_of_K4_le_C4 _ _ (hgood k) hb0 hb2 with hb1 | hb3
        · have h1 : invTile (0, 0) (x, y - 1) = (k, 1) := by
            simp [invTile, k]; split_ifs <;> simp <;> omega
          have hm1 : projTgt (0, 0) ω (x, y - 1) = true := by simpa [projTgt, h1] using hb1
          exact .step (.step ih (neighbors_subset_hNeighbors _ (by simp [neighbors])) hm1)
            (neighbors_subset_hNeighbors _ (by simp [neighbors])) (hopen _ ho)
        · have h3 : invTile (0, 0) (x - 1, y) = (k, 3) := by
            simp [invTile, k]; split_ifs <;> simp <;> omega
          have hm3 : projTgt (0, 0) ω (x - 1, y) = true := by simpa [projTgt, h3] using hb3
          exact .step (.step ih (neighbors_subset_hNeighbors _ (by simp [neighbors])) hm3)
            (neighbors_subset_hNeighbors _ (by simp [neighbors])) (hopen _ ho)
      · let k : Site := (x / 2, y / 2)
        have h1 : invTile (0, 0) (x, y) = (k, 1) := by
          simp [invTile, k]; split_ifs <;> simp <;> omega
        have h3 : invTile (0, 0) (x - 1, y + 1) = (k, 3) := by
          simp [invTile, k]; split_ifs <;> simp <;> omega
        have hb1 : bit4 (ω k).1 1 = true := by simpa [projSrc, h1] using hv_open
        have hb3 : bit4 (ω k).1 3 = true := by simpa [projSrc, h3] using ho
        rcases diag13_of_K4_le_C4 _ _ (hgood k) hb1 hb3 with hb0 | hb2
        · have h0 : invTile (0, 0) (x - 1, y) = (k, 0) := by
            simp [invTile, k]; split_ifs <;> simp <;> omega
          have hm0 : projTgt (0, 0) ω (x - 1, y) = true := by simpa [projTgt, h0] using hb0
          exact .step (.step ih (neighbors_subset_hNeighbors _ (by simp [neighbors])) hm0)
            (neighbors_subset_hNeighbors _ (by simp [neighbors])) (hopen _ ho)
        · have h2 : invTile (0, 0) (x, y + 1) = (k, 2) := by
            simp [invTile, k]; split_ifs <;> simp <;> omega
          have hm2 : projTgt (0, 0) ω (x, y + 1) = true := by simpa [projTgt, h2] using hb2
          exact .step (.step ih (neighbors_subset_hNeighbors _ (by simp [neighbors])) hm2)
            (neighbors_subset_hNeighbors _ (by simp [neighbors])) (hopen _ ho)
      · let k : Site := (x / 2, y / 2)
        have h3 : invTile (0, 0) (x, y) = (k, 3) := by
          simp [invTile, k]; split_ifs <;> simp <;> omega
        have h1 : invTile (0, 0) (x + 1, y - 1) = (k, 1) := by
          simp [invTile, k]; split_ifs <;> simp <;> omega
        have hb3 : bit4 (ω k).1 3 = true := by simpa [projSrc, h3] using hv_open
        have hb1 : bit4 (ω k).1 1 = true := by simpa [projSrc, h1] using ho
        rcases diag13_of_K4_le_C4 _ _ (hgood k) hb1 hb3 with hb0 | hb2
        · have h0 : invTile (0, 0) (x, y - 1) = (k, 0) := by
            simp [invTile, k]; split_ifs <;> simp <;> omega
          have hm0 : projTgt (0, 0) ω (x, y - 1) = true := by simpa [projTgt, h0] using hb0
          exact .step (.step ih (neighbors_subset_hNeighbors _ (by simp [neighbors])) hm0)
            (neighbors_subset_hNeighbors _ (by simp [neighbors])) (hopen _ ho)
        · have h2 : invTile (0, 0) (x + 1, y) = (k, 2) := by
            simp [invTile, k]; split_ifs <;> simp <;> omega
          have hm2 : projTgt (0, 0) ω (x + 1, y) = true := by simpa [projTgt, h2] using hb2
          exact .step (.step ih (neighbors_subset_hNeighbors _ (by simp [neighbors])) hm2)
            (neighbors_subset_hNeighbors _ (by simp [neighbors])) (hopen _ ho)

/-- If `K4_le_C4` holds on every odd–odd 2×2 tile (`sh = (1,1)`), then every open `H`-path
from `(0,0)` yields an open `S`-path from `(0,0)` to the same vertex. -/
theorem hPath_to_sPath {ω : Site → Fin 16 × Fin 16}
    (hgood : ∀ k : Site, K4_le_C4 (ω k).1 (ω k).2 = true)
    {z : Site} (h : FiniteRange.Path hNeighbors (projSrc (1, 1) ω) z) :
    FiniteRange.Path neighbors (projTgt (1, 1) ω) z := by
  have hopen : ∀ v, projSrc (1, 1) ω v = true → projTgt (1, 1) ω v = true := fun v hv ↦
    bit4_imp_of_K4_le_C4 _ _ (hgood _) _ hv
  induction h with
  | origin ho => exact .origin (hopen _ ho)
  | @step v w hprev he ho ih =>
    by_cases hS : w ∈ neighbors v
    · exact .step ih hS (hopen w ho)
    · have hv_open : projSrc (1, 1) ω v = true := hprev.isOpen
      rcases v with ⟨x, y⟩; rcases w with ⟨u, t⟩
      have hdiag : (x % 2 = 1 ∧ y % 2 = 1 ∧ u = x + 1 ∧ t = y + 1) ∨
                   (x % 2 = 0 ∧ y % 2 = 0 ∧ u = x - 1 ∧ t = y - 1) ∨
                   (x % 2 = 0 ∧ y % 2 = 1 ∧ u = x - 1 ∧ t = y + 1) ∨
                   (x % 2 = 1 ∧ y % 2 = 0 ∧ u = x + 1 ∧ t = y - 1) := by
        unfold hNeighbors at he
        rcases Finset.mem_union.mp he with h1 | h2
        · exact absurd h1 hS
        · split_ifs at h2 <;> simp only [Finset.mem_singleton, Prod.mk.injEq] at h2 <;> omega
      rcases hdiag with ⟨hx, hy, rfl, rfl⟩ | ⟨hx, hy, rfl, rfl⟩ | ⟨hx, hy, rfl, rfl⟩ | ⟨hx, hy, rfl, rfl⟩
      · let k : Site := ((x - 1) / 2, (y - 1) / 2)
        have h0 : invTile (1, 1) (x, y) = (k, 0) := by
          simp [invTile, k]; split_ifs <;> simp <;> omega
        have h2 : invTile (1, 1) (x + 1, y + 1) = (k, 2) := by
          simp [invTile, k]; split_ifs <;> simp <;> omega
        have hb0 : bit4 (ω k).1 0 = true := by simpa [projSrc, h0] using hv_open
        have hb2 : bit4 (ω k).1 2 = true := by simpa [projSrc, h2] using ho
        rcases diag02_of_K4_le_C4 _ _ (hgood k) hb0 hb2 with hb1 | hb3
        · have h1 : invTile (1, 1) (x + 1, y) = (k, 1) := by
            simp [invTile, k]; split_ifs <;> simp <;> omega
          have hm1 : projTgt (1, 1) ω (x + 1, y) = true := by simpa [projTgt, h1] using hb1
          exact .step (.step ih (by simp [neighbors]) hm1) (by simp [neighbors]) (hopen _ ho)
        · have h3 : invTile (1, 1) (x, y + 1) = (k, 3) := by
            simp [invTile, k]; split_ifs <;> simp <;> omega
          have hm3 : projTgt (1, 1) ω (x, y + 1) = true := by simpa [projTgt, h3] using hb3
          exact .step (.step ih (by simp [neighbors]) hm3) (by simp [neighbors]) (hopen _ ho)
      · let k : Site := ((x - 1) / 2, (y - 1) / 2)
        have h2 : invTile (1, 1) (x, y) = (k, 2) := by
          simp [invTile, k]; split_ifs <;> simp <;> omega
        have h0 : invTile (1, 1) (x - 1, y - 1) = (k, 0) := by
          simp [invTile, k]; split_ifs <;> simp <;> omega
        have hb2 : bit4 (ω k).1 2 = true := by simpa [projSrc, h2] using hv_open
        have hb0 : bit4 (ω k).1 0 = true := by simpa [projSrc, h0] using ho
        rcases diag02_of_K4_le_C4 _ _ (hgood k) hb0 hb2 with hb1 | hb3
        · have h1 : invTile (1, 1) (x, y - 1) = (k, 1) := by
            simp [invTile, k]; split_ifs <;> simp <;> omega
          have hm1 : projTgt (1, 1) ω (x, y - 1) = true := by simpa [projTgt, h1] using hb1
          exact .step (.step ih (by simp [neighbors]) hm1) (by simp [neighbors]) (hopen _ ho)
        · have h3 : invTile (1, 1) (x - 1, y) = (k, 3) := by
            simp [invTile, k]; split_ifs <;> simp <;> omega
          have hm3 : projTgt (1, 1) ω (x - 1, y) = true := by simpa [projTgt, h3] using hb3
          exact .step (.step ih (by simp [neighbors]) hm3) (by simp [neighbors]) (hopen _ ho)
      · let k : Site := ((x - 1) / 2, (y - 1) / 2)
        have h1 : invTile (1, 1) (x, y) = (k, 1) := by
          simp [invTile, k]; split_ifs <;> simp <;> omega
        have h3 : invTile (1, 1) (x - 1, y + 1) = (k, 3) := by
          simp [invTile, k]; split_ifs <;> simp <;> omega
        have hb1 : bit4 (ω k).1 1 = true := by simpa [projSrc, h1] using hv_open
        have hb3 : bit4 (ω k).1 3 = true := by simpa [projSrc, h3] using ho
        rcases diag13_of_K4_le_C4 _ _ (hgood k) hb1 hb3 with hb0 | hb2
        · have h0 : invTile (1, 1) (x - 1, y) = (k, 0) := by
            simp [invTile, k]; split_ifs <;> simp <;> omega
          have hm0 : projTgt (1, 1) ω (x - 1, y) = true := by simpa [projTgt, h0] using hb0
          exact .step (.step ih (by simp [neighbors]) hm0) (by simp [neighbors]) (hopen _ ho)
        · have h2 : invTile (1, 1) (x, y + 1) = (k, 2) := by
            simp [invTile, k]; split_ifs <;> simp <;> omega
          have hm2 : projTgt (1, 1) ω (x, y + 1) = true := by simpa [projTgt, h2] using hb2
          exact .step (.step ih (by simp [neighbors]) hm2) (by simp [neighbors]) (hopen _ ho)
      · let k : Site := ((x - 1) / 2, (y - 1) / 2)
        have h3 : invTile (1, 1) (x, y) = (k, 3) := by
          simp [invTile, k]; split_ifs <;> simp <;> omega
        have h1 : invTile (1, 1) (x + 1, y - 1) = (k, 1) := by
          simp [invTile, k]; split_ifs <;> simp <;> omega
        have hb3 : bit4 (ω k).1 3 = true := by simpa [projSrc, h3] using hv_open
        have hb1 : bit4 (ω k).1 1 = true := by simpa [projSrc, h1] using ho
        rcases diag13_of_K4_le_C4 _ _ (hgood k) hb1 hb3 with hb0 | hb2
        · have h0 : invTile (1, 1) (x, y - 1) = (k, 0) := by
            simp [invTile, k]; split_ifs <;> simp <;> omega
          have hm0 : projTgt (1, 1) ω (x, y - 1) = true := by simpa [projTgt, h0] using hb0
          exact .step (.step ih (by simp [neighbors]) hm0) (by simp [neighbors]) (hopen _ ho)
        · have h2 : invTile (1, 1) (x + 1, y) = (k, 2) := by
            simp [invTile, k]; split_ifs <;> simp <;> omega
          have hm2 : projTgt (1, 1) ω (x + 1, y) = true := by simpa [projTgt, h2] using hb2
          exact .step (.step ih (by simp [neighbors]) hm2) (by simp [neighbors]) (hopen _ ho)

/-! ### Measure-theoretic infinite-product tile coupling -/

section Coupling
open Classical

private theorem measurable_decide_le (p : unitInterval) :
    Measurable (fun x : unitInterval ↦ decide (x ≤ p)) := by
  have heq : (fun x : unitInterval ↦ decide (x ≤ p)) = fun x ↦ if x ≤ p then true else false := by
    ext x; by_cases h : x ≤ p <;> simp [h]
  rw [heq]
  exact Measurable.ite measurableSet_Iic measurable_const measurable_const

private noncomputable def bern1 (p : unitInterval) : Measure Bool :=
  (volume : Measure unitInterval).map (fun x : unitInterval ↦ decide (x ≤ p))

private instance (p : unitInterval) : IsProbabilityMeasure (bern1 p) :=
  ⟨by rw [bern1, Measure.map_apply (measurable_decide_le p) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩

private theorem bern1_apply_true (p : unitInterval) :
    bern1 p {true} = ENNReal.ofReal (p : ℝ) := by
  unfold bern1
  rw [Measure.map_apply (measurable_decide_le p) (measurableSet_singleton true)]
  have hpre : (fun x : unitInterval ↦ decide (x ≤ p)) ⁻¹' {true} = Set.Iic p := by
    ext x; simp
  rw [hpre]
  exact unitInterval.volume_Iic p

private theorem bern1_apply_false (p : unitInterval) :
    bern1 p {false} = ENNReal.ofReal (1 - (p : ℝ)) := by
  have htot : bern1 p {true} + bern1 p {false} = 1 := by
    have hdisj : Disjoint ({true} : Set Bool) {false} := by simp
    have hunion : ({true} : Set Bool) ∪ {false} = Set.univ := by ext b; cases b <;> simp
    rw [← measure_union hdisj (measurableSet_singleton false), hunion, measure_univ]
  rw [bern1_apply_true] at htot
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hadd : ENNReal.ofReal (p : ℝ) + ENNReal.ofReal (1 - (p : ℝ)) = 1 := by
    rw [← ENNReal.ofReal_add hp0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]
  exact WithTop.add_left_cancel ENNReal.ofReal_ne_top (htot.trans hadd.symm)

private theorem bern4_eq_prod (p : ℚ) (hp0 : 0 ≤ (p : ℝ)) (hp1 : (p : ℝ) ≤ 1) (m : Fin 16) :
    ENNReal.ofReal (bern4 p m : ℝ) =
      ∏ i : Fin 4, bern1 ⟨(p : ℝ), hp0, hp1⟩ {bit4 m i} := by
  let pI : unitInterval := ⟨(p : ℝ), hp0, hp1⟩
  have h1 : ∀ b : Bool, bern1 pI {b} = ENNReal.ofReal (if b then (p : ℝ) else 1 - (p : ℝ)) := by
    intro b; cases b
    · simpa [pI] using bern1_apply_false pI
    · simpa [pI] using bern1_apply_true pI
  change ENNReal.ofReal (bern4 p m : ℝ) = ∏ i : Fin 4, bern1 pI {bit4 m i}
  simp_rw [h1]
  have hnn : ∀ i : Fin 4, 0 ≤ (if bit4 m i then (p : ℝ) else 1 - (p : ℝ)) := by
    intro i; split_ifs <;> linarith
  rw [Fin.prod_univ_four]
  repeat rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hrat : bern4 p m =
      (((if bit4 m 0 then p else 1 - p) * (if bit4 m 1 then p else 1 - p)) *
        (if bit4 m 2 then p else 1 - p)) * (if bit4 m 3 then p else 1 - p) := by
    rcases m with ⟨m, hm⟩
    interval_cases m <;>
      (dsimp only [bern4, pop4, bit4]; norm_num; first | (left; ring) | ring)
  have hcast : (bern4 p m : ℝ) =
      ((((if bit4 m 0 then (p : ℝ) else 1 - (p : ℝ)) * (if bit4 m 1 then (p : ℝ) else 1 - (p : ℝ))) *
        (if bit4 m 2 then (p : ℝ) else 1 - (p : ℝ))) * (if bit4 m 3 then (p : ℝ) else 1 - (p : ℝ))) := by
    rw [hrat]; push_cast; simp only [apply_ite (Rat.cast (K := ℝ)), Rat.cast_sub, Rat.cast_one]
  exact hcast

private theorem marks_map_occupiedAt (p : unitInterval) :
    marks.map (occupiedAt p) = Measure.infinitePi (fun _ : Site ↦ bern1 p) := by
  unfold marks
  exact Measure.infinitePi_map_pi
    (μ := fun _ : Site ↦ (volume : Measure unitInterval)) (fun _ ↦ measurable_decide_le p)

/-- Single-tile coupled measure on `Fin 16 × Fin 16`. -/
private noncomputable def tileMeasure (p u : ℚ) : Measure (Fin 16 × Fin 16) :=
  ∑ xy : Fin 16 × Fin 16, ENNReal.ofReal (tileTransport p u xy.1 xy.2 : ℝ) • Measure.dirac xy

private theorem sum_bern4 (p : ℚ) : ∑ m : Fin 16, bern4 p m = 1 := by
  have h : (∑ m : Fin 16, bern4 p m) = (p + (1 - p)) ^ 4 := by
    rw [Fin.sum_univ_def]
    simp [List.finRange, bern4, pop4, bit4]
    ring
  rw [h]; ring

private theorem finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (m : ι → Measure α) (S : Set α) :
    (∑ i ∈ s, m i) S = ∑ i ∈ s, m i S := by
  simp

private theorem tileMeasure_isProb {p u : ℚ} (hv : ValidTransport p u) :
    IsProbabilityMeasure (tileMeasure p u) := by
  constructor
  unfold tileMeasure
  rw [finset_sum_measure_apply]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [Fintype.sum_prod_type]
  have hsum : ∑ m1 : Fin 16, ∑ m2 : Fin 16, ENNReal.ofReal (tileTransport p u m1 m2 : ℝ) =
      ENNReal.ofReal (∑ m1 : Fin 16, ∑ m2 : Fin 16, (tileTransport p u m1 m2 : ℝ)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun m1 _ ↦ Finset.sum_nonneg fun m2 _ ↦ by
      exact_mod_cast (hv.1 m1 m2).1]
    apply Finset.sum_congr rfl
    intro m1 _
    rw [ENNReal.ofReal_sum_of_nonneg fun m2 _ ↦ by exact_mod_cast (hv.1 m1 m2).1]
  rw [hsum]
  have h1 : (∑ m1 : Fin 16, ∑ m2 : Fin 16, (tileTransport p u m1 m2 : ℝ)) = 1 := by
    have : (∑ m1 : Fin 16, ∑ m2 : Fin 16, tileTransport p u m1 m2) = 1 := by
      simp_rw [hv.2.1, sum_bern4]
    exact_mod_cast this
  rw [h1, ENNReal.ofReal_one]

/-- The source marginal of `Measure.infinitePi (fun _ ↦ tileMeasure p u)` equals
`Measure.infinitePi (fun _ ↦ bern1 p)`. -/
private theorem coupled_map_projSrc {p u : ℚ} (hp0 : 0 ≤ (p : ℝ)) (hp1 : (p : ℝ) ≤ 1)
    (hv : ValidTransport p u) (sh : Site) :
    have : IsProbabilityMeasure (tileMeasure p u) := tileMeasure_isProb hv
    (Measure.infinitePi (fun _ : Site ↦ tileMeasure p u)).map (projSrc sh) =
      Measure.infinitePi (fun _ : Site ↦ bern1 ⟨(p : ℝ), hp0, hp1⟩) := by
  have : IsProbabilityMeasure (tileMeasure p u) := tileMeasure_isProb hv
  let pI : unitInterval := ⟨(p : ℝ), hp0, hp1⟩
  have hmeas_proj : Measurable (projSrc sh) :=
    measurable_pi_iff.mpr fun z ↦
      (measurable_of_countable (fun xy : Fin 16 × Fin 16 ↦ bit4 xy.1 (invTile sh z).2)).comp
        (measurable_pi_apply (invTile sh z).1)
  refine Measure.eq_infinitePi (fun _ ↦ bern1 pI) fun s E hE ↦ ?_
  rw [Measure.map_apply hmeas_proj (MeasurableSet.pi (Finset.countable_toSet s) fun z _ ↦ hE z)]
  let K : Finset Site := s.image (fun z ↦ (invTile sh z).1)
  let F : Site → Set (Fin 16 × Fin 16) := fun k ↦
    {xy | ∀ i : Fin 4, tileCoord sh k i ∈ s → bit4 xy.1 i ∈ E (tileCoord sh k i)}
  have hpre : projSrc sh ⁻¹' Set.pi (s : Set Site) E = Set.pi (K : Set Site) F := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, F, projSrc]
    constructor
    · intro h k _ i hi
      have hinv := invTile_tileCoord sh k i
      have := h (tileCoord sh k i) hi
      simpa [hinv] using this
    · intro h z hz
      have hk : (invTile sh z).1 ∈ K := Finset.mem_image_of_mem _ hz
      have hcoord := tileCoord_invTile sh z
      simpa [hcoord] using h _ hk (invTile sh z).2 (hcoord.symm ▸ hz)
  rw [hpre, Measure.infinitePi_pi (μ := fun _ : Site ↦ tileMeasure p u) (fun k _ ↦ MeasurableSet.of_discrete)]
  have htile (k : Site) :
      tileMeasure p u (F k) =
        ∏ i : Fin 4, if tileCoord sh k i ∈ s then bern1 pI (E (tileCoord sh k i)) else 1 := by
    unfold tileMeasure
    rw [finset_sum_measure_apply]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Set.indicator, Pi.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Fintype.sum_prod_type]
    have hsum1 :
        ∑ m1 : Fin 16, ∑ m2 : Fin 16,
          (if (m1, m2) ∈ F k then ENNReal.ofReal (tileTransport p u m1 m2 : ℝ) else 0) =
        ∑ m1 : Fin 16,
          if ∀ i : Fin 4, tileCoord sh k i ∈ s → bit4 m1 i ∈ E (tileCoord sh k i) then
            ENNReal.ofReal (bern4 p m1 : ℝ)
          else 0 := by
      apply Finset.sum_congr rfl
      intro m1 _
      split_ifs with hm1
      · have hmem : ∀ m2 : Fin 16, (m1, m2) ∈ F k := fun _ ↦ hm1
        simp only [hmem, ↓reduceIte]
        rw [← ENNReal.ofReal_sum_of_nonneg fun m2 _ ↦ by exact_mod_cast (hv.1 m1 m2).1]
        congr 1
        exact_mod_cast hv.2.1 m1
      · have hnot : ∀ m2 : Fin 16, (m1, m2) ∉ F k := fun _ ↦ hm1
        simp [hnot]
    rw [hsum1]
    have hprod_expand :
        (∏ i : Fin 4, if tileCoord sh k i ∈ s then bern1 pI (E (tileCoord sh k i)) else 1) =
        ∑ m1 : Fin 16,
          if ∀ i : Fin 4, tileCoord sh k i ∈ s → bit4 m1 i ∈ E (tileCoord sh k i) then
            ∏ i : Fin 4, bern1 pI {bit4 m1 i}
          else 0 := by
      let f : Fin 4 → Bool → ℝ≥0∞ := fun i b ↦
        if tileCoord sh k i ∈ s then (if b ∈ E (tileCoord sh k i) then bern1 pI {b} else 0)
        else bern1 pI {b}
      have hf_sum (i : Fin 4) :
          ∑ b : Bool, f i b =
            if tileCoord sh k i ∈ s then bern1 pI (E (tileCoord sh k i)) else 1 := by
        split_ifs with hi
        · simp only [f, hi, ↓reduceIte, Fintype.sum_bool]
          by_cases ht : true ∈ E (tileCoord sh k i) <;> by_cases hf : false ∈ E (tileCoord sh k i)
          · have hEeq : E (tileCoord sh k i) = Set.univ := by ext b; cases b <;> simp [ht, hf]
            rw [ite_eq_left ht, ite_eq_left hf, hEeq, ← measure_union (by simp : Disjoint ({true} : Set Bool) {false})
              (measurableSet_singleton false)]
            congr 1; ext b; cases b <;> simp
          · have hEeq : E (tileCoord sh k i) = {true} := by ext b; cases b <;> simp [ht, hf]
            rw [ite_eq_left ht, ite_eq_right hf, hEeq, add_zero]
          · have hEeq : E (tileCoord sh k i) = {false} := by ext b; cases b <;> simp [ht, hf]
            rw [ite_eq_right ht, ite_eq_left hf, hEeq, zero_add]
          · have hEeq : E (tileCoord sh k i) = ∅ := by ext b; cases b <;> simp [ht, hf]
            rw [ite_eq_right ht, ite_eq_right hf, hEeq, add_zero, measure_empty]
        · simp only [f, hi, ↓reduceIte, Fintype.sum_bool]
          rw [← measure_union (by simp : Disjoint ({true} : Set Bool) {false})
            (measurableSet_singleton false)]
          have huniv : ({true} : Set Bool) ∪ {false} = Set.univ := by ext b; cases b <;> simp
          rw [huniv, measure_univ]
      simp_rw [← hf_sum]
      rw [Fintype.prod_sum]
      let e : Fin 16 ≃ (Fin 4 → Bool) :=
        { toFun := bit4
          invFun := fun b ↦
            ⟨(b 0).toNat + 2 * (b 1).toNat + 4 * (b 2).toNat + 8 * (b 3).toNat, by
              cases b 0 <;> cases b 1 <;> cases b 2 <;> cases b 3 <;> decide⟩
          left_inv := by decide
          right_inv := fun b ↦ by
            funext i
            cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;> cases h3 : b 3 <;>
              fin_cases i <;> simp [h0, h1, h2, h3, bit4] }
      rw [← Equiv.sum_comp e]
      apply Finset.sum_congr rfl
      intro m1 _
      split_ifs with hm1
      · apply Finset.prod_congr rfl
        intro i _
        simp only [f, e, Equiv.coe_fn_mk]
        split_ifs with hi hmem
        · rfl
        · exact absurd (hm1 i hi) hmem
        · rfl
      · push Not at hm1
        obtain ⟨i, hi, hnot⟩ := hm1
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f, e, hi, hnot])
    rw [hprod_expand]
    apply Finset.sum_congr rfl
    intro m1 _
    rw [bern4_eq_prod p hp0 hp1 m1]
  simp_rw [htile]
  rw [← Finset.prod_product', ← Finset.prod_filter]
  refine Finset.prod_bij (fun ki _ ↦ tileCoord sh ki.1 ki.2)
    (fun ki hki ↦ (Finset.mem_filter.mp hki).2)
    (fun ki1 _ ki2 _ h ↦ (tileEquiv sh).injective h)
    (fun z hz ↦ ⟨invTile sh z, Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz, Finset.mem_univ _⟩,
       by rwa [tileCoord_invTile]⟩, tileCoord_invTile sh z⟩)
    (fun ki _ ↦ rfl)

/-- The target marginal of `Measure.infinitePi (fun _ ↦ tileMeasure p u)` equals
`Measure.infinitePi (fun _ ↦ bern1 u)`. -/
private theorem coupled_map_projTgt {p u : ℚ} (hu0 : 0 ≤ (u : ℝ)) (hu1 : (u : ℝ) ≤ 1)
    (hv : ValidTransport p u) (sh : Site) :
    have : IsProbabilityMeasure (tileMeasure p u) := tileMeasure_isProb hv
    (Measure.infinitePi (fun _ : Site ↦ tileMeasure p u)).map (projTgt sh) =
      Measure.infinitePi (fun _ : Site ↦ bern1 ⟨(u : ℝ), hu0, hu1⟩) := by
  have : IsProbabilityMeasure (tileMeasure p u) := tileMeasure_isProb hv
  let uI : unitInterval := ⟨(u : ℝ), hu0, hu1⟩
  have hmeas_proj : Measurable (projTgt sh) :=
    measurable_pi_iff.mpr fun z ↦
      (measurable_of_countable (fun xy : Fin 16 × Fin 16 ↦ bit4 xy.2 (invTile sh z).2)).comp
        (measurable_pi_apply (invTile sh z).1)
  refine Measure.eq_infinitePi (fun _ ↦ bern1 uI) fun s E hE ↦ ?_
  rw [Measure.map_apply hmeas_proj (MeasurableSet.pi (Finset.countable_toSet s) fun z _ ↦ hE z)]
  let K : Finset Site := s.image (fun z ↦ (invTile sh z).1)
  let F : Site → Set (Fin 16 × Fin 16) := fun k ↦
    {xy | ∀ i : Fin 4, tileCoord sh k i ∈ s → bit4 xy.2 i ∈ E (tileCoord sh k i)}
  have hpre : projTgt sh ⁻¹' Set.pi (s : Set Site) E = Set.pi (K : Set Site) F := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, F, projTgt]
    constructor
    · intro h k _ i hi
      have hinv := invTile_tileCoord sh k i
      have := h (tileCoord sh k i) hi
      simpa [hinv] using this
    · intro h z hz
      have hk : (invTile sh z).1 ∈ K := Finset.mem_image_of_mem _ hz
      have hcoord := tileCoord_invTile sh z
      simpa [hcoord] using h _ hk (invTile sh z).2 (hcoord.symm ▸ hz)
  rw [hpre, Measure.infinitePi_pi (μ := fun _ : Site ↦ tileMeasure p u) (fun k _ ↦ MeasurableSet.of_discrete)]
  have htile (k : Site) :
      tileMeasure p u (F k) =
        ∏ i : Fin 4, if tileCoord sh k i ∈ s then bern1 uI (E (tileCoord sh k i)) else 1 := by
    unfold tileMeasure
    rw [finset_sum_measure_apply]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Set.indicator, Pi.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Fintype.sum_prod_type_right]
    have hsum1 :
        ∑ m2 : Fin 16, ∑ m1 : Fin 16,
          (if (m1, m2) ∈ F k then ENNReal.ofReal (tileTransport p u m1 m2 : ℝ) else 0) =
        ∑ m2 : Fin 16,
          if ∀ i : Fin 4, tileCoord sh k i ∈ s → bit4 m2 i ∈ E (tileCoord sh k i) then
            ENNReal.ofReal (bern4 u m2 : ℝ)
          else 0 := by
      apply Finset.sum_congr rfl
      intro m2 _
      split_ifs with hm2
      · have hmem : ∀ m1 : Fin 16, (m1, m2) ∈ F k := fun _ ↦ hm2
        simp only [hmem, ↓reduceIte]
        rw [← ENNReal.ofReal_sum_of_nonneg fun m1 _ ↦ by exact_mod_cast (hv.1 m1 m2).1]
        congr 1
        exact_mod_cast hv.2.2 m2
      · have hnot : ∀ m1 : Fin 16, (m1, m2) ∉ F k := fun _ ↦ hm2
        simp [hnot]
    rw [hsum1]
    have hprod_expand :
        (∏ i : Fin 4, if tileCoord sh k i ∈ s then bern1 uI (E (tileCoord sh k i)) else 1) =
        ∑ m2 : Fin 16,
          if ∀ i : Fin 4, tileCoord sh k i ∈ s → bit4 m2 i ∈ E (tileCoord sh k i) then
            ∏ i : Fin 4, bern1 uI {bit4 m2 i}
          else 0 := by
      let f : Fin 4 → Bool → ℝ≥0∞ := fun i b ↦
        if tileCoord sh k i ∈ s then (if b ∈ E (tileCoord sh k i) then bern1 uI {b} else 0)
        else bern1 uI {b}
      have hf_sum (i : Fin 4) :
          ∑ b : Bool, f i b =
            if tileCoord sh k i ∈ s then bern1 uI (E (tileCoord sh k i)) else 1 := by
        split_ifs with hi
        · simp only [f, hi, ↓reduceIte, Fintype.sum_bool]
          by_cases ht : true ∈ E (tileCoord sh k i) <;> by_cases hf : false ∈ E (tileCoord sh k i)
          · have hEeq : E (tileCoord sh k i) = Set.univ := by ext b; cases b <;> simp [ht, hf]
            rw [ite_eq_left ht, ite_eq_left hf, hEeq, ← measure_union (by simp : Disjoint ({true} : Set Bool) {false})
              (measurableSet_singleton false)]
            congr 1; ext b; cases b <;> simp
          · have hEeq : E (tileCoord sh k i) = {true} := by ext b; cases b <;> simp [ht, hf]
            rw [ite_eq_left ht, ite_eq_right hf, hEeq, add_zero]
          · have hEeq : E (tileCoord sh k i) = {false} := by ext b; cases b <;> simp [ht, hf]
            rw [ite_eq_right ht, ite_eq_left hf, hEeq, zero_add]
          · have hEeq : E (tileCoord sh k i) = ∅ := by ext b; cases b <;> simp [ht, hf]
            rw [ite_eq_right ht, ite_eq_right hf, hEeq, add_zero, measure_empty]
        · simp only [f, hi, ↓reduceIte, Fintype.sum_bool]
          rw [← measure_union (by simp : Disjoint ({true} : Set Bool) {false})
            (measurableSet_singleton false)]
          have huniv : ({true} : Set Bool) ∪ {false} = Set.univ := by ext b; cases b <;> simp
          rw [huniv, measure_univ]
      simp_rw [← hf_sum]
      rw [Fintype.prod_sum]
      let e : Fin 16 ≃ (Fin 4 → Bool) :=
        { toFun := bit4
          invFun := fun b ↦
            ⟨(b 0).toNat + 2 * (b 1).toNat + 4 * (b 2).toNat + 8 * (b 3).toNat, by
              cases b 0 <;> cases b 1 <;> cases b 2 <;> cases b 3 <;> decide⟩
          left_inv := by decide
          right_inv := fun b ↦ by
            funext i
            cases h0 : b 0 <;> cases h1 : b 1 <;> cases h2 : b 2 <;> cases h3 : b 3 <;>
              fin_cases i <;> simp [h0, h1, h2, h3, bit4] }
      rw [← Equiv.sum_comp e]
      apply Finset.sum_congr rfl
      intro m2 _
      split_ifs with hm2
      · apply Finset.prod_congr rfl
        intro i _
        simp only [f, e, Equiv.coe_fn_mk]
        split_ifs with hi hmem
        · rfl
        · exact absurd (hm2 i hi) hmem
        · rfl
      · push Not at hm2
        obtain ⟨i, hi, hnot⟩ := hm2
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f, e, hi, hnot])
    rw [hprod_expand]
    apply Finset.sum_congr rfl
    intro m2 _
    rw [bern4_eq_prod u hu0 hu1 m2]
  simp_rw [htile]
  rw [← Finset.prod_product', ← Finset.prod_filter]
  refine Finset.prod_bij (fun ki _ ↦ tileCoord sh ki.1 ki.2)
    (fun ki hki ↦ (Finset.mem_filter.mp hki).2)
    (fun ki1 _ ki2 _ h ↦ (tileEquiv sh).injective h)
    (fun z hz ↦ ⟨invTile sh z, Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz, Finset.mem_univ _⟩,
       by rwa [tileCoord_invTile]⟩, tileCoord_invTile sh z⟩)
    (fun ki _ ↦ rfl)

private def pathSteps (N : FiniteRange.Neighbours) (o : Site → Bool) : ℕ → Site → Prop
  | 0, z => z = (0, 0) ∧ o (0, 0) = true
  | n + 1, z => pathSteps N o n z ∨ ∃ y, pathSteps N o n y ∧ z ∈ N y ∧ o z = true

private theorem path_iff_pathSteps (N : FiniteRange.Neighbours) (o : Site → Bool) (z : Site) :
    FiniteRange.Path N o z ↔ ∃ n, pathSteps N o n z := by
  constructor
  · intro h
    induction h with
    | origin ho => exact ⟨0, rfl, ho⟩
    | step _ he ho ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, Or.inr ⟨_, hn, he, ho⟩⟩
  · rintro ⟨n, hn⟩
    induction n generalizing z with
    | zero => obtain ⟨rfl, ho⟩ := hn; exact .origin ho
    | succ n ih =>
      rcases hn with hn | ⟨y, hy, he, ho⟩
      · exact ih z hn
      · exact .step (ih y hy) he ho

/-- Measurability of `{o : Site → Bool | (Set.ofPred (FiniteRange.Path N o)).Infinite}`. -/
private theorem infinitePath_measurable (N : FiniteRange.Neighbours) :
    MeasurableSet {o : Site → Bool | (Set.ofPred (FiniteRange.Path N o)).Infinite} := by
  have hsteps (n : ℕ) (z : Site) : MeasurableSet {o : Site → Bool | pathSteps N o n z} := by
    induction n generalizing z with
    | zero =>
      simp only [pathSteps, Set.ofPred_and]
      exact (MeasurableSet.const _).inter
        ((measurableSet_singleton true).preimage (measurable_pi_apply (0, 0)))
    | succ n ih =>
      simp only [pathSteps, Set.ofPred_or, Set.ofPred_exists, Set.ofPred_and]
      exact (ih z).union (MeasurableSet.iUnion fun y ↦ (ih y).inter
        ((MeasurableSet.const _).inter
          ((measurableSet_singleton true).preimage (measurable_pi_apply z))))
  have hpath (z : Site) : MeasurableSet {o : Site → Bool | FiniteRange.Path N o z} := by
    have heq : {o : Site → Bool | FiniteRange.Path N o z} =
        ⋃ n : ℕ, {o : Site → Bool | pathSteps N o n z} := by
      ext o; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]; exact path_iff_pathSteps N o z
    rw [heq]
    exact MeasurableSet.iUnion fun n ↦ hsteps n z
  have heq : {o : Site → Bool | (Set.ofPred (FiniteRange.Path N o)).Infinite} =
      ⋂ n : ℕ, ⋃ s : Finset Site, ⋃ (_ : n < s.card), ⋂ z ∈ s, {o | FiniteRange.Path N o z} := by
    ext o
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro hinf n
      obtain ⟨s, hs, hcard⟩ := hinf.exists_subset_card_eq (n + 1)
      exact ⟨s, by omega, fun z hz ↦ hs hz⟩
    · intro h
      by_contra hfin
      rw [Set.not_infinite] at hfin
      obtain ⟨s, hcard, hs⟩ := h hfin.toFinset.card
      have hsub : s ⊆ hfin.toFinset := fun z hz ↦ hfin.mem_toFinset.mpr (hs z hz)
      exact hcard.not_ge (Finset.card_le_card hsub)
  rw [heq]
  exact MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun s ↦ MeasurableSet.iUnion fun _ ↦
    s.measurableSet_biInter fun z _ ↦ hpath z

/-- Generic 2×2 tile substitution inequality: if `ValidTransport p u` and `K4_le_C4`
lifts `N_src`-paths to `N_tgt`-paths, then `θ_{N_src}(p) ≤ θ_{N_tgt}(u)`. -/
private theorem tile_substitution_le {p u : ℚ} (hp0 : 0 ≤ (p : ℝ)) (hp1 : (p : ℝ) ≤ 1)
    (hu0 : 0 ≤ (u : ℝ)) (hu1 : (u : ℝ) ≤ 1)
    (hv : ValidTransport p u) (sh : Site)
    (N_src N_tgt : FiniteRange.Neighbours)
    (hlift : ∀ ω : Site → Fin 16 × Fin 16,
      (∀ k : Site, K4_le_C4 (ω k).1 (ω k).2 = true) →
      ∀ z, FiniteRange.Path N_src (projSrc sh ω) z → FiniteRange.Path N_tgt (projTgt sh ω) z) :
    marks.real (FiniteRange.infiniteEvent N_src ⟨(p : ℝ), hp0, hp1⟩) ≤
      marks.real (FiniteRange.infiniteEvent N_tgt ⟨(u : ℝ), hu0, hu1⟩) := by
  have : IsProbabilityMeasure (tileMeasure p u) := tileMeasure_isProb hv
  let pI : unitInterval := ⟨(p : ℝ), hp0, hp1⟩
  let uI : unitInterval := ⟨(u : ℝ), hu0, hu1⟩
  let μ := Measure.infinitePi (fun _ : Site ↦ tileMeasure p u)
  let InfSrc : Set (Site → Bool) := {o | (Set.ofPred (FiniteRange.Path N_src o)).Infinite}
  let InfTgt : Set (Site → Bool) := {o | (Set.ofPred (FiniteRange.Path N_tgt o)).Infinite}
  let G : Set (Site → Fin 16 × Fin 16) := {ω | ∀ k : Site, K4_le_C4 (ω k).1 (ω k).2 = true}
  have hmeas_occ (q : unitInterval) : Measurable (occupiedAt q) :=
    measurable_pi_iff.mpr fun z ↦ (measurable_decide_le q).comp (measurable_pi_apply z)
  have hmeas_src : Measurable (projSrc sh) :=
    measurable_pi_iff.mpr fun z ↦
      (measurable_of_countable (fun xy : Fin 16 × Fin 16 ↦ bit4 xy.1 (invTile sh z).2)).comp
        (measurable_pi_apply (invTile sh z).1)
  have hmeas_tgt : Measurable (projTgt sh) :=
    measurable_pi_iff.mpr fun z ↦
      (measurable_of_countable (fun xy : Fin 16 × Fin 16 ↦ bit4 xy.2 (invTile sh z).2)).comp
        (measurable_pi_apply (invTile sh z).1)
  have hsrc_eq : marks.real (FiniteRange.infiniteEvent N_src pI) = μ.real (projSrc sh ⁻¹' InfSrc) := by
    have h1 : FiniteRange.infiniteEvent N_src pI = occupiedAt pI ⁻¹' InfSrc := rfl
    rw [h1, Measure.real, Measure.real]
    congr 1
    rw [← Measure.map_apply (hmeas_occ pI) (infinitePath_measurable N_src),
        ← Measure.map_apply hmeas_src (infinitePath_measurable N_src),
        marks_map_occupiedAt pI, coupled_map_projSrc hp0 hp1 hv sh]
  have htgt_eq : marks.real (FiniteRange.infiniteEvent N_tgt uI) = μ.real (projTgt sh ⁻¹' InfTgt) := by
    have h1 : FiniteRange.infiniteEvent N_tgt uI = occupiedAt uI ⁻¹' InfTgt := rfl
    rw [h1, Measure.real, Measure.real]
    congr 1
    rw [← Measure.map_apply (hmeas_occ uI) (infinitePath_measurable N_tgt),
        ← Measure.map_apply hmeas_tgt (infinitePath_measurable N_tgt),
        marks_map_occupiedAt uI, coupled_map_projTgt hu0 hu1 hv sh]
  have hG_compl : μ Gᶜ = 0 := by
    have hcompl : Gᶜ = ⋃ k : Site, {ω | K4_le_C4 (ω k).1 (ω k).2 = false} := by
      ext ω; simp [G]
    rw [hcompl, measure_iUnion_null_iff]
    intro k
    have hcyl : {ω : Site → Fin 16 × Fin 16 | K4_le_C4 (ω k).1 (ω k).2 = false} =
        Set.pi ({k} : Set Site) (fun _ ↦ {xy : Fin 16 × Fin 16 | K4_le_C4 xy.1 xy.2 = false}) := by
      ext ω; simp
    rw [hcyl]
    have hpi := Measure.infinitePi_pi (μ := fun _ : Site ↦ tileMeasure p u)
      (s := {k}) (t := fun _ ↦ {xy : Fin 16 × Fin 16 | K4_le_C4 xy.1 xy.2 = false})
      (fun _ _ ↦ MeasurableSet.of_discrete)
    simp only [Finset.coe_singleton, Finset.prod_singleton] at hpi
    rw [hpi]
    unfold tileMeasure
    rw [finset_sum_measure_apply]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Set.indicator, Pi.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    apply Finset.sum_eq_zero
    intro xy _
    split_ifs with hbad
    · have h0 : tileTransport p u xy.1 xy.2 = 0 := by
        rcases (hv.1 xy.1 xy.2).2 with h0 | htrue
        · exact h0
        · exact absurd (hbad.symm.trans htrue) Bool.false_ne_true
      simp [h0]
    · rfl
  have hsub : projSrc sh ⁻¹' InfSrc ∩ G ⊆ projTgt sh ⁻¹' InfTgt := by
    intro ω ⟨hinf, hg⟩
    exact Set.Infinite.mono (fun z hz ↦ hlift ω hg z hz) hinf
  rw [hsrc_eq, htgt_eq]
  have hle : μ (projSrc sh ⁻¹' InfSrc) ≤ μ (projTgt sh ⁻¹' InfTgt) := by
    calc μ (projSrc sh ⁻¹' InfSrc)
        ≤ μ ((projSrc sh ⁻¹' InfSrc ∩ G) ∪ Gᶜ) :=
          measure_mono fun ω hω ↦ by by_cases hg : ω ∈ G <;> [exact Or.inl ⟨hω, hg⟩; exact Or.inr hg]
      _ ≤ μ (projSrc sh ⁻¹' InfSrc ∩ G) + μ Gᶜ := measure_union_le _ _
      _ = μ (projSrc sh ⁻¹' InfSrc ∩ G) := by rw [hG_compl, add_zero]
      _ ≤ μ (projTgt sh ⁻¹' InfTgt) := measure_mono hsub
  exact ENNReal.toReal_mono (measure_ne_top μ _) hle

/-- **Wierman 2-step 2×2 substitution upper bound**: `p_c(S) ≤ 679493 / 1000000 = 0.679493`. -/
theorem threshold_upper_substitution2x2 :
    (criticalProbability : ℝ) ≤ 679493 / 1000000 := by
  have hP0 : (0 : ℝ) ≤ (P_rat : ℝ) := by norm_num [P_rat]
  have hP1 : (P_rat : ℝ) ≤ 1 := by norm_num [P_rat]
  have hu10 : (0 : ℝ) ≤ (u1_rat : ℝ) := by norm_num [u1_rat]
  have hu11 : (u1_rat : ℝ) ≤ 1 := by norm_num [u1_rat]
  have hu20 : (0 : ℝ) ≤ (u2_rat : ℝ) := by norm_num [u2_rat]
  have hu21 : (u2_rat : ℝ) ≤ 1 := by norm_num [u2_rat]
  let PI : unitInterval := ⟨(P_rat : ℝ), hP0, hP1⟩
  let u1I : unitInterval := ⟨(u1_rat : ℝ), hu10, hu11⟩
  let u2I : unitInterval := ⟨(u2_rat : ℝ), hu20, hu21⟩
  have hposJ : 0 < jTheta PI := jTheta_pos_of_gt_half PI (by norm_num [PI, P_rat])
  have hstep1 : jTheta PI ≤ marks.real (FiniteRange.infiniteEvent hNeighbors u1I) :=
    tile_substitution_le hP0 hP1 hu10 hu11 validTransport_step1 (0, 0) jNeighbors hNeighbors
      (fun _ hg _ hp ↦ jPath_to_hPath hg hp)
  have hstep2 : marks.real (FiniteRange.infiniteEvent hNeighbors u1I) ≤
      marks.real (FiniteRange.infiniteEvent neighbors u2I) :=
    tile_substitution_le hu10 hu11 hu20 hu21 validTransport_step2 (1, 1) hNeighbors neighbors
      (fun _ hg _ hp ↦ hPath_to_sPath hg hp)
  have htheta_eq : marks.real (FiniteRange.infiniteEvent neighbors u2I) = theta u2I := by
    rw [theta_eq_percolates]
    congr 1
    ext u
    change (Set.ofPred (FiniteRange.Path neighbors (occupiedAt u2I u))).Infinite ↔
      (Set.ofPred (BReach (occupiedAt u2I u))).Infinite
    have heq : Set.ofPred (FiniteRange.Path neighbors (occupiedAt u2I u)) =
        Set.ofPred (BReach (occupiedAt u2I u)) := by
      ext z
      change FiniteRange.Path neighbors (occupiedAt u2I u) z ↔ BReach (occupiedAt u2I u) z
      constructor
      · intro h; induction h with
        | origin ho => exact .origin ho
        | step _ he ho ih => exact .step ih he ho
      · intro h; induction h with
        | origin ho => exact .origin ho
        | step _ he ho ih => exact .step ih he ho
    rw [heq]
  have hposS : 0 < theta u2I := by linarith
  have hle : criticalProbability ≤ u2I := sInf_le hposS
  have hle' : (criticalProbability : ℝ) ≤ (u2I : ℝ) := Subtype.coe_le_coe.mpr hle
  simpa [u2I, u2_rat] using hle'

end Coupling

end SquareSite.Upper
