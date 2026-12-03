module

public import SquareSite.Upper.JSharpness
public import SquareSite.Core.Cylinder
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # 4×4 Correlated-Field Block Substitution Framework

Provides the reusable graph-theoretic and measure-theoretic machinery for multi-step
4×4 tile substitution chains `J → J → ... → H → S → ... → S`:
- 4×4 tiling coordinates (`tileCoord4`, `invTile4`) and `TileKind` (`J`, `H1`, `H2`, `S`).
- Boundary-partition dominance (`dom4`) and infinite-cluster transfer (`anyInf_of_dom4`)
  via König-style extraction of an infinite simple open path.
- 4-factor correlated occupation fields (`A` of size 3×3, `B` of size 3×1, `C` of size 1×3,
  `D` of size 1×1) and the shift-compatibility theorem proving that a single 4ℤ²-periodic
  field induces i.i.d. 4×4 tile laws on both `T_r` and `T_{r+1}`.
- Generic single-step substitution inequality `block4x4_substitution_le` and endpoint
  bridges to `jTheta` and `theta`.
-/

@[expose] public section

open Set MeasureTheory Filter Classical
open scoped Topology unitInterval BigOperators ENNReal

namespace SquareSite.Upper.Block4x4

/-! ### 4×4 tile masks and coordinates -/

/-- Bit `i` of a 16-bit mask `m : Fin 65536`.
Local coordinates of `i` are `(i % 4, i / 4)` in `{0, 1, 2, 3}²`. -/
def bit16 (m : Fin 65536) (i : Fin 16) : Bool :=
  ((m.val >>> i.val) &&& 1) == 1

/-- Number of open sites in a 16-bit mask. -/
def pop16 (m : Fin 65536) : ℕ :=
  ∑ i : Fin 16, (bit16 m i).toNat

/-- Transpose of a local site index `(x, y) ↦ (y, x)`. -/
def tauIdx (i : Fin 16) : Fin 16 :=
  ⟨(i.val % 4) * 4 + i.val / 4, by omega⟩

theorem tauIdx_invol (i : Fin 16) : tauIdx (tauIdx i) = i := by
  rcases i with ⟨iv, hiv⟩
  ext
  simp only [tauIdx]
  omega

/-- Site coordinates of local index `i : Fin 16` in tile `k : Site` at offset `sh : Site`. -/
def tileCoord4 (sh k : Site) (i : Fin 16) : Site :=
  (4 * k.1 + (i.val % 4 : ℕ) + sh.1, 4 * k.2 + (i.val / 4 : ℕ) + sh.2)

/-- Inverse of `tileCoord4 sh`: recover the tile index and local index of `z : Site`. -/
def invTile4 (sh z : Site) : Site × Fin 16 :=
  let dx := z.1 - sh.1
  let dy := z.2 - sh.2
  let k : Site := (dx / 4, dy / 4)
  let rx : ℕ := (dx % 4).toNat
  let ry : ℕ := (dy % 4).toNat
  (k, ⟨ry * 4 + rx, by
    have hx0 : 0 ≤ dx % 4 := Int.emod_nonneg dx (by omega)
    have hx4 : dx % 4 < 4 := Int.emod_lt_of_pos dx (by omega)
    have hy0 : 0 ≤ dy % 4 := Int.emod_nonneg dy (by omega)
    have hy4 : dy % 4 < 4 := Int.emod_lt_of_pos dy (by omega)
    omega⟩)

theorem tileCoord4_invTile4 (sh z : Site) :
    tileCoord4 sh (invTile4 sh z).1 (invTile4 sh z).2 = z := by
  rcases sh with ⟨sx, sy⟩; rcases z with ⟨x, y⟩
  unfold invTile4 tileCoord4
  dsimp only
  have hx0 : 0 ≤ (x - sx) % 4 := Int.emod_nonneg _ (by omega)
  have hx4 : (x - sx) % 4 < 4 := Int.emod_lt_of_pos _ (by omega)
  have hy0 : 0 ≤ (y - sy) % 4 := Int.emod_nonneg _ (by omega)
  have hy4 : (y - sy) % 4 < 4 := Int.emod_lt_of_pos _ (by omega)
  have hdx := Int.emod_add_mul_ediv (x - sx) 4
  have hdy := Int.emod_add_mul_ediv (y - sy) 4
  ext <;> dsimp only <;> omega

theorem invTile4_tileCoord4 (sh k : Site) (i : Fin 16) :
    invTile4 sh (tileCoord4 sh k i) = (k, i) := by
  rcases sh with ⟨sx, sy⟩; rcases k with ⟨kx, ky⟩; rcases i with ⟨iv, hiv⟩
  unfold invTile4 tileCoord4
  dsimp only
  apply Prod.ext
  · ext <;> dsimp only <;> omega
  · ext; dsimp only; omega

/-- Equivalence `Site × Fin 16 ≃ Site` given by the 4×4 tiling at offset `sh`. -/
def tileEquiv4 (sh : Site) : Site × Fin 16 ≃ Site where
  toFun ki := tileCoord4 sh ki.1 ki.2
  invFun := invTile4 sh
  left_inv ki := invTile4_tileCoord4 sh ki.1 ki.2
  right_inv z := tileCoord4_invTile4 sh z

/-- Projection of a single-tile configuration onto `Site → Bool`. -/
def projTile4 (sh : Site) (ω : Site → Fin 65536) (z : Site) : Bool :=
  bit16 (ω (invTile4 sh z).1) (invTile4 sh z).2

/-- Projection of a coupled tile configuration onto the source occupation field. -/
def projSrc4 (sh : Site) (ω : Site → Fin 65536 × Fin 65536) (z : Site) : Bool :=
  bit16 (ω (invTile4 sh z).1).1 (invTile4 sh z).2

/-- Projection of a coupled tile configuration onto the target occupation field. -/
def projTgt4 (sh : Site) (ω : Site → Fin 65536 × Fin 65536) (z : Site) : Bool :=
  bit16 (ω (invTile4 sh z).1).2 (invTile4 sh z).2

/-! ### Tile kinds, inside-tile adjacency, and boundary-partition dominance -/

/-- The four local graph types occurring on 4×4 tiles in the 6-step substitution chain. -/
inductive TileKind
  | J
  | H1
  | H2
  | S
  deriving DecidableEq, Repr

/-- Inside-tile adjacency relation for each `TileKind`. -/
def tileAdj (kind : TileKind) (i j : Fin 16) : Bool :=
  let xi := i.val % 4
  let yi := i.val / 4
  let xj := j.val % 4
  let yj := j.val / 4
  let dx := if xi ≥ xj then xi - xj else xj - xi
  let dy := if yi ≥ yj then yi - yj else yj - yi
  if dx + dy == 1 then true
  else if dx == 1 && dy == 1 then
    let mx := min xi xj
    let my := min yi yj
    match kind with
    | .S  => false
    | .H1 => mx == 1 && my == 1
    | .H2 => (mx % 2 == 0) && (my % 2 == 0)
    | .J  => (mx + my) % 2 == 0
  else false

/-- The 12 boundary sites of `{0, 1, 2, 3}²`. -/
def isBoundary16 (i : Fin 16) : Bool :=
  let x := i.val % 4
  let y := i.val / 4
  x == 0 || x == 3 || y == 0 || y == 3

/-- Boundary sites with at least 2 cross-tile edges in `kind`. -/
def isMultiPort (kind : TileKind) (i : Fin 16) : Bool :=
  match kind with
  | .J | .H1 => isBoundary16 i
  | .H2 | .S => i.val == 0 || i.val == 3 || i.val == 12 || i.val == 15

/-- Open path inside a single 4×4 tile for `kind` and mask `m`. -/
inductive TilePath (kind : TileKind) (m : Fin 65536) : Fin 16 → Fin 16 → Prop
  | refl {i} (ho : bit16 m i = true) : TilePath kind m i i
  | step {i j k} (h : TilePath kind m i j) (he : tileAdj kind j k = true)
      (ho : bit16 m k = true) : TilePath kind m i k

theorem TilePath.left_open {kind m i j} (h : TilePath kind m i j) : bit16 m i = true := by
  induction h <;> assumption

theorem TilePath.right_open {kind m i j} (h : TilePath kind m i j) : bit16 m j = true := by
  cases h <;> assumption

/-- Boundary-partition dominance `portPart(kS, m₁) ⪯ portPart(kT, m₂)` on a 4×4 tile. -/
def dom4 (kS kT : TileKind) (m₁ m₂ : Fin 65536) : Prop :=
  (∀ i : Fin 16, isMultiPort kS i = true → bit16 m₁ i = true → bit16 m₂ i = true) ∧
  (∀ i j : Fin 16, isBoundary16 i = true → isBoundary16 j = true → i ≠ j →
    TilePath kS m₁ i j → TilePath kT m₂ i j)

/-! ### Compatibility between global graphs and 4×4 tiles -/

/-- Structural compatibility of a substitution step `(N_src, kS) → (N_tgt, kT)` on tiling `sh`. -/
structure StepCompat (sh : Site) (N_src N_tgt : FiniteRange.Neighbours)
    (kS kT : TileKind) : Prop where
  src_symm : ∀ u v, v ∈ N_src u ↔ u ∈ N_src v
  src_inside : ∀ k i j, tileCoord4 sh k j ∈ N_src (tileCoord4 sh k i) → tileAdj kS i j = true
  tgt_inside : ∀ k i j, tileAdj kT i j = true → tileCoord4 sh k j ∈ N_tgt (tileCoord4 sh k i)
  cross_eq : ∀ u v, (invTile4 sh u).1 ≠ (invTile4 sh v).1 → v ∈ N_src u → v ∈ N_tgt u
  cross_bdy : ∀ u v, (invTile4 sh u).1 ≠ (invTile4 sh v).1 → v ∈ N_src u →
    isBoundary16 (invTile4 sh u).2 = true
  cross_multi : ∀ u v₁ v₂, v₁ ≠ v₂ →
    (invTile4 sh u).1 ≠ (invTile4 sh v₁).1 → (invTile4 sh u).1 ≠ (invTile4 sh v₂).1 →
    v₁ ∈ N_src u → v₂ ∈ N_src u → isMultiPort kS (invTile4 sh u).2 = true

private theorem neighbors_symm {u v : Site} : v ∈ neighbors u ↔ u ∈ neighbors v := by
  rcases u with ⟨x, y⟩; rcases v with ⟨a, b⟩
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

private theorem invTile4_fst_eq_iff (sh u v : Site) :
    (invTile4 sh u).1 = (invTile4 sh v).1 ↔
      (u.1 - sh.1) / 4 = (v.1 - sh.1) / 4 ∧ (u.2 - sh.2) / 4 = (v.2 - sh.2) / 4 := by
  simp [invTile4, Prod.ext_iff]

/-- Helper: if `|dx| ≤ 1` and `|dy| ≤ 1` and `u` has a cross-tile neighbor, then `u` is on the
4×4 tile boundary. -/
private theorem isBoundary16_of_step_cross {sh u v : Site}
    (hne : (invTile4 sh u).1 ≠ (invTile4 sh v).1)
    (hx : |v.1 - u.1| ≤ 1) (hy : |v.2 - u.2| ≤ 1) :
    isBoundary16 (invTile4 sh u).2 = true := by
  rcases sh with ⟨sx, sy⟩; rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
  rw [ne_eq, invTile4_fst_eq_iff] at hne
  dsimp only at hne hx hy
  rw [abs_le] at hx hy
  unfold isBoundary16 invTile4
  dsimp only
  have h1 : 0 ≤ (ux - sx) % 4 := Int.emod_nonneg _ (by omega)
  have h2 : (ux - sx) % 4 < 4 := Int.emod_lt_of_pos _ (by omega)
  have h3 : 0 ≤ (uy - sy) % 4 := Int.emod_nonneg _ (by omega)
  have h4 : (uy - sy) % 4 < 4 := Int.emod_lt_of_pos _ (by omega)
  have h5 := Int.emod_add_mul_ediv (ux - sx) 4
  have h6 := Int.emod_add_mul_ediv (uy - sy) 4
  have h7 := Int.emod_add_mul_ediv (vx - sx) 4
  have h8 := Int.emod_add_mul_ediv (vy - sy) 4
  have h9 : 0 ≤ (vx - sx) % 4 := Int.emod_nonneg _ (by omega)
  have h10 : (vx - sx) % 4 < 4 := Int.emod_lt_of_pos _ (by omega)
  have h11 : 0 ≤ (vy - sy) % 4 := Int.emod_nonneg _ (by omega)
  have h12 : (vy - sy) % 4 < 4 := Int.emod_lt_of_pos _ (by omega)
  simp only [Bool.or_eq_true, beq_iff_eq]
  omega

/-- Helper for `neighbors`: if `u` has two distinct cross-tile `S`-neighbors, then `u` is a corner. -/
private theorem isMultiPort_S_of_two_cross {sh u v₁ v₂ : Site}
    (hne12 : v₁ ≠ v₂)
    (hc1 : (invTile4 sh u).1 ≠ (invTile4 sh v₁).1)
    (hc2 : (invTile4 sh u).1 ≠ (invTile4 sh v₂).1)
    (he1 : v₁ ∈ neighbors u) (he2 : v₂ ∈ neighbors u) :
    isMultiPort .S (invTile4 sh u).2 = true := by
  rcases sh with ⟨sx, sy⟩; rcases u with ⟨ux, uy⟩
  rcases v₁ with ⟨x1, y1⟩; rcases v₂ with ⟨x2, y2⟩
  rw [ne_eq, invTile4_fst_eq_iff] at hc1 hc2
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he1 he2
  dsimp only at hc1 hc2
  unfold isMultiPort invTile4
  dsimp only
  simp only [Bool.or_eq_true, beq_iff_eq]
  have h1 : 0 ≤ (ux - sx) % 4 := Int.emod_nonneg _ (by omega)
  have h2 : (ux - sx) % 4 < 4 := Int.emod_lt_of_pos _ (by omega)
  have h3 : 0 ≤ (uy - sy) % 4 := Int.emod_nonneg _ (by omega)
  have h4 : (uy - sy) % 4 < 4 := Int.emod_lt_of_pos _ (by omega)
  have h5 := Int.emod_add_mul_ediv (ux - sx) 4
  have h6 := Int.emod_add_mul_ediv (uy - sy) 4
  rcases he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases he2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (try exact absurd rfl hne12) <;> omega

private theorem tileAdj_orth (kind : TileKind) (i j : Fin 16)
    (h : (i.val % 4 + 1 = j.val % 4 ∧ i.val / 4 = j.val / 4) ∨
         (j.val % 4 + 1 = i.val % 4 ∧ i.val / 4 = j.val / 4) ∨
         (i.val % 4 = j.val % 4 ∧ i.val / 4 + 1 = j.val / 4) ∨
         (i.val % 4 = j.val % 4 ∧ j.val / 4 + 1 = i.val / 4)) :
    tileAdj kind i j = true := by
  unfold tileAdj; dsimp only
  have hsum : (if i.val % 4 ≥ j.val % 4 then i.val % 4 - j.val % 4 else j.val % 4 - i.val % 4) +
      (if i.val / 4 ≥ j.val / 4 then i.val / 4 - j.val / 4 else j.val / 4 - i.val / 4) = 1 := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (split_ifs <;> omega)
  simp [hsum]

private theorem tileAdj_diag_J (i j : Fin 16)
    (h : (i.val % 4 + 1 = j.val % 4 ∧ i.val / 4 + 1 = j.val / 4 ∧ (i.val % 4 + i.val / 4) % 2 = 0) ∨
         (j.val % 4 + 1 = i.val % 4 ∧ j.val / 4 + 1 = i.val / 4 ∧ (i.val % 4 + i.val / 4) % 2 = 0) ∨
         (j.val % 4 + 1 = i.val % 4 ∧ i.val / 4 + 1 = j.val / 4 ∧ (i.val % 4 + i.val / 4) % 2 = 1) ∨
         (i.val % 4 + 1 = j.val % 4 ∧ j.val / 4 + 1 = i.val / 4 ∧ (i.val % 4 + i.val / 4) % 2 = 1)) :
    tileAdj .J i j = true := by
  unfold tileAdj; dsimp only
  have h1 : (if i.val % 4 ≥ j.val % 4 then i.val % 4 - j.val % 4 else j.val % 4 - i.val % 4) = 1 := by
    rcases h with ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩ <;> (split_ifs <;> omega)
  have h2 : (if i.val / 4 ≥ j.val / 4 then i.val / 4 - j.val / 4 else j.val / 4 - i.val / 4) = 1 := by
    rcases h with ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩ <;> (split_ifs <;> omega)
  have h3 : (min (i.val % 4) (j.val % 4) + min (i.val / 4) (j.val / 4)) % 2 = 0 := by
    rcases h with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> omega
  simp [h1, h2, h3]

private theorem tileAdj_diag_H2 (i j : Fin 16)
    (h : (i.val % 4 + 1 = j.val % 4 ∧ i.val / 4 + 1 = j.val / 4 ∧ i.val % 4 % 2 = 0 ∧ i.val / 4 % 2 = 0) ∨
         (j.val % 4 + 1 = i.val % 4 ∧ j.val / 4 + 1 = i.val / 4 ∧ i.val % 4 % 2 = 1 ∧ i.val / 4 % 2 = 1) ∨
         (j.val % 4 + 1 = i.val % 4 ∧ i.val / 4 + 1 = j.val / 4 ∧ i.val % 4 % 2 = 1 ∧ i.val / 4 % 2 = 0) ∨
         (i.val % 4 + 1 = j.val % 4 ∧ j.val / 4 + 1 = i.val / 4 ∧ i.val % 4 % 2 = 0 ∧ i.val / 4 % 2 = 1)) :
    tileAdj .H2 i j = true := by
  unfold tileAdj; dsimp only
  have h1 : (if i.val % 4 ≥ j.val % 4 then i.val % 4 - j.val % 4 else j.val % 4 - i.val % 4) = 1 := by
    rcases h with ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩ <;> (split_ifs <;> omega)
  have h2 : (if i.val / 4 ≥ j.val / 4 then i.val / 4 - j.val / 4 else j.val / 4 - i.val / 4) = 1 := by
    rcases h with ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩ | ⟨a, b, _⟩ <;> (split_ifs <;> omega)
  have h3 : min (i.val % 4) (j.val % 4) % 2 = 0 ∧ min (i.val / 4) (j.val / 4) % 2 = 0 := by
    rcases h with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;> omega
  simp [h1, h2, h3.1, h3.2]

private theorem tileAdj_cases {kind : TileKind} {i j : Fin 16} (ha : tileAdj kind i j = true) :
    (i.val % 4 + 1 = j.val % 4 ∧ i.val / 4 = j.val / 4) ∨
    (j.val % 4 + 1 = i.val % 4 ∧ i.val / 4 = j.val / 4) ∨
    (i.val % 4 = j.val % 4 ∧ i.val / 4 + 1 = j.val / 4) ∨
    (i.val % 4 = j.val % 4 ∧ j.val / 4 + 1 = i.val / 4) ∨
    ((i.val % 4 + 1 = j.val % 4 ∨ j.val % 4 + 1 = i.val % 4) ∧
     (i.val / 4 + 1 = j.val / 4 ∨ j.val / 4 + 1 = i.val / 4) ∧
     match kind with
     | .S  => False
     | .H1 => min (i.val % 4) (j.val % 4) = 1 ∧ min (i.val / 4) (j.val / 4) = 1
     | .H2 => min (i.val % 4) (j.val % 4) % 2 = 0 ∧ min (i.val / 4) (j.val / 4) % 2 = 0
     | .J  => (min (i.val % 4) (j.val % 4) + min (i.val / 4) (j.val / 4)) % 2 = 0) := by
  unfold tileAdj at ha; dsimp only at ha
  by_cases h1 : ((if i.val % 4 ≥ j.val % 4 then i.val % 4 - j.val % 4 else j.val % 4 - i.val % 4) +
      (if i.val / 4 ≥ j.val / 4 then i.val / 4 - j.val / 4 else j.val / 4 - i.val / 4) == 1) = true
  · simp only [beq_iff_eq] at h1
    split_ifs at h1 <;> omega
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at ha
    by_cases h2 : ((if i.val % 4 ≥ j.val % 4 then i.val % 4 - j.val % 4 else j.val % 4 - i.val % 4) == 1 &&
        (if i.val / 4 ≥ j.val / 4 then i.val / 4 - j.val / 4 else j.val / 4 - i.val / 4) == 1) = true
    · simp only [h2, ↓reduceIte] at ha
      simp only [Bool.and_eq_true, beq_iff_eq] at h2
      right; right; right; right
      refine ⟨by split_ifs at h2 <;> omega, by split_ifs at h2 <;> omega, ?_⟩
      cases kind
      · simp only [beq_iff_eq] at ha; exact ha
      · simp only [Bool.and_eq_true, beq_iff_eq] at ha; exact ha
      · simp only [Bool.and_eq_true, beq_iff_eq] at ha; exact ha
      · cases ha
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at ha

/-- `StepCompat` for `J → J` on any tiling with `(sh.1 + sh.2) % 2 = 0` (e.g. diagonal shifts). -/
theorem stepCompat_J_J (sh : Site) (hpar : (sh.1 + sh.2) % 2 = 0) :
    StepCompat sh jNeighbors jNeighbors .J .J where
  src_symm _ _ := jNeighbors_symm
  src_inside k i j he := by
    rcases sh with ⟨sx, sy⟩; rcases k with ⟨kx, ky⟩; rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
    unfold tileCoord4 jNeighbors at he; dsimp only at he hpar
    split_ifs at he with hp <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he <;>
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact tileAdj_orth .J ⟨iv, hiv⟩ ⟨jv, hjv⟩ (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)
    · exact tileAdj_orth .J ⟨iv, hiv⟩ ⟨jv, hjv⟩ (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩))
    · exact tileAdj_orth .J ⟨iv, hiv⟩ ⟨jv, hjv⟩ (Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)))
    · exact tileAdj_orth .J ⟨iv, hiv⟩ ⟨jv, hjv⟩ (Or.inr (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)))
    · exact tileAdj_diag_J ⟨iv, hiv⟩ ⟨jv, hjv⟩ (Or.inl ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩)
    · exact tileAdj_diag_J ⟨iv, hiv⟩ ⟨jv, hjv⟩ (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩))
    · exact tileAdj_orth .J ⟨iv, hiv⟩ ⟨jv, hjv⟩ (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)
    · exact tileAdj_orth .J ⟨iv, hiv⟩ ⟨jv, hjv⟩ (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩))
    · exact tileAdj_orth .J ⟨iv, hiv⟩ ⟨jv, hjv⟩ (Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)))
    · exact tileAdj_orth .J ⟨iv, hiv⟩ ⟨jv, hjv⟩ (Or.inr (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)))
    · exact tileAdj_diag_J ⟨iv, hiv⟩ ⟨jv, hjv⟩ (Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩)))
    · exact tileAdj_diag_J ⟨iv, hiv⟩ ⟨jv, hjv⟩ (Or.inr (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩)))
  tgt_inside k i j ha := by
    rcases sh with ⟨sx, sy⟩; rcases k with ⟨kx, ky⟩; rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
    have hc := tileAdj_cases ha; dsimp only at hc hpar
    unfold tileCoord4 jNeighbors; dsimp only
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] <;> omega
    · split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] <;> omega
    · split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] <;> omega
    · split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] <;> omega
    · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
        (split_ifs <;> simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] <;> omega)
  cross_eq _ _ _ h := h
  cross_bdy u v hne he := by
    have ⟨hx, hy⟩ := jNeighbors_step_le he
    exact isBoundary16_of_step_cross hne hx hy
  cross_multi u v₁ _ _ hc1 _ he1 _ := by
    have ⟨hx, hy⟩ := jNeighbors_step_le he1
    exact isBoundary16_of_step_cross hc1 hx hy

/-- `StepCompat` for `J → H` on tiling `T₁` (`sh = (0, 0)`). -/
theorem stepCompat_J_H1 : StepCompat (0, 0) jNeighbors hNeighbors .J .H1 where
  src_symm _ _ := jNeighbors_symm
  src_inside := (stepCompat_J_J (0, 0) (by omega)).src_inside
  tgt_inside k i j ha := by
    rcases k with ⟨kx, ky⟩; rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
    have hc := tileAdj_cases ha; dsimp only at hc
    unfold tileCoord4 hNeighbors neighbors; dsimp only
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
    · apply Finset.mem_union_left; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    · apply Finset.mem_union_left; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    · apply Finset.mem_union_left; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    · apply Finset.mem_union_left; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    · apply Finset.mem_union_right
      split_ifs <;> simp only [Finset.mem_singleton, Prod.mk.injEq] <;> omega
  cross_eq u v hne he := by
    rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
    rw [ne_eq, invTile4_fst_eq_iff] at hne; dsimp only at hne
    unfold jNeighbors at he; unfold hNeighbors neighbors; dsimp only at he ⊢
    split_ifs at he with hp <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he <;>
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.mem_union_left _ (by simp)
    · exact Finset.mem_union_left _ (by simp)
    · exact Finset.mem_union_left _ (by simp)
    · exact Finset.mem_union_left _ (by simp)
    · apply Finset.mem_union_right; split_ifs <;> simp only [Finset.mem_singleton, Prod.mk.injEq] <;> omega
    · apply Finset.mem_union_right; split_ifs <;> simp only [Finset.mem_singleton, Prod.mk.injEq] <;> omega
    · exact Finset.mem_union_left _ (by simp)
    · exact Finset.mem_union_left _ (by simp)
    · exact Finset.mem_union_left _ (by simp)
    · exact Finset.mem_union_left _ (by simp)
    · apply Finset.mem_union_right; split_ifs <;> simp only [Finset.mem_singleton, Prod.mk.injEq] <;> omega
    · apply Finset.mem_union_right; split_ifs <;> simp only [Finset.mem_singleton, Prod.mk.injEq] <;> omega
  cross_bdy u v hne he := (stepCompat_J_J (0, 0) (by omega)).cross_bdy u v hne he
  cross_multi u v₁ v₂ hne12 hc1 hc2 he1 he2 :=
    (stepCompat_J_J (0, 0) (by omega)).cross_multi u v₁ v₂ hne12 hc1 hc2 he1 he2

/-- `StepCompat` for `H → S` on tiling `T₂` (`sh = (1, 1)`). -/
theorem stepCompat_H2_S : StepCompat (1, 1) hNeighbors neighbors .H2 .S where
  src_symm _ _ := hNeighbors_symm
  src_inside k i j he := by
    rcases k with ⟨kx, ky⟩; rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
    unfold tileCoord4 hNeighbors neighbors at he; dsimp only at he
    rcases Finset.mem_union.mp he with hS | hD
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hS
      rcases hS with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact tileAdj_orth .H2 ⟨iv, hiv⟩ ⟨jv, hjv⟩ (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)
      · exact tileAdj_orth .H2 ⟨iv, hiv⟩ ⟨jv, hjv⟩ (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩))
      · exact tileAdj_orth .H2 ⟨iv, hiv⟩ ⟨jv, hjv⟩ (Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)))
      · exact tileAdj_orth .H2 ⟨iv, hiv⟩ ⟨jv, hjv⟩ (Or.inr (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)))
    · split_ifs at hD with c1 c2 c3 <;>
        simp only [Finset.mem_singleton, Prod.mk.injEq] at hD
      · exact tileAdj_diag_H2 ⟨iv, hiv⟩ ⟨jv, hjv⟩ (Or.inl ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩)
      · exact tileAdj_diag_H2 ⟨iv, hiv⟩ ⟨jv, hjv⟩ (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩))
      · exact tileAdj_diag_H2 ⟨iv, hiv⟩ ⟨jv, hjv⟩ (Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩)))
      · exact tileAdj_diag_H2 ⟨iv, hiv⟩ ⟨jv, hjv⟩ (Or.inr (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega, by dsimp; omega⟩)))
  tgt_inside k i j ha := by
    rcases k with ⟨kx, ky⟩; rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
    have hc := tileAdj_cases ha; dsimp only at hc
    unfold tileCoord4 neighbors; dsimp only
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, _, hfalse⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    · exact False.elim hfalse
  cross_eq u v hne he := by
    rcases u with ⟨ux, uy⟩; rcases v with ⟨vx, vy⟩
    rw [ne_eq, invTile4_fst_eq_iff] at hne; dsimp only at hne
    unfold hNeighbors at he; dsimp only at he
    rcases Finset.mem_union.mp he with hS | hD
    · exact hS
    · exfalso; split_ifs at hD <;> simp only [Finset.mem_singleton, Prod.mk.injEq] at hD <;> omega
  cross_bdy u v hne he := by
    have ⟨hx, hy⟩ := jNeighbors_step_le (hNeighbors_subset_jNeighbors _ he)
    exact isBoundary16_of_step_cross hne hx hy
  cross_multi u v₁ v₂ hne12 hc1 hc2 he1 he2 := by
    have h1 : v₁ ∈ neighbors u := by
      rcases u with ⟨ux, uy⟩; rcases v₁ with ⟨x1, y1⟩
      rw [ne_eq, invTile4_fst_eq_iff] at hc1; dsimp only at hc1
      unfold hNeighbors at he1; rcases Finset.mem_union.mp he1 with hS | hD
      · exact hS
      · exfalso; split_ifs at hD <;> simp only [Finset.mem_singleton, Prod.mk.injEq] at hD <;> omega
    have h2 : v₂ ∈ neighbors u := by
      rcases u with ⟨ux, uy⟩; rcases v₂ with ⟨x2, y2⟩
      rw [ne_eq, invTile4_fst_eq_iff] at hc2; dsimp only at hc2
      unfold hNeighbors at he2; rcases Finset.mem_union.mp he2 with hS | hD
      · exact hS
      · exfalso; split_ifs at hD <;> simp only [Finset.mem_singleton, Prod.mk.injEq] at hD <;> omega
    exact isMultiPort_S_of_two_cross hne12 hc1 hc2 h1 h2

/-- `StepCompat` for `S → S` on any tiling `sh`. -/
theorem stepCompat_S_S (sh : Site) : StepCompat sh neighbors neighbors .S .S where
  src_symm _ _ := neighbors_symm
  src_inside k i j he := by
    rcases sh with ⟨sx, sy⟩; rcases k with ⟨kx, ky⟩; rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
    unfold tileCoord4 neighbors at he; dsimp only at he
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact tileAdj_orth .S ⟨iv, hiv⟩ ⟨jv, hjv⟩ (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)
    · exact tileAdj_orth .S ⟨iv, hiv⟩ ⟨jv, hjv⟩ (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩))
    · exact tileAdj_orth .S ⟨iv, hiv⟩ ⟨jv, hjv⟩ (Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)))
    · exact tileAdj_orth .S ⟨iv, hiv⟩ ⟨jv, hjv⟩ (Or.inr (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)))
  tgt_inside k i j ha := by
    rcases sh with ⟨sx, sy⟩; rcases k with ⟨kx, ky⟩; rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
    have hc := tileAdj_cases ha; dsimp only at hc
    unfold tileCoord4 neighbors; dsimp only
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, _, hfalse⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
    · exact False.elim hfalse
  cross_eq _ _ _ h := h
  cross_bdy u v hne he := by
    have ⟨hx, hy⟩ := jNeighbors_step_le (hNeighbors_subset_jNeighbors _ (neighbors_subset_hNeighbors _ he))
    exact isBoundary16_of_step_cross hne hx hy
  cross_multi u v₁ v₂ hne12 hc1 hc2 he1 he2 :=
    isMultiPort_S_of_two_cross hne12 hc1 hc2 he1 he2

/-! ### Open paths from arbitrary basepoints and infinite-cluster transfer -/

/-- Open `N`-path from `v` to `w` under occupation configuration `o`. -/
inductive PathFrom (N : FiniteRange.Neighbours) (o : Site → Bool) (v : Site) : Site → Prop
  | refl (ho : o v = true) : PathFrom N o v v
  | step {u w} (h : PathFrom N o v u) (he : w ∈ N u) (ho : o w = true) : PathFrom N o v w

theorem PathFrom.left_open {N o a b} (h : PathFrom N o a b) : o a = true := by
  induction h <;> assumption

theorem PathFrom.trans {N o a b c} (h1 : PathFrom N o a b) (h2 : PathFrom N o b c) :
    PathFrom N o a c := by
  induction h2 with
  | refl _ => exact h1
  | step _ he ho ih => exact .step ih he ho

/-- Event that some vertex belongs to an infinite open `N`-cluster. -/
def anyInf (N : FiniteRange.Neighbours) (o : Site → Bool) : Prop :=
  ∃ v : Site, (Set.ofPred (PathFrom N o v)).Infinite

private def pathFromSteps (N : FiniteRange.Neighbours) (o : Site → Bool) (v : Site) : ℕ → Site → Prop
  | 0, z => z = v ∧ o v = true
  | n + 1, z => pathFromSteps N o v n z ∨ ∃ y, pathFromSteps N o v n y ∧ z ∈ N y ∧ o z = true

private theorem pathFrom_iff_steps (N : FiniteRange.Neighbours) (o : Site → Bool) (v z : Site) :
    PathFrom N o v z ↔ ∃ n, pathFromSteps N o v n z := by
  constructor
  · intro h
    induction h with
    | refl ho => exact ⟨0, rfl, ho⟩
    | step _ he ho ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, Or.inr ⟨_, hn, he, ho⟩⟩
  · rintro ⟨n, hn⟩
    induction n generalizing z with
    | zero => obtain ⟨rfl, ho⟩ := hn; exact .refl ho
    | succ n ih =>
      rcases hn with hn | ⟨y, hy, he, ho⟩
      · exact ih z hn
      · exact .step (ih y hy) he ho

/-- Measurability of `{o | (Set.ofPred (PathFrom N o v)).Infinite}`. -/
theorem infinitePathFrom_measurable (N : FiniteRange.Neighbours) (v : Site) :
    MeasurableSet {o : Site → Bool | (Set.ofPred (PathFrom N o v)).Infinite} := by
  have hsteps (n : ℕ) (z : Site) : MeasurableSet {o : Site → Bool | pathFromSteps N o v n z} := by
    induction n generalizing z with
    | zero =>
      simp only [pathFromSteps, Set.ofPred_and]
      exact (MeasurableSet.const _).inter
        ((measurableSet_singleton true).preimage (measurable_pi_apply v))
    | succ n ih =>
      simp only [pathFromSteps, Set.ofPred_or, Set.ofPred_exists, Set.ofPred_and]
      exact (ih z).union (MeasurableSet.iUnion fun y ↦ (ih y).inter
        ((MeasurableSet.const _).inter
          ((measurableSet_singleton true).preimage (measurable_pi_apply z))))
  have hpath (z : Site) : MeasurableSet {o : Site → Bool | PathFrom N o v z} := by
    have heq : {o : Site → Bool | PathFrom N o v z} =
        ⋃ n : ℕ, {o : Site → Bool | pathFromSteps N o v n z} := by
      ext o; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]; exact pathFrom_iff_steps N o v z
    rw [heq]
    exact MeasurableSet.iUnion fun n ↦ hsteps n z
  have heq : {o : Site → Bool | (Set.ofPred (PathFrom N o v)).Infinite} =
      ⋂ n : ℕ, ⋃ s : Finset Site, ⋃ (_ : n < s.card), ⋂ z ∈ s, {o | PathFrom N o v z} := by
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

/-- Measurability of `{o | anyInf N o}`. -/
theorem anyInf_measurable (N : FiniteRange.Neighbours) :
    MeasurableSet {o : Site → Bool | anyInf N o} := by
  have heq : {o : Site → Bool | anyInf N o} =
      ⋃ v : Site, {o : Site → Bool | (Set.ofPred (PathFrom N o v)).Infinite} := by
    ext o; simp [anyInf]
  rw [heq]
  exact MeasurableSet.iUnion fun v ↦ infinitePathFrom_measurable N v

/-- Open path avoiding a forbidden finite set `F`. -/
private inductive PathAvoid (N : FiniteRange.Neighbours) (o : Site → Bool) (F : Finset Site)
    (v : Site) : Site → Prop
  | refl (ho : o v = true) (hv : v ∉ F) : PathAvoid N o F v v
  | step {u w} (h : PathAvoid N o F v u) (he : w ∈ N u) (ho : o w = true) (hw : w ∉ F) :
      PathAvoid N o F v w

/-- Every path avoiding `F` from `u` to `w ≠ u` starts with a step to some neighbor `x ∈ N u \ F`
and continues avoiding `insert u F`. -/
private theorem pathAvoid_first_step {N o F u w} (h : PathAvoid N o F u w) (hne : w ≠ u) :
    ∃ x ∈ N u, o x = true ∧ x ∉ insert u F ∧ PathAvoid N o (insert u F) x w := by
  induction h with
  | refl _ _ => exact absurd rfl hne
  | @step a b hprev he hb hbF ih =>
    by_cases hau : a = u
    · subst hau
      refine ⟨b, he, hb, ?_, .refl hb ?_⟩
      · simp [hne, hbF]
      · simp [hne, hbF]
    · obtain ⟨x, hxN, hxo, hxF, hxP⟩ := ih hau
      by_cases hbu : b = u
      · exact absurd hbu hne
      · exact ⟨x, hxN, hxo, hxF, .step hxP he hb (by simp [hbu, hbF])⟩

/-- König step: from a vertex `u ∉ F` with infinitely many `PathAvoid F`-reachable sites,
there is a neighbor `x ∈ N u` with `o x = true`, `x ∉ insert u F`, and infinitely many
`PathAvoid (insert u F)`-reachable sites. -/
private theorem exists_next_inf {N o F u}
    (hinf : (Set.ofPred (PathAvoid N o F u)).Infinite) :
    ∃ x ∈ N u, o x = true ∧ x ∉ insert u F ∧
      (Set.ofPred (PathAvoid N o (insert u F) x)).Infinite := by
  by_contra hall
  push Not at hall
  have hsub : Set.ofPred (PathAvoid N o F u) ⊆
      {u} ∪ ⋃ x ∈ (N u).filter (fun x ↦ o x = true ∧ x ∉ insert u F),
        Set.ofPred (PathAvoid N o (insert u F) x) := by
    intro w hw
    by_cases hwu : w = u
    · exact Or.inl hwu
    · right
      obtain ⟨x, hxN, hxo, hxF, hxP⟩ := pathAvoid_first_step hw hwu
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hxN, hxo, hxF⟩) hxP
  have hfin : ({u} ∪ ⋃ x ∈ (N u).filter (fun x ↦ o x = true ∧ x ∉ insert u F),
      Set.ofPred (PathAvoid N o (insert u F) x)).Finite := by
    refine (Set.finite_singleton u).union ((Finset.finite_toSet _).biUnion fun x hx ↦ ?_)
    have ⟨hxN, hxo, hxF⟩ := Finset.mem_filter.mp hx
    exact hall x hxN hxo hxF
  exact hinf (hfin.subset hsub)

/-- From any infinite open cluster, extract an infinite injective open path `p : ℕ → Site`. -/
private theorem exists_inf_simple_path {N : FiniteRange.Neighbours} {o : Site → Bool}
    (h : anyInf N o) :
    ∃ p : ℕ → Site, Function.Injective p ∧ (∀ n, o (p n) = true) ∧ (∀ n, p (n + 1) ∈ N (p n)) := by
  obtain ⟨v, hv⟩ := h
  have hv0 : (Set.ofPred (PathAvoid N o ∅ v)).Infinite := by
    refine hv.mono fun z hz ↦ ?_
    induction hz with
    | refl ho => exact PathAvoid.refl ho (by simp)
    | step _ he ho ih => exact PathAvoid.step ih he ho (by simp)
  have hvo : o v = true := by
    obtain ⟨z, hz⟩ := hv0.nonempty
    induction hz with
    | refl ho _ => exact ho
    | step _ _ _ _ ih => exact ih
  let State := { s : Site × Finset Site // o s.1 = true ∧ s.1 ∉ s.2 ∧
      (Set.ofPred (PathAvoid N o s.2 s.1)).Infinite }
  let stepFn : State → State := fun s ↦
    let hex := exists_next_inf s.2.2.2
    ⟨(Classical.choose hex, insert s.1.1 s.1.2),
      (Classical.choose_spec hex).2.1,
      (Classical.choose_spec hex).2.2.1,
      (Classical.choose_spec hex).2.2.2⟩
  let s0 : State := ⟨(v, ∅), hvo, by simp, hv0⟩
  let seq : ℕ → State := fun n ↦ stepFn^[n] s0
  refine ⟨fun n ↦ (seq n).1.1, ?_, fun n ↦ (seq n).2.1, fun n ↦ ?_⟩
  · have hmem : ∀ m n, m < n → (seq m).1.1 ∈ (seq n).1.2 := by
      intro m n hmn
      induction n with
      | zero => omega
      | succ k ih =>
        have hstep : (seq (k + 1)).1.2 = insert (seq k).1.1 (seq k).1.2 := by
          simp [seq, Function.iterate_succ_apply', stepFn]
        rw [hstep, Finset.mem_insert]
        by_cases hmk : m = k
        · exact Or.inl (by subst hmk; rfl)
        · exact Or.inr (ih (by omega))
    intro m n hEq
    dsimp only at hEq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (seq n).2.2.1 (hEq ▸ hmem m n hlt)
    · exact (seq m).2.2.1 (hEq.symm ▸ hmem n m hgt)
  · have hstep : seq (n + 1) = stepFn (seq n) := Function.iterate_succ_apply' stepFn n s0
    dsimp only; rw [hstep]
    exact (Classical.choose_spec (exists_next_inf (seq n).2.2.2)).1

/-- Lift an inside-tile `TilePath` to a global `PathFrom`. -/
private theorem tilePath_to_pathFrom {sh N_src N_tgt kS kT}
    (hcomp : StepCompat sh N_src N_tgt kS kT)
    {ω : Site → Fin 65536 × Fin 65536} {k : Site} {i j : Fin 16}
    (hp : TilePath kT (ω k).2 i j) :
    PathFrom N_tgt (projTgt4 sh ω) (tileCoord4 sh k i) (tileCoord4 sh k j) := by
  induction hp with
  | refl ho =>
    exact .refl (by simp [projTgt4, invTile4_tileCoord4, ho])
  | @step b c _ he ho ih =>
    exact .step ih (hcomp.tgt_inside k b c he) (by simp [projTgt4, invTile4_tileCoord4, ho])

/-- Core deterministic 4×4 block substitution theorem: if `dom4 kS kT` holds on every tile,
then any infinite open `N_src`-cluster yields an infinite open `N_tgt`-cluster. -/
theorem anyInf_of_dom4 {sh N_src N_tgt kS kT}
    (hcomp : StepCompat sh N_src N_tgt kS kT)
    {ω : Site → Fin 65536 × Fin 65536}
    (hgood : ∀ k : Site, dom4 kS kT (ω k).1 (ω k).2)
    (hinf : anyInf N_src (projSrc4 sh ω)) :
    anyInf N_tgt (projTgt4 sh ω) := by
  obtain ⟨p, hinj, hopen, hedge⟩ := exists_inf_simple_path hinf
  have hcross_exists : ∀ m : ℕ, ∃ n ≥ m, (invTile4 sh (p n)).1 ≠ (invTile4 sh (p (n + 1))).1 := by
    intro m
    by_contra hno
    push Not at hno
    have hsame : ∀ n ≥ m, (invTile4 sh (p n)).1 = (invTile4 sh (p m)).1 := by
      intro n hnm
      induction n with
      | zero =>
          have hm0 : m = 0 := by omega
          rw [hm0]
      | succ k ih =>
        by_cases hmk : m ≤ k
        · exact (hno k hmk).symm.trans (ih hmk)
        · have : k + 1 = m := by omega
          rw [this]
    let f : Fin 17 → Fin 16 := fun t ↦ (invTile4 sh (p (m + t.val))).2
    have hfinj : Function.Injective f := by
      intro t1 t2 ht
      have h1 : invTile4 sh (p (m + t1.val)) = invTile4 sh (p (m + t2.val)) :=
        Prod.ext
          ((hsame (m + t1.val) (by omega)).trans (hsame (m + t2.val) (by omega)).symm)
          ht
      have h2 : p (m + t1.val) = p (m + t2.val) := by
        simpa [tileCoord4_invTile4] using congrArg (fun ki ↦ tileCoord4 sh ki.1 ki.2) h1
      have h3 := hinj h2
      ext; omega
    have hcard := Fintype.card_le_of_injective f hfinj
    simp at hcard
  let nextCross (m : ℕ) : ℕ := Nat.find (hcross_exists m)
  have hnc_ge (m : ℕ) : m ≤ nextCross m := (Nat.find_spec (hcross_exists m)).1
  have hnc_ne (m : ℕ) : (invTile4 sh (p (nextCross m))).1 ≠ (invTile4 sh (p (nextCross m + 1))).1 :=
    (Nat.find_spec (hcross_exists m)).2
  have hnc_min (m n : ℕ) (hmn : m ≤ n) (hn : n < nextCross m) :
      (invTile4 sh (p n)).1 = (invTile4 sh (p (n + 1))).1 := by
    by_contra hne
    exact Nat.find_min (hcross_exists m) hn ⟨hmn, hne⟩
  let c : ℕ → ℕ := Nat.rec (nextCross 0) (fun _ prev ↦ nextCross (prev + 1))
  have hc_lt : ∀ r, c r < c (r + 1) := fun r ↦ by
    change c r < nextCross (c r + 1); exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hnc_ge _)
  have hc_ne : ∀ r, (invTile4 sh (p (c r))).1 ≠ (invTile4 sh (p (c r + 1))).1 := fun r ↦ by
    cases r with
    | zero => exact hnc_ne 0
    | succ r' => exact hnc_ne (c r' + 1)
  have hc_same_seg : ∀ r n, c r + 1 ≤ n → n < c (r + 1) →
      (invTile4 sh (p n)).1 = (invTile4 sh (p (n + 1))).1 := fun r n h1 h2 ↦
    hnc_min (c r + 1) n h1 h2
  have hseg : ∀ r, PathFrom N_tgt (projTgt4 sh ω) (p (c r + 1)) (p (c (r + 1))) := by
    intro r
    let a := p (c r + 1)
    let b := p (c (r + 1))
    let k := (invTile4 sh a).1
    have hstay : ∀ n, c r + 1 ≤ n → n ≤ c (r + 1) → (invTile4 sh (p n)).1 = k := by
      intro n h1 h2
      induction n with
      | zero => omega
      | succ m ih =>
        by_cases hm : c r + 1 ≤ m
        · exact (hc_same_seg r m hm (by omega)).symm.trans (ih hm (by omega))
        · have : m + 1 = c r + 1 := by omega
          rw [this]
    have hkb : (invTile4 sh b).1 = k := hstay (c (r + 1)) (by have := hc_lt r; omega) le_rfl
    by_cases hab : c r + 1 = c (r + 1)
    · have hne_nb : p (c r) ≠ p (c (r + 1) + 1) := fun h ↦ by
        have := hinj h; have := hc_lt r; omega
      have hc1 : (invTile4 sh a).1 ≠ (invTile4 sh (p (c r))).1 := (hc_ne r).symm
      have hc2 : (invTile4 sh a).1 ≠ (invTile4 sh (p (c (r + 1) + 1))).1 := by
        change (invTile4 sh (p (c r + 1))).1 ≠ _; rw [hab]; exact hc_ne (r + 1)
      have he1 : p (c r) ∈ N_src a := (hcomp.src_symm _ _).mp (hedge (c r))
      have he2 : p (c (r + 1) + 1) ∈ N_src a := by
        change p (c (r + 1) + 1) ∈ N_src (p (c r + 1)); rw [hab]; exact hedge (c (r + 1))
      have hmp := hcomp.cross_multi a (p (c r)) (p (c (r + 1) + 1)) hne_nb hc1 hc2 he1 he2
      have hopen_a : bit16 (ω k).1 (invTile4 sh a).2 = true := hopen (c r + 1)
      have htgt_a : projTgt4 sh ω a = true := (hgood k).1 _ hmp hopen_a
      have hEq : a = b := congrArg p hab
      change PathFrom N_tgt (projTgt4 sh ω) a b
      rw [← hEq]
      exact .refl htgt_a
    · have hsrc_tile : ∀ n, c r + 1 ≤ n → n ≤ c (r + 1) →
          TilePath kS (ω k).1 (invTile4 sh a).2 (invTile4 sh (p n)).2 := by
        intro n h1 h2
        induction n with
        | zero => omega
        | succ m ih =>
          by_cases hm : c r + 1 ≤ m
          · have hpm := ih hm (by omega)
            have hkm : (invTile4 sh (p m)).1 = k := hstay m hm (by omega)
            have hkmp : (invTile4 sh (p (m + 1))).1 = k := hstay (m + 1) (by omega) h2
            have he_m : tileCoord4 sh k (invTile4 sh (p (m + 1))).2 ∈
                N_src (tileCoord4 sh k (invTile4 sh (p m)).2) := by
              have h1 : tileCoord4 sh k (invTile4 sh (p (m + 1))).2 = p (m + 1) := by
                rw [← hkmp, tileCoord4_invTile4]
              have h2 : tileCoord4 sh k (invTile4 sh (p m)).2 = p m := by
                rw [← hkm, tileCoord4_invTile4]
              rw [h1, h2]; exact hedge m
            have hadj := hcomp.src_inside k _ _ he_m
            have ho_mp : bit16 (ω k).1 (invTile4 sh (p (m + 1))).2 = true := by
              have := hopen (m + 1); simpa [projSrc4, hkmp] using this
            exact .step hpm hadj ho_mp
          · have hm_eq : m + 1 = c r + 1 := by omega
            rw [hm_eq]
            exact .refl (hopen (c r + 1))
      have hpathS : TilePath kS (ω k).1 (invTile4 sh a).2 (invTile4 sh b).2 :=
        hsrc_tile (c (r + 1)) (by have := hc_lt r; omega) le_rfl
      have hba : isBoundary16 (invTile4 sh a).2 = true :=
        hcomp.cross_bdy a (p (c r)) (hc_ne r).symm ((hcomp.src_symm _ _).mp (hedge (c r)))
      have hbb : isBoundary16 (invTile4 sh b).2 = true :=
        hcomp.cross_bdy b (p (c (r + 1) + 1)) (hc_ne (r + 1)) (hedge (c (r + 1)))
      have hne_idx : (invTile4 sh a).2 ≠ (invTile4 sh b).2 := by
        intro heq
        have hinv : invTile4 sh a = invTile4 sh b := Prod.ext hkb.symm heq
        have hab_eq : a = b := by
          simpa [tileCoord4_invTile4] using congrArg (fun ki ↦ tileCoord4 sh ki.1 ki.2) hinv
        exact absurd (hinj hab_eq) hab
      have hpathT := (hgood k).2 _ _ hba hbb hne_idx hpathS
      have hpf := tilePath_to_pathFrom hcomp hpathT
      have hca : tileCoord4 sh k (invTile4 sh a).2 = a := tileCoord4_invTile4 sh a
      have hcb : tileCoord4 sh k (invTile4 sh b).2 = b := by
        rw [← hkb]; exact tileCoord4_invTile4 sh b
      simpa [hca, hcb] using hpf
  have hreach : ∀ r : ℕ, PathFrom N_tgt (projTgt4 sh ω) (p (c 0 + 1)) (p (c r + 1)) := by
    intro r
    induction r with
    | zero => exact .refl (hseg 0).left_open
    | succ r' ih =>
      have h1 := ih.trans (hseg r')
      have he : p (c (r' + 1) + 1) ∈ N_tgt (p (c (r' + 1))) :=
        hcomp.cross_eq _ _ (hc_ne (r' + 1)) (hedge (c (r' + 1)))
      exact .step h1 he (hseg (r' + 1)).left_open
  refine ⟨p (c 0 + 1), ?_⟩
  have hc_strict : StrictMono c := strictMono_nat_of_lt_succ hc_lt
  have hseq_inj : Function.Injective (fun r : ℕ ↦ p (c r + 1)) := by
    intro r1 r2 h
    have h1 := hinj h
    exact hc_strict.injective (by omega)
  exact (Set.infinite_range_of_injective hseq_inj).mono (by rintro _ ⟨r, rfl⟩; exact hreach r)

/-! ### Measure-theoretic 4×4 tile fields and 4-factor shift compatibility -/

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

private theorem marks_map_occupiedAt (p : unitInterval) :
    marks.map (occupiedAt p) = Measure.infinitePi (fun _ : Site ↦ bern1 p) := by
  unfold marks
  exact Measure.infinitePi_map_pi
    (μ := fun _ : Site ↦ (volume : Measure unitInterval)) (fun _ ↦ measurable_decide_le p)

/-- Discrete probability distribution on `α` given by nonnegative weights summing to `1`. -/
noncomputable def finDist {α : Type*} [Fintype α] [MeasurableSpace α]
    (w : α → ℝ) : Measure α :=
  ∑ x : α, ENNReal.ofReal (w x) • Measure.dirac x

private theorem finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (m : ι → Measure α) (S : Set α) :
    (∑ i ∈ s, m i) S = ∑ i ∈ s, m i S := by
  simp

theorem finDist_apply {α : Type*} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (w : α → ℝ) (S : Set α) :
    finDist w S = ∑ x : α, if x ∈ S then ENNReal.ofReal (w x) else 0 := by
  unfold finDist
  rw [finset_sum_measure_apply]
  apply Finset.sum_congr rfl
  intro x _
  rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
      Set.indicator, Pi.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

theorem finDist_isProb {α : Type*} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {w : α → ℝ} (hnn : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1) :
    IsProbabilityMeasure (finDist w) := by
  constructor
  rw [finDist_apply]
  simp only [Set.mem_univ, ↓reduceIte]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hnn x), hsum, ENNReal.ofReal_one]

/-- I.i.d. 4×4 tile occupation measure on `Site → Bool` at offset `sh` with tile law `w`. -/
noncomputable def tileFieldMeasure (sh : Site) (w : Fin 65536 → ℝ) : Measure (Site → Bool) :=
  (Measure.infinitePi (fun _ : Site ↦ finDist w)).map (projTile4 sh)

/-- Valid mask-level coupling on a 4×4 tile for `(kS, wS) → (kT, wT)`. -/
structure ValidMaskCoupling (kS kT : TileKind) (wS wT : Fin 65536 → ℝ) : Prop where
  src_nn : ∀ m, 0 ≤ wS m
  src_sum : ∑ m, wS m = 1
  tgt_nn : ∀ m, 0 ≤ wT m
  tgt_sum : ∑ m, wT m = 1
  exists_pi : ∃ π : Fin 65536 → Fin 65536 → ℝ,
    (∀ m₁ m₂, 0 ≤ π m₁ m₂) ∧
    (∀ m₁ m₂, π m₁ m₂ ≠ 0 → dom4 kS kT m₁ m₂) ∧
    (∀ m₁, ∑ m₂, π m₁ m₂ = wS m₁) ∧
    (∀ m₂, ∑ m₁, π m₁ m₂ = wT m₂)

private theorem generic_tile_coupling_le {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α]
    {wS wT : α → ℝ} {π : α → α → ℝ} {R : α → α → Prop}
    (hSnn : ∀ a, 0 ≤ wS a) (hSs : ∑ a, wS a = 1)
    (hTnn : ∀ b, 0 ≤ wT b) (hTs : ∑ b, wT b = 1)
    (hnn : ∀ a b, 0 ≤ π a b)
    (hdom : ∀ a b, π a b ≠ 0 → R a b)
    (hmargS : ∀ a, ∑ b, π a b = wS a)
    (hmargT : ∀ b, ∑ a, π a b = wT b)
    (proj : (Site → α) → (Site → Bool)) (hmeas_proj : Measurable proj)
    {E1 E2 : Set (Site → Bool)} (hE1 : MeasurableSet E1) (hE2 : MeasurableSet E2)
    (hlift : ∀ ω : Site → α × α, (∀ k : Site, R (ω k).1 (ω k).2) →
      proj (fun k ↦ (ω k).1) ∈ E1 → proj (fun k ↦ (ω k).2) ∈ E2) :
    ((Measure.infinitePi (fun _ : Site ↦ finDist wS)).map proj).real E1 ≤
      ((Measure.infinitePi (fun _ : Site ↦ finDist wT)).map proj).real E2 := by
  have : IsProbabilityMeasure (finDist wS) := finDist_isProb hSnn hSs
  have : IsProbabilityMeasure (finDist wT) := finDist_isProb hTnn hTs
  let πFlat : α × α → ℝ := fun xy ↦ π xy.1 xy.2
  have hπ_nn : ∀ xy, 0 ≤ πFlat xy := fun xy ↦ hnn xy.1 xy.2
  have hπ_sum : ∑ xy : α × α, πFlat xy = 1 := by
    rw [Fintype.sum_prod_type]; dsimp only [πFlat]; simp_rw [hmargS]; exact hSs
  have : IsProbabilityMeasure (finDist πFlat) := finDist_isProb hπ_nn hπ_sum
  let μ := Measure.infinitePi (fun _ : Site ↦ finDist πFlat)
  have hmeas_fst : Measurable (fun ω : Site → α × α ↦ fun k ↦ (ω k).1) :=
    measurable_pi_iff.mpr fun k ↦ measurable_fst.comp (measurable_pi_apply k)
  have hmeas_snd : Measurable (fun ω : Site → α × α ↦ fun k ↦ (ω k).2) :=
    measurable_pi_iff.mpr fun k ↦ measurable_snd.comp (measurable_pi_apply k)
  have hmarg1 : (finDist πFlat).map Prod.fst = finDist wS := by
    ext S _
    rw [Measure.map_apply measurable_fst MeasurableSet.of_discrete, finDist_apply, finDist_apply,
        Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a ∈ S
    · simp only [Set.mem_preimage, ha, ↓reduceIte]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ hnn a b), hmargS a]
    · simp only [Set.mem_preimage, ha, ↓reduceIte, Finset.sum_const_zero]
  have hmarg2 : (finDist πFlat).map Prod.snd = finDist wT := by
    ext S _
    rw [Measure.map_apply measurable_snd MeasurableSet.of_discrete, finDist_apply, finDist_apply,
        Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : b ∈ S
    · simp only [Set.mem_preimage, hb, ↓reduceIte]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hnn a b), hmargT b]
    · simp only [Set.mem_preimage, hb, ↓reduceIte, Finset.sum_const_zero]
  have hmap_src : μ.map (proj ∘ fun ω k ↦ (ω k).1) = (Measure.infinitePi (fun _ : Site ↦ finDist wS)).map proj := by
    rw [← Measure.map_map hmeas_proj hmeas_fst]
    have hpi : μ.map (fun ω k ↦ (ω k).1) = Measure.infinitePi (fun _ : Site ↦ finDist wS) := by
      simpa [μ, hmarg1] using
        Measure.infinitePi_map_pi (μ := fun _ : Site ↦ finDist πFlat) (fun _ ↦ measurable_fst)
    rw [hpi]
  have hmap_tgt : μ.map (proj ∘ fun ω k ↦ (ω k).2) = (Measure.infinitePi (fun _ : Site ↦ finDist wT)).map proj := by
    rw [← Measure.map_map hmeas_proj hmeas_snd]
    have hpi : μ.map (fun ω k ↦ (ω k).2) = Measure.infinitePi (fun _ : Site ↦ finDist wT) := by
      simpa [μ, hmarg2] using
        Measure.infinitePi_map_pi (μ := fun _ : Site ↦ finDist πFlat) (fun _ ↦ measurable_snd)
    rw [hpi]
  let G : Set (Site → α × α) := {ω | ∀ k : Site, R (ω k).1 (ω k).2}
  have hG_compl : μ Gᶜ = 0 := by
    have hcompl : Gᶜ = ⋃ k : Site, {ω | ¬ R (ω k).1 (ω k).2} := by
      ext ω; simp [G]
    rw [hcompl, measure_iUnion_null_iff]
    intro k
    have hcyl : {ω : Site → α × α | ¬ R (ω k).1 (ω k).2} =
        Set.pi ({k} : Set Site) (fun _ ↦ {xy | ¬ R xy.1 xy.2}) := by
      ext ω; simp
    rw [hcyl]
    have hpi := Measure.infinitePi_pi (μ := fun _ : Site ↦ finDist πFlat)
      (s := {k}) (t := fun _ ↦ {xy | ¬ R xy.1 xy.2})
      (fun _ _ ↦ MeasurableSet.of_discrete)
    simp only [Finset.coe_singleton, Finset.prod_singleton] at hpi
    rw [hpi, finDist_apply]
    apply Finset.sum_eq_zero
    intro xy _
    split_ifs with hbad
    · have h0 : π xy.1 xy.2 = 0 := by
        by_contra hne; exact hbad (hdom xy.1 xy.2 hne)
      rw [show πFlat xy = 0 from h0, ENNReal.ofReal_zero]
    · rfl
  have hsub : (proj ∘ fun ω k ↦ (ω k).1) ⁻¹' E1 ∩ G ⊆ (proj ∘ fun ω k ↦ (ω k).2) ⁻¹' E2 :=
    fun ω ⟨h1, hg⟩ ↦ hlift ω hg h1
  rw [Measure.real, Measure.real, ← hmap_src, ← hmap_tgt,
      Measure.map_apply (hmeas_proj.comp hmeas_fst) hE1,
      Measure.map_apply (hmeas_proj.comp hmeas_snd) hE2]
  refine ENNReal.toReal_mono (measure_ne_top μ _) ?_
  calc μ ((proj ∘ fun ω k ↦ (ω k).1) ⁻¹' E1)
      ≤ μ (((proj ∘ fun ω k ↦ (ω k).1) ⁻¹' E1 ∩ G) ∪ Gᶜ) :=
        measure_mono fun ω hω ↦ by by_cases hg : ω ∈ G <;> [exact Or.inl ⟨hω, hg⟩; exact Or.inr hg]
    _ ≤ μ ((proj ∘ fun ω k ↦ (ω k).1) ⁻¹' E1 ∩ G) + μ Gᶜ := measure_union_le _ _
    _ = μ ((proj ∘ fun ω k ↦ (ω k).1) ⁻¹' E1 ∩ G) := by rw [hG_compl, add_zero]
    _ ≤ μ ((proj ∘ fun ω k ↦ (ω k).2) ⁻¹' E2) := measure_mono hsub

/-- Single-step 4×4 block substitution inequality: a valid mask coupling lifts `anyInf` probability
from `(N_src, wS)` to `(N_tgt, wT)` on tiling `sh`. -/
theorem block4x4_substitution_le {sh N_src N_tgt kS kT wS wT}
    (hcomp : StepCompat sh N_src N_tgt kS kT)
    (hvc : ValidMaskCoupling kS kT wS wT) :
    (tileFieldMeasure sh wS).real {o | anyInf N_src o} ≤
      (tileFieldMeasure sh wT).real {o | anyInf N_tgt o} := by
  obtain ⟨π, hnn, hdom, hmargS, hmargT⟩ := hvc.exists_pi
  have hmeas_tile : Measurable (projTile4 sh) :=
    measurable_pi_iff.mpr fun z ↦
      (measurable_of_countable (fun m : Fin 65536 ↦ bit16 m (invTile4 sh z).2)).comp
        (measurable_pi_apply (invTile4 sh z).1)
  exact generic_tile_coupling_le hvc.src_nn hvc.src_sum hvc.tgt_nn hvc.tgt_sum
    hnn hdom hmargS hmargT (projTile4 sh) hmeas_tile
    (anyInf_measurable N_src) (anyInf_measurable N_tgt)
    (fun ω hg hinf ↦ anyInf_of_dom4 hcomp hg hinf)

/-! ### Bernoulli 4×4 tile law and endpoint bridges -/

/-- Exact i.i.d. Bernoulli(p) weight of a 16-bit 4×4 tile mask `m`. -/
def bern16 (p : ℝ) (m : Fin 65536) : ℝ :=
  p ^ (pop16 m) * (1 - p) ^ (16 - pop16 m)

theorem bern16_eq_prod (p : ℝ) (m : Fin 65536) :
    bern16 p m = ∏ i : Fin 16, if bit16 m i then p else 1 - p := by
  unfold bern16 pop16
  let S := Finset.univ.filter (fun i : Fin 16 ↦ bit16 m i = true)
  have hcard : (∑ i : Fin 16, (bit16 m i).toNat) = S.card := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _; cases bit16 m i <;> simp
  have hcard_le : S.card ≤ 16 := by
    have := Finset.card_le_univ S; simpa using this
  have hcard_c : 16 - S.card = Sᶜ.card := by
    have hadd := Finset.card_add_card_compl S
    have huniv : Fintype.card (Fin 16) = 16 := Fintype.card_fin 16
    omega
  rw [hcard, hcard_c, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin 16 ↦ bit16 m i = true)]
  have h1 : (∏ i ∈ S, if bit16 m i = true then p else 1 - p) = p ^ S.card := by
    trans (∏ _i ∈ S, p)
    · exact Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
    · simp
  have h2 : (∏ i ∈ Finset.univ.filter (fun i : Fin 16 ↦ ¬ bit16 m i = true),
      if bit16 m i = true then p else 1 - p) = (1 - p) ^ Sᶜ.card := by
    have hfilt : Finset.univ.filter (fun i : Fin 16 ↦ ¬ bit16 m i = true) = Sᶜ := by
      ext i; simp [S]
    rw [hfilt]; trans (∏ _i ∈ Sᶜ, (1 - p))
    · exact Finset.prod_congr rfl fun i hi ↦ by
        have : bit16 m i ≠ true := by simpa [S] using hi
        simp [this]
    · simp
  rw [h1, h2]

/-- Equivalence between `Fin 65536` and `Fin 16 → Bool`. -/
def mask16Equiv : Fin 65536 ≃ (Fin 16 → Bool) where
  toFun := bit16
  invFun b := ⟨∑ i : Fin 16, (b i).toNat * 2 ^ i.val, by
    have h : ∑ i : Fin 16, (b i).toNat * 2 ^ i.val ≤ ∑ i : Fin 16, 2 ^ i.val :=
      Finset.sum_le_sum fun i _ ↦ by cases b i <;> simp
    have hsum : (∑ i : Fin 16, 2 ^ i.val) = 65535 := by decide
    omega⟩
  left_inv m := by
    ext
    dsimp only
    have h : ∀ (k : ℕ) (n : ℕ), (∑ i : Fin k, (((n >>> i.val) &&& 1 == 1).toNat * 2 ^ i.val)) = n % 2 ^ k := by
      intro k
      induction k with
      | zero => intro n; simp [Nat.mod_one]
      | succ k ih =>
        intro n
        rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc]; rw [ih n]
        have hbit : (((n >>> k) &&& 1 == 1).toNat) = (n / 2 ^ k) % 2 := by
          rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
          cases hmod : (n / 2 ^ k) % 2 with
          | zero => simp
          | succ r =>
            have : r = 0 := by omega
            subst this; simp
        simp only [Fin.val_last, hbit]
        have h2 : n % 2 ^ (k + 1) = n % 2 ^ k + ((n / 2 ^ k) % 2) * 2 ^ k := by
          have hdiv := Nat.div_add_mod n (2 ^ k)
          have hdiv2 := Nat.div_add_mod (n / 2 ^ k) 2
          have hmod1 : n % 2 ^ k < 2 ^ k := Nat.mod_lt n (by positivity)
          have hmod2 : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
          have heq : n = 2 ^ (k + 1) * ((n / 2 ^ k) / 2) + (n % 2 ^ k + ((n / 2 ^ k) % 2) * 2 ^ k) := by
            have hstep : 2 ^ (k + 1) * ((n / 2 ^ k) / 2) + (n % 2 ^ k + ((n / 2 ^ k) % 2) * 2 ^ k) =
                2 ^ k * (2 * ((n / 2 ^ k) / 2) + (n / 2 ^ k) % 2) + n % 2 ^ k := by
              rw [pow_succ]; ring
            rw [hstep, hdiv2, hdiv]
          have hlt : n % 2 ^ k + ((n / 2 ^ k) % 2) * 2 ^ k < 2 ^ (k + 1) := by
            have hle : ((n / 2 ^ k) % 2) ≤ 1 := by omega
            have hmul : ((n / 2 ^ k) % 2) * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right _ hle
            rw [pow_succ]; omega
          conv_lhs => rw [heq]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        omega
    simpa [bit16, Nat.mod_eq_of_lt m.isLt] using h 16 m.val
  right_inv b := by
    funext j
    simp only [bit16]
    have hdiv : (∑ i : Fin 16, (b i).toNat * 2 ^ i.val) / 2 ^ j.val % 2 = (b j).toNat := by
      have hsplit : (∑ i : Fin 16, (b i).toNat * 2 ^ i.val) =
          (∑ i ∈ Finset.univ.filter (fun i : Fin 16 ↦ i.val < j.val), (b i).toNat * 2 ^ i.val) +
          (b j).toNat * 2 ^ j.val +
          (∑ i ∈ Finset.univ.filter (fun i : Fin 16 ↦ j.val < i.val), (b i).toNat * 2 ^ i.val) := by
        have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : Fin 16 ↦ i.val < j.val) (fun i : Fin 16 ↦ (b i).toNat * 2 ^ i.val)).symm
        rw [h1]
        have h2 : Finset.univ.filter (fun i : Fin 16 ↦ ¬ i.val < j.val) =
            insert j (Finset.univ.filter (fun i : Fin 16 ↦ j.val < i.val)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro h; by_cases heq : i = j; · exact Or.inl heq
            · exact Or.inr (lt_of_le_of_ne (not_lt.mp h) (fun h' ↦ heq (Fin.ext h'.symm)))
          · rintro (rfl | hlt) <;> omega
        rw [h2, Finset.sum_insert (by simp)]
        ring
      have hlo : (∑ i ∈ Finset.univ.filter (fun i : Fin 16 ↦ i.val < j.val),
          (b i).toNat * 2 ^ i.val) < 2 ^ j.val := by
        calc ∑ i ∈ Finset.univ.filter (fun i : Fin 16 ↦ i.val < j.val), (b i).toNat * 2 ^ i.val
            ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin 16 ↦ i.val < j.val), 2 ^ i.val :=
              Finset.sum_le_sum fun i _ ↦ by cases b i <;> simp
          _ = ∑ k ∈ Finset.range j.val, 2 ^ k := by
              refine Finset.sum_bij (fun i _ ↦ i.val)
                (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
                (fun i1 _ i2 _ h ↦ Fin.ext h)
                (fun k hk ↦ ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
                (fun _ _ ↦ rfl)
          _ < 2 ^ j.val := by
              have hgp : ∀ n : ℕ, ∑ k ∈ Finset.range n, 2 ^ k + 1 = 2 ^ n := by
                intro n; induction n with
                | zero => simp
                | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
              have := hgp j.val; omega
      have hhi : 2 ^ (j.val + 1) ∣
          ∑ i ∈ Finset.univ.filter (fun i : Fin 16 ↦ j.val < i.val), (b i).toNat * 2 ^ i.val := by
        refine Finset.dvd_sum fun i hi ↦ ?_
        have hlt := (Finset.mem_filter.mp hi).2
        exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hlt) _
      obtain ⟨q, hq⟩ := hhi
      rw [hsplit, hq, pow_succ]
      have hpos : 0 < 2 ^ j.val := by positivity
      have hcalc : ((∑ i ∈ Finset.univ.filter (fun i : Fin 16 ↦ i.val < j.val),
            (b i).toNat * 2 ^ i.val) + (b j).toNat * 2 ^ j.val + 2 ^ j.val * 2 * q) / 2 ^ j.val =
          (b j).toNat + 2 * q := by
        have : (∑ i ∈ Finset.univ.filter (fun i : Fin 16 ↦ i.val < j.val),
              (b i).toNat * 2 ^ i.val) + (b j).toNat * 2 ^ j.val + 2 ^ j.val * 2 * q =
            (∑ i ∈ Finset.univ.filter (fun i : Fin 16 ↦ i.val < j.val),
              (b i).toNat * 2 ^ i.val) + ((b j).toNat + 2 * q) * 2 ^ j.val := by ring
        rw [this, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlo, zero_add]
      rw [hcalc, Nat.add_mul_mod_self_left]
      cases b j <;> simp
    rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, hdiv]
    cases b j <;> simp

theorem sum_bern16 (p : ℝ) : ∑ m : Fin 65536, bern16 p m = 1 := by
  simp_rw [bern16_eq_prod]
  have h := (Fintype.prod_sum (fun (_ : Fin 16) (b : Bool) ↦ if b then p else 1 - p)).symm
  have h1 : (∑ b : Bool, if b = true then p else 1 - p) = 1 := by
    rw [Fintype.sum_bool]; simp
  simp only [h1, Finset.prod_const_one] at h
  trans (∑ x : Fin 16 → Bool, ∏ i : Fin 16, if x i = true then p else 1 - p)
  · rw [← Equiv.sum_comp mask16Equiv.symm]
    apply Finset.sum_congr rfl
    intro f _
    apply Finset.prod_congr rfl
    intro i _
    have : bit16 (mask16Equiv.symm f) i = f i := congrFun (mask16Equiv.apply_symm_apply f) i
    rw [this]
  · exact h

/-- I.i.d. 4×4 tile field with `bern16 p` equals the Bernoulli(p) occupation measure. -/
theorem tileFieldMeasure_bern16 (sh : Site) (p : unitInterval) :
    tileFieldMeasure sh (bern16 (p : ℝ)) = marks.map (occupiedAt p) := by
  have hnn : ∀ m : Fin 65536, 0 ≤ bern16 (p : ℝ) m := fun m ↦ by
    unfold bern16; exact mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (sub_nonneg.mpr p.2.2) _)
  have : IsProbabilityMeasure (finDist (bern16 (p : ℝ))) := finDist_isProb hnn (sum_bern16 p)
  rw [marks_map_occupiedAt p]
  have hmeas_proj : Measurable (projTile4 sh) :=
    measurable_pi_iff.mpr fun z ↦
      (measurable_of_countable (fun m : Fin 65536 ↦ bit16 m (invTile4 sh z).2)).comp
        (measurable_pi_apply (invTile4 sh z).1)
  refine Measure.eq_infinitePi (fun _ ↦ bern1 p) fun s E hE ↦ ?_
  rw [tileFieldMeasure, Measure.map_apply hmeas_proj
      (MeasurableSet.pi (Finset.countable_toSet s) fun z _ ↦ hE z)]
  let K : Finset Site := s.image (fun z ↦ (invTile4 sh z).1)
  let F : Site → Set (Fin 65536) := fun k ↦
    {m | ∀ i : Fin 16, tileCoord4 sh k i ∈ s → bit16 m i ∈ E (tileCoord4 sh k i)}
  have hpre : projTile4 sh ⁻¹' Set.pi (s : Set Site) E = Set.pi (K : Set Site) F := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, F, projTile4]
    constructor
    · intro h k _ i hi
      have hinv := invTile4_tileCoord4 sh k i
      simpa [hinv] using h (tileCoord4 sh k i) hi
    · intro h z hz
      have hk : (invTile4 sh z).1 ∈ K := Finset.mem_image_of_mem _ hz
      have hcoord := tileCoord4_invTile4 sh z
      simpa [hcoord] using h _ hk (invTile4 sh z).2 (hcoord.symm ▸ hz)
  rw [hpre, Measure.infinitePi_pi (μ := fun _ : Site ↦ finDist (bern16 (p : ℝ)))
      (fun k _ ↦ MeasurableSet.of_discrete)]
  have hbern_prod (m : Fin 65536) :
      ENNReal.ofReal (bern16 (p : ℝ) m) = ∏ i : Fin 16, bern1 p {bit16 m i} := by
    rw [bern16_eq_prod]
    have h1 : ∀ b : Bool, bern1 p {b} = ENNReal.ofReal (if b then (p : ℝ) else 1 - (p : ℝ)) := by
      intro b; cases b
      · simpa using bern1_apply_false p
      · simpa using bern1_apply_true p
    simp_rw [h1]
    rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ by
      split_ifs; exact p.2.1; exact sub_nonneg.mpr p.2.2]
  have htile (k : Site) :
      finDist (bern16 (p : ℝ)) (F k) =
        ∏ i : Fin 16, if tileCoord4 sh k i ∈ s then bern1 p (E (tileCoord4 sh k i)) else 1 := by
    rw [finDist_apply]
    let f : Fin 16 → Bool → ℝ≥0∞ := fun i b ↦
      if tileCoord4 sh k i ∈ s then (if b ∈ E (tileCoord4 sh k i) then bern1 p {b} else 0)
      else bern1 p {b}
    have hf_sum (i : Fin 16) :
        ∑ b : Bool, f i b =
          if tileCoord4 sh k i ∈ s then bern1 p (E (tileCoord4 sh k i)) else 1 := by
      split_ifs with hi
      · simp only [f, hi, ↓reduceIte, Fintype.sum_bool]
        by_cases ht : true ∈ E (tileCoord4 sh k i) <;> by_cases hf : false ∈ E (tileCoord4 sh k i)
        · have hEeq : E (tileCoord4 sh k i) = Set.univ := by ext b; cases b <;> simp [ht, hf]
          rw [ite_eq_left ht, ite_eq_left hf, hEeq,
              ← measure_union (by simp : Disjoint ({true} : Set Bool) {false})
                (measurableSet_singleton false)]
          congr 1; ext b; cases b <;> simp
        · have hEeq : E (tileCoord4 sh k i) = {true} := by ext b; cases b <;> simp [ht, hf]
          rw [ite_eq_left ht, ite_eq_right hf, hEeq, add_zero]
        · have hEeq : E (tileCoord4 sh k i) = {false} := by ext b; cases b <;> simp [ht, hf]
          rw [ite_eq_right ht, ite_eq_left hf, hEeq, zero_add]
        · have hEeq : E (tileCoord4 sh k i) = ∅ := by ext b; cases b <;> simp [ht, hf]
          rw [ite_eq_right ht, ite_eq_right hf, hEeq, add_zero, measure_empty]
      · simp only [f, hi, ↓reduceIte, Fintype.sum_bool]
        rw [← measure_union (by simp : Disjoint ({true} : Set Bool) {false})
          (measurableSet_singleton false)]
        have huniv : ({true} : Set Bool) ∪ {false} = Set.univ := by ext b; cases b <;> simp
        rw [huniv, measure_univ]
    simp_rw [← hf_sum]
    rw [Fintype.prod_sum, ← Equiv.sum_comp mask16Equiv]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hm : m ∈ F k
    · simp only [hm, ↓reduceIte, hbern_prod]
      apply Finset.prod_congr rfl
      intro i _
      simp only [f, mask16Equiv, Equiv.coe_fn_mk]
      split_ifs with hi hmem
      · rfl
      · exact absurd (hm i hi) hmem
      · rfl
    · simp only [hm, ↓reduceIte]
      simp only [F, Set.mem_ofPred_eq] at hm
      push Not at hm
      obtain ⟨i, hi, hnot⟩ := hm
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f, mask16Equiv, hi, hnot])).symm
  simp_rw [htile]
  rw [← Finset.prod_product', ← Finset.prod_filter]
  refine Finset.prod_bij (fun ki _ ↦ tileCoord4 sh ki.1 ki.2)
    (fun ki hki ↦ (Finset.mem_filter.mp hki).2)
    (fun ki1 _ ki2 _ h ↦ (tileEquiv4 sh).injective h)
    (fun z hz ↦ ⟨invTile4 sh z, Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz, Finset.mem_univ _⟩,
       by rwa [tileCoord4_invTile4]⟩, tileCoord4_invTile4 sh z⟩)
    (fun _ _ ↦ rfl)

/-! ### 4-factor correlated field and shift compatibility between `T_r` and `T_{r+1}` -/

/-- State type for the 4 independent sub-blocks `A` (3×3), `B` (3×1), `C` (1×3), `D` (1×1). -/
abbrev Factor4 := Fin 512 × Fin 8 × Fin 8 × Fin 2

/-- Bit extraction for `Fin 512`, `Fin 8`, `Fin 2`. -/
def bitN {N : ℕ} (m : Fin N) (i : ℕ) : Bool := ((m.val >>> i) &&& 1) == 1

/-- Assemble a 16-bit tile mask for `T_r` (target orientation):
`D` at `(0,0)`, `B` at `{1,2,3}×{0}`, `C` at `{0}×{1,2,3}`, `A` at `{1,2,3}²`. -/
def packTgt4 (f : Factor4) : Fin 65536 :=
  mask16Equiv.symm fun i ↦
    let x := i.val % 4
    let y := i.val / 4
    if x == 0 && y == 0 then bitN f.2.2.2 0
    else if y == 0 then bitN f.2.1 (x - 1)
    else if x == 0 then bitN f.2.2.1 (y - 1)
    else bitN f.1 ((y - 1) * 3 + (x - 1))

/-- Assemble a 16-bit tile mask for `T_{r+1}` (source orientation):
`A` at `{0,1,2}²`, `B` at `{0,1,2}×{3}`, `C` at `{3}×{0,1,2}`, `D` at `(3,3)`. -/
def packSrc4 (f : Factor4) : Fin 65536 :=
  mask16Equiv.symm fun i ↦
    let x := i.val % 4
    let y := i.val / 4
    if x == 3 && y == 3 then bitN f.2.2.2 0
    else if y == 3 then bitN f.2.1 x
    else if x == 3 then bitN f.2.2.1 y
    else bitN f.1 (y * 3 + x)

/-- Extract the 4-factor tuple from a 16-bit mask in target (`T_r`) orientation. -/
def unpackTgt4 (m : Fin 65536) : Factor4 :=
  let a : Fin 512 := ⟨∑ j : Fin 9, (bit16 m ⟨(j.val / 3 + 1) * 4 + (j.val % 3 + 1), by omega⟩).toNat * 2 ^ j.val, by
    have h : ∑ j : Fin 9, (bit16 m ⟨(j.val / 3 + 1) * 4 + (j.val % 3 + 1), by omega⟩).toNat * 2 ^ j.val ≤
        ∑ j : Fin 9, 2 ^ j.val := Finset.sum_le_sum fun j _ ↦ by cases bit16 m _ <;> simp
    have hs : (∑ j : Fin 9, 2 ^ j.val) = 511 := by decide
    omega⟩
  let b : Fin 8 := ⟨∑ j : Fin 3, (bit16 m ⟨j.val + 1, by omega⟩).toNat * 2 ^ j.val, by
    have h : ∑ j : Fin 3, (bit16 m ⟨j.val + 1, by omega⟩).toNat * 2 ^ j.val ≤
        ∑ j : Fin 3, 2 ^ j.val := Finset.sum_le_sum fun j _ ↦ by cases bit16 m _ <;> simp
    have hs : (∑ j : Fin 3, 2 ^ j.val) = 7 := by decide
    omega⟩
  let c : Fin 8 := ⟨∑ j : Fin 3, (bit16 m ⟨(j.val + 1) * 4, by omega⟩).toNat * 2 ^ j.val, by
    have h : ∑ j : Fin 3, (bit16 m ⟨(j.val + 1) * 4, by omega⟩).toNat * 2 ^ j.val ≤
        ∑ j : Fin 3, 2 ^ j.val := Finset.sum_le_sum fun j _ ↦ by cases bit16 m _ <;> simp
    have hs : (∑ j : Fin 3, 2 ^ j.val) = 7 := by decide
    omega⟩
  let d : Fin 2 := ⟨(bit16 m 0).toNat, by cases bit16 m 0 <;> simp⟩
  (a, b, c, d)

/-- Extract the 4-factor tuple from a 16-bit mask in source (`T_{r+1}`) orientation. -/
def unpackSrc4 (m : Fin 65536) : Factor4 :=
  let a : Fin 512 := ⟨∑ j : Fin 9, (bit16 m ⟨(j.val / 3) * 4 + (j.val % 3), by omega⟩).toNat * 2 ^ j.val, by
    have h : ∑ j : Fin 9, (bit16 m ⟨(j.val / 3) * 4 + (j.val % 3), by omega⟩).toNat * 2 ^ j.val ≤
        ∑ j : Fin 9, 2 ^ j.val := Finset.sum_le_sum fun j _ ↦ by cases bit16 m _ <;> simp
    have hs : (∑ j : Fin 9, 2 ^ j.val) = 511 := by decide
    omega⟩
  let b : Fin 8 := ⟨∑ j : Fin 3, (bit16 m ⟨12 + j.val, by omega⟩).toNat * 2 ^ j.val, by
    have h : ∑ j : Fin 3, (bit16 m ⟨12 + j.val, by omega⟩).toNat * 2 ^ j.val ≤
        ∑ j : Fin 3, 2 ^ j.val := Finset.sum_le_sum fun j _ ↦ by cases bit16 m _ <;> simp
    have hs : (∑ j : Fin 3, 2 ^ j.val) = 7 := by decide
    omega⟩
  let c : Fin 8 := ⟨∑ j : Fin 3, (bit16 m ⟨j.val * 4 + 3, by omega⟩).toNat * 2 ^ j.val, by
    have h : ∑ j : Fin 3, (bit16 m ⟨j.val * 4 + 3, by omega⟩).toNat * 2 ^ j.val ≤
        ∑ j : Fin 3, 2 ^ j.val := Finset.sum_le_sum fun j _ ↦ by cases bit16 m _ <;> simp
    have hs : (∑ j : Fin 3, 2 ^ j.val) = 7 := by decide
    omega⟩
  let d : Fin 2 := ⟨(bit16 m 15).toNat, by cases bit16 m 15 <;> simp⟩
  (a, b, c, d)

private theorem bitN_sum_pow {k : ℕ} (f : Fin k → Bool) (hbound : ∑ j : Fin k, (f j).toNat * 2 ^ j.val < 2 ^ k)
    (j : Fin k) :
    bitN (⟨∑ i : Fin k, (f i).toNat * 2 ^ i.val, hbound⟩ : Fin (2 ^ k)) j.val = f j := by
  simp only [bitN]
  have hdiv : (∑ i : Fin k, (f i).toNat * 2 ^ i.val) / 2 ^ j.val % 2 = (f j).toNat := by
    have hsplit : (∑ i : Fin k, (f i).toNat * 2 ^ i.val) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < j.val), (f i).toNat * 2 ^ i.val) +
        (f j).toNat * 2 ^ j.val +
        (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ j.val < i.val), (f i).toNat * 2 ^ i.val) := by
      have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin k ↦ i.val < j.val) (fun i : Fin k ↦ (f i).toNat * 2 ^ i.val)).symm
      rw [h1]
      have h2 : Finset.univ.filter (fun i : Fin k ↦ ¬ i.val < j.val) =
          insert j (Finset.univ.filter (fun i : Fin k ↦ j.val < i.val)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro h; by_cases heq : i = j; · exact Or.inl heq
          · exact Or.inr (lt_of_le_of_ne (not_lt.mp h) (fun h' ↦ heq (Fin.ext h'.symm)))
        · rintro (rfl | hlt) <;> omega
      rw [h2, Finset.sum_insert (by simp)]
      ring
    have hlo : (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < j.val),
        (f i).toNat * 2 ^ i.val) < 2 ^ j.val := by
      calc ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < j.val), (f i).toNat * 2 ^ i.val
          ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < j.val), 2 ^ i.val :=
            Finset.sum_le_sum fun i _ ↦ by cases f i <;> simp
        _ = ∑ r ∈ Finset.range j.val, 2 ^ r := by
            refine Finset.sum_bij (fun i _ ↦ i.val)
              (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
              (fun i1 _ i2 _ h ↦ Fin.ext h)
              (fun r hr ↦ ⟨⟨r, by have := Finset.mem_range.mp hr; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)
              (fun _ _ ↦ rfl)
        _ < 2 ^ j.val := by
            have hgp : ∀ n : ℕ, ∑ r ∈ Finset.range n, 2 ^ r + 1 = 2 ^ n := by
              intro n; induction n with
              | zero => simp
              | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
            have := hgp j.val; omega
    have hhi : 2 ^ (j.val + 1) ∣
        ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ j.val < i.val), (f i).toNat * 2 ^ i.val := by
      refine Finset.dvd_sum fun i hi ↦ ?_
      exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (Finset.mem_filter.mp hi).2) _
    obtain ⟨q, hq⟩ := hhi
    rw [hsplit, hq, pow_succ]
    have hpos : 0 < 2 ^ j.val := by positivity
    have hcalc : ((∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < j.val),
          (f i).toNat * 2 ^ i.val) + (f j).toNat * 2 ^ j.val + 2 ^ j.val * 2 * q) / 2 ^ j.val =
        (f j).toNat + 2 * q := by
      have : (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < j.val),
            (f i).toNat * 2 ^ i.val) + (f j).toNat * 2 ^ j.val + 2 ^ j.val * 2 * q =
          (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < j.val),
            (f i).toNat * 2 ^ i.val) + ((f j).toNat + 2 * q) * 2 ^ j.val := by ring
      rw [this, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlo, zero_add]
    rw [hcalc, Nat.add_mul_mod_self_left]
    cases f j <;> simp
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, hdiv]
  cases f j <;> simp

private theorem sum_bitN_pow {k : ℕ} (m : Fin (2 ^ k)) :
    ∑ i : Fin k, (bitN m i.val).toNat * 2 ^ i.val = m.val := by
  have h : ∀ (r : ℕ) (n : ℕ), ∑ i : Fin r, ((((n >>> i.val) &&& 1 == 1).toNat) * 2 ^ i.val) = n % 2 ^ r := by
    intro r
    induction r with
    | zero => intro n; simp [Nat.mod_one]
    | succ r ih =>
      intro n
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc]; rw [ih n]
      have hbit : (((n >>> r) &&& 1 == 1).toNat) = (n / 2 ^ r) % 2 := by
        rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
        cases hmod : (n / 2 ^ r) % 2 with
        | zero => simp
        | succ t =>
          have ht0 : t = 0 := by omega
          rw [ht0]; simp
      simp only [Fin.val_last, hbit]
      have h2 : n % 2 ^ (r + 1) = n % 2 ^ r + ((n / 2 ^ r) % 2) * 2 ^ r := by
        have hdiv := Nat.div_add_mod n (2 ^ r)
        have hdiv2 := Nat.div_add_mod (n / 2 ^ r) 2
        have hmod1 : n % 2 ^ r < 2 ^ r := Nat.mod_lt n (by positivity)
        have hmod2 : (n / 2 ^ r) % 2 < 2 := Nat.mod_lt _ (by omega)
        have heq : n = 2 ^ (r + 1) * ((n / 2 ^ r) / 2) + (n % 2 ^ r + ((n / 2 ^ r) % 2) * 2 ^ r) := by
          have hstep : 2 ^ (r + 1) * ((n / 2 ^ r) / 2) + (n % 2 ^ r + ((n / 2 ^ r) % 2) * 2 ^ r) =
              2 ^ r * (2 * ((n / 2 ^ r) / 2) + (n / 2 ^ r) % 2) + n % 2 ^ r := by
            rw [pow_succ]; ring
          rw [hstep, hdiv2, hdiv]
        have hlt : n % 2 ^ r + ((n / 2 ^ r) % 2) * 2 ^ r < 2 ^ (r + 1) := by
          have hle : ((n / 2 ^ r) % 2) ≤ 1 := by omega
          have hmul : ((n / 2 ^ r) % 2) * 2 ^ r ≤ 1 * 2 ^ r := Nat.mul_le_mul_right _ hle
          rw [pow_succ]; omega
        conv_lhs => rw [heq]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      omega
  simpa [bitN, Nat.mod_eq_of_lt m.isLt] using h k m.val

theorem packTgt4_unpackTgt4 (m : Fin 65536) : packTgt4 (unpackTgt4 m) = m := by
  apply mask16Equiv.injective
  funext i
  simp only [packTgt4, mask16Equiv.apply_symm_apply]
  change (if i.val % 4 == 0 && i.val / 4 == 0 then bitN (unpackTgt4 m).2.2.2 0
    else if i.val / 4 == 0 then bitN (unpackTgt4 m).2.1 (i.val % 4 - 1)
    else if i.val % 4 == 0 then bitN (unpackTgt4 m).2.2.1 (i.val / 4 - 1)
    else bitN (unpackTgt4 m).1 ((i.val / 4 - 1) * 3 + (i.val % 4 - 1))) = bit16 m i
  rcases i with ⟨iv, hiv⟩
  split_ifs with h1 h2 h3
  · have h0 : iv = 0 := by simp at h1; omega
    subst h0; simp [unpackTgt4, bitN]; cases bit16 m 0 <;> simp
  · simp only [beq_iff_eq, Bool.and_eq_true] at h1 h2
    have h := bitN_sum_pow (k := 3) (fun j : Fin 3 ↦ bit16 m ⟨j.val + 1, by omega⟩)
      (unpackTgt4 m).2.1.isLt ⟨iv % 4 - 1, by omega⟩
    simpa [unpackTgt4, show iv % 4 - 1 + 1 = iv by omega] using h
  · simp only [beq_iff_eq, Bool.and_eq_true] at h1 h2 h3
    have h := bitN_sum_pow (k := 3) (fun j : Fin 3 ↦ bit16 m ⟨(j.val + 1) * 4, by omega⟩)
      (unpackTgt4 m).2.2.1.isLt ⟨iv / 4 - 1, by omega⟩
    simpa [unpackTgt4, show (iv / 4 - 1 + 1) * 4 = iv by omega] using h
  · simp only [beq_iff_eq, Bool.and_eq_true] at h1 h2 h3
    have h := bitN_sum_pow (k := 9) (fun j : Fin 9 ↦ bit16 m ⟨(j.val / 3 + 1) * 4 + (j.val % 3 + 1), by omega⟩)
      (unpackTgt4 m).1.isLt ⟨(iv / 4 - 1) * 3 + (iv % 4 - 1), by omega⟩
    have hid : (((iv / 4 - 1) * 3 + (iv % 4 - 1)) / 3 + 1) * 4 +
        ((iv % 4 - 1) % 3 + 1) = iv := by omega
    simpa [unpackTgt4, hid] using h

private theorem bit16_packTgt4 (f : Factor4) (i : Fin 16) :
    bit16 (packTgt4 f) i =
      if i.val % 4 == 0 && i.val / 4 == 0 then bitN f.2.2.2 0
      else if i.val / 4 == 0 then bitN f.2.1 (i.val % 4 - 1)
      else if i.val % 4 == 0 then bitN f.2.2.1 (i.val / 4 - 1)
      else bitN f.1 ((i.val / 4 - 1) * 3 + (i.val % 4 - 1)) := by
  exact congrFun (mask16Equiv.apply_symm_apply _) i

private theorem bit16_packSrc4 (f : Factor4) (i : Fin 16) :
    bit16 (packSrc4 f) i =
      if i.val % 4 == 3 && i.val / 4 == 3 then bitN f.2.2.2 0
      else if i.val / 4 == 3 then bitN f.2.1 (i.val % 4)
      else if i.val % 4 == 3 then bitN f.2.2.1 (i.val / 4)
      else bitN f.1 ((i.val / 4) * 3 + (i.val % 4)) := by
  exact congrFun (mask16Equiv.apply_symm_apply _) i

theorem unpackTgt4_packTgt4 (f : Factor4) : unpackTgt4 (packTgt4 f) = f := by
  rcases f with ⟨a, b, c, d⟩
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))
  · change (∑ j : Fin 9, (bit16 (packTgt4 (a, b, c, d))
        ⟨(j.val / 3 + 1) * 4 + (j.val % 3 + 1), by omega⟩).toNat * 2 ^ j.val) = a.val
    rw [← sum_bitN_pow (k := 9) a]
    apply Finset.sum_congr rfl
    intro j _
    rw [bit16_packTgt4]
    have hx : ((j.val / 3 + 1) * 4 + (j.val % 3 + 1)) % 4 = j.val % 3 + 1 := by omega
    have hy : ((j.val / 3 + 1) * 4 + (j.val % 3 + 1)) / 4 = j.val / 3 + 1 := by omega
    simp [hx, hy, show (j.val / 3) * 3 + j.val % 3 = j.val by omega]
  · change (∑ j : Fin 3, (bit16 (packTgt4 (a, b, c, d))
        ⟨j.val + 1, by omega⟩).toNat * 2 ^ j.val) = b.val
    rw [← sum_bitN_pow (k := 3) b]
    apply Finset.sum_congr rfl
    intro j _
    rw [bit16_packTgt4]
    have hx : (j.val + 1) % 4 = j.val + 1 := by omega
    have hy : (j.val + 1) / 4 = 0 := by omega
    simp [hx, hy]
  · change (∑ j : Fin 3, (bit16 (packTgt4 (a, b, c, d))
        ⟨(j.val + 1) * 4, by omega⟩).toNat * 2 ^ j.val) = c.val
    rw [← sum_bitN_pow (k := 3) c]
    apply Finset.sum_congr rfl
    intro j _
    rw [bit16_packTgt4]
    have hx : ((j.val + 1) * 4) % 4 = 0 := by omega
    have hy : ((j.val + 1) * 4) / 4 = j.val + 1 := by omega
    simp [hx, hy]
  · change (bit16 (packTgt4 (a, b, c, d)) 0).toNat = d.val
    rw [bit16_packTgt4]
    rcases d with ⟨dv, hdv⟩
    interval_cases dv <;> simp [bitN]

theorem packSrc4_unpackSrc4 (m : Fin 65536) : packSrc4 (unpackSrc4 m) = m := by
  apply mask16Equiv.injective
  funext i
  simp only [packSrc4, mask16Equiv.apply_symm_apply]
  change (if i.val % 4 == 3 && i.val / 4 == 3 then bitN (unpackSrc4 m).2.2.2 0
    else if i.val / 4 == 3 then bitN (unpackSrc4 m).2.1 (i.val % 4)
    else if i.val % 4 == 3 then bitN (unpackSrc4 m).2.2.1 (i.val / 4)
    else bitN (unpackSrc4 m).1 ((i.val / 4) * 3 + (i.val % 4))) = bit16 m i
  rcases i with ⟨iv, hiv⟩
  split_ifs with h1 h2 h3
  · have h15 : iv = 15 := by simp at h1; omega
    subst h15; simp [unpackSrc4, bitN]; cases bit16 m 15 <;> simp
  · simp only [beq_iff_eq, Bool.and_eq_true] at h1 h2
    have h := bitN_sum_pow (k := 3) (fun j : Fin 3 ↦ bit16 m ⟨12 + j.val, by omega⟩)
      (unpackSrc4 m).2.1.isLt ⟨iv % 4, by omega⟩
    simpa [unpackSrc4, show 12 + iv % 4 = iv by omega] using h
  · simp only [beq_iff_eq, Bool.and_eq_true] at h1 h2 h3
    have h := bitN_sum_pow (k := 3) (fun j : Fin 3 ↦ bit16 m ⟨j.val * 4 + 3, by omega⟩)
      (unpackSrc4 m).2.2.1.isLt ⟨iv / 4, by omega⟩
    simpa [unpackSrc4, show (iv / 4) * 4 + 3 = iv by omega] using h
  · simp only [beq_iff_eq, Bool.and_eq_true] at h1 h2 h3
    have h := bitN_sum_pow (k := 9) (fun j : Fin 9 ↦ bit16 m ⟨(j.val / 3) * 4 + (j.val % 3), by omega⟩)
      (unpackSrc4 m).1.isLt ⟨(iv / 4) * 3 + (iv % 4), by omega⟩
    have hid : (((iv / 4) * 3 + iv % 4) / 3) * 4 + ((iv % 4) % 3) = iv := by omega
    simpa [unpackSrc4, hid] using h

theorem unpackSrc4_packSrc4 (f : Factor4) : unpackSrc4 (packSrc4 f) = f := by
  rcases f with ⟨a, b, c, d⟩
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))
  · change (∑ j : Fin 9, (bit16 (packSrc4 (a, b, c, d))
        ⟨(j.val / 3) * 4 + (j.val % 3), by omega⟩).toNat * 2 ^ j.val) = a.val
    rw [← sum_bitN_pow (k := 9) a]
    apply Finset.sum_congr rfl
    intro j _
    rw [bit16_packSrc4]
    have hx : ((j.val / 3) * 4 + j.val % 3) % 4 = j.val % 3 := by omega
    have hy : ((j.val / 3) * 4 + j.val % 3) / 4 = j.val / 3 := by omega
    have hx3 : j.val % 3 ≠ 3 := by omega
    have hy3 : j.val / 3 ≠ 3 := by omega
    simp [hx, hy, hx3, hy3, show (j.val / 3) * 3 + j.val % 3 = j.val by omega]
  · change (∑ j : Fin 3, (bit16 (packSrc4 (a, b, c, d))
        ⟨12 + j.val, by omega⟩).toNat * 2 ^ j.val) = b.val
    rw [← sum_bitN_pow (k := 3) b]
    apply Finset.sum_congr rfl
    intro j _
    rw [bit16_packSrc4]
    have hx : (12 + j.val) % 4 = j.val := by omega
    have hy : (12 + j.val) / 4 = 3 := by omega
    have hx3 : j.val ≠ 3 := by omega
    simp [hx, hy, hx3]
  · change (∑ j : Fin 3, (bit16 (packSrc4 (a, b, c, d))
        ⟨j.val * 4 + 3, by omega⟩).toNat * 2 ^ j.val) = c.val
    rw [← sum_bitN_pow (k := 3) c]
    apply Finset.sum_congr rfl
    intro j _
    rw [bit16_packSrc4]
    have hx : (j.val * 4 + 3) % 4 = 3 := by omega
    have hy : (j.val * 4 + 3) / 4 = j.val := by omega
    have hy3 : j.val ≠ 3 := by omega
    simp [hx, hy, hy3]
  · change (bit16 (packSrc4 (a, b, c, d)) 15).toNat = d.val
    rw [bit16_packSrc4]
    rcases d with ⟨dv, hdv⟩
    interval_cases dv <;> simp [bitN]

/-- 4-factor tile weight in target (`T_r`) orientation. -/
def factorWeightTgt (wA : Fin 512 → ℝ) (wB : Fin 8 → ℝ) (wC : Fin 8 → ℝ) (wD : Fin 2 → ℝ)
    (m : Fin 65536) : ℝ :=
  let f := unpackTgt4 m
  wA f.1 * wB f.2.1 * wC f.2.2.1 * wD f.2.2.2

/-- 4-factor tile weight in source (`T_{r+1}`) orientation. -/
def factorWeightSrc (wA : Fin 512 → ℝ) (wB : Fin 8 → ℝ) (wC : Fin 8 → ℝ) (wD : Fin 2 → ℝ)
    (m : Fin 65536) : ℝ :=
  let f := unpackSrc4 m
  wA f.1 * wB f.2.1 * wC f.2.2.1 * wD f.2.2.2

/-- **Shift compatibility**: a 4-factor correlated field induces the exact same probability
measure on `Site → Bool` whether viewed on tiling `T_r` (offset `sh`, target orientation) or
on tiling `T_{r+1}` (offset `(sh.1 + 1, sh.2 + 1)`, source orientation). -/
theorem tileFieldMeasure_shift_compat (sh : Site)
    (wA : Fin 512 → ℝ) (wB : Fin 8 → ℝ) (wC : Fin 8 → ℝ) (wD : Fin 2 → ℝ)
    (hAnn : ∀ a, 0 ≤ wA a) (hAs : ∑ a, wA a = 1)
    (hBnn : ∀ b, 0 ≤ wB b) (hBs : ∑ b, wB b = 1)
    (hCnn : ∀ c, 0 ≤ wC c) (hCs : ∑ c, wC c = 1)
    (hDnn : ∀ d, 0 ≤ wD d) (hDs : ∑ d, wD d = 1) :
    tileFieldMeasure sh (factorWeightTgt wA wB wC wD) =
      tileFieldMeasure (sh.1 + 1, sh.2 + 1) (factorWeightSrc wA wB wC wD) := by
  have : IsProbabilityMeasure (finDist wA) := finDist_isProb hAnn hAs
  have : IsProbabilityMeasure (finDist wB) := finDist_isProb hBnn hBs
  have : IsProbabilityMeasure (finDist wC) := finDist_isProb hCnn hCs
  have : IsProbabilityMeasure (finDist wD) := finDist_isProb hDnn hDs
  let wF : Factor4 → ℝ := fun f ↦ wA f.1 * wB f.2.1 * wC f.2.2.1 * wD f.2.2.2
  have hFnn : ∀ f, 0 ≤ wF f := fun f ↦ by
    exact mul_nonneg (mul_nonneg (mul_nonneg (hAnn _) (hBnn _)) (hCnn _)) (hDnn _)
  have hFs : ∑ f : Factor4, wF f = 1 := by
    simp only [wF, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hDs, mul_one, ← Finset.mul_sum, hCs, mul_one,
      ← Finset.mul_sum, hBs, mul_one, hAs]
  have : IsProbabilityMeasure (finDist wF) := finDist_isProb hFnn hFs
  have hTgt_nn : ∀ m, 0 ≤ factorWeightTgt wA wB wC wD m := fun m ↦ hFnn (unpackTgt4 m)
  have hTgt_s : ∑ m, factorWeightTgt wA wB wC wD m = 1 := by
    let eT : Fin 65536 ≃ Factor4 := ⟨unpackTgt4, packTgt4, packTgt4_unpackTgt4, unpackTgt4_packTgt4⟩
    simpa [eT, factorWeightTgt, wF] using (Equiv.sum_comp eT wF).trans hFs
  have hSrc_nn : ∀ m, 0 ≤ factorWeightSrc wA wB wC wD m := fun m ↦ hFnn (unpackSrc4 m)
  have hSrc_s : ∑ m, factorWeightSrc wA wB wC wD m = 1 := by
    let eS : Fin 65536 ≃ Factor4 := ⟨unpackSrc4, packSrc4, packSrc4_unpackSrc4, unpackSrc4_packSrc4⟩
    simpa [eS, factorWeightSrc, wF] using (Equiv.sum_comp eS wF).trans hFs
  have : IsProbabilityMeasure (finDist (factorWeightTgt wA wB wC wD)) :=
    finDist_isProb hTgt_nn hTgt_s
  have : IsProbabilityMeasure (finDist (factorWeightSrc wA wB wC wD)) :=
    finDist_isProb hSrc_nn hSrc_s
  let μA := Measure.infinitePi (fun _ : Site ↦ finDist wA)
  let μB := Measure.infinitePi (fun _ : Site ↦ finDist wB)
  let μC := Measure.infinitePi (fun _ : Site ↦ finDist wC)
  let μD := Measure.infinitePi (fun _ : Site ↦ finDist wD)
  let μAll := (μA.prod μB).prod (μC.prod μD)
  let toTgt : ((Site → Fin 512) × (Site → Fin 8)) × ((Site → Fin 8) × (Site → Fin 2)) →
      (Site → Fin 65536) := fun ω k ↦ packTgt4 (ω.1.1 k, ω.1.2 k, ω.2.1 k, ω.2.2 k)
  let toSrc : ((Site → Fin 512) × (Site → Fin 8)) × ((Site → Fin 8) × (Site → Fin 2)) →
      (Site → Fin 65536) := fun ω k ↦
        packSrc4 (ω.1.1 k, ω.1.2 (k.1, k.2 + 1), ω.2.1 (k.1 + 1, k.2), ω.2.2 (k.1 + 1, k.2 + 1))
  have hmeas_toTgt : Measurable toTgt :=
    measurable_pi_iff.mpr fun k ↦
      (measurable_of_countable packTgt4).comp
        (((measurable_pi_apply k).comp (measurable_fst.comp measurable_fst)).prodMk
          (((measurable_pi_apply k).comp (measurable_snd.comp measurable_fst)).prodMk
            (((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)).prodMk
              ((measurable_pi_apply k).comp (measurable_snd.comp measurable_snd)))))
  have hmeas_toSrc : Measurable toSrc :=
    measurable_pi_iff.mpr fun k ↦
      (measurable_of_countable packSrc4).comp
        (((measurable_pi_apply k).comp (measurable_fst.comp measurable_fst)).prodMk
          (((measurable_pi_apply (k.1, k.2 + 1)).comp (measurable_snd.comp measurable_fst)).prodMk
            (((measurable_pi_apply (k.1 + 1, k.2)).comp (measurable_fst.comp measurable_snd)).prodMk
              ((measurable_pi_apply (k.1 + 1, k.2 + 1)).comp (measurable_snd.comp measurable_snd)))))
  have hmeas_projT : Measurable (projTile4 sh) :=
    measurable_pi_iff.mpr fun z ↦
      (measurable_of_countable (fun m : Fin 65536 ↦ bit16 m (invTile4 sh z).2)).comp
        (measurable_pi_apply (invTile4 sh z).1)
  have hmeas_projS : Measurable (projTile4 (sh.1 + 1, sh.2 + 1)) :=
    measurable_pi_iff.mpr fun z ↦
      (measurable_of_countable (fun m : Fin 65536 ↦ bit16 m (invTile4 (sh.1 + 1, sh.2 + 1) z).2)).comp
        (measurable_pi_apply (invTile4 (sh.1 + 1, sh.2 + 1) z).1)
  have hmapT : μAll.map toTgt = Measure.infinitePi (fun _ : Site ↦ finDist (factorWeightTgt wA wB wC wD)) := by
    refine Measure.eq_infinitePi (fun _ ↦ finDist (factorWeightTgt wA wB wC wD)) fun s E _ ↦ ?_
    rw [Measure.map_apply hmeas_toTgt (MeasurableSet.pi (Finset.countable_toSet s) fun _ _ ↦ MeasurableSet.of_discrete)]
    let good : Finset (s → Factor4) := Finset.univ.filter fun g ↦ ∀ k : s, packTgt4 (g k) ∈ E k.1
    have hpre : toTgt ⁻¹' Set.pi (s : Set Site) E =
        ⋃ g ∈ good,
          ((Set.pi (s : Set Site) (fun k ↦ if h : k ∈ s then {(g ⟨k, h⟩).1} else Set.univ)) ×ˢ
           (Set.pi (s : Set Site) (fun k ↦ if h : k ∈ s then {(g ⟨k, h⟩).2.1} else Set.univ))) ×ˢ
          ((Set.pi (s : Set Site) (fun k ↦ if h : k ∈ s then {(g ⟨k, h⟩).2.2.1} else Set.univ)) ×ˢ
           (Set.pi (s : Set Site) (fun k ↦ if h : k ∈ s then {(g ⟨k, h⟩).2.2.2} else Set.univ))) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, toTgt, Set.mem_iUnion,
        Set.mem_prod, good, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        refine ⟨fun k ↦ (ω.1.1 k.1, ω.1.2 k.1, ω.2.1 k.1, ω.2.2 k.1), fun k ↦ h k.1 k.2, ?_⟩
        refine ⟨⟨fun k hk ↦ by simp [hk], fun k hk ↦ by simp [hk]⟩,
                ⟨fun k hk ↦ by simp [hk], fun k hk ↦ by simp [hk]⟩⟩
      · rintro ⟨g, hg, ⟨hA, hB⟩, ⟨hC, hD⟩⟩ k hk
        have ha : ω.1.1 k = (g ⟨k, hk⟩).1 := by simpa [hk] using hA k hk
        have hb : ω.1.2 k = (g ⟨k, hk⟩).2.1 := by simpa [hk] using hB k hk
        have hc : ω.2.1 k = (g ⟨k, hk⟩).2.2.1 := by simpa [hk] using hC k hk
        have hd : ω.2.2 k = (g ⟨k, hk⟩).2.2.2 := by simpa [hk] using hD k hk
        rw [ha, hb, hc, hd]; exact hg ⟨k, hk⟩
    have hdisj : (good : Set (s → Factor4)).PairwiseDisjoint (fun g ↦
          ((Set.pi (s : Set Site) (fun k ↦ if h : k ∈ s then {(g ⟨k, h⟩).1} else Set.univ)) ×ˢ
           (Set.pi (s : Set Site) (fun k ↦ if h : k ∈ s then {(g ⟨k, h⟩).2.1} else Set.univ))) ×ˢ
          ((Set.pi (s : Set Site) (fun k ↦ if h : k ∈ s then {(g ⟨k, h⟩).2.2.1} else Set.univ)) ×ˢ
           (Set.pi (s : Set Site) (fun k ↦ if h : k ∈ s then {(g ⟨k, h⟩).2.2.2} else Set.univ)))) := by
      intro g1 _ g2 _ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro ω ⟨⟨hA1, hB1⟩, ⟨hC1, hD1⟩⟩ ⟨⟨hA2, hB2⟩, ⟨hC2, hD2⟩⟩
      apply hne; funext ⟨k, hk⟩
      have ha : (g1 ⟨k, hk⟩).1 = (g2 ⟨k, hk⟩).1 :=
        (by simpa [hk] using hA1 k hk : ω.1.1 k = _).symm.trans (by simpa [hk] using hA2 k hk)
      have hb : (g1 ⟨k, hk⟩).2.1 = (g2 ⟨k, hk⟩).2.1 :=
        (by simpa [hk] using hB1 k hk : ω.1.2 k = _).symm.trans (by simpa [hk] using hB2 k hk)
      have hc : (g1 ⟨k, hk⟩).2.2.1 = (g2 ⟨k, hk⟩).2.2.1 :=
        (by simpa [hk] using hC1 k hk : ω.2.1 k = _).symm.trans (by simpa [hk] using hC2 k hk)
      have hd : (g1 ⟨k, hk⟩).2.2.2 = (g2 ⟨k, hk⟩).2.2.2 :=
        (by simpa [hk] using hD1 k hk : ω.2.2 k = _).symm.trans (by simpa [hk] using hD2 k hk)
      exact Prod.ext ha (Prod.ext hb (Prod.ext hc hd))
    rw [hpre, measure_biUnion_finset hdisj (fun g _ ↦
      ((MeasurableSet.pi (Finset.countable_toSet s) fun _ _ ↦ MeasurableSet.of_discrete).prod
       (MeasurableSet.pi (Finset.countable_toSet s) fun _ _ ↦ MeasurableSet.of_discrete)).prod
      ((MeasurableSet.pi (Finset.countable_toSet s) fun _ _ ↦ MeasurableSet.of_discrete).prod
       (MeasurableSet.pi (Finset.countable_toSet s) fun _ _ ↦ MeasurableSet.of_discrete)))]
    have hterm (g : s → Factor4) :
        μAll (((Set.pi (s : Set Site) (fun k ↦ if h : k ∈ s then {(g ⟨k, h⟩).1} else Set.univ)) ×ˢ
               (Set.pi (s : Set Site) (fun k ↦ if h : k ∈ s then {(g ⟨k, h⟩).2.1} else Set.univ))) ×ˢ
              ((Set.pi (s : Set Site) (fun k ↦ if h : k ∈ s then {(g ⟨k, h⟩).2.2.1} else Set.univ)) ×ˢ
               (Set.pi (s : Set Site) (fun k ↦ if h : k ∈ s then {(g ⟨k, h⟩).2.2.2} else Set.univ)))) =
        ∏ k : s, ENNReal.ofReal (wF (g k)) := by
      simp only [μAll, Measure.prod_prod, μA, μB, μC, μD]
      rw [Measure.infinitePi_pi (μ := fun _ : Site ↦ finDist wA) (fun _ _ ↦ MeasurableSet.of_discrete),
          Measure.infinitePi_pi (μ := fun _ : Site ↦ finDist wB) (fun _ _ ↦ MeasurableSet.of_discrete),
          Measure.infinitePi_pi (μ := fun _ : Site ↦ finDist wC) (fun _ _ ↦ MeasurableSet.of_discrete),
          Measure.infinitePi_pi (μ := fun _ : Site ↦ finDist wD) (fun _ _ ↦ MeasurableSet.of_discrete)]
      rw [← Finset.prod_coe_sort s, ← Finset.prod_coe_sort s,
          ← Finset.prod_coe_sort s, ← Finset.prod_coe_sort s,
          ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      rintro ⟨k, hk⟩ _
      simp only [hk, ↓reduceDIte, finDist_apply, Set.mem_singleton_iff, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, wF]
      rw [← ENNReal.ofReal_mul (hAnn (g ⟨k, hk⟩).1), ← ENNReal.ofReal_mul (hCnn (g ⟨k, hk⟩).2.2.1),
          ← ENNReal.ofReal_mul (mul_nonneg (hAnn (g ⟨k, hk⟩).1) (hBnn (g ⟨k, hk⟩).2.1))]
      exact congrArg ENNReal.ofReal (by ring)
    simp_rw [hterm]
    rw [← Finset.prod_coe_sort s]
    have hrhs : ∀ k : s, finDist (factorWeightTgt wA wB wC wD) (E k.1) =
        ∑ f : Factor4, if packTgt4 f ∈ E k.1 then ENNReal.ofReal (wF f) else 0 := by
      intro k
      rw [finDist_apply]
      let eT : Fin 65536 ≃ Factor4 := ⟨unpackTgt4, packTgt4, packTgt4_unpackTgt4, unpackTgt4_packTgt4⟩
      rw [← Equiv.sum_comp eT.symm]
      apply Finset.sum_congr rfl
      intro f _
      change (if packTgt4 f ∈ E k.1 then ENNReal.ofReal (factorWeightTgt wA wB wC wD (packTgt4 f)) else 0) = _
      rw [factorWeightTgt, unpackTgt4_packTgt4]
    simp_rw [hrhs, Fintype.prod_sum]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro g _
    by_cases hg : ∀ k : s, packTgt4 (g k) ∈ E k.1
    · simp [hg]
    · simp only [hg, ↓reduceIte]
      push Not at hg
      obtain ⟨k, hk⟩ := hg
      exact (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])).symm
  have hmapS : μAll.map toSrc = Measure.infinitePi (fun _ : Site ↦ finDist (factorWeightSrc wA wB wC wD)) := by
    refine Measure.eq_infinitePi (fun _ ↦ finDist (factorWeightSrc wA wB wC wD)) fun s E _ ↦ ?_
    rw [Measure.map_apply hmeas_toSrc (MeasurableSet.pi (Finset.countable_toSet s) fun _ _ ↦ MeasurableSet.of_discrete)]
    let sB : Finset Site := s.image (fun k ↦ (k.1, k.2 + 1))
    let sC : Finset Site := s.image (fun k ↦ (k.1 + 1, k.2))
    let sD : Finset Site := s.image (fun k ↦ (k.1 + 1, k.2 + 1))
    let good : Finset (s → Factor4) := Finset.univ.filter fun g ↦ ∀ k : s, packSrc4 (g k) ∈ E k.1
    have hpre : toSrc ⁻¹' Set.pi (s : Set Site) E =
        ⋃ g ∈ good,
          ((Set.pi (s : Set Site) (fun k ↦ if h : k ∈ s then {(g ⟨k, h⟩).1} else Set.univ)) ×ˢ
           (Set.pi (sB : Set Site) (fun k ↦ if h : (k.1, k.2 - 1) ∈ s then {(g ⟨(k.1, k.2 - 1), h⟩).2.1} else Set.univ))) ×ˢ
          ((Set.pi (sC : Set Site) (fun k ↦ if h : (k.1 - 1, k.2) ∈ s then {(g ⟨(k.1 - 1, k.2), h⟩).2.2.1} else Set.univ)) ×ˢ
           (Set.pi (sD : Set Site) (fun k ↦ if h : (k.1 - 1, k.2 - 1) ∈ s then {(g ⟨(k.1 - 1, k.2 - 1), h⟩).2.2.2} else Set.univ))) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, toSrc, Set.mem_iUnion,
        Set.mem_prod, good, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        refine ⟨fun k ↦ (ω.1.1 k.1, ω.1.2 (k.1.1, k.1.2 + 1), ω.2.1 (k.1.1 + 1, k.1.2), ω.2.2 (k.1.1 + 1, k.1.2 + 1)),
          fun k ↦ h k.1 k.2, ?_⟩
        refine ⟨⟨fun k hk ↦ by simp [hk], fun k hk ↦ ?_⟩, ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩⟩
        · obtain ⟨k0, hk0, rfl⟩ := Finset.mem_image.mp hk; simp [hk0]
        · obtain ⟨k0, hk0, rfl⟩ := Finset.mem_image.mp hk; simp [hk0]
        · obtain ⟨k0, hk0, rfl⟩ := Finset.mem_image.mp hk; simp [hk0]
      · rintro ⟨g, hg, ⟨hA, hB⟩, ⟨hC, hD⟩⟩ k hk
        have ha : ω.1.1 k = (g ⟨k, hk⟩).1 := by simpa [hk] using hA k hk
        have hb : ω.1.2 (k.1, k.2 + 1) = (g ⟨k, hk⟩).2.1 := by
          simpa [hk] using hB (k.1, k.2 + 1) (Finset.mem_image_of_mem _ hk)
        have hc : ω.2.1 (k.1 + 1, k.2) = (g ⟨k, hk⟩).2.2.1 := by
          simpa [hk] using hC (k.1 + 1, k.2) (Finset.mem_image_of_mem _ hk)
        have hd : ω.2.2 (k.1 + 1, k.2 + 1) = (g ⟨k, hk⟩).2.2.2 := by
          simpa [hk] using hD (k.1 + 1, k.2 + 1) (Finset.mem_image_of_mem _ hk)
        rw [ha, hb, hc, hd]; exact hg ⟨k, hk⟩
    have hdisj : (good : Set (s → Factor4)).PairwiseDisjoint (fun g ↦
          ((Set.pi (s : Set Site) (fun k ↦ if h : k ∈ s then {(g ⟨k, h⟩).1} else Set.univ)) ×ˢ
           (Set.pi (sB : Set Site) (fun k ↦ if h : (k.1, k.2 - 1) ∈ s then {(g ⟨(k.1, k.2 - 1), h⟩).2.1} else Set.univ))) ×ˢ
          ((Set.pi (sC : Set Site) (fun k ↦ if h : (k.1 - 1, k.2) ∈ s then {(g ⟨(k.1 - 1, k.2), h⟩).2.2.1} else Set.univ)) ×ˢ
           (Set.pi (sD : Set Site) (fun k ↦ if h : (k.1 - 1, k.2 - 1) ∈ s then {(g ⟨(k.1 - 1, k.2 - 1), h⟩).2.2.2} else Set.univ)))) := by
      intro g1 _ g2 _ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro ω ⟨⟨hA1, hB1⟩, ⟨hC1, hD1⟩⟩ ⟨⟨hA2, hB2⟩, ⟨hC2, hD2⟩⟩
      apply hne; funext ⟨k, hk⟩
      have ha : (g1 ⟨k, hk⟩).1 = (g2 ⟨k, hk⟩).1 :=
        (by simpa [hk] using hA1 k hk : ω.1.1 k = _).symm.trans (by simpa [hk] using hA2 k hk)
      have hb : (g1 ⟨k, hk⟩).2.1 = (g2 ⟨k, hk⟩).2.1 :=
        (by simpa [hk] using hB1 (k.1, k.2 + 1) (Finset.mem_image_of_mem _ hk) : ω.1.2 (k.1, k.2 + 1) = _).symm.trans
          (by simpa [hk] using hB2 (k.1, k.2 + 1) (Finset.mem_image_of_mem _ hk))
      have hc : (g1 ⟨k, hk⟩).2.2.1 = (g2 ⟨k, hk⟩).2.2.1 :=
        (by simpa [hk] using hC1 (k.1 + 1, k.2) (Finset.mem_image_of_mem _ hk) : ω.2.1 (k.1 + 1, k.2) = _).symm.trans
          (by simpa [hk] using hC2 (k.1 + 1, k.2) (Finset.mem_image_of_mem _ hk))
      have hd : (g1 ⟨k, hk⟩).2.2.2 = (g2 ⟨k, hk⟩).2.2.2 :=
        (by simpa [hk] using hD1 (k.1 + 1, k.2 + 1) (Finset.mem_image_of_mem _ hk) : ω.2.2 (k.1 + 1, k.2 + 1) = _).symm.trans
          (by simpa [hk] using hD2 (k.1 + 1, k.2 + 1) (Finset.mem_image_of_mem _ hk))
      exact Prod.ext ha (Prod.ext hb (Prod.ext hc hd))
    rw [hpre, measure_biUnion_finset hdisj (fun g _ ↦
      ((MeasurableSet.pi (Finset.countable_toSet s) fun _ _ ↦ MeasurableSet.of_discrete).prod
       (MeasurableSet.pi (Finset.countable_toSet sB) fun _ _ ↦ MeasurableSet.of_discrete)).prod
      ((MeasurableSet.pi (Finset.countable_toSet sC) fun _ _ ↦ MeasurableSet.of_discrete).prod
       (MeasurableSet.pi (Finset.countable_toSet sD) fun _ _ ↦ MeasurableSet.of_discrete)))]
    have hterm (g : s → Factor4) :
        μAll (((Set.pi (s : Set Site) (fun k ↦ if h : k ∈ s then {(g ⟨k, h⟩).1} else Set.univ)) ×ˢ
               (Set.pi (sB : Set Site) (fun k ↦ if h : (k.1, k.2 - 1) ∈ s then {(g ⟨(k.1, k.2 - 1), h⟩).2.1} else Set.univ))) ×ˢ
              ((Set.pi (sC : Set Site) (fun k ↦ if h : (k.1 - 1, k.2) ∈ s then {(g ⟨(k.1 - 1, k.2), h⟩).2.2.1} else Set.univ)) ×ˢ
               (Set.pi (sD : Set Site) (fun k ↦ if h : (k.1 - 1, k.2 - 1) ∈ s then {(g ⟨(k.1 - 1, k.2 - 1), h⟩).2.2.2} else Set.univ)))) =
        ∏ k : s, ENNReal.ofReal (wF (g k)) := by
      simp only [μAll, Measure.prod_prod, μA, μB, μC, μD]
      rw [Measure.infinitePi_pi (μ := fun _ : Site ↦ finDist wA) (fun _ _ ↦ MeasurableSet.of_discrete),
          Measure.infinitePi_pi (μ := fun _ : Site ↦ finDist wB) (fun _ _ ↦ MeasurableSet.of_discrete),
          Measure.infinitePi_pi (μ := fun _ : Site ↦ finDist wC) (fun _ _ ↦ MeasurableSet.of_discrete),
          Measure.infinitePi_pi (μ := fun _ : Site ↦ finDist wD) (fun _ _ ↦ MeasurableSet.of_discrete)]
      have hBprod : (∏ k ∈ sB, finDist wB (if h : (k.1, k.2 - 1) ∈ s then {(g ⟨(k.1, k.2 - 1), h⟩).2.1} else Set.univ)) =
          ∏ k ∈ s, finDist wB (if h : k ∈ s then {(g ⟨k, h⟩).2.1} else Set.univ) := by
        rw [Finset.prod_image (fun k1 _ k2 _ h ↦ by
          rcases k1 with ⟨x1, y1⟩; rcases k2 with ⟨x2, y2⟩
          simp only [Prod.mk.injEq] at h; ext <;> omega)]
        apply Finset.prod_congr rfl; intro k hk; simp [hk]
      have hCprod : (∏ k ∈ sC, finDist wC (if h : (k.1 - 1, k.2) ∈ s then {(g ⟨(k.1 - 1, k.2), h⟩).2.2.1} else Set.univ)) =
          ∏ k ∈ s, finDist wC (if h : k ∈ s then {(g ⟨k, h⟩).2.2.1} else Set.univ) := by
        rw [Finset.prod_image (fun k1 _ k2 _ h ↦ by
          rcases k1 with ⟨x1, y1⟩; rcases k2 with ⟨x2, y2⟩
          simp only [Prod.mk.injEq] at h; ext <;> omega)]
        apply Finset.prod_congr rfl; intro k hk; simp [hk]
      have hDprod : (∏ k ∈ sD, finDist wD (if h : (k.1 - 1, k.2 - 1) ∈ s then {(g ⟨(k.1 - 1, k.2 - 1), h⟩).2.2.2} else Set.univ)) =
          ∏ k ∈ s, finDist wD (if h : k ∈ s then {(g ⟨k, h⟩).2.2.2} else Set.univ) := by
        rw [Finset.prod_image (fun k1 _ k2 _ h ↦ by
          rcases k1 with ⟨x1, y1⟩; rcases k2 with ⟨x2, y2⟩
          simp only [Prod.mk.injEq] at h; ext <;> omega)]
        apply Finset.prod_congr rfl; intro k hk; simp [hk]
      rw [hBprod, hCprod, hDprod, ← Finset.prod_coe_sort s, ← Finset.prod_coe_sort s,
          ← Finset.prod_coe_sort s, ← Finset.prod_coe_sort s,
          ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      rintro ⟨k, hk⟩ _
      simp only [hk, ↓reduceDIte, finDist_apply, Set.mem_singleton_iff, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, wF]
      rw [← ENNReal.ofReal_mul (hAnn (g ⟨k, hk⟩).1), ← ENNReal.ofReal_mul (hCnn (g ⟨k, hk⟩).2.2.1),
          ← ENNReal.ofReal_mul (mul_nonneg (hAnn (g ⟨k, hk⟩).1) (hBnn (g ⟨k, hk⟩).2.1))]
      exact congrArg ENNReal.ofReal (by ring)
    simp_rw [hterm]
    rw [← Finset.prod_coe_sort s]
    have hrhs : ∀ k : s, finDist (factorWeightSrc wA wB wC wD) (E k.1) =
        ∑ f : Factor4, if packSrc4 f ∈ E k.1 then ENNReal.ofReal (wF f) else 0 := by
      intro k
      rw [finDist_apply]
      let eS : Fin 65536 ≃ Factor4 := ⟨unpackSrc4, packSrc4, packSrc4_unpackSrc4, unpackSrc4_packSrc4⟩
      rw [← Equiv.sum_comp eS.symm]
      apply Finset.sum_congr rfl
      intro f _
      change (if packSrc4 f ∈ E k.1 then ENNReal.ofReal (factorWeightSrc wA wB wC wD (packSrc4 f)) else 0) = _
      rw [factorWeightSrc, unpackSrc4_packSrc4]
    simp_rw [hrhs, Fintype.prod_sum]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro g _
    by_cases hg : ∀ k : s, packSrc4 (g k) ∈ E k.1
    · simp [hg]
    · simp only [hg, ↓reduceIte]
      push Not at hg
      obtain ⟨k, hk⟩ := hg
      exact (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])).symm
  have hpoint : (projTile4 sh) ∘ toTgt = (projTile4 (sh.1 + 1, sh.2 + 1)) ∘ toSrc := by
    funext ω z
    rcases sh with ⟨sx, sy⟩; rcases z with ⟨zx, zy⟩
    simp only [Function.comp_apply, projTile4, toTgt, toSrc]
    rw [bit16_packTgt4, bit16_packSrc4]
    unfold invTile4
    dsimp only
    have hx0 : 0 ≤ (zx - sx) % 4 := Int.emod_nonneg _ (by omega)
    have hx4 : (zx - sx) % 4 < 4 := Int.emod_lt_of_pos _ (by omega)
    have hy0 : 0 ≤ (zy - sy) % 4 := Int.emod_nonneg _ (by omega)
    have hy4 : (zy - sy) % 4 < 4 := Int.emod_lt_of_pos _ (by omega)
    have hrx : (zx - sx) % 4 = 0 ∨ (zx - sx) % 4 = 1 ∨ (zx - sx) % 4 = 2 ∨ (zx - sx) % 4 = 3 := by omega
    have hry : (zy - sy) % 4 = 0 ∨ (zy - sy) % 4 = 1 ∨ (zy - sy) % 4 = 2 ∨ (zy - sy) % 4 = 3 := by omega
    rcases hrx with hr | hr | hr | hr <;> rcases hry with hc | hc | hc | hc <;>
      (have hd1 : (zx - (sx + 1)) / 4 = if (zx - sx) % 4 = 0 then (zx - sx) / 4 - 1 else (zx - sx) / 4 := by omega
       have hd2 : (zy - (sy + 1)) / 4 = if (zy - sy) % 4 = 0 then (zy - sy) / 4 - 1 else (zy - sy) / 4 := by omega
       have hm1 : (zx - (sx + 1)) % 4 = if (zx - sx) % 4 = 0 then 3 else (zx - sx) % 4 - 1 := by omega
       have hm2 : (zy - (sy + 1)) % 4 = if (zy - sy) % 4 = 0 then 3 else (zy - sy) % 4 - 1 := by omega
       simp only [hd1, hd2, hm1, hm2]
       simp [hr, hc, sub_add_cancel])
  rw [tileFieldMeasure, tileFieldMeasure, ← hmapT, ← hmapS,
      Measure.map_map hmeas_projT hmeas_toTgt, Measure.map_map hmeas_projS hmeas_toSrc, hpoint]

/-! ### Endpoint bridges to `jTheta` and `theta` -/

theorem jTheta_le_anyInf (P : unitInterval) :
    jTheta P ≤ (marks.map (occupiedAt P)).real {o | anyInf jNeighbors o} := by
  have hmeas_occ : Measurable (occupiedAt P) :=
    measurable_pi_iff.mpr fun z ↦ (measurable_decide_le P).comp (measurable_pi_apply z)
  rw [jTheta, Measure.real, Measure.real,
      Measure.map_apply hmeas_occ (anyInf_measurable jNeighbors)]
  refine ENNReal.toReal_mono (measure_ne_top marks _) (measure_mono fun u hu ↦ ?_)
  refine ⟨(0, 0), hu.mono fun z hz ↦ ?_⟩
  induction hz with
  | origin ho => exact PathFrom.refl ho
  | step _ he ho ih => exact PathFrom.step ih he ho

theorem theta_pos_of_anyInf_pos (u : unitInterval)
    (hpos : 0 < (marks.map (occupiedAt u)).real {o | anyInf neighbors o}) :
    0 < theta u := by
  have hmeas_occ : Measurable (occupiedAt u) :=
    measurable_pi_iff.mpr fun z ↦ (measurable_decide_le u).comp (measurable_pi_apply z)
  have hmeas_ne : (marks.map (occupiedAt u)) {o | anyInf neighbors o} ≠ 0 := by
    intro h0; rw [Measure.real, h0] at hpos; simp at hpos
  have hunion : {o : Site → Bool | anyInf neighbors o} =
      ⋃ v : Site, {o | (Set.ofPred (PathFrom neighbors o v)).Infinite} := by
    ext o; simp [anyInf]
  rw [hunion] at hmeas_ne
  have hex : ∃ v : Site, (marks.map (occupiedAt u)) {o | (Set.ofPred (PathFrom neighbors o v)).Infinite} ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hmeas_ne (measure_iUnion_null hall)
  obtain ⟨v, hv⟩ := hex
  let f : Site → Site := fun z ↦ (z.1 + v.1, z.2 + v.2)
  have hfinj : Function.Injective f := fun a b h ↦ by
    rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by_⟩
    simp only [f, Prod.mk.injEq] at h; ext <;> omega
  have hmp := perm_preserving f hfinj
  have hpre : (fun (r : Ranks) z ↦ r (f z)) ⁻¹' (occupiedAt u ⁻¹' {o | (Set.ofPred (PathFrom neighbors o (0, 0))).Infinite}) =
      occupiedAt u ⁻¹' {o | (Set.ofPred (PathFrom neighbors o v)).Infinite} := by
    ext r
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hbij : ∀ z : Site, PathFrom neighbors (occupiedAt u (fun z ↦ r (f z))) (0, 0) z ↔
        PathFrom neighbors (occupiedAt u r) v (f z) := by
      intro z
      constructor
      · intro h
        induction h with
        | refl ho =>
          have hf0 : f (0, 0) = v := by ext <;> simp [f]
          rw [hf0]; exact .refl (by simpa [occupiedAt, hf0] using ho)
        | @step a b _ he ho ih =>
          have he' : f b ∈ neighbors (f a) := by
            rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by_⟩
            simp only [neighbors, f, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he ⊢
            omega
          exact .step ih he' (by simpa [occupiedAt, f] using ho)
      · intro h
        have hgen : ∀ w, PathFrom neighbors (occupiedAt u r) v w →
            PathFrom neighbors (occupiedAt u (fun z ↦ r (f z))) (0, 0) (w.1 - v.1, w.2 - v.2) := by
          intro w hw
          induction hw with
          | refl ho =>
            have h0 : (v.1 - v.1, v.2 - v.2) = (0, 0) := by ext <;> omega
            rw [h0]; exact .refl (by simpa [occupiedAt, f] using ho)
          | @step a b _ he ho ih =>
            have he' : (b.1 - v.1, b.2 - v.2) ∈ neighbors (a.1 - v.1, a.2 - v.2) := by
              rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by_⟩
              simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at he ⊢
              omega
            exact .step ih he' (by
              have hfz : f (b.1 - v.1, b.2 - v.2) = b := by ext <;> simp [f]
              simpa [occupiedAt, hfz] using ho)
        have hfz : ((f z).1 - v.1, (f z).2 - v.2) = z := by ext <;> simp [f]
        simpa [hfz] using hgen (f z) h
    constructor
    · intro hinf
      exact (hinf.image hfinj.injOn).mono (by rintro _ ⟨z, hz, rfl⟩; exact (hbij z).mp hz)
    · intro hinf
      let g : Site → Site := fun w ↦ (w.1 - v.1, w.2 - v.2)
      have hginj : Function.Injective g := fun a b h ↦ by
        rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by_⟩
        simp only [g, Prod.mk.injEq] at h; ext <;> omega
      exact (hinf.image hginj.injOn).mono (by
        rintro _ ⟨w, hw, rfl⟩
        have hfg : f (g w) = w := by ext <;> simp [f, g]
        exact (hbij (g w)).mpr (hfg.symm ▸ hw))
  have h0_ne : marks (occupiedAt u ⁻¹' {o | (Set.ofPred (PathFrom neighbors o (0, 0))).Infinite}) ≠ 0 := by
    rw [← hmp.measure_preimage ((infinitePathFrom_measurable neighbors (0, 0)).preimage hmeas_occ).nullMeasurableSet,
        hpre, ← Measure.map_apply hmeas_occ (infinitePathFrom_measurable neighbors v)]
    exact hv
  have htheta_eq : theta u =
      marks.real (occupiedAt u ⁻¹' {o | (Set.ofPred (PathFrom neighbors o (0, 0))).Infinite}) := by
    rw [theta_eq_percolates]
    congr 1
    ext r
    change (Set.ofPred (BReach (occupiedAt u r))).Infinite ↔
      (Set.ofPred (PathFrom neighbors (occupiedAt u r) (0, 0))).Infinite
    have heq : Set.ofPred (BReach (occupiedAt u r)) =
        Set.ofPred (PathFrom neighbors (occupiedAt u r) (0, 0)) := by
      ext z
      change BReach (occupiedAt u r) z ↔ PathFrom neighbors (occupiedAt u r) (0, 0) z
      constructor
      · intro h; induction h with
        | origin ho => exact .refl ho
        | step _ he ho ih => exact .step ih he ho
      · intro h; induction h with
        | refl ho => exact .origin ho
        | step _ he ho ih => exact .step ih he ho
    rw [heq]
  rw [htheta_eq, Measure.real]
  exact ENNReal.toReal_pos h0_ne (measure_ne_top marks _)

end SquareSite.Upper.Block4x4
