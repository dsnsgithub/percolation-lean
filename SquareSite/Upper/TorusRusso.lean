import SquareSite.Upper.TorusDuality
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Overlapping-Tile Differential Substitution on the Torus

This file establishes the generic overlapping-tile Russo derivative and flow-domination
framework on `𝕋_n = (ZMod n)²` for any rectangular tile `Lx × Ly`:

1. Rectangular tile configurations, boundary connectivity (`tileReach`, `PartLe`), and
   monotonicity of `TorusCycle n` under `PartLe` (`torusCycle_mono_of_partLe`).
2. Exact finite-sum Russo derivative on `𝕋_n` (`hasDerivAt_torusProb`) and exact
   zero-boundary-error tile localization (`deriv_torusProb_nonpos_of_tile`).
3. Flow domination (`sum_le_zero_of_flow`), Bernstein convexity (`bernstein_sum_le_zero`),
   and piecewise-smooth integration (`critical_le_of_piecewise_tile`).
-/

namespace SquareSite.Upper.TorusRusso

open SquareSite
open SquareSite.Upper.TorusDuality

/-! ### Part 1: Rectangular tile geometry and boundary connectivity -/

abbrev TileSite (Lx Ly : ℕ) := Fin Lx × Fin Ly
abbrev TileSq (Lx Ly : ℕ) := Fin (Lx - 1) × Fin (Ly - 1)
abbrev TileCfg (Lx Ly : ℕ) := (TileSite Lx Ly → Bool) × (TileSq Lx Ly → Bool)

def isTileBdy {Lx Ly : ℕ} (v : TileSite Lx Ly) : Prop :=
  v.1.val = 0 ∨ v.1.val = Lx - 1 ∨ v.2.val = 0 ∨ v.2.val = Ly - 1

def isTileInt {Lx Ly : ℕ} (v : TileSite Lx Ly) : Prop :=
  0 < v.1.val ∧ v.1.val < Lx - 1 ∧ 0 < v.2.val ∧ v.2.val < Ly - 1

theorem isTileBdy_or_isTileInt {Lx Ly : ℕ} (v : TileSite Lx Ly) :
    isTileBdy v ∨ isTileInt v := by
  unfold isTileBdy isTileInt
  have h1 := v.1.isLt
  have h2 := v.2.isLt
  omega

theorem not_isTileBdy_of_isTileInt {Lx Ly : ℕ} {v : TileSite Lx Ly} (h : isTileInt v) :
    ¬ isTileBdy v := by
  unfold isTileBdy isTileInt at *
  omega

/-- Local adjacency inside an `Lx × Ly` tile under `τ = (c, sw)`. -/
def tileAdj {Lx Ly : ℕ} (τ : TileCfg Lx Ly) (u v : TileSite Lx Ly) : Prop :=
  τ.1 u = true ∧ τ.1 v = true ∧
  ( ((v.1.val : ℤ) - u.1.val = 1 ∧ v.2 = u.2) ∨
    ((u.1.val : ℤ) - v.1.val = 1 ∧ v.2 = u.2) ∨
    (v.1 = u.1 ∧ (v.2.val : ℤ) - u.2.val = 1) ∨
    (v.1 = u.1 ∧ (u.2.val : ℤ) - v.2.val = 1) ∨
    (∃ q : TileSq Lx Ly, τ.2 q = true ∧
      ((u.1.val = q.1.val ∧ u.2.val = q.2.val ∧ v.1.val = q.1.val + 1 ∧ v.2.val = q.2.val + 1) ∨
       (v.1.val = q.1.val ∧ v.2.val = q.2.val ∧ u.1.val = q.1.val + 1 ∧ u.2.val = q.2.val + 1) ∨
       (u.1.val = q.1.val ∧ u.2.val = q.2.val + 1 ∧ v.1.val = q.1.val + 1 ∧ v.2.val = q.2.val) ∨
       (v.1.val = q.1.val ∧ v.2.val = q.2.val + 1 ∧ u.1.val = q.1.val + 1 ∧ u.2.val = q.2.val))) )

/-- Open reachability inside the tile. -/
def tileReach {Lx Ly : ℕ} (τ : TileCfg Lx Ly) (u v : TileSite Lx Ly) : Prop :=
  τ.1 u = true ∧ Relation.ReflTransGen (tileAdj τ) u v

/-- Boundary connectivity domination: `τ₂` dominates `τ₁` on the boundary of the tile. -/
def PartLe {Lx Ly : ℕ} (τ₁ τ₂ : TileCfg Lx Ly) : Prop :=
  ∀ b₁ b₂ : TileSite Lx Ly, isTileBdy b₁ → isTileBdy b₂ →
    tileReach τ₁ b₁ b₂ → tileReach τ₂ b₁ b₂

theorem PartLe.refl {Lx Ly : ℕ} (τ : TileCfg Lx Ly) : PartLe τ τ :=
  fun _ _ _ _ h ↦ h

theorem PartLe.trans {Lx Ly : ℕ} {τ₁ τ₂ τ₃ : TileCfg Lx Ly}
    (h12 : PartLe τ₁ τ₂) (h23 : PartLe τ₂ τ₃) : PartLe τ₁ τ₃ :=
  fun b₁ b₂ hb₁ hb₂ h ↦ h23 b₁ b₂ hb₁ hb₂ (h12 b₁ b₂ hb₁ hb₂ h)

theorem PartLe.open_bdy {Lx Ly : ℕ} {τ₁ τ₂ : TileCfg Lx Ly}
    (hle : PartLe τ₁ τ₂) {b : TileSite Lx Ly} (hb : isTileBdy b) (ho : τ₁.1 b = true) :
    τ₂.1 b = true :=
  (hle b b hb hb ⟨ho, .refl⟩).1

/-! ### Part 2: Embedding a tile into `𝕋_n` and patching configurations -/

def embSite (n Lx Ly : ℕ) (t₀ : TSite n) (v : TileSite Lx Ly) : TSite n :=
  (t₀.1 + (v.1.val : ZMod n), t₀.2 + (v.2.val : ZMod n))

def embSq (n Lx Ly : ℕ) (t₀ : TSite n) (q : TileSq Lx Ly) : TSite n :=
  (t₀.1 + (q.1.val : ZMod n), t₀.2 + (q.2.val : ZMod n))

theorem natCast_zmod_inj {n : ℕ} {a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
  have : NeZero n := ⟨by omega⟩
  have := congrArg ZMod.val h
  simpa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using this

theorem embSite_inj {n Lx Ly : ℕ} (hLx : Lx ≤ n) (hLy : Ly ≤ n) (t₀ : TSite n) :
    Function.Injective (embSite n Lx Ly t₀) := by
  intro u v huv
  simp only [embSite, Prod.mk.injEq, add_right_inj] at huv
  exact Prod.ext
    (Fin.ext (natCast_zmod_inj (lt_of_lt_of_le u.1.isLt hLx) (lt_of_lt_of_le v.1.isLt hLx) huv.1))
    (Fin.ext (natCast_zmod_inj (lt_of_lt_of_le u.2.isLt hLy) (lt_of_lt_of_le v.2.isLt hLy) huv.2))

theorem embSq_inj {n Lx Ly : ℕ} (hLx : Lx ≤ n) (hLy : Ly ≤ n) (t₀ : TSite n) :
    Function.Injective (embSq n Lx Ly t₀) := by
  intro u v huv
  simp only [embSq, Prod.mk.injEq, add_right_inj] at huv
  exact Prod.ext
    (Fin.ext (natCast_zmod_inj (by omega) (by omega) huv.1))
    (Fin.ext (natCast_zmod_inj (by omega) (by omega) huv.2))

noncomputable def patchTile (n Lx Ly : ℕ) (t₀ : TSite n) (ω : TConfig n) (τ : TileCfg Lx Ly) :
    TConfig n :=
  open Classical in
  (fun x ↦ if h : ∃ v : TileSite Lx Ly, embSite n Lx Ly t₀ v = x then τ.1 (Classical.choose h) else ω.1 x,
   fun q ↦ if h : ∃ j : TileSq Lx Ly, embSq n Lx Ly t₀ j = q then τ.2 (Classical.choose h) else ω.2 q)

theorem patchTile_embSite {n Lx Ly : ℕ} (hLx : Lx ≤ n) (hLy : Ly ≤ n)
    (t₀ : TSite n) (ω : TConfig n) (τ : TileCfg Lx Ly) (v : TileSite Lx Ly) :
    (patchTile n Lx Ly t₀ ω τ).1 (embSite n Lx Ly t₀ v) = τ.1 v := by
  classical
  unfold patchTile
  have hex : ∃ u : TileSite Lx Ly, embSite n Lx Ly t₀ u = embSite n Lx Ly t₀ v := ⟨v, rfl⟩
  simp only [dite_eq_left hex]
  exact congrArg τ.1 (embSite_inj hLx hLy t₀ (Classical.choose_spec hex))

theorem patchTile_not_embSite {n Lx Ly : ℕ}
    (t₀ : TSite n) (ω : TConfig n) (τ : TileCfg Lx Ly) {x : TSite n}
    (hx : ¬ ∃ v : TileSite Lx Ly, embSite n Lx Ly t₀ v = x) :
    (patchTile n Lx Ly t₀ ω τ).1 x = ω.1 x := by
  classical
  unfold patchTile
  simp only [dite_eq_right hx]

theorem patchTile_embSq {n Lx Ly : ℕ} (hLx : Lx ≤ n) (hLy : Ly ≤ n)
    (t₀ : TSite n) (ω : TConfig n) (τ : TileCfg Lx Ly) (q : TileSq Lx Ly) :
    (patchTile n Lx Ly t₀ ω τ).2 (embSq n Lx Ly t₀ q) = τ.2 q := by
  classical
  unfold patchTile
  have hex : ∃ j : TileSq Lx Ly, embSq n Lx Ly t₀ j = embSq n Lx Ly t₀ q := ⟨q, rfl⟩
  simp only [dite_eq_left hex]
  exact congrArg τ.2 (embSq_inj hLx hLy t₀ (Classical.choose_spec hex))

theorem patchTile_not_embSq {n Lx Ly : ℕ}
    (t₀ : TSite n) (ω : TConfig n) (τ : TileCfg Lx Ly) {q : TSite n}
    (hq : ¬ ∃ j : TileSq Lx Ly, embSq n Lx Ly t₀ j = q) :
    (patchTile n Lx Ly t₀ ω τ).2 q = ω.2 q := by
  classical
  unfold patchTile
  simp only [dite_eq_right hq]

/-! ### Part 3: Monotonicity of `TorusCycle n` under `PartLe` -/

section Monotonicity

variable {n Lx Ly : ℕ} [NeZero n]

/-- Relative coordinates modulo `n` of a lifted site `z : Site` with respect to `t₀ : TSite n`. -/
private def relX (n : ℕ) (t₀ : TSite n) (z : Site) : ℤ := (z.1 - (t₀.1.val : ℤ)) % (n : ℤ)
private def relY (n : ℕ) (t₀ : TSite n) (z : Site) : ℤ := (z.2 - (t₀.2.val : ℤ)) % (n : ℤ)
private def blockX (n : ℕ) (t₀ : TSite n) (z : Site) : ℤ := (z.1 - (t₀.1.val : ℤ)) / (n : ℤ)
private def blockY (n : ℕ) (t₀ : TSite n) (z : Site) : ℤ := (z.2 - (t₀.2.val : ℤ)) / (n : ℤ)

private theorem relX_nonneg (n : ℕ) [NeZero n] (t₀ : TSite n) (z : Site) :
    0 ≤ relX n t₀ z :=
  Int.emod_nonneg _ (Nat.cast_ne_zero.mpr (NeZero.ne n))

private theorem relY_nonneg (n : ℕ) [NeZero n] (t₀ : TSite n) (z : Site) :
    0 ≤ relY n t₀ z :=
  Int.emod_nonneg _ (Nat.cast_ne_zero.mpr (NeZero.ne n))

private theorem relX_lt (n : ℕ) [NeZero n] (t₀ : TSite n) (z : Site) :
    relX n t₀ z < (n : ℤ) :=
  Int.emod_lt_of_pos _ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))

private theorem relY_lt (n : ℕ) [NeZero n] (t₀ : TSite n) (z : Site) :
    relY n t₀ z < (n : ℤ) :=
  Int.emod_lt_of_pos _ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))

private theorem projT_eq_embSite_of_rel (_hLx : Lx ≤ n) (_hLy : Ly ≤ n)
    (t₀ : TSite n) (z : Site)
    (hx : relX n t₀ z < Lx) (hy : relY n t₀ z < Ly) :
    projT n z = embSite n Lx Ly t₀
      (⟨(relX n t₀ z).toNat, by have := relX_nonneg n t₀ z; omega⟩,
       ⟨(relY n t₀ z).toNat, by have := relY_nonneg n t₀ z; omega⟩) := by
  have hrx0 := relX_nonneg n t₀ z
  have hry0 := relY_nonneg n t₀ z
  have hcastX : (((relX n t₀ z).toNat : ℕ) : ZMod n) = (z.1 : ZMod n) - t₀.1 := by
    have h1 : (((relX n t₀ z).toNat : ℤ) : ZMod n) = (relX n t₀ z : ZMod n) := by
      congr 1; exact Int.toNat_of_nonneg hrx0
    rw [← Int.cast_natCast, h1]
    unfold relX
    rw [ZMod.intCast_mod]
    push_cast
    simp
  have hcastY : (((relY n t₀ z).toNat : ℕ) : ZMod n) = (z.2 : ZMod n) - t₀.2 := by
    have h1 : (((relY n t₀ z).toNat : ℤ) : ZMod n) = (relY n t₀ z : ZMod n) := by
      congr 1; exact Int.toNat_of_nonneg hry0
    rw [← Int.cast_natCast, h1]
    unfold relY
    rw [ZMod.intCast_mod]
    push_cast
    simp
  simp only [projT, embSite, Prod.mk.injEq]
  constructor
  · rw [hcastX]; ring
  · rw [hcastY]; ring

private theorem projT_eq_embSq_of_rel (_hLx : Lx ≤ n) (_hLy : Ly ≤ n)
    (t₀ : TSite n) (z : Site)
    (hx : relX n t₀ z < Lx - 1) (hy : relY n t₀ z < Ly - 1) :
    projT n z = embSq n Lx Ly t₀
      (⟨(relX n t₀ z).toNat, by have := relX_nonneg n t₀ z; omega⟩,
       ⟨(relY n t₀ z).toNat, by have := relY_nonneg n t₀ z; omega⟩) := by
  have hrx0 := relX_nonneg n t₀ z
  have hry0 := relY_nonneg n t₀ z
  have hcastX : (((relX n t₀ z).toNat : ℕ) : ZMod n) = (z.1 : ZMod n) - t₀.1 := by
    have h1 : (((relX n t₀ z).toNat : ℤ) : ZMod n) = (relX n t₀ z : ZMod n) := by
      congr 1; exact Int.toNat_of_nonneg hrx0
    rw [← Int.cast_natCast, h1]
    unfold relX
    rw [ZMod.intCast_mod]
    push_cast
    simp
  have hcastY : (((relY n t₀ z).toNat : ℕ) : ZMod n) = (z.2 : ZMod n) - t₀.2 := by
    have h1 : (((relY n t₀ z).toNat : ℤ) : ZMod n) = (relY n t₀ z : ZMod n) := by
      congr 1; exact Int.toNat_of_nonneg hry0
    rw [← Int.cast_natCast, h1]
    unfold relY
    rw [ZMod.intCast_mod]
    push_cast
    simp
  simp only [projT, embSq, Prod.mk.injEq]
  constructor
  · rw [hcastX]; ring
  · rw [hcastY]; ring

private theorem rel_of_projT_eq_embSite (hLx : Lx ≤ n) (hLy : Ly ≤ n)
    (t₀ : TSite n) (z : Site) (v : TileSite Lx Ly)
    (h : projT n z = embSite n Lx Ly t₀ v) :
    relX n t₀ z = (v.1.val : ℤ) ∧ relY n t₀ z = (v.2.val : ℤ) := by
  have hrx0 := relX_nonneg n t₀ z
  have hry0 := relY_nonneg n t₀ z
  have hrxlt := relX_lt n t₀ z
  have hrylt := relY_lt n t₀ z
  simp only [projT, embSite, Prod.mk.injEq] at h
  have hx : ((relX n t₀ z).toNat : ZMod n) = (v.1.val : ZMod n) := by
    have h1 : (((relX n t₀ z).toNat : ℤ) : ZMod n) = (relX n t₀ z : ZMod n) := by
      congr 1; exact Int.toNat_of_nonneg hrx0
    rw [← Int.cast_natCast, h1]
    unfold relX
    rw [ZMod.intCast_mod]
    push_cast
    rw [h.1, ZMod.natCast_zmod_val]
    ring
  have hy : ((relY n t₀ z).toNat : ZMod n) = (v.2.val : ZMod n) := by
    have h1 : (((relY n t₀ z).toNat : ℤ) : ZMod n) = (relY n t₀ z : ZMod n) := by
      congr 1; exact Int.toNat_of_nonneg hry0
    rw [← Int.cast_natCast, h1]
    unfold relY
    rw [ZMod.intCast_mod]
    push_cast
    rw [h.2, ZMod.natCast_zmod_val]
    ring
  have hx' := natCast_zmod_inj (by omega) (lt_of_lt_of_le v.1.isLt hLx) hx
  have hy' := natCast_zmod_inj (by omega) (lt_of_lt_of_le v.2.isLt hLy) hy
  omega

private theorem rel_of_projT_eq_embSq (hLx : Lx ≤ n) (hLy : Ly ≤ n)
    (t₀ : TSite n) (z : Site) (q : TileSq Lx Ly)
    (h : projT n z = embSq n Lx Ly t₀ q) :
    relX n t₀ z = (q.1.val : ℤ) ∧ relY n t₀ z = (q.2.val : ℤ) := by
  have hrx0 := relX_nonneg n t₀ z
  have hry0 := relY_nonneg n t₀ z
  have hrxlt := relX_lt n t₀ z
  have hrylt := relY_lt n t₀ z
  simp only [projT, embSq, Prod.mk.injEq] at h
  have hx : ((relX n t₀ z).toNat : ZMod n) = (q.1.val : ZMod n) := by
    have h1 : (((relX n t₀ z).toNat : ℤ) : ZMod n) = (relX n t₀ z : ZMod n) := by
      congr 1; exact Int.toNat_of_nonneg hrx0
    rw [← Int.cast_natCast, h1]
    unfold relX
    rw [ZMod.intCast_mod]
    push_cast
    rw [h.1, ZMod.natCast_zmod_val]
    ring
  have hy : ((relY n t₀ z).toNat : ZMod n) = (q.2.val : ZMod n) := by
    have h1 : (((relY n t₀ z).toNat : ℤ) : ZMod n) = (relY n t₀ z : ZMod n) := by
      congr 1; exact Int.toNat_of_nonneg hry0
    rw [← Int.cast_natCast, h1]
    unfold relY
    rw [ZMod.intCast_mod]
    push_cast
    rw [h.2, ZMod.natCast_zmod_val]
    ring
  have hx' := natCast_zmod_inj (by omega) (by omega) hx
  have hy' := natCast_zmod_inj (by omega) (by omega) hy
  omega

/-- A lifted site `z` is in the lifted interior of tile `T(t₀)`. -/
private def isLiftInt (n Lx Ly : ℕ) (t₀ : TSite n) (z : Site) : Prop :=
  0 < relX n t₀ z ∧ relX n t₀ z < (Lx : ℤ) - 1 ∧
  0 < relY n t₀ z ∧ relY n t₀ z < (Ly : ℤ) - 1

/-- If `z` is a lifted interior site and `w` is at `L∞` distance `≤ 1`, then `w` is in the
same lifted copy of `T(t₀)` and its relative coordinates shift by `w - z`. -/
private theorem liftInt_step (hLx : Lx + 1 ≤ n) (hLy : Ly + 1 ≤ n)
    (t₀ : TSite n) {z w : Site} (hz : isLiftInt n Lx Ly t₀ z)
    (hdx : |w.1 - z.1| ≤ 1) (hdy : |w.2 - z.2| ≤ 1) :
    blockX n t₀ w = blockX n t₀ z ∧ blockY n t₀ w = blockY n t₀ z ∧
    relX n t₀ w = relX n t₀ z + (w.1 - z.1) ∧
    relY n t₀ w = relY n t₀ z + (w.2 - z.2) ∧
    relX n t₀ w < Lx ∧ relY n t₀ w < Ly := by
  unfold isLiftInt at hz
  have h1 := Int.emod_add_mul_ediv (z.1 - (t₀.1.val : ℤ)) (n : ℤ)
  have h2 := Int.emod_add_mul_ediv (z.2 - (t₀.2.val : ℤ)) (n : ℤ)
  have h3 := Int.emod_add_mul_ediv (w.1 - (t₀.1.val : ℤ)) (n : ℤ)
  have h4 := Int.emod_add_mul_ediv (w.2 - (t₀.2.val : ℤ)) (n : ℤ)
  have hrx0 := relX_nonneg n t₀ w
  have hry0 := relY_nonneg n t₀ w
  have hrxlt := relX_lt n t₀ w
  have hrylt := relY_lt n t₀ w
  have hdx' := abs_le.mp hdx
  have hdy' := abs_le.mp hdy
  unfold relX relY blockX blockY at *
  have hbx : (w.1 - ↑t₀.1.val) / ↑n = (z.1 - ↑t₀.1.val) / ↑n := by
    have : (n : ℤ) * ((w.1 - ↑t₀.1.val) / ↑n - (z.1 - ↑t₀.1.val) / ↑n) =
        (w.1 - z.1) + ((z.1 - ↑t₀.1.val) % ↑n - (w.1 - ↑t₀.1.val) % ↑n) := by linarith
    nlinarith
  have hby : (w.2 - ↑t₀.2.val) / ↑n = (z.2 - ↑t₀.2.val) / ↑n := by
    have : (n : ℤ) * ((w.2 - ↑t₀.2.val) / ↑n - (z.2 - ↑t₀.2.val) / ↑n) =
        (w.2 - z.2) + ((z.2 - ↑t₀.2.val) % ↑n - (w.2 - ↑t₀.2.val) % ↑n) := by linarith
    nlinarith
  refine ⟨hbx, hby, ?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- Lifting a local tile path `tileReach τ u v` inside block `(bx, by)` gives `LiftReach`. -/
private theorem tileReach_to_liftReach (hLx : Lx ≤ n) (hLy : Ly ≤ n)
    (t₀ : TSite n) (ω : TConfig n) (τ : TileCfg Lx Ly) (bx by_ : ℤ)
    {u v : TileSite Lx Ly} (hr : tileReach τ u v) :
    LiftReach n (patchTile n Lx Ly t₀ ω τ)
      (bx * n + t₀.1.val + u.1.val, by_ * n + t₀.2.val + u.2.val)
      (bx * n + t₀.1.val + v.1.val, by_ * n + t₀.2.val + v.2.val) := by
  let pt : TileSite Lx Ly → Site :=
    fun a ↦ (bx * n + t₀.1.val + a.1.val, by_ * n + t₀.2.val + a.2.val)
  have hproj : ∀ a : TileSite Lx Ly, projT n (pt a) = embSite n Lx Ly t₀ a := by
    intro a
    simp only [pt, projT, embSite, Prod.mk.injEq]
    constructor <;> (push_cast; simp)
  have hopen : ∀ a : TileSite Lx Ly, liftOpen n (patchTile n Lx Ly t₀ ω τ) (pt a) = τ.1 a := by
    intro a
    simp only [liftOpen, hproj a, patchTile_embSite hLx hLy]
  have hprojSq : ∀ q : TileSq Lx Ly,
      projT n (bx * n + t₀.1.val + q.1.val, by_ * n + t₀.2.val + q.2.val) = embSq n Lx Ly t₀ q := by
    intro q
    simp only [projT, embSq, Prod.mk.injEq]
    constructor <;> (push_cast; simp)
  have hsw : ∀ q : TileSq Lx Ly,
      liftSw n (patchTile n Lx Ly t₀ ω τ)
        (bx * n + t₀.1.val + q.1.val, by_ * n + t₀.2.val + q.2.val) = τ.2 q := by
    intro q
    simp only [liftSw, hprojSq q, patchTile_embSq hLx hLy]
  obtain ⟨hr1, hr2⟩ := hr
  refine ⟨by rw [hopen]; exact hr1, ?_⟩
  change Relation.ReflTransGen _ (pt u) (pt v)
  induction hr2 with
  | refl => exact .refl
  | @tail a b _ hab ih =>
    refine ih.tail ⟨?_, by rw [hopen]; exact hab.2.1⟩
    rcases hab.2.2 with h | h | h | h | ⟨q, hq, hdiag⟩
    · left; simp only [neighbors, pt, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      left; constructor <;> [omega; rw [h.2]]
    · left; simp only [neighbors, pt, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      right; left; constructor <;> [omega; rw [h.2]]
    · left; simp only [neighbors, pt, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      right; right; left; constructor <;> [rw [h.1]; omega]
    · left; simp only [neighbors, pt, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      right; right; right; constructor <;> [rw [h.1]; omega]
    · rcases hdiag with ⟨ha1, ha2, hb1, hb2⟩ | ⟨hb1, hb2, ha1, ha2⟩ |
          ⟨ha1, ha2, hb1, hb2⟩ | ⟨hb1, hb2, ha1, ha2⟩
      · right; left
        refine ⟨by ext <;> dsimp [pt] <;> omega, ?_⟩
        have heq : pt a = (bx * n + t₀.1.val + q.1.val, by_ * n + t₀.2.val + q.2.val) := by
          ext <;> dsimp [pt] <;> omega
        rw [heq, hsw]; exact hq
      · right; right; left
        refine ⟨by ext <;> dsimp [pt] <;> omega, ?_⟩
        have heq : pt b = (bx * n + t₀.1.val + q.1.val, by_ * n + t₀.2.val + q.2.val) := by
          ext <;> dsimp [pt] <;> omega
        rw [heq, hsw]; exact hq
      · right; right; right; left
        refine ⟨by ext <;> dsimp [pt] <;> omega, ?_⟩
        have heq : ((pt a).1, (pt a).2 - 1) = (bx * n + t₀.1.val + q.1.val, by_ * n + t₀.2.val + q.2.val) := by
          ext <;> dsimp [pt] <;> omega
        rw [heq, hsw]; exact hq
      · right; right; right; right
        refine ⟨by ext <;> dsimp [pt] <;> omega, ?_⟩
        have heq : ((pt b).1, (pt b).2 - 1) = (bx * n + t₀.1.val + q.1.val, by_ * n + t₀.2.val + q.2.val) := by
          ext <;> dsimp [pt] <;> omega
        rw [heq, hsw]; exact hq

/-- A single `adj2` step between two sites in the same lifted copy of `T(t₀)` gives a `tileAdj` step. -/
private theorem lift_step_to_tileAdj (hLx : Lx + 1 ≤ n) (hLy : Ly + 1 ≤ n)
    (t₀ : TSite n) (ω : TConfig n) (τ : TileCfg Lx Ly)
    {z w : Site}
    (hzx : relX n t₀ z < Lx) (hzy : relY n t₀ z < Ly)
    (hwx : relX n t₀ w < Lx) (hwy : relY n t₀ w < Ly)
    (hbx : blockX n t₀ w = blockX n t₀ z) (hby : blockY n t₀ w = blockY n t₀ z)
    (hoz : liftOpen n (patchTile n Lx Ly t₀ ω τ) z = true)
    (how : liftOpen n (patchTile n Lx Ly t₀ ω τ) w = true)
    (hadj : adj2 (liftSw n (patchTile n Lx Ly t₀ ω τ)) z w) :
    tileAdj τ
      (⟨(relX n t₀ z).toNat, by have := relX_nonneg n t₀ z; omega⟩,
       ⟨(relY n t₀ z).toNat, by have := relY_nonneg n t₀ z; omega⟩)
      (⟨(relX n t₀ w).toNat, by have := relX_nonneg n t₀ w; omega⟩,
       ⟨(relY n t₀ w).toNat, by have := relY_nonneg n t₀ w; omega⟩) := by
  have hLx' : Lx ≤ n := by omega
  have hLy' : Ly ≤ n := by omega
  have hrxz := relX_nonneg n t₀ z
  have hryz := relY_nonneg n t₀ z
  have hrxw := relX_nonneg n t₀ w
  have hryw := relY_nonneg n t₀ w
  have hdz1 : w.1 - z.1 = relX n t₀ w - relX n t₀ z := by
    have h1 := Int.emod_add_mul_ediv (z.1 - (t₀.1.val : ℤ)) (n : ℤ)
    have h2 := Int.emod_add_mul_ediv (w.1 - (t₀.1.val : ℤ)) (n : ℤ)
    unfold relX blockX at *; nlinarith
  have hdz2 : w.2 - z.2 = relY n t₀ w - relY n t₀ z := by
    have h1 := Int.emod_add_mul_ediv (z.2 - (t₀.2.val : ℤ)) (n : ℤ)
    have h2 := Int.emod_add_mul_ediv (w.2 - (t₀.2.val : ℤ)) (n : ℤ)
    unfold relY blockY at *; nlinarith
  have hoz' : τ.1 (⟨(relX n t₀ z).toNat, by omega⟩, ⟨(relY n t₀ z).toNat, by omega⟩) = true := by
    rw [← patchTile_embSite hLx' hLy' t₀ ω τ,
        ← projT_eq_embSite_of_rel (by omega) (by omega) t₀ z hzx hzy]
    exact hoz
  have how' : τ.1 (⟨(relX n t₀ w).toNat, by omega⟩, ⟨(relY n t₀ w).toNat, by omega⟩) = true := by
    rw [← patchTile_embSite hLx' hLy' t₀ ω τ,
        ← projT_eq_embSite_of_rel (by omega) (by omega) t₀ w hwx hwy]
    exact how
  refine ⟨hoz', how', ?_⟩
  rcases hadj with hnb | ⟨heq, hsw⟩ | ⟨heq, hsw⟩ | ⟨heq, hsw⟩ | ⟨heq, hsw⟩
  · simp only [neighbors, Finset.mem_insert, Finset.mem_singleton] at hnb
    rcases hnb with heq | heq | heq | heq
    · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
      left; exact ⟨by dsimp; omega, Fin.ext (by dsimp; omega)⟩
    · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
      right; left; exact ⟨by dsimp; omega, Fin.ext (by dsimp; omega)⟩
    · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
      right; right; left; exact ⟨Fin.ext (by dsimp; omega), by dsimp; omega⟩
    · have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
      right; right; right; left; exact ⟨Fin.ext (by dsimp; omega), by dsimp; omega⟩
  · -- w = (z.1 + 1, z.2 + 1), liftSw z = true
    have h1 : w.1 = z.1 + 1 := congrArg Prod.fst heq
    have h2 : w.2 = z.2 + 1 := congrArg Prod.snd heq
    have hzx' : relX n t₀ z < Lx - 1 := by omega
    have hzy' : relY n t₀ z < Ly - 1 := by omega
    let q : TileSq Lx Ly := (⟨(relX n t₀ z).toNat, by omega⟩, ⟨(relY n t₀ z).toNat, by omega⟩)
    right; right; right; right
    refine ⟨q, ?_, Or.inl ⟨rfl, rfl, by dsimp [q]; omega, by dsimp [q]; omega⟩⟩
    rw [← patchTile_embSq hLx' hLy' t₀ ω τ q,
        ← projT_eq_embSq_of_rel (by omega) (by omega) t₀ z hzx' hzy']
    exact hsw
  · -- z = (w.1 + 1, w.2 + 1), liftSw w = true
    have h1 : z.1 = w.1 + 1 := congrArg Prod.fst heq
    have h2 : z.2 = w.2 + 1 := congrArg Prod.snd heq
    have hwx' : relX n t₀ w < Lx - 1 := by omega
    have hwy' : relY n t₀ w < Ly - 1 := by omega
    let q : TileSq Lx Ly := (⟨(relX n t₀ w).toNat, by omega⟩, ⟨(relY n t₀ w).toNat, by omega⟩)
    right; right; right; right
    refine ⟨q, ?_, Or.inr (Or.inl ⟨rfl, rfl, by dsimp [q]; omega, by dsimp [q]; omega⟩)⟩
    rw [← patchTile_embSq hLx' hLy' t₀ ω τ q,
        ← projT_eq_embSq_of_rel (by omega) (by omega) t₀ w hwx' hwy']
    exact hsw
  · -- w = (z.1 + 1, z.2 - 1), liftSw (z.1, z.2 - 1) = true
    have h1 : w.1 = z.1 + 1 := congrArg Prod.fst heq
    have h2 : w.2 = z.2 - 1 := congrArg Prod.snd heq
    have hzx' : relX n t₀ z < Lx - 1 := by omega
    have hwy' : relY n t₀ w < Ly - 1 := by omega
    have hrel_q : relX n t₀ (z.1, z.2 - 1) = relX n t₀ z ∧ relY n t₀ (z.1, z.2 - 1) = relY n t₀ w := by
      refine ⟨rfl, ?_⟩; unfold relY; rw [← h2]
    let q : TileSq Lx Ly := (⟨(relX n t₀ z).toNat, by omega⟩, ⟨(relY n t₀ w).toNat, by omega⟩)
    right; right; right; right
    refine ⟨q, ?_, Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp [q]; omega, by dsimp [q]; omega, rfl⟩))⟩
    have hq_eq : projT n (z.1, z.2 - 1) = embSq n Lx Ly t₀ q := by
      have := projT_eq_embSq_of_rel (Lx := Lx) (Ly := Ly) (by omega) (by omega) t₀ (z.1, z.2 - 1)
        (by rw [hrel_q.1]; exact hzx') (by rw [hrel_q.2]; exact hwy')
      simpa only [hrel_q.1, hrel_q.2] using this
    rw [← patchTile_embSq hLx' hLy' t₀ ω τ q, ← hq_eq]
    exact hsw
  · -- z = (w.1 + 1, w.2 - 1), liftSw (w.1, w.2 - 1) = true
    have h1 : z.1 = w.1 + 1 := congrArg Prod.fst heq
    have h2 : z.2 = w.2 - 1 := congrArg Prod.snd heq
    have hwx' : relX n t₀ w < Lx - 1 := by omega
    have hzy' : relY n t₀ z < Ly - 1 := by omega
    have hrel_q : relX n t₀ (w.1, w.2 - 1) = relX n t₀ w ∧ relY n t₀ (w.1, w.2 - 1) = relY n t₀ z := by
      refine ⟨rfl, ?_⟩; unfold relY; rw [← h2]
    let q : TileSq Lx Ly := (⟨(relX n t₀ w).toNat, by omega⟩, ⟨(relY n t₀ z).toNat, by omega⟩)
    right; right; right; right
    refine ⟨q, ?_, Or.inr (Or.inr (Or.inr ⟨rfl, by dsimp [q]; omega, by dsimp [q]; omega, rfl⟩))⟩
    have hq_eq : projT n (w.1, w.2 - 1) = embSq n Lx Ly t₀ q := by
      have := projT_eq_embSq_of_rel (Lx := Lx) (Ly := Ly) (by omega) (by omega) t₀ (w.1, w.2 - 1)
        (by rw [hrel_q.1]; exact hwx') (by rw [hrel_q.2]; exact hzy')
      simpa only [hrel_q.1, hrel_q.2] using this
    rw [← patchTile_embSq hLx' hLy' t₀ ω τ q, ← hq_eq]
    exact hsw

/-- A site open in `patchTile t₀ ω τ₁` that is NOT in the lifted interior is also open in
`patchTile t₀ ω τ₂` when `PartLe τ₁ τ₂`. -/
private theorem nonInt_open_mono (hLx : Lx ≤ n) (hLy : Ly ≤ n)
    (t₀ : TSite n) (ω : TConfig n) {τ₁ τ₂ : TileCfg Lx Ly} (hle : PartLe τ₁ τ₂)
    {z : Site} (hni : ¬ isLiftInt n Lx Ly t₀ z)
    (ho : liftOpen n (patchTile n Lx Ly t₀ ω τ₁) z = true) :
    liftOpen n (patchTile n Lx Ly t₀ ω τ₂) z = true := by
  by_cases hmem : relX n t₀ z < Lx ∧ relY n t₀ z < Ly
  · have hrx0 := relX_nonneg n t₀ z
    have hry0 := relY_nonneg n t₀ z
    let v : TileSite Lx Ly := (⟨(relX n t₀ z).toNat, by omega⟩, ⟨(relY n t₀ z).toNat, by omega⟩)
    have hp := projT_eq_embSite_of_rel hLx hLy t₀ z hmem.1 hmem.2
    have hb : isTileBdy v := by
      rcases isTileBdy_or_isTileInt v with hb | hi
      · exact hb
      · exfalso; apply hni; unfold isTileInt at hi; unfold isLiftInt; dsimp [v] at hi; omega
    have ho1 : τ₁.1 v = true := by
      rw [← patchTile_embSite hLx hLy t₀ ω τ₁ v, ← hp]; exact ho
    have ho2 := hle.open_bdy hb ho1
    simp only [liftOpen, hp, patchTile_embSite hLx hLy]
    exact ho2
  · have hnot : ¬ ∃ v : TileSite Lx Ly, embSite n Lx Ly t₀ v = projT n z := by
      rintro ⟨v, hv⟩
      have ⟨h1, h2⟩ := rel_of_projT_eq_embSite hLx hLy t₀ z v hv.symm
      exact hmem ⟨by omega, by omega⟩
    simp only [liftOpen] at ho ⊢
    rw [patchTile_not_embSite t₀ ω τ₁ hnot] at ho
    rw [patchTile_not_embSite t₀ ω τ₂ hnot]
    exact ho

/-- A single `adj2` step between two non-interior sites transfers from `τ₁` to `τ₂` under `PartLe`. -/
private theorem nonInt_step_mono (hLx : Lx + 1 ≤ n) (hLy : Ly + 1 ≤ n)
    (t₀ : TSite n) (ω : TConfig n) {τ₁ τ₂ : TileCfg Lx Ly} (hle : PartLe τ₁ τ₂)
    {z w : Site} (hni_z : ¬ isLiftInt n Lx Ly t₀ z) (hni_w : ¬ isLiftInt n Lx Ly t₀ w)
    (hoz : liftOpen n (patchTile n Lx Ly t₀ ω τ₁) z = true)
    (how : liftOpen n (patchTile n Lx Ly t₀ ω τ₁) w = true)
    (hadj : adj2 (liftSw n (patchTile n Lx Ly t₀ ω τ₁)) z w) :
    LiftReach n (patchTile n Lx Ly t₀ ω τ₂) z w := by
  by_cases hsame : relX n t₀ z < Lx ∧ relY n t₀ z < Ly ∧
      relX n t₀ w < Lx ∧ relY n t₀ w < Ly ∧
      blockX n t₀ w = blockX n t₀ z ∧ blockY n t₀ w = blockY n t₀ z
  · obtain ⟨hzx, hzy, hwx, hwy, hbx, hby⟩ := hsame
    have hrxz := relX_nonneg n t₀ z; have hryz := relY_nonneg n t₀ z
    have hrxw := relX_nonneg n t₀ w; have hryw := relY_nonneg n t₀ w
    let u : TileSite Lx Ly := (⟨(relX n t₀ z).toNat, by omega⟩, ⟨(relY n t₀ z).toNat, by omega⟩)
    let v : TileSite Lx Ly := (⟨(relX n t₀ w).toNat, by omega⟩, ⟨(relY n t₀ w).toNat, by omega⟩)
    have hbu : isTileBdy u := by
      rcases isTileBdy_or_isTileInt u with hb | hi
      · exact hb
      · exfalso; apply hni_z; unfold isTileInt at hi; unfold isLiftInt; dsimp [u] at hi; omega
    have hbv : isTileBdy v := by
      rcases isTileBdy_or_isTileInt v with hb | hi
      · exact hb
      · exfalso; apply hni_w; unfold isTileInt at hi; unfold isLiftInt; dsimp [v] at hi; omega
    have hta := lift_step_to_tileAdj hLx hLy t₀ ω τ₁ hzx hzy hwx hwy hbx hby hoz how hadj
    have hr2 := hle u v hbu hbv ⟨hta.1, .single hta⟩
    have hlr := tileReach_to_liftReach (by omega) (by omega) t₀ ω τ₂ (blockX n t₀ z) (blockY n t₀ z) hr2
    have hzeq : (blockX n t₀ z * n + t₀.1.val + u.1.val, blockY n t₀ z * n + t₀.2.val + u.2.val) = z := by
      have h1 := Int.emod_add_mul_ediv (z.1 - (t₀.1.val : ℤ)) (n : ℤ)
      have h2 := Int.emod_add_mul_ediv (z.2 - (t₀.2.val : ℤ)) (n : ℤ)
      ext
      · dsimp [u, relX, blockX] at hrxz ⊢; rw [Int.toNat_of_nonneg hrxz]; linarith
      · dsimp [u, relY, blockY] at hryz ⊢; rw [Int.toNat_of_nonneg hryz]; linarith
    have hweq : (blockX n t₀ z * n + t₀.1.val + v.1.val, blockY n t₀ z * n + t₀.2.val + v.2.val) = w := by
      have h1 := Int.emod_add_mul_ediv (w.1 - (t₀.1.val : ℤ)) (n : ℤ)
      have h2 := Int.emod_add_mul_ediv (w.2 - (t₀.2.val : ℤ)) (n : ℤ)
      rw [← hbx, ← hby]
      ext
      · dsimp [v, relX, blockX] at *; rw [Int.toNat_of_nonneg hrxw]; linarith
      · dsimp [v, relY, blockY] at *; rw [Int.toNat_of_nonneg hryw]; linarith
    rwa [hzeq, hweq] at hlr
  · -- Not both in the same lifted copy of T(t₀): the step uses no square inside T(t₀)!
    have hoz2 := nonInt_open_mono (by omega) (by omega) t₀ ω hle hni_z hoz
    have how2 := nonInt_open_mono (by omega) (by omega) t₀ ω hle hni_w how
    -- Helper: if a diagonal square `s` were in `embSq`, then both corners `(s.1+dx, s.2+dy)` (dx,dy ∈ {0,1})
    -- would lie in the same lifted copy of T(t₀), contradicting `hsame`.
    have hsq_out : ∀ s : Site,
        (z = s ∧ w = (s.1 + 1, s.2 + 1) ∨ w = s ∧ z = (s.1 + 1, s.2 + 1) ∨
         z = (s.1, s.2 + 1) ∧ w = (s.1 + 1, s.2) ∨ w = (s.1, s.2 + 1) ∧ z = (s.1 + 1, s.2)) →
        ¬ ∃ q : TileSq Lx Ly, embSq n Lx Ly t₀ q = projT n s := by
      intro s hcor ⟨q, hq⟩
      have ⟨hsx, hsy⟩ := rel_of_projT_eq_embSq (by omega) (by omega) t₀ s q hq.symm
      have hstep : ∀ (a : Site) (dx dy : ℤ), (dx = 0 ∨ dx = 1) → (dy = 0 ∨ dy = 1) →
          a = (s.1 + dx, s.2 + dy) →
          relX n t₀ a < Lx ∧ relY n t₀ a < Ly ∧
          blockX n t₀ a = blockX n t₀ s ∧ blockY n t₀ a = blockY n t₀ s := by
        intro a dx dy hdx hdy ha
        have h1 := Int.emod_add_mul_ediv (s.1 - (t₀.1.val : ℤ)) (n : ℤ)
        have h2 := Int.emod_add_mul_ediv (s.2 - (t₀.2.val : ℤ)) (n : ℤ)
        have h3 := Int.emod_add_mul_ediv (a.1 - (t₀.1.val : ℤ)) (n : ℤ)
        have h4 := Int.emod_add_mul_ediv (a.2 - (t₀.2.val : ℤ)) (n : ℤ)
        have hax : a.1 = s.1 + dx := congrArg Prod.fst ha
        have hay : a.2 = s.2 + dy := congrArg Prod.snd ha
        have hrx0 := relX_nonneg n t₀ a; have hrxlt := relX_lt n t₀ a
        have hry0 := relY_nonneg n t₀ a; have hrylt := relY_lt n t₀ a
        have hq1 : (q.1.val : ℤ) < (Lx : ℤ) - 1 := by have := q.1.isLt; omega
        have hq2 : (q.2.val : ℤ) < (Ly : ℤ) - 1 := by have := q.2.isLt; omega
        have hq10 : (0 : ℤ) ≤ q.1.val := Int.natCast_nonneg _
        have hq20 : (0 : ℤ) ≤ q.2.val := Int.natCast_nonneg _
        have hn1 : (Lx : ℤ) + 1 ≤ (n : ℤ) := by omega
        have hn2 : (Ly : ℤ) + 1 ≤ (n : ℤ) := by omega
        unfold relX relY blockX blockY at *
        have hbx : (a.1 - ↑t₀.1.val) / ↑n = (s.1 - ↑t₀.1.val) / ↑n := by
          have hmul : (n : ℤ) * ((a.1 - ↑t₀.1.val) / ↑n - (s.1 - ↑t₀.1.val) / ↑n) =
              dx + ((s.1 - ↑t₀.1.val) % ↑n - (a.1 - ↑t₀.1.val) % ↑n) := by linarith
          have hlt1 : dx + ((s.1 - ↑t₀.1.val) % ↑n - (a.1 - ↑t₀.1.val) % ↑n) < (n : ℤ) := by
            rcases hdx with rfl | rfl <;> linarith
          have hgt1 : -(n : ℤ) < dx + ((s.1 - ↑t₀.1.val) % ↑n - (a.1 - ↑t₀.1.val) % ↑n) := by
            rcases hdx with rfl | rfl <;> linarith
          have hzero : (a.1 - ↑t₀.1.val) / ↑n - (s.1 - ↑t₀.1.val) / ↑n = 0 := by nlinarith
          linarith
        have hby : (a.2 - ↑t₀.2.val) / ↑n = (s.2 - ↑t₀.2.val) / ↑n := by
          have hmul : (n : ℤ) * ((a.2 - ↑t₀.2.val) / ↑n - (s.2 - ↑t₀.2.val) / ↑n) =
              dy + ((s.2 - ↑t₀.2.val) % ↑n - (a.2 - ↑t₀.2.val) % ↑n) := by linarith
          have hlt1 : dy + ((s.2 - ↑t₀.2.val) % ↑n - (a.2 - ↑t₀.2.val) % ↑n) < (n : ℤ) := by
            rcases hdy with rfl | rfl <;> linarith
          have hgt1 : -(n : ℤ) < dy + ((s.2 - ↑t₀.2.val) % ↑n - (a.2 - ↑t₀.2.val) % ↑n) := by
            rcases hdy with rfl | rfl <;> linarith
          have hzero : (a.2 - ↑t₀.2.val) / ↑n - (s.2 - ↑t₀.2.val) / ↑n = 0 := by nlinarith
          linarith
        have hrx_eq : (a.1 - ↑t₀.1.val) % ↑n = (s.1 - ↑t₀.1.val) % ↑n + dx := by
          rw [hbx] at h3; linarith
        have hry_eq : (a.2 - ↑t₀.2.val) % ↑n = (s.2 - ↑t₀.2.val) % ↑n + dy := by
          rw [hby] at h4; linarith
        refine ⟨?_, ?_, hbx, hby⟩
        · rcases hdx with rfl | rfl <;> linarith
        · rcases hdy with rfl | rfl <;> linarith
      apply hsame
      rcases hcor with ⟨rfl, hw⟩ | ⟨rfl, hz⟩ | ⟨hz, hw⟩ | ⟨hw, hz⟩
      · have h1 := hstep z 0 0 (Or.inl rfl) (Or.inl rfl) (by ext <;> simp)
        have h2 := hstep w 1 1 (Or.inr rfl) (Or.inr rfl) hw
        exact ⟨h1.1, h1.2.1, h2.1, h2.2.1, h2.2.2.1.trans h1.2.2.1.symm, h2.2.2.2.trans h1.2.2.2.symm⟩
      · have h1 := hstep z 1 1 (Or.inr rfl) (Or.inr rfl) hz
        have h2 := hstep w 0 0 (Or.inl rfl) (Or.inl rfl) (by ext <;> simp)
        exact ⟨h1.1, h1.2.1, h2.1, h2.2.1, h2.2.2.1.trans h1.2.2.1.symm, h2.2.2.2.trans h1.2.2.2.symm⟩
      · have h1 := hstep z 0 1 (Or.inl rfl) (Or.inr rfl) (by rw [hz]; ext <;> simp)
        have h2 := hstep w 1 0 (Or.inr rfl) (Or.inl rfl) (by rw [hw]; ext <;> simp)
        exact ⟨h1.1, h1.2.1, h2.1, h2.2.1, h2.2.2.1.trans h1.2.2.1.symm, h2.2.2.2.trans h1.2.2.2.symm⟩
      · have h1 := hstep z 1 0 (Or.inr rfl) (Or.inl rfl) (by rw [hz]; ext <;> simp)
        have h2 := hstep w 0 1 (Or.inl rfl) (Or.inr rfl) (by rw [hw]; ext <;> simp)
        exact ⟨h1.1, h1.2.1, h2.1, h2.2.1, h2.2.2.1.trans h1.2.2.1.symm, h2.2.2.2.trans h1.2.2.2.symm⟩
    refine ⟨hoz2, .single ⟨?_, how2⟩⟩
    rcases hadj with hnb | ⟨heq, hsw⟩ | ⟨heq, hsw⟩ | ⟨heq, hsw⟩ | ⟨heq, hsw⟩
    · exact Or.inl hnb
    · right; left; refine ⟨heq, ?_⟩
      have hnot := hsq_out z (Or.inl ⟨rfl, heq⟩)
      simp only [liftSw] at hsw ⊢
      rw [patchTile_not_embSq t₀ ω τ₁ hnot] at hsw
      rw [patchTile_not_embSq t₀ ω τ₂ hnot]; exact hsw
    · right; right; left; refine ⟨heq, ?_⟩
      have hnot := hsq_out w (Or.inr (Or.inl ⟨rfl, heq⟩))
      simp only [liftSw] at hsw ⊢
      rw [patchTile_not_embSq t₀ ω τ₁ hnot] at hsw
      rw [patchTile_not_embSq t₀ ω τ₂ hnot]; exact hsw
    · right; right; right; left; refine ⟨heq, ?_⟩
      have hnot := hsq_out (z.1, z.2 - 1) (Or.inr (Or.inr (Or.inl ⟨by ext <;> simp, by rw [heq]⟩)))
      simp only [liftSw] at hsw ⊢
      rw [patchTile_not_embSq t₀ ω τ₁ hnot] at hsw
      rw [patchTile_not_embSq t₀ ω τ₂ hnot]; exact hsw
    · right; right; right; right; refine ⟨heq, ?_⟩
      have hnot := hsq_out (w.1, w.2 - 1) (Or.inr (Or.inr (Or.inr ⟨by ext <;> simp, by rw [heq]⟩)))
      simp only [liftSw] at hsw ⊢
      rw [patchTile_not_embSq t₀ ω τ₁ hnot] at hsw
      rw [patchTile_not_embSq t₀ ω τ₂ hnot]; exact hsw

/-- Extract a `List Site` witness for a `ReflTransGen` path. -/
private theorem reflTransGen_to_list {α : Type*} {R : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen R a b) :
    ∃ l : List α, l.head? = some a ∧ l.getLast? = some b ∧
      ∀ i (hi : i + 1 < l.length), R l[i] l[i + 1] := by
  induction h with
  | refl =>
    exact ⟨[a], rfl, rfl, fun i hi ↦ by simp at hi⟩
  | @tail c d _ hcd ih =>
    obtain ⟨l, hhead, hlast, hstep⟩ := ih
    have hne : l ≠ [] := by intro h; rw [h] at hhead; simp at hhead
    refine ⟨l ++ [d], ?_, by simp, ?_⟩
    · rw [List.head?_append_of_ne_nil _ hne]; exact hhead
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hilt : i + 1 < l.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hilt]
        exact hstep i hilt
      · have hi_eq : i + 1 = l.length := by omega
        have hi_lt : i < l.length := by omega
        rw [List.getElem_append_left hi_lt, List.getElem_append_right (by omega)]
        simp only [hi_eq, Nat.sub_self, List.getElem_cons_zero]
        have hlast_eq : l[i] = c := by
          have := List.getLast?_eq_some_getLast hne
          rw [hlast] at this
          have hlc : l.getLast hne = c := Option.some.inj this.symm
          rw [← hlc, List.getLast_eq_getElem]
          congr 1; omega
        rw [hlast_eq]; exact hcd

private theorem adj2_dx_dy_le {sw : Site → Bool} {u v : Site} (h : adj2 sw u v) :
    |v.1 - u.1| ≤ 1 ∧ |v.2 - u.2| ≤ 1 := by
  rcases h with hnb | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩
  · simp only [neighbors, Finset.mem_insert, Finset.mem_singleton] at hnb
    rcases hnb with heq | heq | heq | heq <;>
      (have := congrArg Prod.fst heq; have := congrArg Prod.snd heq;
       exact ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩)
  · have := congrArg Prod.fst heq; have := congrArg Prod.snd heq
    exact ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩
  · have := congrArg Prod.fst heq; have := congrArg Prod.snd heq
    exact ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩
  · have := congrArg Prod.fst heq; have := congrArg Prod.snd heq
    exact ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩
  · have := congrArg Prod.fst heq; have := congrArg Prod.snd heq
    exact ⟨abs_le.mpr ⟨by omega, by omega⟩, abs_le.mpr ⟨by omega, by omega⟩⟩

/-- Path transfer between any two non-interior sites under `PartLe`. -/
private theorem liftReach_nonInt_mono (hLx : Lx + 1 ≤ n) (hLy : Ly + 1 ≤ n)
    (t₀ : TSite n) (ω : TConfig n) {τ₁ τ₂ : TileCfg Lx Ly} (hle : PartLe τ₁ τ₂)
    {a b : Site} (hni_a : ¬ isLiftInt n Lx Ly t₀ a) (hni_b : ¬ isLiftInt n Lx Ly t₀ b)
    (hreach : LiftReach n (patchTile n Lx Ly t₀ ω τ₁) a b) :
    LiftReach n (patchTile n Lx Ly t₀ ω τ₂) a b := by
  obtain ⟨l, hhead, hlast, hstep⟩ := reflTransGen_to_list hreach.2
  -- Strong induction on the length of `l`.
  suffices ∀ (k : ℕ) (l : List Site), l.length ≤ k →
      ∀ a b, l.head? = some a → l.getLast? = some b →
      ¬ isLiftInt n Lx Ly t₀ a → ¬ isLiftInt n Lx Ly t₀ b →
      liftOpen n (patchTile n Lx Ly t₀ ω τ₁) a = true →
      (∀ i (hi : i + 1 < l.length),
        adj2 (liftSw n (patchTile n Lx Ly t₀ ω τ₁)) l[i] l[i + 1] ∧
        liftOpen n (patchTile n Lx Ly t₀ ω τ₁) l[i + 1] = true) →
      LiftReach n (patchTile n Lx Ly t₀ ω τ₂) a b by
    exact this l.length l le_rfl a b hhead hlast hni_a hni_b hreach.1 hstep
  intro k
  induction k with
  | zero =>
    intro l hlen a _ hhead; cases l with
    | nil => simp at hhead
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro l hlen a b hhead hlast hni_a hni_b hoa hstep
    match l with
    | [] => simp at hhead
    | [x] =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hhead; subst hlast
      exact ⟨nonInt_open_mono (by omega) (by omega) t₀ ω hle hni_a hoa, .refl⟩
    | x :: y :: rest =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have hxy := hstep 0 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hxy
      by_cases hni_y : ¬ isLiftInt n Lx Ly t₀ y
      · have h1 := nonInt_step_mono hLx hLy t₀ ω hle hni_a hni_y hoa hxy.2 hxy.1
        have h2 := ih (y :: rest) (by simp at hlen ⊢; omega) y b rfl
          (by simpa [List.getLast?_cons_cons] using hlast) hni_y hni_b hxy.2
          (fun i hi ↦ by
            have := hstep (i + 1) (by simp at hi ⊢; omega)
            simpa only [List.getElem_cons_succ] using this)
        exact h1.trans h2
      · -- `y` IS an interior site! Find the first non-interior site `l[r]` for `r ≥ 1`.
        push Not at hni_y
        let L := x :: y :: rest
        have hLlen : 2 ≤ L.length := by simp [L]
        have hlast_idx : L[L.length - 1]'(by omega) = b := by
          have hne : L ≠ [] := by simp [L]
          have := List.getLast?_eq_some_getLast hne
          rw [hlast] at this
          rw [← List.getLast_eq_getElem hne]
          exact Option.some.inj this.symm
        have hex_ni : ∃ r : ℕ, ∃ hr : r < L.length, 1 ≤ r ∧ ¬ isLiftInt n Lx Ly t₀ L[r] :=
          ⟨L.length - 1, by omega, by omega, by rw [hlast_idx]; exact hni_b⟩
        classical
        let r := Nat.find hex_ni
        have hr_spec : ∃ hr : r < L.length, 1 ≤ r ∧ ¬ isLiftInt n Lx Ly t₀ L[r] :=
          Nat.find_spec hex_ni
        obtain ⟨hr_lt, hr_ge1, hr_ni⟩ := hr_spec
        have hr_min : ∀ j, 1 ≤ j → j < r → ∃ hj : j < L.length, isLiftInt n Lx Ly t₀ L[j] := by
          intro j hj1 hjr
          have hj_lt : j < L.length := lt_trans hjr hr_lt
          refine ⟨hj_lt, ?_⟩
          by_contra hnj
          exact Nat.find_min hex_ni hjr ⟨hj_lt, hj1, hnj⟩
        have hr_ge2 : 2 ≤ r := by
          by_contra hlt
          have hr1 : r = 1 := by omega
          have hL1 : L[r] = y := by simp [L, hr1]
          exact hr_ni (hL1 ▸ hni_y)
        -- Every site L[0], ..., L[r] lies in the same lifted copy `(bx, by_)` as `y = L[1]`!
        set bx := blockX n t₀ y
        set by_ := blockY n t₀ y
        have hin_same : ∀ j (hj : j ≤ r),
            blockX n t₀ (L[j]'(by omega)) = bx ∧ blockY n t₀ (L[j]'(by omega)) = by_ ∧
            relX n t₀ (L[j]'(by omega)) < Lx ∧ relY n t₀ (L[j]'(by omega)) < Ly ∧
            liftOpen n (patchTile n Lx Ly t₀ ω τ₁) (L[j]'(by omega)) = true := by
          intro j hj
          by_cases hj0 : j = 0
          · subst hj0
            have hL0 : L[0] = x := rfl
            have hdx := adj2_dx_dy_le hxy.1
            have hst := liftInt_step hLx hLy t₀ hni_y
              (by rw [abs_sub_comm]; exact hdx.1) (by rw [abs_sub_comm]; exact hdx.2)
            exact ⟨hst.1, hst.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2, hoa⟩
          · induction j with
            | zero => contradiction
            | succ m ihm =>
              by_cases hm0 : m = 0
              · subst hm0
                exact ⟨rfl, rfl, by simp only [L, List.getElem_cons_succ, List.getElem_cons_zero]; unfold isLiftInt at hni_y; omega,
                  by simp only [L, List.getElem_cons_succ, List.getElem_cons_zero]; unfold isLiftInt at hni_y; omega, hxy.2⟩
              · have hm_lt : m < r := by omega
                have hmi := (hr_min m (by omega) hm_lt).2
                have hm_same := ihm (by omega) hm0
                have hsm := hstep m (by simp only [L] at hr_lt; omega)
                have hdx := adj2_dx_dy_le hsm.1
                have hst := liftInt_step hLx hLy t₀ hmi hdx.1 hdx.2
                exact ⟨hst.1.trans hm_same.1, hst.2.1.trans hm_same.2.1,
                  hst.2.2.2.2.1, hst.2.2.2.2.2, hsm.2⟩
        -- Build `tileReach τ₁` from `L[0]` to `L[r]`.
        let toTile : ∀ j (hj : j ≤ r), TileSite Lx Ly := fun j hj ↦
          (⟨(relX n t₀ (L[j]'(by omega))).toNat,
            by have := relX_nonneg n t₀ (L[j]'(by omega)); have := (hin_same j hj).2.2.1; omega⟩,
           ⟨(relY n t₀ (L[j]'(by omega))).toNat,
            by have := relY_nonneg n t₀ (L[j]'(by omega)); have := (hin_same j hj).2.2.2.1; omega⟩)
        have htr : ∀ j (hj : j ≤ r), tileReach τ₁ (toTile 0 (by omega)) (toTile j hj) := by
          intro j
          induction j with
          | zero =>
            intro hj
            have hLx' : Lx ≤ n := by omega
            have hLy' : Ly ≤ n := by omega
            have h0 := hin_same 0 hj
            have hp0 := projT_eq_embSite_of_rel (by omega) (by omega) t₀ (L[0]) h0.2.2.1 h0.2.2.2.1
            refine ⟨?_, .refl⟩
            rw [← patchTile_embSite hLx' hLy' t₀ ω τ₁, ← hp0]
            exact h0.2.2.2.2
          | succ m ihm =>
            intro hj
            have hprev := ihm (by omega)
            have hm := hin_same m (by omega)
            have hm1 := hin_same (m + 1) hj
            have hsm := hstep m (by simp only [L] at hr_lt; omega)
            have hta := lift_step_to_tileAdj hLx hLy t₀ ω τ₁
              hm.2.2.1 hm.2.2.2.1 hm1.2.2.1 hm1.2.2.2.1
              (hm1.1.trans hm.1.symm) (hm1.2.1.trans hm.2.1.symm)
              hm.2.2.2.2 hm1.2.2.2.2 hsm.1
            exact ⟨hprev.1, hprev.2.tail hta⟩
        have hb0 : isTileBdy (toTile 0 (by omega)) := by
          rcases isTileBdy_or_isTileInt (toTile 0 (by omega)) with hb | hi
          · exact hb
          · exfalso; apply hni_a; unfold isTileInt at hi; unfold isLiftInt
            simp only [toTile, L, List.getElem_cons_zero] at hi
            have := relX_nonneg n t₀ x; have := relY_nonneg n t₀ x; omega
        have hbr : isTileBdy (toTile r le_rfl) := by
          rcases isTileBdy_or_isTileInt (toTile r le_rfl) with hb | hi
          · exact hb
          · exfalso; apply hr_ni; unfold isTileInt at hi; unfold isLiftInt
            dsimp [toTile] at hi; omega
        have htr2 := hle (toTile 0 (by omega)) (toTile r le_rfl) hb0 hbr (htr r le_rfl)
        have hlr1 := tileReach_to_liftReach (by omega) (by omega) t₀ ω τ₂ bx by_ htr2
        have h0eq : (bx * n + t₀.1.val + (toTile 0 (by omega)).1.val,
            by_ * n + t₀.2.val + (toTile 0 (by omega)).2.val) = x := by
          have h0 := hin_same 0 (by omega)
          have h1 := Int.emod_add_mul_ediv (x.1 - (t₀.1.val : ℤ)) (n : ℤ)
          have h2 := Int.emod_add_mul_ediv (x.2 - (t₀.2.val : ℤ)) (n : ℤ)
          have hrx0 := relX_nonneg n t₀ x; have hry0 := relY_nonneg n t₀ x
          have hbx0 : bx = blockX n t₀ x := h0.1.symm
          have hby0 : by_ = blockY n t₀ x := h0.2.1.symm
          rw [hbx0, hby0]
          ext
          · dsimp [toTile, L, relX, blockX] at *; rw [Int.toNat_of_nonneg hrx0]; linarith
          · dsimp [toTile, L, relY, blockY] at *; rw [Int.toNat_of_nonneg hry0]; linarith
        have hreq : (bx * n + t₀.1.val + (toTile r le_rfl).1.val,
            by_ * n + t₀.2.val + (toTile r le_rfl).2.val) = L[r] := by
          have hr' := hin_same r le_rfl
          have h1 := Int.emod_add_mul_ediv ((L[r]).1 - (t₀.1.val : ℤ)) (n : ℤ)
          have h2 := Int.emod_add_mul_ediv ((L[r]).2 - (t₀.2.val : ℤ)) (n : ℤ)
          have hrx0 := relX_nonneg n t₀ L[r]; have hry0 := relY_nonneg n t₀ L[r]
          have hbxr : bx = blockX n t₀ L[r] := hr'.1.symm
          have hbyr : by_ = blockY n t₀ L[r] := hr'.2.1.symm
          rw [hbxr, hbyr]
          ext
          · dsimp [toTile, relX, blockX] at *; rw [Int.toNat_of_nonneg hrx0]; linarith
          · dsimp [toTile, relY, blockY] at *; rw [Int.toNat_of_nonneg hry0]; linarith
        rw [h0eq, hreq] at hlr1
        -- Now apply IH to `L.drop r` (which has length `L.length - r ≤ k`).
        let L' := L.drop r
        have hL'_ne : L' ≠ [] := by
          simp [L', List.drop_eq_nil_iff]; omega
        have hL'_head : L'.head? = some L[r] := by
          simp [L', List.head?_drop, hr_lt]
        have hL'_last : L'.getLast? = some b := by
          rw [List.getLast?_drop, ite_eq_right (by omega)]; exact hlast
        have hlr2 := ih L' (by simp [L', L] at hlen ⊢; omega) L[r] b hL'_head hL'_last
          hr_ni hni_b (hin_same r le_rfl).2.2.2.2
          (fun i hi ↦ by
            simp only [L', List.length_drop] at hi
            have := hstep (r + i) (by simp only [L] at hi hr_lt ⊢; omega)
            simpa only [L', List.getElem_drop, Nat.add_assoc] using this)
        exact hlr1.trans hlr2

/-- **Tile Monotonicity of `TorusCycle`**: replacing `τ₁` by `τ₂` with `PartLe τ₁ τ₂`
inside any translate `t₀` of an `Lx × Ly` tile preserves `TorusCycle n`. -/
theorem torusCycle_mono_of_partLe (n Lx Ly : ℕ) [NeZero n]
    (hLx : Lx + 1 ≤ n) (hLy : Ly + 1 ≤ n)
    (t₀ : TSite n) (ω : TConfig n) {τ₁ τ₂ : TileCfg Lx Ly} (hle : PartLe τ₁ τ₂)
    (hcyc : TorusCycle n (patchTile n Lx Ly t₀ ω τ₁)) :
    TorusCycle n (patchTile n Lx Ly t₀ ω τ₂) := by
  obtain ⟨a, k₁, k₂, hne, hreach⟩ := hcyc
  -- First find a non-interior site `b` on the path from `a` to `a + (k₁ * n, k₂ * n)`.
  obtain ⟨l, hhead, hlast, hstep⟩ := reflTransGen_to_list hreach.2
  have hex_ni : ∃ i, ∃ hi : i < l.length, ¬ isLiftInt n Lx Ly t₀ l[i] := by
    by_contra hall
    push Not at hall
    have hne_l : l ≠ [] := by intro h; rw [h] at hhead; simp at hhead
    have hlpos : 0 < l.length := List.length_pos_iff.mpr hne_l
    have hl0 : l[0]'hlpos = a := by
      rw [← List.head_eq_getElem_zero hne_l]
      have := List.head?_eq_some_head hne_l
      rw [hhead] at this; exact Option.some.inj this.symm
    have hll : l[l.length - 1]'(by omega) = a + (k₁ * n, k₂ * n) := by
      rw [← List.getLast_eq_getElem hne_l]
      have := List.getLast?_eq_some_getLast hne_l
      rw [hlast] at this; exact Option.some.inj this.symm
    -- If every site on `l` were interior, `blockX` and `blockY` would be constant along `l`!
    have hconst : ∀ i (hi : i < l.length),
        blockX n t₀ l[i] = blockX n t₀ a ∧ blockY n t₀ l[i] = blockY n t₀ a := by
      intro i
      induction i with
      | zero => intro hi; rw [hl0]; exact ⟨rfl, rfl⟩
      | succ m ihm =>
        intro hi
        have hm := ihm (by omega)
        have hmi := hall m (by omega)
        have hdx := adj2_dx_dy_le (hstep m hi).1
        have hst := liftInt_step hLx hLy t₀ hmi hdx.1 hdx.2
        exact ⟨hst.1.trans hm.1, hst.2.1.trans hm.2⟩
    have hlast_b := hconst (l.length - 1) (by omega)
    rw [hll] at hlast_b
    have hbx_shift : blockX n t₀ (a + (k₁ * n, k₂ * n)) = blockX n t₀ a + k₁ := by
      unfold blockX
      have h1 : (a + (k₁ * ↑n, k₂ * ↑n)).1 - ↑t₀.1.val = (a.1 - ↑t₀.1.val) + k₁ * ↑n := by
        simp; ring
      rw [h1, Int.add_mul_ediv_right _ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]
    have hby_shift : blockY n t₀ (a + (k₁ * n, k₂ * n)) = blockY n t₀ a + k₂ := by
      unfold blockY
      have h1 : (a + (k₁ * ↑n, k₂ * ↑n)).2 - ↑t₀.2.val = (a.2 - ↑t₀.2.val) + k₂ * ↑n := by
        simp; ring
      rw [h1, Int.add_mul_ediv_right _ _ (Nat.cast_ne_zero.mpr (NeZero.ne n))]
    rw [hbx_shift, hby_shift] at hlast_b
    rcases hne with h1 | h2 <;> omega
  obtain ⟨i, hi, hni_i⟩ := hex_ni
  set b := l[i]
  -- Build `LiftReach n (patchTile t₀ ω τ₁) a b` and `LiftReach n (patchTile t₀ ω τ₁) b (a + (k₁*n, k₂*n))`.
  have hprefix : ∀ j (hj : j < l.length),
      LiftReach n (patchTile n Lx Ly t₀ ω τ₁) a l[j] := by
    intro j
    induction j with
    | zero =>
      intro hj
      have hne_l : l ≠ [] := by intro h; rw [h] at hhead; simp at hhead
      have hl0 : l[0] = a := by
        rw [← List.head_eq_getElem_zero hne_l]
        have := List.head?_eq_some_head hne_l
        rw [hhead] at this; exact Option.some.inj this.symm
      rw [hl0]; exact ⟨hreach.1, .refl⟩
    | succ m ihm =>
      intro hj
      have hprev := ihm (by omega)
      exact ⟨hprev.1, hprev.2.tail (hstep m hj)⟩
  have hab : LiftReach n (patchTile n Lx Ly t₀ ω τ₁) a b := hprefix i hi
  have hba' : LiftReach n (patchTile n Lx Ly t₀ ω τ₁) b (a + (k₁ * n, k₂ * n)) :=
    hab.symm.trans hreach
  have hab_shift : LiftReach n (patchTile n Lx Ly t₀ ω τ₁) (a + (k₁ * n, k₂ * n)) (b + (k₁ * n, k₂ * n)) :=
    liftReach_shift k₁ k₂ hab
  have hbb : LiftReach n (patchTile n Lx Ly t₀ ω τ₁) b (b + (k₁ * n, k₂ * n)) :=
    hba'.trans hab_shift
  have hni_b' : ¬ isLiftInt n Lx Ly t₀ (b + (k₁ * n, k₂ * n)) := by
    have hrx : relX n t₀ (b + (k₁ * n, k₂ * n)) = relX n t₀ b := by
      unfold relX
      have : (b + (k₁ * ↑n, k₂ * ↑n)).1 - ↑t₀.1.val = (b.1 - ↑t₀.1.val) + k₁ * ↑n := by
        simp; ring
      rw [this, Int.add_mul_emod_self_right]
    have hry : relY n t₀ (b + (k₁ * n, k₂ * n)) = relY n t₀ b := by
      unfold relY
      have : (b + (k₁ * ↑n, k₂ * ↑n)).2 - ↑t₀.2.val = (b.2 - ↑t₀.2.val) + k₂ * ↑n := by
        simp; ring
      rw [this, Int.add_mul_emod_self_right]
    unfold isLiftInt
    rw [hrx, hry]
    exact hni_i
  exact ⟨b, k₁, k₂, hne, liftReach_nonInt_mono hLx hLy t₀ ω hle hni_i hni_b' hbb⟩

end Monotonicity

/-! ### Part 4: Finite-sum Russo derivative on `𝕋_n` and exact tile localization -/

/-- Derivative of `torusWeight` with respect to site `v`'s open probability `p`. -/
def torusDWeightSite (n : ℕ) [NeZero n] (p s : ℝ) (v : TSite n) (ω : TConfig n) : ℝ :=
  ((if ω.1 v then (1 : ℝ) else -1) *
    ∏ u ∈ Finset.univ.erase v, (if ω.1 u then p else 1 - p)) *
  (∏ q : TSite n, if ω.2 q then s else 1 - s)

/-- Derivative of `torusWeight` with respect to square `q`'s active probability `s`. -/
def torusDWeightSq (n : ℕ) [NeZero n] (p s : ℝ) (q : TSite n) (ω : TConfig n) : ℝ :=
  (∏ u : TSite n, if ω.1 u then p else 1 - p) *
  ((if ω.2 q then (1 : ℝ) else -1) *
    ∏ r ∈ Finset.univ.erase q, (if ω.2 r then s else 1 - s))

/-- Derivative of a Bernoulli product `∏ i, (if f i then p t else 1 - p t)`. -/
private theorem hasDerivAt_bernoulli_finset {ι : Type*} [DecidableEq ι]
    {p : ℝ → ℝ} {p' t : ℝ} (hp : HasDerivAt p p' t) (f : ι → Bool) (s : Finset ι) :
    HasDerivAt (fun x ↦ ∏ i ∈ s, (if f i then p x else 1 - p x))
      (p' * ∑ i ∈ s, (if f i then (1 : ℝ) else -1) *
        ∏ j ∈ s.erase i, (if f j then p t else 1 - p t)) t := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty, mul_zero]
    exact hasDerivAt_const t (1 : ℝ)
  | @insert a s ha ih =>
    have ha_deriv : HasDerivAt (fun x ↦ if f a then p x else 1 - p x)
        ((if f a then (1 : ℝ) else -1) * p') t := by
      cases f a
      · simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul]
        have h := (hasDerivAt_const t (1 : ℝ)).sub hp
        simpa [Pi.sub_def] using h
      · simp only [↓reduceIte, one_mul]; exact hp
    have hmul := ha_deriv.mul ih
    have hfun : (fun x ↦ ∏ i ∈ insert a s, (if f i then p x else 1 - p x)) =
        (fun x ↦ (if f a then p x else 1 - p x) * ∏ i ∈ s, (if f i then p x else 1 - p x)) := by
      funext x; exact Finset.prod_insert ha
    rw [hfun]
    have hval :
        ((if f a then (1 : ℝ) else -1) * p') * (∏ i ∈ s, if f i then p t else 1 - p t) +
        (if f a then p t else 1 - p t) *
          (p' * ∑ i ∈ s, (if f i then (1 : ℝ) else -1) * ∏ j ∈ s.erase i, if f j then p t else 1 - p t) =
        p' * ∑ i ∈ insert a s, (if f i then (1 : ℝ) else -1) *
          ∏ j ∈ (insert a s).erase i, if f j then p t else 1 - p t := by
      rw [Finset.sum_insert ha, Finset.erase_insert ha, mul_add]
      congr 1
      · ring
      · have hmul2 : (if f a then p t else 1 - p t) * (p' * ∑ i ∈ s, (if f i then (1 : ℝ) else -1) *
            ∏ j ∈ s.erase i, if f j then p t else 1 - p t) =
            ∑ i ∈ s, p' * ((if f i then (1 : ℝ) else -1) *
              ((if f a then p t else 1 - p t) * ∏ j ∈ s.erase i, if f j then p t else 1 - p t)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _; ring
        rw [hmul2, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
        rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (by simp [ha])]
    rw [← hval]
    exact hmul

theorem hasDerivAt_bernoulli_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ → ℝ} {p' t : ℝ} (hp : HasDerivAt p p' t) (f : ι → Bool) :
    HasDerivAt (fun x ↦ ∏ i : ι, (if f i then p x else 1 - p x))
      (p' * ∑ i : ι, (if f i then (1 : ℝ) else -1) *
        ∏ j ∈ Finset.univ.erase i, (if f j then p t else 1 - p t)) t :=
  hasDerivAt_bernoulli_finset hp f Finset.univ

/-- **Finite-Sum Russo Formula on `𝕋_n`**: exact derivative of `torusProb n (p t) (s t) E`. -/
theorem hasDerivAt_torusProb (n : ℕ) [NeZero n] (E : TConfig n → Prop)
    {p s : ℝ → ℝ} {p' s' t : ℝ} (hp : HasDerivAt p p' t) (hs : HasDerivAt s s' t) :
    HasDerivAt (fun x ↦ torusProb n (p x) (s x) E)
      (by classical exact
        p' * (∑ v : TSite n, ∑ ω : TConfig n, if E ω then torusDWeightSite n (p t) (s t) v ω else 0) +
        s' * (∑ q : TSite n, ∑ ω : TConfig n, if E ω then torusDWeightSq n (p t) (s t) q ω else 0)) t := by
  classical
  have hterm : ∀ ω ∈ (Finset.univ : Finset (TConfig n)),
      HasDerivAt (fun x ↦ if E ω then torusWeight n (p x) (s x) ω else 0)
        (if E ω then
          p' * (∑ v : TSite n, torusDWeightSite n (p t) (s t) v ω) +
          s' * (∑ q : TSite n, torusDWeightSq n (p t) (s t) q ω)
        else 0) t := by
    intro ω _
    split_ifs with hE
    · have h1 := hasDerivAt_bernoulli_prod hp ω.1
      have h2 := hasDerivAt_bernoulli_prod hs ω.2
      have hmul := h1.mul h2
      have hfun : (fun x ↦ torusWeight n (p x) (s x) ω) =
          (fun x ↦ (∏ i, if ω.1 i then p x else 1 - p x) * (∏ i, if ω.2 i then s x else 1 - s x)) := rfl
      rw [hfun]
      have hval :
          (p' * ∑ i, (if ω.1 i then (1 : ℝ) else -1) * ∏ j ∈ Finset.univ.erase i, if ω.1 j then p t else 1 - p t) *
            (∏ i, if ω.2 i then s t else 1 - s t) +
          (∏ i, if ω.1 i then p t else 1 - p t) *
            (s' * ∑ i, (if ω.2 i then (1 : ℝ) else -1) * ∏ j ∈ Finset.univ.erase i, if ω.2 j then s t else 1 - s t) =
          p' * (∑ v : TSite n, torusDWeightSite n (p t) (s t) v ω) +
          s' * (∑ q : TSite n, torusDWeightSq n (p t) (s t) q ω) := by
        unfold torusDWeightSite torusDWeightSq
        rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
      rw [← hval]
      exact hmul
    · exact hasDerivAt_const t 0
  have hsum := HasDerivAt.fun_sum hterm
  have hfun : (fun x ↦ torusProb n (p x) (s x) E) =
      (fun x ↦ ∑ ω : TConfig n, if E ω then torusWeight n (p x) (s x) ω else 0) := rfl
  rw [hfun]
  convert hsum using 1
  have hr1 :
      (∑ ω : TConfig n,
        if E ω then
          p' * (∑ v : TSite n, torusDWeightSite n (p t) (s t) v ω) +
          s' * (∑ q : TSite n, torusDWeightSq n (p t) (s t) q ω)
        else 0) =
      (∑ ω : TConfig n, if E ω then p' * ∑ v, torusDWeightSite n (p t) (s t) v ω else 0) +
      (∑ ω : TConfig n, if E ω then s' * ∑ q, torusDWeightSq n (p t) (s t) q ω else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ω _; split_ifs <;> ring
  rw [hr1]
  congr 1
  · rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ω _
    split_ifs <;> simp [Finset.mul_sum]
  · rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ω _
    split_ifs <;> simp [Finset.mul_sum]

/-- Local tile site-derivative weight. -/
def tileDWeightSite (Lx Ly : ℕ) (p s : ℝ) (i : TileSite Lx Ly) (τ : TileCfg Lx Ly) : ℝ :=
  ((if τ.1 i then (1 : ℝ) else -1) *
    ∏ i' ∈ Finset.univ.erase i, (if τ.1 i' then p else 1 - p)) *
  (∏ j : TileSq Lx Ly, if τ.2 j then s else 1 - s)

/-- Local tile square-derivative weight. -/
def tileDWeightSq (Lx Ly : ℕ) (p s : ℝ) (j : TileSq Lx Ly) (τ : TileCfg Lx Ly) : ℝ :=
  (∏ i : TileSite Lx Ly, if τ.1 i then p else 1 - p) *
  ((if τ.2 j then (1 : ℝ) else -1) *
    ∏ j' ∈ Finset.univ.erase j, (if τ.2 j' then s else 1 - s))

/-- Splitting a Bernoulli product over `TSite n` into a tile subset `Im(emb)` and its complement. -/
private theorem prod_split_emb {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
    (emb : α → ι) (hinj : Function.Injective emb) (g : ι → ℝ) :
    ∏ x : ι, g x =
      (∏ x ∈ Finset.univ \ Finset.univ.image emb, g x) * (∏ a : α, g (emb a)) := by
  have hsub : Finset.univ.image emb ⊆ (Finset.univ : Finset ι) := Finset.subset_univ _
  rw [← Finset.prod_sdiff (f := g) hsub]
  congr 1
  exact Finset.prod_image (fun a _ b _ h ↦ hinj h)

private theorem prod_erase_split_emb {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
    (emb : α → ι) (hinj : Function.Injective emb) (a₀ : α) (g : ι → ℝ) :
    ∏ x ∈ Finset.univ.erase (emb a₀), g x =
      (∏ x ∈ Finset.univ \ Finset.univ.image emb, g x) *
      (∏ a ∈ Finset.univ.erase a₀, g (emb a)) := by
  have hdisj : Disjoint (Finset.univ \ Finset.univ.image emb) ((Finset.univ.erase a₀).image emb) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image] at hx1 hx2
    obtain ⟨a, _, rfl⟩ := hx2
    exact hx1 ⟨a, rfl⟩
  have hunion : (Finset.univ \ Finset.univ.image emb) ∪ (Finset.univ.erase a₀).image emb =
      Finset.univ.erase (emb a₀) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro (hnot | ⟨a, ha, rfl⟩)
      · exact ⟨fun heq ↦ hnot ⟨a₀, heq.symm⟩, trivial⟩
      · exact ⟨fun heq ↦ ha.1 (hinj heq), trivial⟩
    · intro hne
      by_cases hex : ∃ a : α, emb a = x
      · obtain ⟨a, rfl⟩ := hex
        exact Or.inr ⟨a, ⟨fun h ↦ hne.1 (congrArg emb h), trivial⟩, rfl⟩
      · exact Or.inl hex
  rw [← hunion, Finset.prod_union hdisj]
  congr 1
  exact Finset.prod_image (fun a _ b _ h ↦ hinj h)

/-- **Exact Overlapping-Tile Localization on `𝕋_n`**:
If the local tile weighted Russo functional is `≤ 0` for every nonnegative `PartLe`-monotone
function `g : TileCfg Lx Ly → ℝ`, then the global Russo derivative of `TorusCycle n` is `≤ 0`. -/
theorem deriv_torusProb_nonpos_of_tile (n Lx Ly : ℕ) [NeZero n]
    (hLx : Lx + 1 ≤ n) (hLy : Ly + 1 ≤ n)
    (p s p' s' : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (u : TileSite Lx Ly → ℝ) (hu : ∑ i, u i = 1)
    (w : TileSq Lx Ly → ℝ) (hw : ∑ j, w j = 1)
    (hlocal : ∀ g : TileCfg Lx Ly → ℝ,
      (∀ τ, 0 ≤ g τ) →
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      ∑ τ : TileCfg Lx Ly, g τ *
        (p' * (∑ i : TileSite Lx Ly, u i * tileDWeightSite Lx Ly p s i τ) +
         s' * (∑ j : TileSq Lx Ly, w j * tileDWeightSq Lx Ly p s j τ)) ≤ 0) :
    ((by classical exact
      p' * (∑ v : TSite n, ∑ ω : TConfig n,
          if TorusCycle n ω then torusDWeightSite n p s v ω else 0) +
      s' * (∑ q : TSite n, ∑ ω : TConfig n,
          if TorusCycle n ω then torusDWeightSq n p s q ω else 0)) : ℝ) ≤ 0 := by
  classical
  -- Step 1: Rewrite global site/square sums as exact sums over all translates `t₀ : TSite n`.
  have hsite_sum :
      (∑ v : TSite n, ∑ ω : TConfig n,
          if TorusCycle n ω then torusDWeightSite n p s v ω else 0) =
      ∑ t₀ : TSite n, ∑ i : TileSite Lx Ly, u i *
        (∑ ω : TConfig n,
          if TorusCycle n ω then torusDWeightSite n p s (embSite n Lx Ly t₀ i) ω else 0) := by
    symm
    rw [Finset.sum_comm]
    have hinner : ∀ i : TileSite Lx Ly,
        (∑ t₀ : TSite n, u i * ∑ ω : TConfig n,
          if TorusCycle n ω then torusDWeightSite n p s (embSite n Lx Ly t₀ i) ω else 0) =
        u i * (∑ v : TSite n, ∑ ω : TConfig n,
          if TorusCycle n ω then torusDWeightSite n p s v ω else 0) := by
      intro i
      rw [← Finset.mul_sum]
      congr 1
      have hbij : Function.Bijective (fun t₀ : TSite n ↦ embSite n Lx Ly t₀ i) := by
        refine ⟨fun a b h ↦ ?_, fun v ↦ ⟨(v.1 - (i.1.val : ZMod n), v.2 - (i.2.val : ZMod n)), ?_⟩⟩
        · simp only [embSite, Prod.mk.injEq, add_left_inj] at h
          exact Prod.ext h.1 h.2
        · ext <;> dsimp [embSite] <;> ring
      exact Fintype.sum_bijective (fun t₀ ↦ embSite n Lx Ly t₀ i) hbij _ _ (fun _ ↦ rfl)
    simp_rw [hinner, ← Finset.sum_mul, hu, one_mul]
  have hsq_sum :
      (∑ q : TSite n, ∑ ω : TConfig n,
          if TorusCycle n ω then torusDWeightSq n p s q ω else 0) =
      ∑ t₀ : TSite n, ∑ j : TileSq Lx Ly, w j *
        (∑ ω : TConfig n,
          if TorusCycle n ω then torusDWeightSq n p s (embSq n Lx Ly t₀ j) ω else 0) := by
    symm
    rw [Finset.sum_comm]
    have hinner : ∀ j : TileSq Lx Ly,
        (∑ t₀ : TSite n, w j * ∑ ω : TConfig n,
          if TorusCycle n ω then torusDWeightSq n p s (embSq n Lx Ly t₀ j) ω else 0) =
        w j * (∑ q : TSite n, ∑ ω : TConfig n,
          if TorusCycle n ω then torusDWeightSq n p s q ω else 0) := by
      intro j
      rw [← Finset.mul_sum]
      congr 1
      have hbij : Function.Bijective (fun t₀ : TSite n ↦ embSq n Lx Ly t₀ j) := by
        refine ⟨fun a b h ↦ ?_, fun q ↦ ⟨(q.1 - (j.1.val : ZMod n), q.2 - (j.2.val : ZMod n)), ?_⟩⟩
        · simp only [embSq, Prod.mk.injEq, add_left_inj] at h
          exact Prod.ext h.1 h.2
        · ext <;> dsimp [embSq] <;> ring
      exact Fintype.sum_bijective (fun t₀ ↦ embSq n Lx Ly t₀ j) hbij _ _ (fun _ ↦ rfl)
    simp_rw [hinner, ← Finset.sum_mul, hw, one_mul]
  rw [hsite_sum, hsq_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hLx' : Lx ≤ n := by omega
  have hLy' : Ly ≤ n := by omega
  -- Step 2: Show each translate `t₀` contributes `≤ 0`.
  apply Finset.sum_nonpos
  intro t₀ _
  -- Decompose `TConfig n` into exterior `(c_ext, sw_ext)` and interior `τ : TileCfg Lx Ly`.
  let S_in : Finset (TSite n) := Finset.univ.image (embSite n Lx Ly t₀)
  let Q_in : Finset (TSite n) := Finset.univ.image (embSq n Lx Ly t₀)
  let S_out : Finset (TSite n) := Finset.univ \ S_in
  let Q_out : Finset (TSite n) := Finset.univ \ Q_in
  let ExtCfg := ({x // x ∈ S_out} → Bool) × ({q // q ∈ Q_out} → Bool)
  let combine : ExtCfg × TileCfg Lx Ly → TConfig n := fun ⟨ext, τ⟩ ↦
    patchTile n Lx Ly t₀
      (fun x ↦ if hx : x ∈ S_out then ext.1 ⟨x, hx⟩ else false,
       fun q ↦ if hq : q ∈ Q_out then ext.2 ⟨q, hq⟩ else false) τ
  have hcombine_bij : Function.Bijective combine := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨e1, e2⟩, ⟨t1, t2⟩⟩ ⟨⟨e1', e2'⟩, ⟨t1', t2'⟩⟩ h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      have ht1 : t1 = t1' := by
        funext v
        have hv := congrFun h1 (embSite n Lx Ly t₀ v)
        simpa only [combine, patchTile_embSite hLx' hLy'] using hv
      have ht2 : t2 = t2' := by
        funext q
        have hq := congrFun h2 (embSq n Lx Ly t₀ q)
        simpa only [combine, patchTile_embSq hLx' hLy'] using hq
      have he1 : e1 = e1' := by
        funext ⟨x, hx⟩
        have hnot : ¬ ∃ v : TileSite Lx Ly, embSite n Lx Ly t₀ v = x := by
          simp only [S_out, S_in, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image] at hx
          rintro ⟨v, rfl⟩; exact hx ⟨v, rfl⟩
        have hx' := congrFun h1 x
        simpa only [combine, patchTile_not_embSite _ _ _ hnot, dite_eq_left hx] using hx'
      have he2 : e2 = e2' := by
        funext ⟨q, hq⟩
        have hnot : ¬ ∃ j : TileSq Lx Ly, embSq n Lx Ly t₀ j = q := by
          simp only [Q_out, Q_in, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image] at hq
          rintro ⟨j, rfl⟩; exact hq ⟨j, rfl⟩
        have hq' := congrFun h2 q
        simpa only [combine, patchTile_not_embSq _ _ _ hnot, dite_eq_left hq] using hq'
      subst ht1; subst ht2; subst he1; subst he2; rfl
    · intro ω
      refine ⟨((fun x ↦ ω.1 x.1, fun q ↦ ω.2 q.1),
        (fun v ↦ ω.1 (embSite n Lx Ly t₀ v), fun j ↦ ω.2 (embSq n Lx Ly t₀ j))), ?_⟩
      ext x
      · by_cases hx : ∃ v : TileSite Lx Ly, embSite n Lx Ly t₀ v = x
        · obtain ⟨v, rfl⟩ := hx
          simp only [combine, patchTile_embSite hLx' hLy']
        · have hxout : x ∈ S_out := by
            simp only [S_out, S_in, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image]
            rintro ⟨v, _, rfl⟩; exact hx ⟨v, rfl⟩
          simp only [combine, patchTile_not_embSite _ _ _ hx, dite_eq_left hxout]
      · by_cases hq : ∃ j : TileSq Lx Ly, embSq n Lx Ly t₀ j = x
        · obtain ⟨j, rfl⟩ := hq
          simp only [combine, patchTile_embSq hLx' hLy']
        · have hqout : x ∈ Q_out := by
            simp only [Q_out, Q_in, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image]
            rintro ⟨j, _, rfl⟩; exact hq ⟨j, rfl⟩
          simp only [combine, patchTile_not_embSq _ _ _ hq, dite_eq_left hqout]
  -- Factor `torusDWeightSite` and `torusDWeightSq` along `combine`.
  let extWeight : ExtCfg → ℝ := fun ext ↦
    (∏ x ∈ S_out, if (if hx : x ∈ S_out then ext.1 ⟨x, hx⟩ else false) then p else 1 - p) *
    (∏ q ∈ Q_out, if (if hq : q ∈ Q_out then ext.2 ⟨q, hq⟩ else false) then s else 1 - s)
  have hext_nonneg : ∀ ext : ExtCfg, 0 ≤ extWeight ext := fun ext ↦
    mul_nonneg
      (Finset.prod_nonneg fun x _ ↦ by split_ifs <;> linarith)
      (Finset.prod_nonneg fun q _ ↦ by split_ifs <;> linarith)
  have hfac_site : ∀ (i : TileSite Lx Ly) (ext : ExtCfg) (τ : TileCfg Lx Ly),
      torusDWeightSite n p s (embSite n Lx Ly t₀ i) (combine (ext, τ)) =
      extWeight ext * tileDWeightSite Lx Ly p s i τ := by
    intro i ext τ
    unfold torusDWeightSite tileDWeightSite extWeight
    rw [prod_erase_split_emb (embSite n Lx Ly t₀) (embSite_inj (by omega) (by omega) t₀) i]
    rw [prod_split_emb (embSq n Lx Ly t₀) (embSq_inj (by omega) (by omega) t₀)]
    have h1 : (combine (ext, τ)).1 (embSite n Lx Ly t₀ i) = τ.1 i :=
      patchTile_embSite hLx' hLy' t₀ _ τ i
    have h2 : (∏ a ∈ Finset.univ.erase i, if (combine (ext, τ)).1 (embSite n Lx Ly t₀ a) then p else 1 - p) =
        ∏ a ∈ Finset.univ.erase i, if τ.1 a then p else 1 - p :=
      Finset.prod_congr rfl fun a _ ↦ by simp only [combine, patchTile_embSite hLx' hLy']
    have h3 : (∏ j : TileSq Lx Ly, if (combine (ext, τ)).2 (embSq n Lx Ly t₀ j) then s else 1 - s) =
        ∏ j : TileSq Lx Ly, if τ.2 j then s else 1 - s :=
      Finset.prod_congr rfl fun j _ ↦ by simp only [combine, patchTile_embSq hLx' hLy']
    have h4 : (∏ x ∈ S_out, if (combine (ext, τ)).1 x then p else 1 - p) =
        ∏ x ∈ S_out, if (if hx : x ∈ S_out then ext.1 ⟨x, hx⟩ else false) then p else 1 - p := by
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hnot : ¬ ∃ v : TileSite Lx Ly, embSite n Lx Ly t₀ v = x := by
        simp only [S_out, S_in, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image] at hx
        rintro ⟨v, rfl⟩; exact hx ⟨v, rfl⟩
      simp only [combine, patchTile_not_embSite _ _ _ hnot]
    have h5 : (∏ q ∈ Q_out, if (combine (ext, τ)).2 q then s else 1 - s) =
        ∏ q ∈ Q_out, if (if hq : q ∈ Q_out then ext.2 ⟨q, hq⟩ else false) then s else 1 - s := by
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      have hnot : ¬ ∃ j : TileSq Lx Ly, embSq n Lx Ly t₀ j = q := by
        simp only [Q_out, Q_in, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image] at hq
        rintro ⟨j, rfl⟩; exact hq ⟨j, rfl⟩
      simp only [combine, patchTile_not_embSq _ _ _ hnot]
    rw [h1, h2, h3]; change _ = _
    rw [show Finset.univ \ Finset.univ.image (embSite n Lx Ly t₀) = S_out from rfl,
        show Finset.univ \ Finset.univ.image (embSq n Lx Ly t₀) = Q_out from rfl, h4, h5]
    ring
  have hfac_sq : ∀ (j : TileSq Lx Ly) (ext : ExtCfg) (τ : TileCfg Lx Ly),
      torusDWeightSq n p s (embSq n Lx Ly t₀ j) (combine (ext, τ)) =
      extWeight ext * tileDWeightSq Lx Ly p s j τ := by
    intro j ext τ
    unfold torusDWeightSq tileDWeightSq extWeight
    rw [prod_split_emb (embSite n Lx Ly t₀) (embSite_inj (by omega) (by omega) t₀)]
    rw [prod_erase_split_emb (embSq n Lx Ly t₀) (embSq_inj (by omega) (by omega) t₀) j]
    have h1 : (combine (ext, τ)).2 (embSq n Lx Ly t₀ j) = τ.2 j :=
      patchTile_embSq hLx' hLy' t₀ _ τ j
    have h2 : (∏ a : TileSite Lx Ly, if (combine (ext, τ)).1 (embSite n Lx Ly t₀ a) then p else 1 - p) =
        ∏ a : TileSite Lx Ly, if τ.1 a then p else 1 - p :=
      Finset.prod_congr rfl fun a _ ↦ by simp only [combine, patchTile_embSite hLx' hLy']
    have h3 : (∏ r ∈ Finset.univ.erase j, if (combine (ext, τ)).2 (embSq n Lx Ly t₀ r) then s else 1 - s) =
        ∏ r ∈ Finset.univ.erase j, if τ.2 r then s else 1 - s :=
      Finset.prod_congr rfl fun r _ ↦ by simp only [combine, patchTile_embSq hLx' hLy']
    have h4 : (∏ x ∈ S_out, if (combine (ext, τ)).1 x then p else 1 - p) =
        ∏ x ∈ S_out, if (if hx : x ∈ S_out then ext.1 ⟨x, hx⟩ else false) then p else 1 - p := by
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      have hnot : ¬ ∃ v : TileSite Lx Ly, embSite n Lx Ly t₀ v = x := by
        simp only [S_out, S_in, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image] at hx
        rintro ⟨v, rfl⟩; exact hx ⟨v, rfl⟩
      simp only [combine, patchTile_not_embSite _ _ _ hnot]
    have h5 : (∏ q ∈ Q_out, if (combine (ext, τ)).2 q then s else 1 - s) =
        ∏ q ∈ Q_out, if (if hq : q ∈ Q_out then ext.2 ⟨q, hq⟩ else false) then s else 1 - s := by
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      have hnot : ¬ ∃ r : TileSq Lx Ly, embSq n Lx Ly t₀ r = q := by
        simp only [Q_out, Q_in, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image] at hq
        rintro ⟨r, rfl⟩; exact hq ⟨r, rfl⟩
      simp only [combine, patchTile_not_embSq _ _ _ hnot]
    rw [h1, h2, h3]
    rw [show Finset.univ \ Finset.univ.image (embSite n Lx Ly t₀) = S_out from rfl,
        show Finset.univ \ Finset.univ.image (embSq n Lx Ly t₀) = Q_out from rfl, h4, h5]
    ring
  -- Reindex `∑ ω` to `∑ ext, ∑ τ` and apply `hlocal` for each `ext`.
  have hreidx_site : ∀ i : TileSite Lx Ly,
      (∑ ω : TConfig n, if TorusCycle n ω then torusDWeightSite n p s (embSite n Lx Ly t₀ i) ω else 0) =
      ∑ ext : ExtCfg, extWeight ext * ∑ τ : TileCfg Lx Ly,
        (if TorusCycle n (combine (ext, τ)) then (1 : ℝ) else 0) * tileDWeightSite Lx Ly p s i τ := by
    intro i
    rw [← Fintype.sum_bijective combine hcombine_bij _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro ext _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ _
    rw [hfac_site]
    split_ifs <;> ring
  have hreidx_sq : ∀ j : TileSq Lx Ly,
      (∑ ω : TConfig n, if TorusCycle n ω then torusDWeightSq n p s (embSq n Lx Ly t₀ j) ω else 0) =
      ∑ ext : ExtCfg, extWeight ext * ∑ τ : TileCfg Lx Ly,
        (if TorusCycle n (combine (ext, τ)) then (1 : ℝ) else 0) * tileDWeightSq Lx Ly p s j τ := by
    intro j
    rw [← Fintype.sum_bijective combine hcombine_bij _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro ext _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro τ _
    rw [hfac_sq]
    split_ifs <;> ring
  simp_rw [hreidx_site, hreidx_sq]
  -- Pull `∑ ext, extWeight ext * ...` outside.
  have hpull :
      p' * (∑ i : TileSite Lx Ly, u i * ∑ ext : ExtCfg, extWeight ext *
        ∑ τ : TileCfg Lx Ly, (if TorusCycle n (combine (ext, τ)) then (1 : ℝ) else 0) *
          tileDWeightSite Lx Ly p s i τ) +
      s' * (∑ j : TileSq Lx Ly, w j * ∑ ext : ExtCfg, extWeight ext *
        ∑ τ : TileCfg Lx Ly, (if TorusCycle n (combine (ext, τ)) then (1 : ℝ) else 0) *
          tileDWeightSq Lx Ly p s j τ) =
      ∑ ext : ExtCfg, extWeight ext *
        ∑ τ : TileCfg Lx Ly, (if TorusCycle n (combine (ext, τ)) then (1 : ℝ) else 0) *
          (p' * (∑ i : TileSite Lx Ly, u i * tileDWeightSite Lx Ly p s i τ) +
           s' * (∑ j : TileSq Lx Ly, w j * tileDWeightSq Lx Ly p s j τ)) := by
    have h1 :
        p' * (∑ i : TileSite Lx Ly, u i * ∑ ext : ExtCfg, extWeight ext *
          ∑ τ : TileCfg Lx Ly, (if TorusCycle n (combine (ext, τ)) then (1 : ℝ) else 0) *
            tileDWeightSite Lx Ly p s i τ) =
        ∑ ext : ExtCfg, extWeight ext * ∑ τ : TileCfg Lx Ly,
          (if TorusCycle n (combine (ext, τ)) then (1 : ℝ) else 0) *
            (p' * ∑ i : TileSite Lx Ly, u i * tileDWeightSite Lx Ly p s i τ) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro ext _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro τ _
      apply Finset.sum_congr rfl; intro i _; ring
    have h2 :
        s' * (∑ j : TileSq Lx Ly, w j * ∑ ext : ExtCfg, extWeight ext *
          ∑ τ : TileCfg Lx Ly, (if TorusCycle n (combine (ext, τ)) then (1 : ℝ) else 0) *
            tileDWeightSq Lx Ly p s j τ) =
        ∑ ext : ExtCfg, extWeight ext * ∑ τ : TileCfg Lx Ly,
          (if TorusCycle n (combine (ext, τ)) then (1 : ℝ) else 0) *
            (s' * ∑ j : TileSq Lx Ly, w j * tileDWeightSq Lx Ly p s j τ) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro ext _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro τ _
      apply Finset.sum_congr rfl; intro j _; ring
    rw [h1, h2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro ext _
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl; intro τ _; ring
  rw [hpull]
  apply Finset.sum_nonpos
  intro ext _
  refine mul_nonpos_of_nonneg_of_nonpos (hext_nonneg ext) ?_
  refine hlocal (fun τ ↦ if TorusCycle n (combine (ext, τ)) then 1 else 0)
    (fun τ ↦ by split_ifs <;> norm_num) ?_
  intro τ₁ τ₂ hle
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; exact h2 (torusCycle_mono_of_partLe n Lx Ly hLx hLy t₀ _ hle h1)
  · norm_num
  · exact le_rfl

/-! ### Part 5: Flow Domination, Bernstein Convexity, and Piecewise Integration -/

/-- **Flow Domination Lemma**: if `G ≥ 0` is monotone along every edge `(src e, dst e)`
and `d a ≤ outflow a - inflow a` for a nonnegative flow `f`, then `∑ a, G a * d a ≤ 0`. -/
theorem sum_le_zero_of_flow {ι E : Type*} [Fintype ι] [Fintype E] [DecidableEq ι]
    (G : ι → ℝ) (hG0 : ∀ a, 0 ≤ G a)
    (src dst : E → ι) (hmono : ∀ e, G (src e) ≤ G (dst e))
    (f : E → ℝ) (hf : ∀ e, 0 ≤ f e)
    (d : ι → ℝ)
    (hbal : ∀ a, d a ≤ (∑ e with src e = a, f e) - (∑ e with dst e = a, f e)) :
    ∑ a : ι, G a * d a ≤ 0 := by
  calc ∑ a : ι, G a * d a
      ≤ ∑ a : ι, G a * ((∑ e with src e = a, f e) - (∑ e with dst e = a, f e)) :=
        Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hbal a) (hG0 a)
    _ = (∑ a : ι, ∑ e with src e = a, G a * f e) -
        (∑ a : ι, ∑ e with dst e = a, G a * f e) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro a _
        rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
    _ = (∑ e : E, G (src e) * f e) - (∑ e : E, G (dst e) * f e) := by
        congr 1
        · rw [← Finset.sum_fiberwise_of_maps_to (g := src) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro e he
          rw [(Finset.mem_filter.1 he).2]
        · rw [← Finset.sum_fiberwise_of_maps_to (g := dst) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro e he
          rw [(Finset.mem_filter.1 he).2]
    _ = ∑ e : E, (G (src e) - G (dst e)) * f e := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro e _; ring
    _ ≤ 0 := Finset.sum_nonpos fun e _ ↦
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmono e)) (hf e)

/-- Degree-`D` Bernstein basis polynomial `B_{D, m}(λ) = C(D, m) * λ^m * (1 - λ)^(D - m)`. -/
def bernstein (D m : ℕ) (x : ℝ) : ℝ :=
  (Nat.choose D m : ℝ) * x ^ m * (1 - x) ^ (D - m)

theorem bernstein_nonneg {D m : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ bernstein D m x := by
  unfold bernstein
  apply mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 m))
  exact pow_nonneg (sub_nonneg.mpr hx1) (D - m)

/-- **Bernstein-Mode Flow Domination**: if each Bernstein mode `m ≤ D` has a nonnegative flow
dominating `d_mode m`, then for every `λ ∈ [0, 1]` the Bernstein combination is `≤ 0`. -/
theorem bernstein_flow_domination {ι E : Type*} [Fintype ι] [Fintype E] [DecidableEq ι]
    (D : ℕ) (G : ι → ℝ) (hG0 : ∀ a, 0 ≤ G a)
    (src dst : E → ι) (hmono : ∀ e, G (src e) ≤ G (dst e))
    (f_mode : Fin (D + 1) → E → ℝ) (hf : ∀ m e, 0 ≤ f_mode m e)
    (d_mode : Fin (D + 1) → ι → ℝ)
    (hbal : ∀ m a, d_mode m a ≤
      (∑ e with src e = a, f_mode m e) - (∑ e with dst e = a, f_mode m e))
    (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∑ a : ι, G a * (∑ m : Fin (D + 1), bernstein D m.val x * d_mode m a) ≤ 0 := by
  have hswap :
      (∑ a : ι, G a * (∑ m : Fin (D + 1), bernstein D m.val x * d_mode m a)) =
      ∑ m : Fin (D + 1), bernstein D m.val x * (∑ a : ι, G a * d_mode m a) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro m _
    apply Finset.sum_congr rfl; intro a _; ring
  rw [hswap]
  apply Finset.sum_nonpos
  intro m _
  exact mul_nonpos_of_nonneg_of_nonpos (bernstein_nonneg hx0 hx1)
    (sum_le_zero_of_flow G hG0 src dst hmono (f_mode m) (hf m) (d_mode m) (hbal m))

/-- Antitonicity of `torusProb n (p t) t (TorusCycle n)` on an interval `[a, b]` from the
local tile condition. -/
theorem torusProb_antitone_on_Icc (n Lx Ly : ℕ) [NeZero n]
    (hLx : Lx + 1 ≤ n) (hLy : Ly + 1 ≤ n)
    {a b : ℝ} (hab : a ≤ b) (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (p p' : ℝ → ℝ)
    (hp_deriv : ∀ t ∈ Set.Icc a b, HasDerivAt p (p' t) t)
    (hp_bounds : ∀ t ∈ Set.Icc a b, 0 ≤ p t ∧ p t ≤ 1)
    (u : ℝ → TileSite Lx Ly → ℝ) (hu : ∀ t ∈ Set.Icc a b, ∑ i, u t i = 1)
    (w : ℝ → TileSq Lx Ly → ℝ) (hw : ∀ t ∈ Set.Icc a b, ∑ j, w t j = 1)
    (hlocal : ∀ t ∈ Set.Icc a b, ∀ g : TileCfg Lx Ly → ℝ,
      (∀ τ, 0 ≤ g τ) →
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      ∑ τ : TileCfg Lx Ly, g τ *
        (p' t * (∑ i : TileSite Lx Ly, u t i * tileDWeightSite Lx Ly (p t) t i τ) +
         (1 : ℝ) * (∑ j : TileSq Lx Ly, w t j * tileDWeightSq Lx Ly (p t) t j τ)) ≤ 0) :
    torusProb n (p b) b (TorusCycle n) ≤ torusProb n (p a) a (TorusCycle n) := by
  classical
  let F : ℝ → ℝ := fun t ↦ torusProb n (p t) t (TorusCycle n)
  have hF_deriv : ∀ t ∈ Set.Icc a b,
      HasDerivAt F
        (p' t * (∑ v : TSite n, ∑ ω : TConfig n,
            if TorusCycle n ω then torusDWeightSite n (p t) t v ω else 0) +
        (1 : ℝ) * (∑ q : TSite n, ∑ ω : TConfig n,
            if TorusCycle n ω then torusDWeightSq n (p t) t q ω else 0)) t :=
    fun t ht ↦ hasDerivAt_torusProb n (TorusCycle n) (hp_deriv t ht) (hasDerivAt_id t)
  have hcont : ContinuousOn F (Set.Icc a b) :=
    fun t ht ↦ (hF_deriv t ht).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ F (interior (Set.Icc a b)) :=
    fun t ht ↦ (hF_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
  have hderiv_nonpos : ∀ t ∈ interior (Set.Icc a b), deriv F t ≤ 0 := by
    intro t ht
    have ht' : t ∈ Set.Icc a b := interior_subset ht
    rw [(hF_deriv t ht').deriv]
    exact deriv_torusProb_nonpos_of_tile n Lx Ly hLx hLy (p t) t (p' t) 1
      (hp_bounds t ht').1 (hp_bounds t ht').2 (le_trans ha0 ht'.1) (le_trans ht'.2 hb1)
      (u t) (hu t ht') (w t) (hw t ht') (hlocal t ht')
  exact antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont hdiff hderiv_nonpos
    (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab

/-- **Master Upper-Bound Theorem**: given `K` intervals partitioning `[0, 1/2]` on which a
continuous piecewise-differentiable path `p` decreases from `p₀` at `s = 0` to `1/2` at `s = 1/2`
and satisfies the local `Lx × Ly` tile domination inequality on each interval, we have
`criticalProbability ≤ p₀`. -/
theorem critical_le_of_piecewise_tile (Lx Ly K : ℕ) (hK : 0 < K)
    (hLx9 : Lx ≤ 9) (hLy9 : Ly ≤ 9)
    (p₀ : unitInterval)
    (s_grid : Fin (K + 1) → ℝ)
    (hs0 : s_grid ⟨0, Nat.succ_pos K⟩ = 0)
    (hsK : s_grid ⟨K, Nat.lt_succ_self K⟩ = 1 / 2)
    (hs_mono : ∀ k : Fin K, s_grid k.castSucc ≤ s_grid k.succ)
    (p_seg p'_seg : Fin K → ℝ → ℝ)
    (hp_start : p_seg ⟨0, hK⟩ 0 = (p₀ : ℝ))
    (hp_end : p_seg ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ (1 / 2) = 1 / 2)
    (hp_join : ∀ (k : ℕ) (hk : k + 1 < K),
      p_seg ⟨k, by omega⟩ (s_grid ⟨k + 1, by omega⟩) =
      p_seg ⟨k + 1, hk⟩ (s_grid ⟨k + 1, by omega⟩))
    (hp_deriv : ∀ k : Fin K, ∀ t ∈ Set.Icc (s_grid k.castSucc) (s_grid k.succ),
      HasDerivAt (p_seg k) (p'_seg k t) t)
    (hp_bounds : ∀ k : Fin K, ∀ t ∈ Set.Icc (s_grid k.castSucc) (s_grid k.succ),
      0 ≤ p_seg k t ∧ p_seg k t ≤ 1)
    (u_seg : Fin K → ℝ → TileSite Lx Ly → ℝ)
    (hu : ∀ k : Fin K, ∀ t ∈ Set.Icc (s_grid k.castSucc) (s_grid k.succ), ∑ i, u_seg k t i = 1)
    (w_seg : Fin K → ℝ → TileSq Lx Ly → ℝ)
    (hw : ∀ k : Fin K, ∀ t ∈ Set.Icc (s_grid k.castSucc) (s_grid k.succ), ∑ j, w_seg k t j = 1)
    (hlocal : ∀ k : Fin K, ∀ t ∈ Set.Icc (s_grid k.castSucc) (s_grid k.succ),
      ∀ g : TileCfg Lx Ly → ℝ,
      (∀ τ, 0 ≤ g τ) →
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      ∑ τ : TileCfg Lx Ly, g τ *
        (p'_seg k t * (∑ i : TileSite Lx Ly, u_seg k t i * tileDWeightSite Lx Ly (p_seg k t) t i τ) +
         (1 : ℝ) * (∑ j : TileSq Lx Ly, w_seg k t j * tileDWeightSq Lx Ly (p_seg k t) t j τ)) ≤ 0) :
    (criticalProbability : ℝ) ≤ (p₀ : ℝ) := by
  have hs_le : ∀ i j : Fin (K + 1), i ≤ j → s_grid i ≤ s_grid j := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    change i ≤ j at hij
    induction j with
    | zero =>
      have : i = 0 := by omega
      subst this; exact le_rfl
    | succ m ihm =>
      by_cases h : i = m + 1
      · subst h; exact le_rfl
      · exact le_trans (ihm (by omega) (by omega)) (hs_mono ⟨m, by omega⟩)
  apply critical_le_of_torusProb_ge_half p₀
  intro n _ hn
  have hstep : ∀ k : Fin K,
      torusProb n (p_seg k (s_grid k.succ)) (s_grid k.succ) (TorusCycle n) ≤
      torusProb n (p_seg k (s_grid k.castSucc)) (s_grid k.castSucc) (TorusCycle n) := by
    intro k
    have ha0 : 0 ≤ s_grid k.castSucc := hs0 ▸ hs_le ⟨0, Nat.succ_pos K⟩ k.castSucc (Nat.zero_le _)
    have hb1 : s_grid k.succ ≤ 1 := by
      have h1 : s_grid k.succ ≤ s_grid ⟨K, Nat.lt_succ_self K⟩ :=
        hs_le k.succ ⟨K, Nat.lt_succ_self K⟩ (Nat.succ_le_of_lt k.isLt)
      rw [hsK] at h1; linarith
    exact torusProb_antitone_on_Icc n Lx Ly (by omega) (by omega)
      (hs_mono k) ha0 hb1 (p_seg k) (p'_seg k)
      (hp_deriv k) (hp_bounds k) (u_seg k) (hu k) (w_seg k) (hw k) (hlocal k)
  have hchain : ∀ m : ℕ, ∀ hm : m < K,
      torusProb n (p_seg ⟨m, hm⟩ (s_grid ⟨m + 1, by omega⟩)) (s_grid ⟨m + 1, by omega⟩) (TorusCycle n) ≤
      torusProb n (p_seg ⟨0, hK⟩ (s_grid ⟨0, Nat.succ_pos K⟩)) (s_grid ⟨0, Nat.succ_pos K⟩) (TorusCycle n) := by
    intro m
    induction m with
    | zero => intro hm; exact hstep ⟨0, hm⟩
    | succ j ihj =>
      intro hj
      have h1 := hstep ⟨j + 1, hj⟩
      have h2 := ihj (by omega)
      have hjoin := hp_join j hj
      change torusProb n (p_seg ⟨j + 1, hj⟩ (s_grid ⟨j + 2, by omega⟩)) (s_grid ⟨j + 2, by omega⟩) (TorusCycle n) ≤
        torusProb n (p_seg ⟨j + 1, hj⟩ (s_grid ⟨j + 1, by omega⟩)) (s_grid ⟨j + 1, by omega⟩) (TorusCycle n) at h1
      rw [← hjoin] at h1
      exact le_trans h1 h2
  have hfinal := hchain (K - 1) (Nat.sub_lt hK Nat.one_pos)
  have hidx : (⟨K - 1 + 1, by omega⟩ : Fin (K + 1)) = ⟨K, Nat.lt_succ_self K⟩ := Fin.ext (by dsimp; omega)
  rw [hidx, hsK, hp_end, hs0, hp_start] at hfinal
  exact le_trans (torusProb_half_ge_half n) hfinal


/-! ### Part 6: Local `D₂` Symmetry Averaging on Rectangular Tiles -/

section D2Symmetry

def siteFlipX {Lx Ly : ℕ} (v : TileSite Lx Ly) : TileSite Lx Ly :=
  (⟨Lx - 1 - v.1.val, by have := v.1.isLt; omega⟩, v.2)

def siteFlipY {Lx Ly : ℕ} (v : TileSite Lx Ly) : TileSite Lx Ly :=
  (v.1, ⟨Ly - 1 - v.2.val, by have := v.2.isLt; omega⟩)

def sqFlipX {Lx Ly : ℕ} (q : TileSq Lx Ly) : TileSq Lx Ly :=
  (⟨Lx - 2 - q.1.val, by have := q.1.isLt; omega⟩, q.2)

def sqFlipY {Lx Ly : ℕ} (q : TileSq Lx Ly) : TileSq Lx Ly :=
  (q.1, ⟨Ly - 2 - q.2.val, by have := q.2.isLt; omega⟩)

def tileFlipX {Lx Ly : ℕ} (τ : TileCfg Lx Ly) : TileCfg Lx Ly :=
  (fun v ↦ τ.1 (siteFlipX v), fun q ↦ τ.2 (sqFlipX q))

def tileFlipY {Lx Ly : ℕ} (τ : TileCfg Lx Ly) : TileCfg Lx Ly :=
  (fun v ↦ τ.1 (siteFlipY v), fun q ↦ τ.2 (sqFlipY q))

theorem siteFlipX_invol {Lx Ly : ℕ} (v : TileSite Lx Ly) : siteFlipX (siteFlipX v) = v := by
  ext <;> simp [siteFlipX]
  have := v.1.isLt; omega

theorem siteFlipY_invol {Lx Ly : ℕ} (v : TileSite Lx Ly) : siteFlipY (siteFlipY v) = v := by
  ext <;> simp [siteFlipY]
  have := v.2.isLt; omega

theorem sqFlipX_invol {Lx Ly : ℕ} (q : TileSq Lx Ly) : sqFlipX (sqFlipX q) = q := by
  ext <;> simp [sqFlipX]
  have := q.1.isLt; omega

theorem sqFlipY_invol {Lx Ly : ℕ} (q : TileSq Lx Ly) : sqFlipY (sqFlipY q) = q := by
  ext <;> simp [sqFlipY]
  have := q.2.isLt; omega

theorem tileFlipX_invol {Lx Ly : ℕ} (τ : TileCfg Lx Ly) : tileFlipX (tileFlipX τ) = τ := by
  ext v : 2
  · simp [tileFlipX, siteFlipX_invol]
  · simp [tileFlipX, sqFlipX_invol]

theorem tileFlipY_invol {Lx Ly : ℕ} (τ : TileCfg Lx Ly) : tileFlipY (tileFlipY τ) = τ := by
  ext v : 2
  · simp [tileFlipY, siteFlipY_invol]
  · simp [tileFlipY, sqFlipY_invol]

theorem tileFlipX_comm_Y {Lx Ly : ℕ} (τ : TileCfg Lx Ly) :
    tileFlipX (tileFlipY τ) = tileFlipY (tileFlipX τ) := by
  ext v : 2 <;> rfl

theorem isTileBdy_siteFlipX {Lx Ly : ℕ} {v : TileSite Lx Ly} (h : isTileBdy v) :
    isTileBdy (siteFlipX v) := by
  unfold isTileBdy siteFlipX at *; have := v.1.isLt; dsimp; omega

theorem isTileBdy_siteFlipY {Lx Ly : ℕ} {v : TileSite Lx Ly} (h : isTileBdy v) :
    isTileBdy (siteFlipY v) := by
  unfold isTileBdy siteFlipY at *; have := v.2.isLt; dsimp; omega

theorem tileAdj_flipX {Lx Ly : ℕ} {τ : TileCfg Lx Ly} {u v : TileSite Lx Ly}
    (h : tileAdj (tileFlipX τ) u v) : tileAdj τ (siteFlipX u) (siteFlipX v) := by
  refine ⟨h.1, h.2.1, ?_⟩
  have hu1 := u.1.isLt; have hv1 := v.1.isLt
  rcases h.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨q, hq, hd⟩
  · right; left; exact ⟨by dsimp [siteFlipX]; omega, h2⟩
  · left; exact ⟨by dsimp [siteFlipX]; omega, h2⟩
  · right; right; left; exact ⟨Fin.ext (by dsimp [siteFlipX]; rw [h1]), h2⟩
  · right; right; right; left; exact ⟨Fin.ext (by dsimp [siteFlipX]; rw [h1]), h2⟩
  · right; right; right; right
    refine ⟨sqFlipX q, hq, ?_⟩
    have hq1 := q.1.isLt
    rcases hd with ⟨a1, a2, b1, b2⟩ | ⟨a1, a2, b1, b2⟩ | ⟨a1, a2, b1, b2⟩ | ⟨a1, a2, b1, b2⟩
    · right; right; right; dsimp [siteFlipX, sqFlipX]; omega
    · right; right; left; dsimp [siteFlipX, sqFlipX]; omega
    · right; left; dsimp [siteFlipX, sqFlipX]; omega
    · left; dsimp [siteFlipX, sqFlipX]; omega

theorem tileAdj_flipY {Lx Ly : ℕ} {τ : TileCfg Lx Ly} {u v : TileSite Lx Ly}
    (h : tileAdj (tileFlipY τ) u v) : tileAdj τ (siteFlipY u) (siteFlipY v) := by
  refine ⟨h.1, h.2.1, ?_⟩
  have hu2 := u.2.isLt; have hv2 := v.2.isLt
  rcases h.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨q, hq, hd⟩
  · left; exact ⟨h1, Fin.ext (by dsimp [siteFlipY]; rw [h2])⟩
  · right; left; exact ⟨h1, Fin.ext (by dsimp [siteFlipY]; rw [h2])⟩
  · right; right; right; left; exact ⟨h1, by dsimp [siteFlipY]; omega⟩
  · right; right; left; exact ⟨h1, by dsimp [siteFlipY]; omega⟩
  · right; right; right; right
    refine ⟨sqFlipY q, hq, ?_⟩
    have hq2 := q.2.isLt
    rcases hd with ⟨a1, a2, b1, b2⟩ | ⟨a1, a2, b1, b2⟩ | ⟨a1, a2, b1, b2⟩ | ⟨a1, a2, b1, b2⟩
    · right; right; left; dsimp [siteFlipY, sqFlipY]; omega
    · right; right; right; dsimp [siteFlipY, sqFlipY]; omega
    · left; dsimp [siteFlipY, sqFlipY]; omega
    · right; left; dsimp [siteFlipY, sqFlipY]; omega

theorem partLe_flipX {Lx Ly : ℕ} {τ₁ τ₂ : TileCfg Lx Ly} (h : PartLe τ₁ τ₂) :
    PartLe (tileFlipX τ₁) (tileFlipX τ₂) := by
  intro b₁ b₂ hb₁ hb₂ hr
  have hr1 : tileReach τ₁ (siteFlipX b₁) (siteFlipX b₂) :=
    ⟨hr.1, hr.2.lift siteFlipX (fun _ _ hab ↦ tileAdj_flipX hab)⟩
  have hr2 := h (siteFlipX b₁) (siteFlipX b₂) (isTileBdy_siteFlipX hb₁) (isTileBdy_siteFlipX hb₂) hr1
  have hback := hr2.2.lift siteFlipX (fun a b hab ↦
    tileAdj_flipX (τ := tileFlipX τ₂) (u := a) (v := b) (by rwa [tileFlipX_invol]))
  exact ⟨hr2.1, by simpa only [Function.onFun, siteFlipX_invol] using hback⟩

theorem partLe_flipY {Lx Ly : ℕ} {τ₁ τ₂ : TileCfg Lx Ly} (h : PartLe τ₁ τ₂) :
    PartLe (tileFlipY τ₁) (tileFlipY τ₂) := by
  intro b₁ b₂ hb₁ hb₂ hr
  have hr1 : tileReach τ₁ (siteFlipY b₁) (siteFlipY b₂) :=
    ⟨hr.1, hr.2.lift siteFlipY (fun _ _ hab ↦ tileAdj_flipY hab)⟩
  have hr2 := h (siteFlipY b₁) (siteFlipY b₂) (isTileBdy_siteFlipY hb₁) (isTileBdy_siteFlipY hb₂) hr1
  have hback := hr2.2.lift siteFlipY (fun a b hab ↦
    tileAdj_flipY (τ := tileFlipY τ₂) (u := a) (v := b) (by rwa [tileFlipY_invol]))
  exact ⟨hr2.1, by simpa only [Function.onFun, siteFlipY_invol] using hback⟩

/-- Local `D₂` symmetry reduction: if `u` and `w` are `D₂`-invariant, then it suffices to check
the local tile inequality on `D₂`-invariant nonnegative `PartLe`-monotone functions `g`. -/
theorem local_tile_of_D2Inv {Lx Ly : ℕ} (p s p' s' : ℝ)
    (u : TileSite Lx Ly → ℝ) (huX : ∀ i, u (siteFlipX i) = u i) (huY : ∀ i, u (siteFlipY i) = u i)
    (w : TileSq Lx Ly → ℝ) (hwX : ∀ j, w (sqFlipX j) = w j) (hwY : ∀ j, w (sqFlipY j) = w j)
    (hD2 : ∀ g : TileCfg Lx Ly → ℝ,
      (∀ τ, 0 ≤ g τ) →
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) →
      (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ τ : TileCfg Lx Ly, g τ *
        (p' * (∑ i : TileSite Lx Ly, u i * tileDWeightSite Lx Ly p s i τ) +
         s' * (∑ j : TileSq Lx Ly, w j * tileDWeightSq Lx Ly p s j τ)) ≤ 0)
    (g : TileCfg Lx Ly → ℝ) (hg0 : ∀ τ, 0 ≤ g τ) (hg_mono : ∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) :
    ∑ τ : TileCfg Lx Ly, g τ *
      (p' * (∑ i : TileSite Lx Ly, u i * tileDWeightSite Lx Ly p s i τ) +
       s' * (∑ j : TileSq Lx Ly, w j * tileDWeightSq Lx Ly p s j τ)) ≤ 0 := by
  let D : TileCfg Lx Ly → ℝ := fun τ ↦
    p' * (∑ i : TileSite Lx Ly, u i * tileDWeightSite Lx Ly p s i τ) +
    s' * (∑ j : TileSq Lx Ly, w j * tileDWeightSq Lx Ly p s j τ)
  have hbijSX : Function.Bijective (siteFlipX (Lx := Lx) (Ly := Ly)) :=
    Function.Involutive.bijective siteFlipX_invol
  have hbijSY : Function.Bijective (siteFlipY (Lx := Lx) (Ly := Ly)) :=
    Function.Involutive.bijective siteFlipY_invol
  have hbijQX : Function.Bijective (sqFlipX (Lx := Lx) (Ly := Ly)) :=
    Function.Involutive.bijective sqFlipX_invol
  have hbijQY : Function.Bijective (sqFlipY (Lx := Lx) (Ly := Ly)) :=
    Function.Involutive.bijective sqFlipY_invol
  have hDX : ∀ τ, D (tileFlipX τ) = D τ := by
    intro τ
    dsimp only [D]
    congr 1
    · congr 1
      refine Fintype.sum_bijective siteFlipX hbijSX _ _ fun i ↦ ?_
      rw [huX i]
      congr 1
      unfold tileDWeightSite tileFlipX
      congr 1
      · congr 1
        refine Finset.prod_bij (fun a _ ↦ siteFlipX a) (fun a ha ↦ ?_) (fun a _ b _ h ↦ hbijSX.1 h)
          (fun b hb ↦ ⟨siteFlipX b, ?_, siteFlipX_invol b⟩) (fun _ _ ↦ rfl)
        · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ha ⊢
          exact fun h ↦ ha (hbijSX.1 h)
        · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb ⊢
          exact fun h ↦ hb (by rw [← siteFlipX_invol b, h])
      · exact Fintype.prod_bijective sqFlipX hbijQX _ _ fun _ ↦ rfl
    · congr 1
      refine Fintype.sum_bijective sqFlipX hbijQX _ _ fun j ↦ ?_
      rw [hwX j]
      congr 1
      unfold tileDWeightSq tileFlipX
      congr 1
      · exact Fintype.prod_bijective siteFlipX hbijSX _ _ fun _ ↦ rfl
      · congr 1
        refine Finset.prod_bij (fun a _ ↦ sqFlipX a) (fun a ha ↦ ?_) (fun a _ b _ h ↦ hbijQX.1 h)
          (fun b hb ↦ ⟨sqFlipX b, ?_, sqFlipX_invol b⟩) (fun _ _ ↦ rfl)
        · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ha ⊢
          exact fun h ↦ ha (hbijQX.1 h)
        · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb ⊢
          exact fun h ↦ hb (by rw [← sqFlipX_invol b, h])
  have hDY : ∀ τ, D (tileFlipY τ) = D τ := by
    intro τ
    dsimp only [D]
    congr 1
    · congr 1
      refine Fintype.sum_bijective siteFlipY hbijSY _ _ fun i ↦ ?_
      rw [huY i]
      congr 1
      unfold tileDWeightSite tileFlipY
      congr 1
      · congr 1
        refine Finset.prod_bij (fun a _ ↦ siteFlipY a) (fun a ha ↦ ?_) (fun a _ b _ h ↦ hbijSY.1 h)
          (fun b hb ↦ ⟨siteFlipY b, ?_, siteFlipY_invol b⟩) (fun _ _ ↦ rfl)
        · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ha ⊢
          exact fun h ↦ ha (hbijSY.1 h)
        · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb ⊢
          exact fun h ↦ hb (by rw [← siteFlipY_invol b, h])
      · exact Fintype.prod_bijective sqFlipY hbijQY _ _ fun _ ↦ rfl
    · congr 1
      refine Fintype.sum_bijective sqFlipY hbijQY _ _ fun j ↦ ?_
      rw [hwY j]
      congr 1
      unfold tileDWeightSq tileFlipY
      congr 1
      · exact Fintype.prod_bijective siteFlipY hbijSY _ _ fun _ ↦ rfl
      · congr 1
        refine Finset.prod_bij (fun a _ ↦ sqFlipY a) (fun a ha ↦ ?_) (fun a _ b _ h ↦ hbijQY.1 h)
          (fun b hb ↦ ⟨sqFlipY b, ?_, sqFlipY_invol b⟩) (fun _ _ ↦ rfl)
        · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ha ⊢
          exact fun h ↦ ha (hbijQY.1 h)
        · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb ⊢
          exact fun h ↦ hb (by rw [← sqFlipY_invol b, h])
  let gbar : TileCfg Lx Ly → ℝ := fun τ ↦
    (g τ + g (tileFlipX τ) + g (tileFlipY τ) + g (tileFlipX (tileFlipY τ))) / 4
  have hsum_eq : ∑ τ : TileCfg Lx Ly, g τ * D τ = ∑ τ : TileCfg Lx Ly, gbar τ * D τ := by
    have h1 : ∑ τ : TileCfg Lx Ly, g (tileFlipX τ) * D τ = ∑ τ : TileCfg Lx Ly, g τ * D τ :=
      Fintype.sum_bijective tileFlipX (Function.Involutive.bijective tileFlipX_invol) _ _
        fun τ ↦ by rw [hDX τ]
    have h2 : ∑ τ : TileCfg Lx Ly, g (tileFlipY τ) * D τ = ∑ τ : TileCfg Lx Ly, g τ * D τ :=
      Fintype.sum_bijective tileFlipY (Function.Involutive.bijective tileFlipY_invol) _ _
        fun τ ↦ by rw [hDY τ]
    have h3 : ∑ τ : TileCfg Lx Ly, g (tileFlipX (tileFlipY τ)) * D τ = ∑ τ : TileCfg Lx Ly, g τ * D τ := by
      have hbijXY : Function.Bijective (fun τ : TileCfg Lx Ly ↦ tileFlipX (tileFlipY τ)) :=
        (Function.Involutive.bijective tileFlipX_invol).comp (Function.Involutive.bijective tileFlipY_invol)
      exact Fintype.sum_bijective _ hbijXY _ _ fun τ ↦ by rw [hDX, hDY]
    have h4 : ∑ τ : TileCfg Lx Ly, gbar τ * D τ =
        ((∑ τ, g τ * D τ) + (∑ τ, g (tileFlipX τ) * D τ) +
         (∑ τ, g (tileFlipY τ) * D τ) + (∑ τ, g (tileFlipX (tileFlipY τ)) * D τ)) / 4 := by
      simp only [← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl; intro τ _; dsimp only [gbar]; ring
    rw [h4, h1, h2, h3]; ring
  change ∑ τ : TileCfg Lx Ly, g τ * D τ ≤ 0
  rw [hsum_eq]
  refine hD2 gbar
    (fun τ ↦ by dsimp only [gbar]; linarith [hg0 τ, hg0 (tileFlipX τ), hg0 (tileFlipY τ), hg0 (tileFlipX (tileFlipY τ))])
    (fun τ₁ τ₂ hle ↦ by
      dsimp only [gbar]
      linarith [hg_mono _ _ hle, hg_mono _ _ (partLe_flipX hle),
        hg_mono _ _ (partLe_flipY hle), hg_mono _ _ (partLe_flipX (partLe_flipY hle))])
    (fun τ ↦ by dsimp only [gbar]; rw [tileFlipX_invol, ← tileFlipX_comm_Y, tileFlipX_invol]; ring)
    (fun τ ↦ by dsimp only [gbar]; rw [tileFlipY_invol, tileFlipX_comm_Y]; ring)

end D2Symmetry

end SquareSite.Upper.TorusRusso
