module

public import SquareSite.Upper.DiffSub.TorusDuality
public import SquareSite.Upper.DiffSub.TileFlow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Tile locality and boundary-connectivity monotonicity on the torus

For any `Lx × Ly` tile (`Lx, Ly ≥ 2`) embedded at the origin of `Torus n` (`n ≥ max Lx Ly + 2`),
we prove:
1. **Boundary-connectivity monotonicity** (`torusCycle_mono_of_tileConn`): if two tile
   configurations `(a₁, b₁)` and `(a₂, b₂)` satisfy `tileConnLe Lx Ly a₁ b₁ a₂ b₂` (every pair of
   boundary sites connected inside the tile under `(a₁, b₁)` is also connected under `(a₂, b₂)`),
   then for every exterior configuration `(a_ext, b_ext)`, `torusCycle n` is monotone from
   `(a₁, b₁)` to `(a₂, b₂)`.
2. **D₂ / D₄ invariance of `torusCycle`** (`torusCycle_hflip`, `torusCycle_vflip`,
   `torusCycle_transpose`): horizontal flip, vertical flip, and transpose preserve `torusCycle`
   and `switchMean`.
3. **Tile interval step** (`switchMean_le_of_tile_cert`): combines translation invariance,
   tile splitting (`dSite_split`/`dSwitch_split`), locality, unnormalized Bernstein polynomials,
   and Hasse-DAG flow certificates to prove
   `switchMean univ univ p0 s0 (torusCycleInd n) ≤ switchMean univ univ p1 s1 (torusCycleInd n)`.
-/

@[expose] public section

namespace SquareSite.Upper.DiffSub

open SquareSite.Comparison SquareSite.Duality Finset

/-! ### 1. Finite tile geometry and boundary connectivity -/

abbrev TileSite (Lx Ly : ℕ) := Fin Lx × Fin Ly
abbrev TileSwitch (Lx Ly : ℕ) := Fin (Lx - 1) × Fin (Ly - 1)

/-- Embed a tile site `(x, y)` into `ℤ²`. -/
def tileToSite {Lx Ly : ℕ} (v : TileSite Lx Ly) : Site := ((v.1.val : ℤ), (v.2.val : ℤ))

/-- Embed a tile switch `(x, y)` into `ℤ²`. -/
def tileSwitchToSite {Lx Ly : ℕ} (q : TileSwitch Lx Ly) : Site := ((q.1.val : ℤ), (q.2.val : ℤ))

/-- Embed a tile site `(x, y)` into `Torus n`. -/
def embSite (n : ℕ) {Lx Ly : ℕ} (v : TileSite Lx Ly) : Torus n := modN n (tileToSite v)

/-- Embed a tile switch `(x, y)` into `Torus n`. -/
def embSwitch (n : ℕ) {Lx Ly : ℕ} (q : TileSwitch Lx Ly) : Torus n := modN n (tileSwitchToSite q)

theorem embSite_inj {n Lx Ly : ℕ} (hn : max Lx Ly < n) :
    Function.Injective (embSite n (Lx := Lx) (Ly := Ly)) := by
  intro u v h
  rw [embSite, embSite, modN_eq_iff] at h
  obtain ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩ := h
  simp only [tileToSite] at hk1 hk2
  have h1 : |((v.1.val : ℤ) - (u.1.val : ℤ))| < (n : ℤ) := by
    rw [abs_lt]; constructor <;> omega
  have h2 : |((v.2.val : ℤ) - (u.2.val : ℤ))| < (n : ℤ) := by
    rw [abs_lt]; constructor <;> omega
  have hk10 : k1 = 0 := by
    by_contra hk
    have : (n : ℤ) ≤ |((v.1.val : ℤ) - (u.1.val : ℤ))| := by
      rw [hk1, abs_mul, abs_of_nonneg (Int.natCast_nonneg n)]
      have : (1 : ℤ) ≤ |k1| := Int.one_le_abs hk
      nlinarith
    omega
  have hk20 : k2 = 0 := by
    by_contra hk
    have : (n : ℤ) ≤ |((v.2.val : ℤ) - (u.2.val : ℤ))| := by
      rw [hk2, abs_mul, abs_of_nonneg (Int.natCast_nonneg n)]
      have : (1 : ℤ) ≤ |k2| := Int.one_le_abs hk
      nlinarith
    omega
  subst hk10; subst hk20
  ext <;> omega

theorem embSwitch_inj {n Lx Ly : ℕ} (hn : max Lx Ly < n) :
    Function.Injective (embSwitch n (Lx := Lx) (Ly := Ly)) := by
  intro u v h
  rw [embSwitch, embSwitch, modN_eq_iff] at h
  obtain ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩ := h
  simp only [tileSwitchToSite] at hk1 hk2
  have h1 : |((v.1.val : ℤ) - (u.1.val : ℤ))| < (n : ℤ) := by
    rw [abs_lt]; constructor <;> omega
  have h2 : |((v.2.val : ℤ) - (u.2.val : ℤ))| < (n : ℤ) := by
    rw [abs_lt]; constructor <;> omega
  have hk10 : k1 = 0 := by
    by_contra hk
    have : (n : ℤ) ≤ |((v.1.val : ℤ) - (u.1.val : ℤ))| := by
      rw [hk1, abs_mul, abs_of_nonneg (Int.natCast_nonneg n)]
      have : (1 : ℤ) ≤ |k1| := Int.one_le_abs hk
      nlinarith
    omega
  have hk20 : k2 = 0 := by
    by_contra hk
    have : (n : ℤ) ≤ |((v.2.val : ℤ) - (u.2.val : ℤ))| := by
      rw [hk2, abs_mul, abs_of_nonneg (Int.natCast_nonneg n)]
      have : (1 : ℤ) ≤ |k2| := Int.one_le_abs hk
      nlinarith
    omega
  subst hk10; subst hk20
  ext <;> omega

/-- Boundary predicate on a tile `Fin Lx × Fin Ly`. -/
def isTileBdry {Lx Ly : ℕ} (v : TileSite Lx Ly) : Prop :=
  v.1.val = 0 ∨ v.1.val + 1 = Lx ∨ v.2.val = 0 ∨ v.2.val + 1 = Ly

/-- Adjacency inside the tile `Fin Lx × Fin Ly` with switch set `b`. -/
def tileAdj {Lx Ly : ℕ} (b : Finset (TileSwitch Lx Ly)) (u v : TileSite Lx Ly) : Prop :=
  tileToSite v ∈ neighbors (tileToSite u) ∨
  ∃ q ∈ b, ∃ k : Fin 4,
    corner (tileSwitchToSite q) k = tileToSite u ∧
    corner (tileSwitchToSite q) (k + 2) = tileToSite v

/-- Connectivity inside the tile `Fin Lx × Fin Ly` under site set `a` and switch set `b`. -/
def tileConn {Lx Ly : ℕ} (a : Finset (TileSite Lx Ly)) (b : Finset (TileSwitch Lx Ly))
    (u v : TileSite Lx Ly) : Prop :=
  u ∈ a ∧ v ∈ a ∧
    Relation.ReflTransGen (fun x y ↦ tileAdj b x y ∧ y ∈ a) u v

/-- Boundary connectivity refinement preorder: `(a₁, b₁) ≤_T (a₂, b₂)` iff every pair of boundary
sites connected in `(a₁, b₁)` is also connected in `(a₂, b₂)`. -/
def tileConnLe (Lx Ly : ℕ) (a₁ : Finset (TileSite Lx Ly)) (b₁ : Finset (TileSwitch Lx Ly))
    (a₂ : Finset (TileSite Lx Ly)) (b₂ : Finset (TileSwitch Lx Ly)) : Prop :=
  ∀ u v : TileSite Lx Ly, isTileBdry u → isTileBdry v → tileConn a₁ b₁ u v → tileConn a₂ b₂ u v

/-! ### 2. Tile locality theorem on `Torus n` -/

/-- A site `z : Site` lies in a lifted copy of the `Lx × Ly` tile at period `n` iff its
coordinates mod `n` lie in `[0, Lx - 1] × [0, Ly - 1]`. -/
def inLiftedTile (n Lx Ly : ℕ) (z : Site) : Prop :=
  (z.1 % (n : ℤ)) < Lx ∧ (z.2 % (n : ℤ)) < Ly

/-- For `z` in a lifted copy of the tile, its local tile coordinate `(x, y) : TileSite Lx Ly`. -/
def toTileSite {n Lx Ly : ℕ} (hn : 0 < n) {z : Site} (hz : inLiftedTile n Lx Ly z) :
    TileSite Lx Ly :=
  (⟨(z.1 % (n : ℤ)).toNat, by
      have h0 := Int.emod_nonneg z.1 (by omega : (n : ℤ) ≠ 0)
      have := hz.1; omega⟩,
   ⟨(z.2 % (n : ℤ)).toNat, by
      have h0 := Int.emod_nonneg z.2 (by omega : (n : ℤ) ≠ 0)
      have := hz.2; omega⟩)

/-- The period-lattice shift `(k₁ * n, k₂ * n)` of the copy of the tile containing `z`. -/
def tileBase (n : ℕ) (z : Site) : Site :=
  ((z.1 / (n : ℤ)) * (n : ℤ), (z.2 / (n : ℤ)) * (n : ℤ))

theorem tileBase_add_local {n Lx Ly : ℕ} (hn : 0 < n) {z : Site} (hz : inLiftedTile n Lx Ly z) :
    tileBase n z + tileToSite (toTileSite hn hz) = z := by
  have h1 := Int.emod_add_mul_ediv z.1 (n : ℤ)
  have h2 := Int.emod_add_mul_ediv z.2 (n : ℤ)
  have hm1 := Int.emod_nonneg z.1 (by omega : (n : ℤ) ≠ 0)
  have hm2 := Int.emod_nonneg z.2 (by omega : (n : ℤ) ≠ 0)
  ext
  · simp only [tileBase, tileToSite, toTileSite, Prod.fst_add]
    have : ((z.1 % (n : ℤ)).toNat : ℤ) = z.1 % (n : ℤ) := Int.toNat_of_nonneg hm1
    linarith
  · simp only [tileBase, tileToSite, toTileSite, Prod.snd_add]
    have : ((z.2 % (n : ℤ)).toNat : ℤ) = z.2 % (n : ℤ) := Int.toNat_of_nonneg hm2
    linarith

theorem modN_tileBase (n : ℕ) (z : Site) : modN n (tileBase n z) = 0 := by
  ext <;> simp [modN, tileBase]

/-- For `n ≥ max Lx Ly + 2`, any `adjSw` step from a tile site `z` to a site `w` in a DIFFERENT
tile copy (or outside all tile copies) must start on `∂T` (when `z ∈ T`) and end on `∂T`
(when `w ∈ T`), and cannot jump directly between two distinct tile copies! -/
theorem tile_step_same_base {n Lx Ly : ℕ} (hn : max Lx Ly + 2 ≤ n)
    {z w : Site} (hz : inLiftedTile n Lx Ly z) (hw : inLiftedTile n Lx Ly w)
    (hdx : |w.1 - z.1| ≤ 1) (hdy : |w.2 - z.2| ≤ 1) :
    tileBase n z = tileBase n w := by
  have hn0 : (n : ℤ) ≠ 0 := by omega
  have hLx : (Lx : ℤ) + 2 ≤ n := by omega
  have hLy : (Ly : ℤ) + 2 ≤ n := by omega
  have hm1z := Int.emod_nonneg z.1 hn0
  have hm2z := Int.emod_nonneg z.2 hn0
  have hm1w := Int.emod_nonneg w.1 hn0
  have hm2w := Int.emod_nonneg w.2 hn0
  have hdiv1z := Int.emod_add_mul_ediv z.1 (n : ℤ)
  have hdiv2z := Int.emod_add_mul_ediv z.2 (n : ℤ)
  have hdiv1w := Int.emod_add_mul_ediv w.1 (n : ℤ)
  have hdiv2w := Int.emod_add_mul_ediv w.2 (n : ℤ)
  have hdx' := abs_le.mp hdx
  have hdy' := abs_le.mp hdy
  have hq1 : z.1 / (n : ℤ) = w.1 / (n : ℤ) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (z.1 / (n : ℤ) + 1) * (n : ℤ) ≤ (w.1 / (n : ℤ)) * (n : ℤ) := by nlinarith
      have := hz.1
      nlinarith
    · have : (w.1 / (n : ℤ) + 1) * (n : ℤ) ≤ (z.1 / (n : ℤ)) * (n : ℤ) := by nlinarith
      have := hw.1
      nlinarith
  have hq2 : z.2 / (n : ℤ) = w.2 / (n : ℤ) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (z.2 / (n : ℤ) + 1) * (n : ℤ) ≤ (w.2 / (n : ℤ)) * (n : ℤ) := by nlinarith
      have := hz.2
      nlinarith
    · have : (w.2 / (n : ℤ) + 1) * (n : ℤ) ≤ (z.2 / (n : ℤ)) * (n : ℤ) := by nlinarith
      have := hw.2
      nlinarith
  simp [tileBase, hq1, hq2]

/-- If `z ∈ T` and `w ∉ T` with `|w - z|∞ ≤ 1`, then `z` is on the tile boundary `∂T`. -/
theorem tile_exit_isBdry {n Lx Ly : ℕ} (hn : max Lx Ly + 2 ≤ n)
    {z w : Site} (hz : inLiftedTile n Lx Ly z) (hw : ¬inLiftedTile n Lx Ly w)
    (hdx : |w.1 - z.1| ≤ 1) (hdy : |w.2 - z.2| ≤ 1) :
    isTileBdry (toTileSite (by omega) hz) := by
  have hn0 : (n : ℤ) ≠ 0 := by omega
  have hLx : (Lx : ℤ) + 2 ≤ n := by omega
  have hLy : (Ly : ℤ) + 2 ≤ n := by omega
  have hm1z := Int.emod_nonneg z.1 hn0
  have hm2z := Int.emod_nonneg z.2 hn0
  have hm1w := Int.emod_nonneg w.1 hn0
  have hm2w := Int.emod_nonneg w.2 hn0
  have hdiv1z := Int.emod_add_mul_ediv z.1 (n : ℤ)
  have hdiv2z := Int.emod_add_mul_ediv z.2 (n : ℤ)
  have hdiv1w := Int.emod_add_mul_ediv w.1 (n : ℤ)
  have hdiv2w := Int.emod_add_mul_ediv w.2 (n : ℤ)
  have hlt1w := Int.emod_lt_of_pos w.1 (by omega : (0 : ℤ) < n)
  have hlt2w := Int.emod_lt_of_pos w.2 (by omega : (0 : ℤ) < n)
  have hdx' := abs_le.mp hdx
  have hdy' := abs_le.mp hdy
  unfold isTileBdry toTileSite
  by_contra hnb
  push Not at hnb
  obtain ⟨h1, h2, h3, h4⟩ := hnb
  simp only at h1 h2 h3 h4
  have htn1 : ((z.1 % (n : ℤ)).toNat : ℤ) = z.1 % (n : ℤ) := Int.toNat_of_nonneg hm1z
  have htn2 : ((z.2 % (n : ℤ)).toNat : ℤ) = z.2 % (n : ℤ) := Int.toNat_of_nonneg hm2z
  have hz1 : 1 ≤ z.1 % (n : ℤ) ∧ z.1 % (n : ℤ) + 1 < Lx := by
    have := hz.1; omega
  have hz2 : 1 ≤ z.2 % (n : ℤ) ∧ z.2 % (n : ℤ) + 1 < Ly := by
    have := hz.2; omega
  have hw1 : w.1 % (n : ℤ) = z.1 % (n : ℤ) + (w.1 - z.1) := by
    calc w.1 % (n : ℤ)
        = ((z.1 % (n : ℤ) + (w.1 - z.1)) + (n : ℤ) * (z.1 / (n : ℤ))) % (n : ℤ) := by
          congr 1; linarith
      _ = (z.1 % (n : ℤ) + (w.1 - z.1)) % (n : ℤ) := Int.add_mul_emod_self_left _ _ _
      _ = z.1 % (n : ℤ) + (w.1 - z.1) := Int.emod_eq_of_lt (by omega) (by omega)
  have hw2 : w.2 % (n : ℤ) = z.2 % (n : ℤ) + (w.2 - z.2) := by
    calc w.2 % (n : ℤ)
        = ((z.2 % (n : ℤ) + (w.2 - z.2)) + (n : ℤ) * (z.2 / (n : ℤ))) % (n : ℤ) := by
          congr 1; linarith
      _ = (z.2 % (n : ℤ) + (w.2 - z.2)) % (n : ℤ) := Int.add_mul_emod_self_left _ _ _
      _ = z.2 % (n : ℤ) + (w.2 - z.2) := Int.emod_eq_of_lt (by omega) (by omega)
  exact hw ⟨by omega, by omega⟩

/-- **Tile Locality Theorem**: for `n ≥ max Lx Ly + 2`, if `(a₁, b₁) ≤_T (a₂, b₂)` in boundary
connectivity, then for every exterior configuration `(a_ext, b_ext)` disjoint from the embedded tile,
`torusCycle n` is monotone from `(a₁, b₁)` to `(a₂, b₂)`. -/
theorem torusCycle_mono_of_tileConn {n Lx Ly : ℕ} [NeZero n] (hn : max Lx Ly + 2 ≤ n)
    {a₁ a₂ : Finset (TileSite Lx Ly)} {b₁ b₂ : Finset (TileSwitch Lx Ly)}
    (hle : tileConnLe Lx Ly a₁ b₁ a₂ b₂)
    (a_ext b_ext : Finset (Torus n))
    (ha_disj : Disjoint (Finset.univ.image (embSite n (Lx := Lx) (Ly := Ly))) a_ext)
    (hb_disj : Disjoint (Finset.univ.image (embSwitch n (Lx := Lx) (Ly := Ly))) b_ext) :
    torusCycle n (a₁.image (embSite n) ∪ a_ext) (b₁.image (embSwitch n) ∪ b_ext) →
    torusCycle n (a₂.image (embSite n) ∪ a_ext) (b₂.image (embSwitch n) ∪ b_ext) := by
  classical
  have hn_pos : 0 < n := by omega
  let A₁ := a₁.image (embSite n) ∪ a_ext
  let B₁ := b₁.image (embSwitch n) ∪ b_ext
  let A₂ := a₂.image (embSite n) ∪ a_ext
  let B₂ := b₂.image (embSwitch n) ∪ b_ext
  have hinjV := embSite_inj (n := n) (Lx := Lx) (Ly := Ly) (by omega)
  have hinjQ := embSwitch_inj (n := n) (Lx := Lx) (Ly := Ly) (by omega)
  -- Helper: for z in a lifted tile, modN n z ∈ A_i ↔ toTileSite z ∈ a_i
  have hmem_tile_V : ∀ (a : Finset (TileSite Lx Ly)) (z : Site) (hz : inLiftedTile n Lx Ly z),
      Disjoint (Finset.univ.image (embSite n (Lx := Lx) (Ly := Ly))) a_ext →
      (modN n z ∈ a.image (embSite n) ∪ a_ext ↔ toTileSite hn_pos hz ∈ a) := by
    intro a z hz hdisj
    have hmod : modN n z = embSite n (toTileSite hn_pos hz) := by
      calc modN n z = modN n (tileBase n z + tileToSite (toTileSite hn_pos hz)) :=
            congrArg (modN n) (tileBase_add_local hn_pos hz).symm
        _ = embSite n (toTileSite hn_pos hz) := by rw [modN_add, modN_tileBase, zero_add, embSite]
    rw [hmod, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨v, hv, hveq⟩ | hext)
      · exact (hinjV hveq) ▸ hv
      · exfalso
        exact Finset.disjoint_left.mp hdisj
          (Finset.mem_image.mpr ⟨toTileSite hn_pos hz, Finset.mem_univ _, rfl⟩) hext
    · intro h; exact Or.inl ⟨_, h, rfl⟩
  -- Helper: for z NOT in a lifted tile, modN n z ∈ A_i ↔ modN n z ∈ a_ext
  have hmem_ext_V : ∀ (a : Finset (TileSite Lx Ly)) (z : Site),
      ¬inLiftedTile n Lx Ly z →
      (modN n z ∈ a.image (embSite n) ∪ a_ext ↔ modN n z ∈ a_ext) := by
    intro a z hz
    rw [Finset.mem_union, Finset.mem_image]
    constructor
    · rintro (⟨v, -, hveq⟩ | hext)
      · exfalso; apply hz
        rw [embSite, modN_eq_iff] at hveq
        obtain ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩ := hveq
        simp only [tileToSite] at hk1 hk2
        have hm1 : z.1 % (n : ℤ) = (v.1.val : ℤ) := by
          have : z.1 = (v.1.val : ℤ) + (n : ℤ) * k1 := by linarith
          rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
        have hm2 : z.2 % (n : ℤ) = (v.2.val : ℤ) := by
          have : z.2 = (v.2.val : ℤ) + (n : ℤ) * k2 := by linarith
          rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
        exact ⟨by omega, by omega⟩
      · exact hext
    · exact Or.inr
  -- Helper: an adjSw step with at least one endpoint outside all lifted tiles uses NO switch in Q_T
  have hadj_ext : ∀ {x y : Site}, (¬inLiftedTile n Lx Ly x ∨ ¬inLiftedTile n Lx Ly y) →
      adjSw (liftSw B₁) x y → adjSw (liftSw B₂) x y := by
    intro x y hout h
    rcases h with hnn | ⟨c, hsw, k, rfl, rfl⟩
    · exact Or.inl hnn
    · right
      refine ⟨c, ?_, k, rfl, rfl⟩
      -- If c were in Q_T (lifted), ALL 4 corners of c would be in inLiftedTile!
      have hc_not_Q : modN n c ∉ Finset.univ.image (embSwitch n (Lx := Lx) (Ly := Ly)) := by
        intro hcQ
        obtain ⟨q, -, hqeq⟩ := Finset.mem_image.mp hcQ
        rw [embSwitch, modN_eq_iff] at hqeq
        obtain ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩ := hqeq
        simp only [tileSwitchToSite] at hk1 hk2
        have hcorner_in : ∀ j : Fin 4, inLiftedTile n Lx Ly (corner c j) := by
          intro j
          have hcx : c.1 = (q.1.val : ℤ) + (n : ℤ) * k1 := by linarith
          have hcy : c.2 = (q.2.val : ℤ) + (n : ℤ) * k2 := by linarith
          fin_cases j <;> simp [corner, inLiftedTile]
          · constructor
            · rw [hcx, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; omega
            · rw [hcy, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; omega
          · constructor
            · have : c.1 + 1 = ((q.1.val : ℤ) + 1) + (n : ℤ) * k1 := by omega
              rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; omega
            · rw [hcy, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; omega
          · constructor
            · have : c.1 + 1 = ((q.1.val : ℤ) + 1) + (n : ℤ) * k1 := by omega
              rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; omega
            · have : c.2 + 1 = ((q.2.val : ℤ) + 1) + (n : ℤ) * k2 := by omega
              rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; omega
          · constructor
            · rw [hcx, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; omega
            · have : c.2 + 1 = ((q.2.val : ℤ) + 1) + (n : ℤ) * k2 := by omega
              rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; omega
        rcases hout with hx | hy
        · exact hx (hcorner_in k)
        · exact hy (hcorner_in (k + 2))
      simp only [liftSw, decide_eq_true_eq, B₁, B₂, Finset.mem_union] at hsw ⊢
      rcases hsw with h1 | h2
      · exfalso
        exact hc_not_Q (Finset.image_subset_image (Finset.subset_univ b₁) h1)
      · exact Or.inr h2
  -- Helper: an adjSw step with BOTH endpoints in the same lifted tile lifts to `tileAdj b₁`
  have hadj_tile : ∀ {x y : Site} (hx : inLiftedTile n Lx Ly x) (hy : inLiftedTile n Lx Ly y),
      adjSw (liftSw B₁) x y → tileAdj b₁ (toTileSite hn_pos hx) (toTileSite hn_pos hy) := by
    intro x y hx hy h
    have hbase := tile_step_same_base hn hx hy (adjSw_dx_dy h).1 (adjSw_dx_dy h).2
    have hx' := tileBase_add_local hn_pos hx
    have hy' := tileBase_add_local hn_pos hy
    rcases h with hnn | ⟨c, hsw, k, hck1, hck2⟩
    · left
      rw [← hx', ← hy', hbase] at hnn
      have := (neighbors_shift (t := tileBase n y)).mp hnn
      simpa using this
    · right
      -- Since both corner c k = x and corner c (k+2) = y are in the same tile copy with base `tileBase n x`,
      -- c - tileBase n x must be a tile switch in Fin (Lx - 1) × Fin (Ly - 1)!
      have hcx : c.1 = min x.1 y.1 := by
        subst hck1; subst hck2; fin_cases k <;> simp [corner] <;> omega
      have hcy : c.2 = min x.2 y.2 := by
        subst hck1; subst hck2; fin_cases k <;> simp [corner] <;> omega
      have hcx_max : c.1 + 1 = max x.1 y.1 := by
        subst hck1; subst hck2; fin_cases k <;> simp [corner] <;> omega
      have hcy_max : c.2 + 1 = max x.2 y.2 := by
        subst hck1; subst hck2; fin_cases k <;> simp [corner] <;> omega
      let ux := toTileSite hn_pos hx
      let uy := toTileSite hn_pos hy
      have hbx : x.1 = (tileBase n y).1 + (ux.1.val : ℤ) := by
        have := congrArg Prod.fst hx'; rw [hbase] at this; simpa [ux, tileToSite] using this.symm
      have hby : x.2 = (tileBase n y).2 + (ux.2.val : ℤ) := by
        have := congrArg Prod.snd hx'; rw [hbase] at this; simpa [ux, tileToSite] using this.symm
      have hbx2 : y.1 = (tileBase n y).1 + (uy.1.val : ℤ) := by
        have := congrArg Prod.fst hy'; simpa [uy, tileToSite] using this.symm
      have hby2 : y.2 = (tileBase n y).2 + (uy.2.val : ℤ) := by
        have := congrArg Prod.snd hy'; simpa [uy, tileToSite] using this.symm
      let qx : ℕ := min ux.1.val uy.1.val
      let qy : ℕ := min ux.2.val uy.2.val
      have hqx_lt : qx < Lx - 1 := by
        have : max ux.1.val uy.1.val < Lx := max_lt ux.1.isLt uy.1.isLt
        have : min ux.1.val uy.1.val + 1 = max ux.1.val uy.1.val := by omega
        omega
      have hqy_lt : qy < Ly - 1 := by
        have : max ux.2.val uy.2.val < Ly := max_lt ux.2.isLt uy.2.isLt
        have : min ux.2.val uy.2.val + 1 = max ux.2.val uy.2.val := by omega
        omega
      let q : TileSwitch Lx Ly := (⟨qx, hqx_lt⟩, ⟨qy, hqy_lt⟩)
      have hc_eq : c = tileBase n y + tileSwitchToSite q := by
        ext
        · simp only [tileSwitchToSite, q, qx, Prod.fst_add]; omega
        · simp only [tileSwitchToSite, q, qy, Prod.snd_add]; omega
      have hq_mem : q ∈ b₁ := by
        have hmodc : modN n c = embSwitch n q := by
          rw [hc_eq, modN_add, modN_tileBase, zero_add, embSwitch]
        simp only [liftSw, decide_eq_true_eq, B₁, hmodc, Finset.mem_union, Finset.mem_image] at hsw
        rcases hsw with ⟨q', hq', hqeq⟩ | hext
        · exact (hinjQ hqeq) ▸ hq'
        · exfalso
          exact Finset.disjoint_left.mp hb_disj
            (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩) hext
      refine ⟨q, hq_mem, k, ?_, ?_⟩
      · have h1 := congrArg (· - tileBase n y) hck1
        rw [hc_eq] at h1
        have hshift : corner (tileBase n y + tileSwitchToSite q) k - tileBase n y =
            corner (tileSwitchToSite q) k := by
          obtain ⟨bx, by_⟩ := tileBase n y; obtain ⟨sx, sy⟩ := tileSwitchToSite q
          fin_cases k <;> simp [corner, Prod.mk_add_mk, Prod.mk_sub_mk] <;> omega
        rw [hshift] at h1
        rw [h1]
        exact (eq_sub_of_add_eq' (hbase ▸ hx')).symm
      · have h2 := congrArg (· - tileBase n y) hck2
        rw [hc_eq] at h2
        have hshift : corner (tileBase n y + tileSwitchToSite q) (k + 2) - tileBase n y =
            corner (tileSwitchToSite q) (k + 2) := by
          obtain ⟨bx, by_⟩ := tileBase n y; obtain ⟨sx, sy⟩ := tileSwitchToSite q
          fin_cases k <;> simp [corner, Prod.mk_add_mk, Prod.mk_sub_mk] <;> omega
        rw [hshift] at h2
        rw [h2]
        exact (eq_sub_of_add_eq' hy').symm
  -- Helper: lift a `tileConn a₂ b₂ u v` path back to an `adjSw (liftSw B₂)`-open path at base `base`
  have hlift_tileConn : ∀ (base : Site), modN n base = 0 →
      ∀ {u v : TileSite Lx Ly}, tileConn a₂ b₂ u v →
      Relation.ReflTransGen (fun x y ↦ adjSw (liftSw B₂) x y ∧ liftCol A₂ y = true)
        (base + tileToSite u) (base + tileToSite v) := by
    rintro base hbase u v ⟨-, -, hp⟩
    refine Relation.ReflTransGen.lift (fun w : TileSite Lx Ly ↦ base + tileToSite w) ?_ u v hp
    intro x y ⟨hadj, hya⟩
    constructor
    · rcases hadj with hnn | ⟨q, hqb, k, hk1, hk2⟩
      · left; dsimp only; rw [add_comm base, add_comm base]; simpa using (neighbors_shift (t := -base)).mp hnn
      · right
        refine ⟨base + tileSwitchToSite q, ?_, k, ?_, ?_⟩
        · simp only [liftSw, decide_eq_true_eq, modN_add, hbase, zero_add, B₂, Finset.mem_union]
          exact Or.inl (Finset.mem_image.mpr ⟨q, hqb, rfl⟩)
        · dsimp only; rw [← hk1]; obtain ⟨bx, by_⟩ := base; obtain ⟨qx, qy⟩ := tileSwitchToSite q
          fin_cases k <;> simp [corner, Prod.mk_add_mk] <;> omega
        · dsimp only; rw [← hk2]; obtain ⟨bx, by_⟩ := base; obtain ⟨qx, qy⟩ := tileSwitchToSite q
          fin_cases k <;> simp [corner, Prod.mk_add_mk] <;> omega
    · simp only [liftCol, decide_eq_true_eq, modN_add, hbase, zero_add, A₂, Finset.mem_union]
      exact Or.inl (Finset.mem_image.mpr ⟨y, hya, rfl⟩)
  -- Main proof: given a cycle u → v for (A₁, B₁), first find a vertex w outside all lifted tiles!
  rintro ⟨u, v, huv, hne, hu, hpath⟩
  have hpath_shift : ∀ (d : Site), modN n d = 0 → ∀ {x y : Site},
      Relation.ReflTransGen (fun p q ↦ adjSw (liftSw B₁) p q ∧ liftCol A₁ q = true) x y →
      Relation.ReflTransGen (fun p q ↦ adjSw (liftSw B₁) p q ∧ liftCol A₁ q = true) (x + d) (y + d) := by
    intro d hd x y hxy
    refine Relation.ReflTransGen.lift (· + d) (fun p q hpq ↦ ?_) x y hxy
    refine ⟨?_, ?_⟩
    · have := (adjSw_shift (liftSw B₁) d p q).mp hpq.1
      convert this using 2
      rename_i z; simp [liftSw, modN_sub, hd]
    · simpa [liftCol, modN_add, hd] using hpq.2
  -- Show there exists a vertex w on `hpath` with `¬inLiftedTile n Lx Ly w`!
  have hex_out : ∃ w : Site, ¬inLiftedTile n Lx Ly w ∧
      Relation.ReflTransGen (fun p q ↦ adjSw (liftSw B₁) p q ∧ liftCol A₁ q = true) u w ∧
      Relation.ReflTransGen (fun p q ↦ adjSw (liftSw B₁) p q ∧ liftCol A₁ q = true) w v := by
    -- If every vertex on hpath were in inLiftedTile, then by induction all have the same tileBase!
    have hall : ∀ y, Relation.ReflTransGen (fun p q ↦ adjSw (liftSw B₁) p q ∧ liftCol A₁ q = true) u y →
        (∃ w, ¬inLiftedTile n Lx Ly w ∧
          Relation.ReflTransGen (fun p q ↦ adjSw (liftSw B₁) p q ∧ liftCol A₁ q = true) u w ∧
          Relation.ReflTransGen (fun p q ↦ adjSw (liftSw B₁) p q ∧ liftCol A₁ q = true) w y) ∨
        (inLiftedTile n Lx Ly u ∧ inLiftedTile n Lx Ly y ∧ tileBase n u = tileBase n y) := by
      intro y hy
      induction hy with
      | refl =>
        by_cases huT : inLiftedTile n Lx Ly u
        · exact Or.inr ⟨huT, huT, rfl⟩
        · exact Or.inl ⟨u, huT, .refl, .refl⟩
      | @tail p q hup hpq ih =>
        rcases ih with ⟨w, hw, huw, hwp⟩ | ⟨huT, hpT, hbase⟩
        · exact Or.inl ⟨w, hw, huw, hwp.tail hpq⟩
        · by_cases hqT : inLiftedTile n Lx Ly q
          · exact Or.inr ⟨huT, hqT, hbase.trans (tile_step_same_base hn hpT hqT
              (adjSw_dx_dy hpq.1).1 (adjSw_dx_dy hpq.1).2)⟩
          · exact Or.inl ⟨q, hqT, hup.tail hpq, .refl⟩
    rcases hall v hpath with hdone | ⟨huT, hvT, hbase⟩
    · exact hdone
    · exfalso
      -- Same tileBase AND same modN implies u = v!
      have hu' := tileBase_add_local hn_pos huT
      have hv' := tileBase_add_local hn_pos hvT
      have hmod_eq : toTileSite hn_pos huT = toTileSite hn_pos hvT := by
        apply hinjV
        have hmu : embSite n (toTileSite hn_pos huT) = modN n u := by
          calc embSite n (toTileSite hn_pos huT)
              = modN n (tileBase n u) + modN n (tileToSite (toTileSite hn_pos huT)) := by
                rw [modN_tileBase, zero_add, embSite]
            _ = modN n u := by rw [← modN_add, hu']
        have hmv : embSite n (toTileSite hn_pos hvT) = modN n v := by
          calc embSite n (toTileSite hn_pos hvT)
              = modN n (tileBase n v) + modN n (tileToSite (toTileSite hn_pos hvT)) := by
                rw [modN_tileBase, zero_add, embSite]
            _ = modN n v := by rw [← modN_add, hv']
        rw [hmu, hmv, huv]
      apply hne
      rw [← hu', ← hv', hbase, hmod_eq]
  obtain ⟨w, hw_out, huw, hwv⟩ := hex_out
  -- Concatenate hwv with translated huw to get a path from w to w + (v - u)!
  have hd0 : modN n (v - u) = 0 := by rw [modN_sub, huv, sub_self]
  have hw_col : liftCol A₁ w = true := by
    cases huw with
    | refl => exact hu
    | tail _ hs => exact hs.2
  have hloop : Relation.ReflTransGen (fun p q ↦ adjSw (liftSw B₁) p q ∧ liftCol A₁ q = true)
      w (w + (v - u)) := by
    have h2 := hpath_shift (v - u) hd0 huw
    have : u + (v - u) = v := add_sub_cancel u v
    rw [this] at h2
    exact hwv.trans h2
  -- Now prove by induction on any path starting at an exterior vertex `w`:
  -- either the current vertex `y` is exterior (and reachable from `w` in `(A₂, B₂)`),
  -- or `y` is in a lifted tile entered at some boundary vertex `b` reachable from `w` in `(A₂, B₂)`
  -- with `tileConn a₁ b₁ (toTileSite b) (toTileSite y)`.
  have htrans : ∀ y,
      Relation.ReflTransGen (fun p q ↦ adjSw (liftSw B₁) p q ∧ liftCol A₁ q = true) w y →
      (¬inLiftedTile n Lx Ly y ∧
        Relation.ReflTransGen (fun p q ↦ adjSw (liftSw B₂) p q ∧ liftCol A₂ q = true) w y) ∨
      (∃ (hy : inLiftedTile n Lx Ly y) (b : Site) (hb : inLiftedTile n Lx Ly b),
        tileBase n b = tileBase n y ∧
        isTileBdry (toTileSite hn_pos hb) ∧
        tileConn a₁ b₁ (toTileSite hn_pos hb) (toTileSite hn_pos hy) ∧
        ∃ p_ext : Site, ¬inLiftedTile n Lx Ly p_ext ∧
          adjSw (liftSw B₂) p_ext b ∧
          Relation.ReflTransGen (fun p q ↦ adjSw (liftSw B₂) p q ∧ liftCol A₂ q = true) w p_ext) := by
    intro y hy
    induction hy with
    | refl => exact Or.inl ⟨hw_out, .refl⟩
    | @tail p q hwp hpq ih =>
      rcases ih with ⟨hp_out, hreach_p⟩ | ⟨hp_in, b, hb_in, hbase_bp, hb_bdry, hconn_bp, p_ext, hpext_out, hpext_b, hreach_pext⟩
      · -- p is exterior
        by_cases hq_in : inLiftedTile n Lx Ly q
        · -- Entering a lifted tile at q! So q is on ∂T!
          have hq_bdry : isTileBdry (toTileSite hn_pos hq_in) :=
            tile_exit_isBdry hn hq_in hp_out (by rw [abs_sub_comm]; exact (adjSw_dx_dy hpq.1).1)
              (by rw [abs_sub_comm]; exact (adjSw_dx_dy hpq.1).2)
          have hq_mem : toTileSite hn_pos hq_in ∈ a₁ := by
            have := hpq.2
            simp only [liftCol, decide_eq_true_eq] at this
            exact (hmem_tile_V a₁ q hq_in ha_disj).mp this
          exact Or.inr ⟨hq_in, q, hq_in, rfl, hq_bdry, ⟨hq_mem, hq_mem, .refl⟩,
            p, hp_out, hadj_ext (Or.inl hp_out) hpq.1, hreach_p⟩
        · -- Staying exterior
          have hq_col2 : liftCol A₂ q = true := by
            have := hpq.2
            simp only [liftCol, decide_eq_true_eq] at this ⊢
            exact (hmem_ext_V a₂ q hq_in).mpr ((hmem_ext_V a₁ q hq_in).mp this)
          exact Or.inl ⟨hq_in, hreach_p.tail ⟨hadj_ext (Or.inl hp_out) hpq.1, hq_col2⟩⟩
      · -- p is inside a lifted tile
        by_cases hq_in : inLiftedTile n Lx Ly q
        · -- Staying in the SAME lifted tile!
          have hbase_pq := tile_step_same_base hn hp_in hq_in (adjSw_dx_dy hpq.1).1 (adjSw_dx_dy hpq.1).2
          have hq_mem : toTileSite hn_pos hq_in ∈ a₁ := by
            have := hpq.2
            simp only [liftCol, decide_eq_true_eq] at this
            exact (hmem_tile_V a₁ q hq_in ha_disj).mp this
          have hconn_bq : tileConn a₁ b₁ (toTileSite hn_pos hb_in) (toTileSite hn_pos hq_in) :=
            ⟨hconn_bp.1, hq_mem, hconn_bp.2.2.tail ⟨hadj_tile hp_in hq_in hpq.1, hq_mem⟩⟩
          exact Or.inr ⟨hq_in, b, hb_in, hbase_bp.trans hbase_pq, hb_bdry, hconn_bq,
            p_ext, hpext_out, hpext_b, hreach_pext⟩
        · -- Exiting the lifted tile from p (on ∂T!) to exterior q!
          have hp_bdry : isTileBdry (toTileSite hn_pos hp_in) :=
            tile_exit_isBdry hn hp_in hq_in (adjSw_dx_dy hpq.1).1 (adjSw_dx_dy hpq.1).2
          have hconn2 : tileConn a₂ b₂ (toTileSite hn_pos hb_in) (toTileSite hn_pos hp_in) :=
            hle _ _ hb_bdry hp_bdry hconn_bp
          have hb_col2 : liftCol A₂ b = true := by
            simp only [liftCol, decide_eq_true_eq]
            exact (hmem_tile_V a₂ b hb_in ha_disj).mpr hconn2.1
          have hbp_path : Relation.ReflTransGen (fun x y ↦ adjSw (liftSw B₂) x y ∧ liftCol A₂ y = true) b p := by
            have hl := hlift_tileConn (tileBase n p) (modN_tileBase n p) hconn2
            rwa [← hbase_bp, tileBase_add_local hn_pos hb_in, hbase_bp, tileBase_add_local hn_pos hp_in] at hl
          have hq_col2 : liftCol A₂ q = true := by
            have := hpq.2
            simp only [liftCol, decide_eq_true_eq] at this ⊢
            exact (hmem_ext_V a₂ q hq_in).mpr ((hmem_ext_V a₁ q hq_in).mp this)
          exact Or.inl ⟨hq_in,
            ((hreach_pext.tail ⟨hpext_b, hb_col2⟩).trans hbp_path).tail
              ⟨hadj_ext (Or.inr hq_in) hpq.1, hq_col2⟩⟩
  -- Since w + (v - u) has the same modN as w, it is ALSO exterior!
  have hw2_out : ¬inLiftedTile n Lx Ly (w + (v - u)) := by
    intro h
    apply hw_out
    have hd := modN_eq_iff n u v |>.mp huv
    obtain ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩ := hd
    have h1 : (w + (v - u)).1 % (n : ℤ) = w.1 % (n : ℤ) := by
      have : (w + (v - u)).1 = w.1 + (n : ℤ) * k1 := by simp; linarith
      rw [this, Int.add_mul_emod_self_left]
    have h2 : (w + (v - u)).2 % (n : ℤ) = w.2 % (n : ℤ) := by
      have : (w + (v - u)).2 = w.2 + (n : ℤ) * k2 := by simp; linarith
      rw [this, Int.add_mul_emod_self_left]
    exact ⟨h1 ▸ h.1, h2 ▸ h.2⟩
  rcases htrans (w + (v - u)) hloop with ⟨-, hreach2⟩ | ⟨hy_in, -⟩
  · have hw_col2 : liftCol A₂ w = true := by
      simp only [liftCol, decide_eq_true_eq] at hw_col ⊢
      exact (hmem_ext_V a₂ w hw_out).mpr ((hmem_ext_V a₁ w hw_out).mp hw_col)
    refine ⟨w, w + (v - u), by simp [modN_add, hd0], ?_, hw_col2, hreach2⟩
    intro heq
    have : v - u = 0 := by
      have := congrArg (· - w) heq
      simpa using this.symm
    exact hne (sub_eq_zero.mp this).symm
  · exact absurd hy_in hw2_out

end SquareSite.Upper.DiffSub
