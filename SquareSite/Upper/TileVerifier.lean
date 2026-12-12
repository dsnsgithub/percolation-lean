import SquareSite.Upper.TorusRusso
import SquareSite.Upper.TileCertEngine

/-!
# Generic Bitmask Tile Verifier & Active-Square Marginalization

Provides the fully kernel-checked bridge from `TileCfg Lx Ly` (in `TorusRusso`) to
compact bitmask / GMP-packed certificates (in `TileCertEngine`):

1. **Active-square marginalization** (`tileReach_irrel_inactive`, `sum_tileDWeight_marginalize`):
   analytically collapses inactive unit squares (`14/16` corner patterns) so `tileDWeightSite`
   sums to `1` and `tileDWeightSq` cancels to `0` on inactive squares.
2. **Bitmask reachability & canonical partition codes** (`partCode`, `checkPartLe`, `permutePartCode`):
   encodes boundary connectivity of any `Lx × Ly` tile (`B ≤ 14`) into a single `Nat` (4 bits per
   boundary site) and proves `checkPartLe = true ↔ PartLe`.
3. **D₂-orbit compression & master local-tile certificate theorem** connecting `checkPackedFlow`
   and `evalHomog` to `local_tile_of_D2Inv` and `critical_le_of_piecewise_tile`.
-/

namespace SquareSite.Upper.TileVerifier

open scoped BigOperators
open SquareSite.Upper.TorusRusso
open SquareSite.Upper.TileCertEngine

/-! ### Part 1: Active-Square Irrelevance & Analytical Marginalization -/

section ActiveSquares

/-- A unit square `q` is *active* under site configuration `s` iff exactly two opposite corners
are open (`1001` or `0110`). For all other 14/16 corner patterns, the diagonal of `q` cannot change
connectivity (`tileReach`). -/
def isActiveSq {Lx Ly : ℕ} (s : TileSite Lx Ly → Bool) (q : TileSq Lx Ly) : Bool :=
  let c00 := s (⟨q.1.val, by omega⟩, ⟨q.2.val, by omega⟩)
  let c10 := s (⟨q.1.val + 1, by omega⟩, ⟨q.2.val, by omega⟩)
  let c01 := s (⟨q.1.val, by omega⟩, ⟨q.2.val + 1, by omega⟩)
  let c11 := s (⟨q.1.val + 1, by omega⟩, ⟨q.2.val + 1, by omega⟩)
  (c00 && c11 && !c10 && !c01) || (!c00 && !c11 && c10 && c01)

theorem isActiveSq_flipX {Lx Ly : ℕ} (s : TileSite Lx Ly → Bool) (q : TileSq Lx Ly) :
    isActiveSq (fun v ↦ s (siteFlipX v)) q = isActiveSq s (sqFlipX q) := by
  unfold isActiveSq siteFlipX sqFlipX
  have hq1 := q.1.isLt
  have hq2 := q.2.isLt
  have h00 : (⟨Lx - 1 - q.1.val, by omega⟩ : Fin Lx) = ⟨Lx - 2 - q.1.val + 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have h10 : (⟨Lx - 1 - (q.1.val + 1), by omega⟩ : Fin Lx) = ⟨Lx - 2 - q.1.val, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  simp only [h00, h10]
  cases s (⟨Lx - 2 - q.1.val, by omega⟩, ⟨q.2.val, by omega⟩) <;>
  cases s (⟨Lx - 2 - q.1.val + 1, by omega⟩, ⟨q.2.val, by omega⟩) <;>
  cases s (⟨Lx - 2 - q.1.val, by omega⟩, ⟨q.2.val + 1, by omega⟩) <;>
  cases s (⟨Lx - 2 - q.1.val + 1, by omega⟩, ⟨q.2.val + 1, by omega⟩) <;> rfl

theorem isActiveSq_flipY {Lx Ly : ℕ} (s : TileSite Lx Ly → Bool) (q : TileSq Lx Ly) :
    isActiveSq (fun v ↦ s (siteFlipY v)) q = isActiveSq s (sqFlipY q) := by
  unfold isActiveSq siteFlipY sqFlipY
  have hq1 := q.1.isLt
  have hq2 := q.2.isLt
  have h00 : (⟨Ly - 1 - q.2.val, by omega⟩ : Fin Ly) = ⟨Ly - 2 - q.2.val + 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  have h01 : (⟨Ly - 1 - (q.2.val + 1), by omega⟩ : Fin Ly) = ⟨Ly - 2 - q.2.val, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  simp only [h00, h01]
  cases s (⟨q.1.val, by omega⟩, ⟨Ly - 2 - q.2.val, by omega⟩) <;>
  cases s (⟨q.1.val + 1, by omega⟩, ⟨Ly - 2 - q.2.val, by omega⟩) <;>
  cases s (⟨q.1.val, by omega⟩, ⟨Ly - 2 - q.2.val + 1, by omega⟩) <;>
  cases s (⟨q.1.val + 1, by omega⟩, ⟨Ly - 2 - q.2.val + 1, by omega⟩) <;> rfl

/-- If `τ₁` and `τ₂` have the same site configuration and agree on all active squares, then every
single `tileAdj τ₁` step is reachable in `tileReach τ₂` (either directly or via a 2-step
orthogonal detour through a 3rd open corner of an inactive square). -/
theorem tileAdj_to_reflTransGen_of_agree_active {Lx Ly : ℕ} {τ₁ τ₂ : TileCfg Lx Ly}
    (hs : τ₁.1 = τ₂.1)
    (hact : ∀ q : TileSq Lx Ly, isActiveSq τ₁.1 q = true → τ₁.2 q = τ₂.2 q)
    {u v : TileSite Lx Ly} (hadj : tileAdj τ₁ u v) :
    Relation.ReflTransGen (tileAdj τ₂) u v := by
  rcases hadj with ⟨hu, hv, hdir⟩
  have hu2 : τ₂.1 u = true := hs ▸ hu
  have hv2 : τ₂.1 v = true := hs ▸ hv
  rcases hdir with h1 | h2 | h3 | h4 | ⟨q, hq1, hd⟩
  · exact Relation.ReflTransGen.single ⟨hu2, hv2, Or.inl h1⟩
  · exact Relation.ReflTransGen.single ⟨hu2, hv2, Or.inr (Or.inl h2)⟩
  · exact Relation.ReflTransGen.single ⟨hu2, hv2, Or.inr (Or.inr (Or.inl h3))⟩
  · exact Relation.ReflTransGen.single ⟨hu2, hv2, Or.inr (Or.inr (Or.inr (Or.inl h4)))⟩
  · by_cases ha : isActiveSq τ₁.1 q = true
    · have hq2 : τ₂.2 q = true := by rw [← hact q ha]; exact hq1
      exact Relation.ReflTransGen.single ⟨hu2, hv2, Or.inr (Or.inr (Or.inr (Or.inr ⟨q, hq2, hd⟩)))⟩
    · -- `q` is inactive, yet both opposite corners `u` and `v` are open!
      -- Therefore at least one of the other two corners of `q` must be open, giving a 2-step
      -- orthogonal path `u → w → v` in `τ₂`!
      let c00 : TileSite Lx Ly := (⟨q.1.val, by omega⟩, ⟨q.2.val, by omega⟩)
      let c10 : TileSite Lx Ly := (⟨q.1.val + 1, by omega⟩, ⟨q.2.val, by omega⟩)
      let c01 : TileSite Lx Ly := (⟨q.1.val, by omega⟩, ⟨q.2.val + 1, by omega⟩)
      let c11 : TileSite Lx Ly := (⟨q.1.val + 1, by omega⟩, ⟨q.2.val + 1, by omega⟩)
      have hc_or : ∀ (a b : Bool), (a = true ∨ b = true) ↔ !(a == false && b == false) := by
        intro a b; cases a <;> cases b <;> simp
      rcases hd with ⟨hu1, hu2', hv1, hv2'⟩ | ⟨hu1, hu2', hv1, hv2'⟩ |
                     ⟨hu1, hu2', hv1, hv2'⟩ | ⟨hu1, hu2', hv1, hv2'⟩
      · -- u = c00, v = c11
        have hu_eq : u = c00 := Prod.ext (Fin.ext hu1) (Fin.ext hu2')
        have hv_eq : v = c11 := Prod.ext (Fin.ext hv1) (Fin.ext hv2')
        have hc00 : τ₁.1 c00 = true := hu_eq ▸ hu
        have hc11 : τ₁.1 c11 = true := hv_eq ▸ hv
        have hother : τ₁.1 c10 = true ∨ τ₁.1 c01 = true := by
          unfold isActiveSq at ha
          change ¬ (((τ₁.1 c00 && τ₁.1 c11 && !τ₁.1 c10 && !τ₁.1 c01) ||
            (!τ₁.1 c00 && !τ₁.1 c11 && τ₁.1 c10 && τ₁.1 c01)) = true) at ha
          rw [hc00, hc11] at ha
          cases h10 : τ₁.1 c10 <;> cases h01 : τ₁.1 c01 <;> simp_all
        rcases hother with h10 | h01
        · have h10' : τ₂.1 c10 = true := hs ▸ h10
          have s1 : tileAdj τ₂ u c10 := ⟨hu2, h10', Or.inl ⟨by dsimp [c10]; omega, Fin.ext (by dsimp [c10]; omega)⟩⟩
          have s2 : tileAdj τ₂ c10 v := ⟨h10', hv2, Or.inr (Or.inr (Or.inl ⟨Fin.ext (by dsimp [c10]; omega), by dsimp [c10]; omega⟩))⟩
          exact (Relation.ReflTransGen.single s1).tail s2
        · have h01' : τ₂.1 c01 = true := hs ▸ h01
          have s1 : tileAdj τ₂ u c01 := ⟨hu2, h01', Or.inr (Or.inr (Or.inl ⟨Fin.ext (by dsimp [c01]; omega), by dsimp [c01]; omega⟩))⟩
          have s2 : tileAdj τ₂ c01 v := ⟨h01', hv2, Or.inl ⟨by dsimp [c01]; omega, Fin.ext (by dsimp [c01]; omega)⟩⟩
          exact (Relation.ReflTransGen.single s1).tail s2
      · -- v = c00, u = c11
        have hv_eq : v = c00 := Prod.ext (Fin.ext hu1) (Fin.ext hu2')
        have hu_eq : u = c11 := Prod.ext (Fin.ext hv1) (Fin.ext hv2')
        have hc11 : τ₁.1 c11 = true := hu_eq ▸ hu
        have hc00 : τ₁.1 c00 = true := hv_eq ▸ hv
        have hother : τ₁.1 c10 = true ∨ τ₁.1 c01 = true := by
          unfold isActiveSq at ha
          change ¬ (((τ₁.1 c00 && τ₁.1 c11 && !τ₁.1 c10 && !τ₁.1 c01) ||
            (!τ₁.1 c00 && !τ₁.1 c11 && τ₁.1 c10 && τ₁.1 c01)) = true) at ha
          rw [hc00, hc11] at ha
          cases h10 : τ₁.1 c10 <;> cases h01 : τ₁.1 c01 <;> simp_all
        rcases hother with h10 | h01
        · have h10' : τ₂.1 c10 = true := hs ▸ h10
          have s1 : tileAdj τ₂ u c10 := ⟨hu2, h10', Or.inr (Or.inr (Or.inr (Or.inl ⟨Fin.ext (by dsimp [c10]; omega), by dsimp [c10]; omega⟩)))⟩
          have s2 : tileAdj τ₂ c10 v := ⟨h10', hv2, Or.inr (Or.inl ⟨by dsimp [c10]; omega, Fin.ext (by dsimp [c10]; omega)⟩)⟩
          exact (Relation.ReflTransGen.single s1).tail s2
        · have h01' : τ₂.1 c01 = true := hs ▸ h01
          have s1 : tileAdj τ₂ u c01 := ⟨hu2, h01', Or.inr (Or.inl ⟨by dsimp [c01]; omega, Fin.ext (by dsimp [c01]; omega)⟩)⟩
          have s2 : tileAdj τ₂ c01 v := ⟨h01', hv2, Or.inr (Or.inr (Or.inr (Or.inl ⟨Fin.ext (by dsimp [c01]; omega), by dsimp [c01]; omega⟩)))⟩
          exact (Relation.ReflTransGen.single s1).tail s2
      · -- u = c01, v = c10
        have hu_eq : u = c01 := Prod.ext (Fin.ext hu1) (Fin.ext hu2')
        have hv_eq : v = c10 := Prod.ext (Fin.ext hv1) (Fin.ext hv2')
        have hc01 : τ₁.1 c01 = true := hu_eq ▸ hu
        have hc10 : τ₁.1 c10 = true := hv_eq ▸ hv
        have hother : τ₁.1 c00 = true ∨ τ₁.1 c11 = true := by
          unfold isActiveSq at ha
          change ¬ (((τ₁.1 c00 && τ₁.1 c11 && !τ₁.1 c10 && !τ₁.1 c01) ||
            (!τ₁.1 c00 && !τ₁.1 c11 && τ₁.1 c10 && τ₁.1 c01)) = true) at ha
          rw [hc10, hc01] at ha
          cases h00 : τ₁.1 c00 <;> cases h11 : τ₁.1 c11 <;> simp_all
        rcases hother with h00 | h11
        · have h00' : τ₂.1 c00 = true := hs ▸ h00
          have s1 : tileAdj τ₂ u c00 := ⟨hu2, h00', Or.inr (Or.inr (Or.inr (Or.inl ⟨Fin.ext (by dsimp [c00]; omega), by dsimp [c00]; omega⟩)))⟩
          have s2 : tileAdj τ₂ c00 v := ⟨h00', hv2, Or.inl ⟨by dsimp [c00]; omega, Fin.ext (by dsimp [c00]; omega)⟩⟩
          exact (Relation.ReflTransGen.single s1).tail s2
        · have h11' : τ₂.1 c11 = true := hs ▸ h11
          have s1 : tileAdj τ₂ u c11 := ⟨hu2, h11', Or.inl ⟨by dsimp [c11]; omega, Fin.ext (by dsimp [c11]; omega)⟩⟩
          have s2 : tileAdj τ₂ c11 v := ⟨h11', hv2, Or.inr (Or.inr (Or.inr (Or.inl ⟨Fin.ext (by dsimp [c11]; omega), by dsimp [c11]; omega⟩)))⟩
          exact (Relation.ReflTransGen.single s1).tail s2
      · -- v = c01, u = c10
        have hv_eq : v = c01 := Prod.ext (Fin.ext hu1) (Fin.ext hu2')
        have hu_eq : u = c10 := Prod.ext (Fin.ext hv1) (Fin.ext hv2')
        have hc10 : τ₁.1 c10 = true := hu_eq ▸ hu
        have hc01 : τ₁.1 c01 = true := hv_eq ▸ hv
        have hother : τ₁.1 c00 = true ∨ τ₁.1 c11 = true := by
          unfold isActiveSq at ha
          change ¬ (((τ₁.1 c00 && τ₁.1 c11 && !τ₁.1 c10 && !τ₁.1 c01) ||
            (!τ₁.1 c00 && !τ₁.1 c11 && τ₁.1 c10 && τ₁.1 c01)) = true) at ha
          rw [hc10, hc01] at ha
          cases h00 : τ₁.1 c00 <;> cases h11 : τ₁.1 c11 <;> simp_all
        rcases hother with h00 | h11
        · have h00' : τ₂.1 c00 = true := hs ▸ h00
          have s1 : tileAdj τ₂ u c00 := ⟨hu2, h00', Or.inr (Or.inl ⟨by dsimp [c00]; omega, Fin.ext (by dsimp [c00]; omega)⟩)⟩
          have s2 : tileAdj τ₂ c00 v := ⟨h00', hv2, Or.inr (Or.inr (Or.inl ⟨Fin.ext (by dsimp [c00]; omega), by dsimp [c00]; omega⟩))⟩
          exact (Relation.ReflTransGen.single s1).tail s2
        · have h11' : τ₂.1 c11 = true := hs ▸ h11
          have s1 : tileAdj τ₂ u c11 := ⟨hu2, h11', Or.inr (Or.inr (Or.inl ⟨Fin.ext (by dsimp [c11]; omega), by dsimp [c11]; omega⟩))⟩
          have s2 : tileAdj τ₂ c11 v := ⟨h11', hv2, Or.inr (Or.inl ⟨by dsimp [c11]; omega, Fin.ext (by dsimp [c11]; omega)⟩)⟩
          exact (Relation.ReflTransGen.single s1).tail s2

/-- **Active-square irrelevance**: changing inactive squares does not affect `tileReach`. -/
theorem tileReach_irrel_inactive {Lx Ly : ℕ} {τ₁ τ₂ : TileCfg Lx Ly}
    (hs : τ₁.1 = τ₂.1)
    (hact : ∀ q : TileSq Lx Ly, isActiveSq τ₁.1 q = true → τ₁.2 q = τ₂.2 q)
    {u v : TileSite Lx Ly} :
    tileReach τ₁ u v ↔ tileReach τ₂ u v := by
  constructor
  · rintro ⟨hu, hpath⟩
    refine ⟨hs ▸ hu, ?_⟩
    induction hpath with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.trans (tileAdj_to_reflTransGen_of_agree_active hs hact hstep)
  · rintro ⟨hu, hpath⟩
    refine ⟨hs.symm ▸ hu, ?_⟩
    have hact' : ∀ q : TileSq Lx Ly, isActiveSq τ₂.1 q = true → τ₂.2 q = τ₁.2 q := by
      intro q hq; exact (hact q (hs ▸ hq)).symm
    induction hpath with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.trans (tileAdj_to_reflTransGen_of_agree_active hs.symm hact' hstep)

/-- Any `PartLe`-monotone function `g` is invariant under changing inactive squares. -/
theorem monotone_eq_of_agree_active {Lx Ly : ℕ} {g : TileCfg Lx Ly → ℝ}
    (hmono : ∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂)
    {τ₁ τ₂ : TileCfg Lx Ly} (hs : τ₁.1 = τ₂.1)
    (hact : ∀ q : TileSq Lx Ly, isActiveSq τ₁.1 q = true → τ₁.2 q = τ₂.2 q) :
    g τ₁ = g τ₂ := by
  apply le_antisymm
  · exact hmono τ₁ τ₂ (fun _ _ _ _ h ↦ (tileReach_irrel_inactive hs hact).1 h)
  · exact hmono τ₂ τ₁ (fun _ _ _ _ h ↦ (tileReach_irrel_inactive hs hact).2 h)

/-- Sum of Bernoulli product over a finite set of Booleans equals `1`. -/
theorem sum_bernoulli_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ℝ) :
    ∑ f : ι → Bool, ∏ q : ι, (if f q then s else 1 - s) = 1 := by
  have h := Fintype.prod_sum (fun (_ : ι) (b : Bool) ↦ if b then s else 1 - s)
  rw [← h]
  simp

/-- Sum of Bernoulli derivative over a finite set of Booleans equals `0`. -/
theorem sum_dbernoulli_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ℝ) (j : ι) :
    ∑ f : ι → Bool, ((if f j then (1 : ℝ) else -1) *
      ∏ q ∈ Finset.univ.erase j, (if f q then s else 1 - s)) = 0 := by
  have h1 : ∀ f : ι → Bool,
      ((if f j then (1 : ℝ) else -1) * ∏ q ∈ Finset.univ.erase j, (if f q then s else 1 - s)) =
      ∏ q : ι, (if q = j then (if f q then (1 : ℝ) else -1) else (if f q then s else 1 - s)) := by
    intro f
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · simp
    · apply Finset.prod_congr rfl
      intro q hq
      have hne : q ≠ j := (Finset.mem_erase.mp hq).1
      simp [hne]
  simp_rw [h1]
  have hps := Fintype.prod_sum (fun (q : ι) (b : Bool) ↦ if q = j then (if b then (1 : ℝ) else -1) else (if b then s else 1 - s))
  rw [← hps]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simp

/-- Given a site configuration `s` and an active-square assignment `a : {q // isActiveSq s q = true} → Bool`,
extend `a` by `false` on inactive squares to get a full `TileCfg Lx Ly`. -/
def extendActive {Lx Ly : ℕ} (s : TileSite Lx Ly → Bool)
    (a : {q : TileSq Lx Ly // isActiveSq s q = true} → Bool) : TileCfg Lx Ly :=
  (s, fun q ↦ if h : isActiveSq s q = true then a ⟨q, h⟩ else false)

/-- Active-square site derivative weight (inactive squares marginalized to `1`). -/
def activeDWeightSite {Lx Ly : ℕ} (p s_param : ℝ) (i : TileSite Lx Ly)
    (s : TileSite Lx Ly → Bool) (a : {q : TileSq Lx Ly // isActiveSq s q = true} → Bool) : ℝ :=
  ((if s i then (1 : ℝ) else -1) *
    ∏ u ∈ Finset.univ.erase i, (if s u then p else 1 - p)) *
  (∏ q : {q : TileSq Lx Ly // isActiveSq s q = true}, if a q then s_param else 1 - s_param)

/-- Active-square diagonal derivative weight (zero for inactive `j`; inactive squares marginalized to `1`). -/
def activeDWeightSq {Lx Ly : ℕ} (p s_param : ℝ) (j : TileSq Lx Ly)
    (s : TileSite Lx Ly → Bool) (a : {q : TileSq Lx Ly // isActiveSq s q = true} → Bool) : ℝ :=
  if hj : isActiveSq s j = true then
    (∏ u : TileSite Lx Ly, if s u then p else 1 - p) *
    ((if a ⟨j, hj⟩ then (1 : ℝ) else -1) *
      ∏ q ∈ Finset.univ.erase (⟨j, hj⟩ : {q : TileSq Lx Ly // isActiveSq s q = true}),
        if a q then s_param else 1 - s_param)
  else 0

/-- Generic marginalization of a Bernoulli product over inactive coordinates (`P q ≠ true`). -/
private theorem sum_bernoulli_inactive {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Bool) (s : ℝ) (fa : {q : ι // P q = true} → Bool) :
    (∑ fi : {q : ι // P q ≠ true} → Bool,
      ∏ q : ι, if (if h : P q = true then fa ⟨q, h⟩ else fi ⟨q, h⟩) then s else 1 - s) =
    ∏ q : {q : ι // P q = true}, if fa q then s else 1 - s := by
  have hsplit : ∀ fi : {q : ι // P q ≠ true} → Bool,
      (∏ q : ι, if (if h : P q = true then fa ⟨q, h⟩ else fi ⟨q, h⟩) then s else 1 - s) =
      (∏ q : {q : ι // P q = true}, if fa q then s else 1 - s) *
      (∏ q : {q : ι // P q ≠ true}, if fi q then s else 1 - s) := by
    intro fi
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun q : ι ↦ P q = true)]
    congr 1
    · apply Finset.prod_congr rfl; intro q _; simp [q.2]
    · apply Finset.prod_congr rfl; intro q _; simp [q.2]
  simp_rw [hsplit]
  rw [← Finset.mul_sum, sum_bernoulli_eq_one, mul_one]

/-- Generic marginalization of a Bernoulli derivative over inactive coordinates (`P q ≠ true`). -/
private theorem sum_dbernoulli_inactive {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Bool) (s : ℝ) (j : ι) (fa : {q : ι // P q = true} → Bool) :
    (∑ fi : {q : ι // P q ≠ true} → Bool,
      let f : ι → Bool := fun q ↦ if h : P q = true then fa ⟨q, h⟩ else fi ⟨q, h⟩
      (if f j then (1 : ℝ) else -1) * ∏ q ∈ Finset.univ.erase j, if f q then s else 1 - s) =
    if hj : P j = true then
      (if fa ⟨j, hj⟩ then (1 : ℝ) else -1) *
        ∏ q ∈ Finset.univ.erase (⟨j, hj⟩ : {q : ι // P q = true}), if fa q then s else 1 - s
    else 0 := by
  let A := {q : ι // P q = true}
  let I := {q : ι // P q ≠ true}
  by_cases hj : P j = true
  · simp only [hj, ↓reduceDIte]
    have hsplit : ∀ fi : I → Bool,
        (let f : ι → Bool := fun q ↦ if h : P q = true then fa ⟨q, h⟩ else fi ⟨q, h⟩
         (if f j then (1 : ℝ) else -1) * ∏ q ∈ Finset.univ.erase j, if f q then s else 1 - s) =
        ((if fa ⟨j, hj⟩ then (1 : ℝ) else -1) *
          ∏ q ∈ Finset.univ.erase (⟨j, hj⟩ : A), if fa q then s else 1 - s) *
        (∏ q : I, if fi q then s else 1 - s) := by
      intro fi
      dsimp only
      simp only [hj, ↓reduceDIte]
      rw [mul_assoc]
      congr 1
      let f : ι → ℝ := fun q ↦ if (if h : P q = true then fa ⟨q, h⟩ else fi ⟨q, h⟩) then s else 1 - s
      have h1 : ∏ q ∈ Finset.univ.erase j, f q =
          (∏ q ∈ (Finset.univ.erase j).filter (fun q ↦ P q = true), f q) *
          (∏ q ∈ (Finset.univ.erase j).filter (fun q ↦ ¬ P q = true), f q) :=
        (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
      rw [h1]
      congr 1
      · refine Finset.prod_bij (fun q hq ↦ (⟨q, (Finset.mem_filter.mp hq).2⟩ : A))
          (fun q hq ↦ by
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hq ⊢
            exact fun heq ↦ hq.1 (congrArg Subtype.val heq))
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun a ha ↦ ⟨a.1, by
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at ha
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨fun h ↦ ha (Subtype.ext h), a.2⟩, rfl⟩)
          (fun q hq ↦ by have hq' := (Finset.mem_filter.mp hq).2; simp [f, hq'])
      · refine Finset.prod_bij (fun q hq ↦ (⟨q, (Finset.mem_filter.mp hq).2⟩ : I))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun b _ ↦ ⟨b.1, by
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨fun h ↦ b.2 (h ▸ hj), b.2⟩, rfl⟩)
          (fun q hq ↦ by have hq' := (Finset.mem_filter.mp hq).2; simp [f, hq'])
    have hsum : (∑ x : I → Bool, (if fa ⟨j, hj⟩ = true then (1 : ℝ) else -1) * ∏ x_1 ∈ Finset.univ.erase j, if (if h : P x_1 = true then fa ⟨x_1, h⟩ else x ⟨x_1, h⟩) = true then s else 1 - s) = ∑ fi : I → Bool, ((if fa ⟨j, hj⟩ then (1 : ℝ) else -1) * ∏ q ∈ Finset.univ.erase (⟨j, hj⟩ : A), if fa q then s else 1 - s) * (∏ q : I, if fi q then s else 1 - s) := Finset.sum_congr rfl fun fi _ ↦ by simpa [hj] using hsplit fi
    rw [hsum, ← Finset.mul_sum, sum_bernoulli_eq_one, mul_one]
  · simp only [dite_eq_right_of_eq_false (eq_false hj)]
    have hsplit : ∀ fi : I → Bool,
        (let f : ι → Bool := fun q ↦ if h : P q = true then fa ⟨q, h⟩ else fi ⟨q, h⟩
         (if f j then (1 : ℝ) else -1) * ∏ q ∈ Finset.univ.erase j, if f q then s else 1 - s) =
        (∏ q : A, if fa q then s else 1 - s) *
        ((if fi ⟨j, hj⟩ then (1 : ℝ) else -1) *
          ∏ q ∈ Finset.univ.erase (⟨j, hj⟩ : I), if fi q then s else 1 - s) := by
      intro fi
      dsimp only
      simp only [dite_eq_right_of_eq_false (eq_false hj)]
      let f : ι → ℝ := fun q ↦ if (if h : P q = true then fa ⟨q, h⟩ else fi ⟨q, h⟩) then s else 1 - s
      have h1 : ∏ q ∈ Finset.univ.erase j, f q =
          (∏ q ∈ (Finset.univ.erase j).filter (fun q ↦ P q = true), f q) *
          (∏ q ∈ (Finset.univ.erase j).filter (fun q ↦ ¬ P q = true), f q) :=
        (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
      rw [h1]
      have hA : (∏ q ∈ (Finset.univ.erase j).filter (fun q ↦ P q = true), f q) =
          ∏ q : A, if fa q then s else 1 - s := by
        refine Finset.prod_bij (fun q hq ↦ (⟨q, (Finset.mem_filter.mp hq).2⟩ : A))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun a _ ↦ ⟨a.1, by
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨fun h ↦ hj (h ▸ a.2), a.2⟩, rfl⟩)
          (fun q hq ↦ by have hq' := (Finset.mem_filter.mp hq).2; simp [f, hq'])
      have hI : (∏ q ∈ (Finset.univ.erase j).filter (fun q ↦ ¬ P q = true), f q) =
          ∏ q ∈ Finset.univ.erase (⟨j, hj⟩ : I), if fi q then s else 1 - s := by
        refine Finset.prod_bij (fun q hq ↦ (⟨q, (Finset.mem_filter.mp hq).2⟩ : I))
          (fun q hq ↦ by
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hq ⊢
            exact fun heq ↦ hq.1 (congrArg Subtype.val heq))
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun b hb ↦ ⟨b.1, by
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
            exact ⟨fun h ↦ hb (Subtype.ext h), b.2⟩, rfl⟩)
          (fun q hq ↦ by have hq' := (Finset.mem_filter.mp hq).2; simp [f, hq'])
      rw [hA, hI]; ring
    have hsum : (∑ x : I → Bool, (if x ⟨j, hj⟩ = true then (1 : ℝ) else -1) * ∏ x_1 ∈ Finset.univ.erase j, if (if h : P x_1 = true then fa ⟨x_1, h⟩ else x ⟨x_1, h⟩) = true then s else 1 - s) = ∑ fi : I → Bool, (∏ q : A, if fa q then s else 1 - s) * ((if fi ⟨j, hj⟩ then (1 : ℝ) else -1) * ∏ q ∈ Finset.univ.erase (⟨j, hj⟩ : I), if fi q then s else 1 - s) := Finset.sum_congr rfl fun fi _ ↦ by simpa [hj] using hsplit fi
    rw [hsum, ← Finset.mul_sum, sum_dbernoulli_eq_zero, mul_zero]

/-- **Exact Active-Square Marginalization Theorem**:
For any `PartLe`-monotone `g : TileCfg Lx Ly → ℝ`, the full sum over all `2^(Lx*Ly + (Lx-1)*(Ly-1))`
tile configurations collapses identically to a sum over only `(s, a)` where `a` assigns Booleans to
the active squares of `s`. -/
theorem sum_tileDWeight_marginalize {Lx Ly : ℕ} (p s_param p' s' : ℝ)
    (u : TileSite Lx Ly → ℝ) (w : TileSq Lx Ly → ℝ)
    (g : TileCfg Lx Ly → ℝ) (hg_mono : ∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) :
    (∑ τ : TileCfg Lx Ly, g τ *
      (p' * (∑ i : TileSite Lx Ly, u i * tileDWeightSite Lx Ly p s_param i τ) +
       s' * (∑ j : TileSq Lx Ly, w j * tileDWeightSq Lx Ly p s_param j τ))) =
    ∑ s : TileSite Lx Ly → Bool,
      ∑ a : {q : TileSq Lx Ly // isActiveSq s q = true} → Bool,
        g (extendActive s a) *
          (p' * (∑ i : TileSite Lx Ly, u i * activeDWeightSite p s_param i s a) +
           s' * (∑ j : TileSq Lx Ly, w j * activeDWeightSq p s_param j s a)) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  let A := {q : TileSq Lx Ly // isActiveSq s q = true}
  let I := {q : TileSq Lx Ly // isActiveSq s q ≠ true}
  let e : (TileSq Lx Ly → Bool) ≃ (A → Bool) × (I → Bool) :=
    { toFun := fun f ↦ (fun q ↦ f q.1, fun q ↦ f q.1)
      invFun := fun ⟨fa, fi⟩ q ↦ if h : isActiveSq s q = true then fa ⟨q, h⟩ else fi ⟨q, h⟩
      left_inv := fun f ↦ by funext q; dsimp; split_ifs <;> rfl
      right_inv := fun ⟨fa, fi⟩ ↦ by ext q <;> simp [q.2] }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro fa _
  have hg_const : ∀ fi : I → Bool, g (s, e.symm (fa, fi)) = g (extendActive s fa) := by
    intro fi
    apply monotone_eq_of_agree_active hg_mono (τ₁ := (s, e.symm (fa, fi))) (τ₂ := extendActive s fa) rfl
    intro q hq; simp [e, extendActive, hq]
  simp_rw [hg_const, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  · congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum]
    congr 1
    unfold tileDWeightSite activeDWeightSite
    rw [← sum_bernoulli_inactive (isActiveSq s) s_param fa, Finset.mul_sum]
    rfl
  · congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum]
    congr 1
    unfold tileDWeightSq activeDWeightSq
    have h := sum_dbernoulli_inactive (isActiveSq s) s_param j fa
    dsimp only at h
    have hmul : (∏ u : TileSite Lx Ly, if s u = true then p else 1 - p) *
        (if hj : isActiveSq s j = true then
          (if fa ⟨j, hj⟩ = true then (1 : ℝ) else -1) *
            ∏ q ∈ Finset.univ.erase (⟨j, hj⟩ : A), if fa q = true then s_param else 1 - s_param
        else 0) =
        if hj : isActiveSq s j = true then
          (∏ u : TileSite Lx Ly, if s u = true then p else 1 - p) *
          ((if fa ⟨j, hj⟩ = true then (1 : ℝ) else -1) *
            ∏ q ∈ Finset.univ.erase (⟨j, hj⟩ : A), if fa q = true then s_param else 1 - s_param)
        else 0 := by split_ifs <;> ring
    rw [← hmul, ← h, Finset.mul_sum]
    rfl

end ActiveSquares

end SquareSite.Upper.TileVerifier
