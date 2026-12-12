import SquareSite.Upper.TileMaster
import SquareSite.Upper.TileCertEngine
import SquareSite.Upper.TileVerifier

/-!
# Certificate Bridge: BFS-Free Witness Soundness, `(n₁, a₁, a₀)` Factorization & Rounded Flow Domination

This module bridges the verified tile theory (`TorusRusso`, `TileVerifier`, `TileMaster`)
and the packed GMP arithmetic engine (`TileCertEngine`) with three key components:

1. **BFS-Free Component-Labeling & Spanning-Forest Witness (`orbitVal_eq_g_of_witness`)**:
   Certifies `g (cfgOfMasks Lx Ly sm qm) = orbitVal Lx Ly g C` without running BFS or
   evaluating `partCode` in Lean's kernel.
2. **Exact Active-Square Weight Factorization (`activeDWeightSite_eq_pow`, `activeDWeightSq_eq_pow`)**:
   Expresses `activeDWeightSite` and `activeDWeightSq` purely as monomials in `(p, 1-p, s, 1-s)`
   indexed by `(n₁, a₁, a₀)`.
3. **Rounded Packed-Flow Bernstein Domination (`bernstein_sum_nonpos_of_rounded_flow`)**:
   Connects `checkPackedFlow` (with integer-rounded 48-bit lanes) to `evalHomog` nonpositivity
   on `[0, 1]`.
-/

namespace SquareSite.Upper.TileCertBridge

open SquareSite.Upper.TorusRusso
open SquareSite.Upper.TileVerifier
open SquareSite.Upper.TilePartition
open SquareSite.Upper.TilePartitionSound
open SquareSite.Upper.TileMaster
open SquareSite.Upper.TileCertEngine

/-! ### Part 1: Balanced-Tree Verification Helper -/

/-- Balanced binary-tree universal check over `[lo, lo + 2^d)`.
Recursion depth is `d = log₂ N`, avoiding linear call-stack blowups in Lean's kernel. -/
def rangeAll (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => p lo
  | d + 1, lo => rangeAll p d lo && rangeAll p d (lo + (1 <<< d))

theorem rangeAll_true {p : ℕ → Bool} {d lo : ℕ}
    (h : rangeAll p d lo = true) {i : ℕ} (hlo : lo ≤ i) (hhi : i < lo + 2 ^ d) :
    p i = true := by
  induction d generalizing lo with
  | zero =>
    have : i = lo := by omega
    subst this; exact h
  | succ d ih =>
    simp only [rangeAll, Bool.and_eq_true, Nat.shiftLeft_eq, one_mul] at h
    by_cases hmid : i < lo + 2 ^ d
    · exact ih h.1 hlo hmid
    · apply ih h.2 (by omega)
      have : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      omega

/-! ### Part 2: BFS-Free Component-Labeling & Spanning-Forest Witness -/

section Witness

/-- Extract 4-bit component label of site `v` from packed label mask `L`. -/
def lblAt {Lx Ly : ℕ} (L : ℕ) (v : TileSite Lx Ly) : ℕ :=
  (L >>> (4 * siteIdx v)) % 16

/-- Extract 3-bit parent direction of site `v` from packed parent/depth mask `P`. -/
def dirAt {Lx Ly : ℕ} (P : ℕ) (v : TileSite Lx Ly) : ℕ :=
  (P >>> (8 * siteIdx v)) % 8

/-- Extract 5-bit spanning-forest depth of site `v` from packed parent/depth mask `P`. -/
def depAt {Lx Ly : ℕ} (P : ℕ) (v : TileSite Lx Ly) : ℕ :=
  (P >>> (8 * siteIdx v + 3)) % 32

/-- Given site `v` and direction `d ∈ 0..7` (0:E, 1:W, 2:N, 3:S, 4:NE, 5:NW, 6:SE, 7:SW),
check that the neighbor `u` is in bounds, both `v` and `u` are open in `sm`, and (for diagonal
directions) the corresponding square is open in `qm`. Returns `some u` if valid. -/
def checkParentEdge {Lx Ly : ℕ} (sm qm : ℕ) (v : TileSite Lx Ly) (d : ℕ) : Option (TileSite Lx Ly) :=
  let x := v.1.val
  let y := v.2.val
  if !sm.testBit (siteIdx v) then none
  else match d with
  | 0 =>
    if hx : x + 1 < Lx then
      let u : TileSite Lx Ly := (⟨x + 1, hx⟩, v.2)
      if sm.testBit (siteIdx u) then some u else none
    else none
  | 1 =>
    if hx : 0 < x then
      let u : TileSite Lx Ly := (⟨x - 1, by omega⟩, v.2)
      if sm.testBit (siteIdx u) then some u else none
    else none
  | 2 =>
    if hy : y + 1 < Ly then
      let u : TileSite Lx Ly := (v.1, ⟨y + 1, hy⟩)
      if sm.testBit (siteIdx u) then some u else none
    else none
  | 3 =>
    if hy : 0 < y then
      let u : TileSite Lx Ly := (v.1, ⟨y - 1, by omega⟩)
      if sm.testBit (siteIdx u) then some u else none
    else none
  | 4 =>
    if h : x + 1 < Lx ∧ y + 1 < Ly then
      let u : TileSite Lx Ly := (⟨x + 1, h.1⟩, ⟨y + 1, h.2⟩)
      let q : TileSq Lx Ly := (⟨x, by omega⟩, ⟨y, by omega⟩)
      if sm.testBit (siteIdx u) && qm.testBit (sqIdx q) then some u else none
    else none
  | 5 =>
    if h : 0 < x ∧ y + 1 < Ly then
      let u : TileSite Lx Ly := (⟨x - 1, by omega⟩, ⟨y + 1, h.2⟩)
      let q : TileSq Lx Ly := (⟨x - 1, by omega⟩, ⟨y, by omega⟩)
      if sm.testBit (siteIdx u) && qm.testBit (sqIdx q) then some u else none
    else none
  | 6 =>
    if h : x + 1 < Lx ∧ 0 < y then
      let u : TileSite Lx Ly := (⟨x + 1, h.1⟩, ⟨y - 1, by omega⟩)
      let q : TileSq Lx Ly := (⟨x, by omega⟩, ⟨y - 1, by omega⟩)
      if sm.testBit (siteIdx u) && qm.testBit (sqIdx q) then some u else none
    else none
  | 7 =>
    if h : 0 < x ∧ 0 < y then
      let u : TileSite Lx Ly := (⟨x - 1, by omega⟩, ⟨y - 1, by omega⟩)
      let q : TileSq Lx Ly := (⟨x - 1, by omega⟩, ⟨y - 1, by omega⟩)
      if sm.testBit (siteIdx u) && qm.testBit (sqIdx q) then some u else none
    else none
  | _ => none

theorem tileAdj_of_checkParentEdge {Lx Ly : ℕ} {sm qm : ℕ} {v u : TileSite Lx Ly} {d : ℕ}
    (h : checkParentEdge sm qm v d = some u) :
    tileAdj (cfgOfMasks Lx Ly sm qm) v u := by
  by_cases hv : sm.testBit (siteIdx v) = true
  · rcases d with _ | _ | _ | _ | _ | _ | _ | _ | d
    · unfold checkParentEdge at h
      simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      split_ifs at h with hx hu
      injection h with hEq; subst hEq
      exact ⟨hv, hu, Or.inl ⟨by dsimp; omega, rfl⟩⟩
    · unfold checkParentEdge at h
      simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      split_ifs at h with hx hu
      injection h with hEq; subst hEq
      exact ⟨hv, hu, Or.inr (Or.inl ⟨by dsimp; omega, rfl⟩)⟩
    · unfold checkParentEdge at h
      simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      split_ifs at h with hy hu
      injection h with hEq; subst hEq
      exact ⟨hv, hu, Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp; omega⟩))⟩
    · unfold checkParentEdge at h
      simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      split_ifs at h with hy hu
      injection h with hEq; subst hEq
      exact ⟨hv, hu, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp; omega⟩)))⟩
    · unfold checkParentEdge at h
      simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      split_ifs at h with hxy huq
      simp only [Bool.and_eq_true] at huq
      injection h with hEq; subst hEq
      refine ⟨hv, huq.1, Or.inr (Or.inr (Or.inr (Or.inr ⟨(⟨v.1.val, by omega⟩, ⟨v.2.val, by omega⟩), huq.2, ?_⟩)))⟩
      exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
    · unfold checkParentEdge at h
      simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      split_ifs at h with hxy huq
      simp only [Bool.and_eq_true] at huq
      injection h with hEq; subst hEq
      refine ⟨hv, huq.1, Or.inr (Or.inr (Or.inr (Or.inr ⟨(⟨v.1.val - 1, by omega⟩, ⟨v.2.val, by omega⟩), huq.2, ?_⟩)))⟩
      exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by dsimp; omega, rfl⟩))
    · unfold checkParentEdge at h
      simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      split_ifs at h with hxy huq
      simp only [Bool.and_eq_true] at huq
      injection h with hEq; subst hEq
      refine ⟨hv, huq.1, Or.inr (Or.inr (Or.inr (Or.inr ⟨(⟨v.1.val, by omega⟩, ⟨v.2.val - 1, by omega⟩), huq.2, ?_⟩)))⟩
      exact Or.inr (Or.inr (Or.inl ⟨rfl, by dsimp; omega, rfl, rfl⟩))
    · unfold checkParentEdge at h
      simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      split_ifs at h with hxy huq
      simp only [Bool.and_eq_true] at huq
      injection h with hEq; subst hEq
      refine ⟨hv, huq.1, Or.inr (Or.inr (Or.inr (Or.inr ⟨(⟨v.1.val - 1, by omega⟩, ⟨v.2.val - 1, by omega⟩), huq.2, ?_⟩)))⟩
      exact Or.inr (Or.inl ⟨rfl, rfl, by dsimp; omega, by dsimp; omega⟩)
    · unfold checkParentEdge at h
      simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      simp at h
  · have hvf : sm.testBit (siteIdx v) = false := Bool.eq_false_iff.mpr hv
    unfold checkParentEdge at h
    simp [hvf] at h

/-- Check that `L` is constant across all open cardinal and diagonal edges of `(sm, qm)`. -/
def checkLabelEdges (Lx Ly : ℕ) (sm qm L : ℕ) : Bool :=
  let cardOk := (allSites Lx Ly).all fun v ↦
    if !sm.testBit (siteIdx v) then true
    else
      let lv := lblAt L v
      let hOk :=
        if hx : v.1.val + 1 < Lx then
          let u : TileSite Lx Ly := (⟨v.1.val + 1, hx⟩, v.2)
          !sm.testBit (siteIdx u) || lblAt L u == lv
        else true
      let vOk :=
        if hy : v.2.val + 1 < Ly then
          let u : TileSite Lx Ly := (v.1, ⟨v.2.val + 1, hy⟩)
          !sm.testBit (siteIdx u) || lblAt L u == lv
        else true
      hOk && vOk
  let diagOk := (allSqs Lx Ly).all fun q ↦
    if !qm.testBit (sqIdx q) then true
    else
      let x := q.1.val
      let y := q.2.val
      let v00 : TileSite Lx Ly := (⟨x, by omega⟩, ⟨y, by omega⟩)
      let v11 : TileSite Lx Ly := (⟨x + 1, by omega⟩, ⟨y + 1, by omega⟩)
      let v10 : TileSite Lx Ly := (⟨x + 1, by omega⟩, ⟨y, by omega⟩)
      let v01 : TileSite Lx Ly := (⟨x, by omega⟩, ⟨y + 1, by omega⟩)
      let d1 := !(sm.testBit (siteIdx v00) && sm.testBit (siteIdx v11)) || lblAt L v00 == lblAt L v11
      let d2 := !(sm.testBit (siteIdx v10) && sm.testBit (siteIdx v01)) || lblAt L v10 == lblAt L v01
      d1 && d2
  cardOk && diagOk

theorem lblAt_eq_of_tileAdj {Lx Ly : ℕ} {sm qm L : ℕ}
    (hchk : checkLabelEdges Lx Ly sm qm L = true)
    {u v : TileSite Lx Ly} (hadj : tileAdj (cfgOfMasks Lx Ly sm qm) u v) :
    lblAt L u = lblAt L v := by
  unfold checkLabelEdges at hchk
  simp only [Bool.and_eq_true, List.all_eq_true] at hchk
  obtain ⟨hcard, hdiag⟩ := hchk
  have hu : sm.testBit (siteIdx u) = true := hadj.1
  have hv : sm.testBit (siteIdx v) = true := hadj.2.1
  rcases hadj.2.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨q, hq, hd⟩
  · have h := hcard u (mem_allSites u)
    simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    have hx' : u.1.val + 1 < Lx := by omega
    have h1 := h.1
    simp only [hx', ↓reduceDIte] at h1
    have hv_eq : (⟨u.1.val + 1, hx'⟩, u.2) = v := Prod.ext (Fin.ext (by dsimp; omega)) hy.symm
    rw [hv_eq, hv] at h1
    simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at h1
    exact h1.symm
  · have h := hcard v (mem_allSites v)
    simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    have hx' : v.1.val + 1 < Lx := by omega
    have h1 := h.1
    simp only [hx', ↓reduceDIte] at h1
    have hu_eq : (⟨v.1.val + 1, hx'⟩, v.2) = u := Prod.ext (Fin.ext (by dsimp; omega)) hy
    rw [hu_eq, hu] at h1
    simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at h1
    exact h1
  · have h := hcard u (mem_allSites u)
    simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    have hy' : u.2.val + 1 < Ly := by omega
    have h2 := h.2
    simp only [hy', ↓reduceDIte] at h2
    have hv_eq : (u.1, ⟨u.2.val + 1, hy'⟩) = v := Prod.ext hx.symm (Fin.ext (by dsimp; omega))
    rw [hv_eq, hv] at h2
    simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at h2
    exact h2.symm
  · have h := hcard v (mem_allSites v)
    simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    have hy' : v.2.val + 1 < Ly := by omega
    have h2 := h.2
    simp only [hy', ↓reduceDIte] at h2
    have hu_eq : (v.1, ⟨v.2.val + 1, hy'⟩) = u := Prod.ext hx (Fin.ext (by dsimp; omega))
    rw [hu_eq, hu] at h2
    simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at h2
    exact h2
  · have h := hdiag q (mem_allSqs q)
    have hqt : qm.testBit (sqIdx q) = true := hq
    simp only [hqt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
    rcases hd with ⟨a1, a2, b1, b2⟩ | ⟨a1, a2, b1, b2⟩ | ⟨a1, a2, b1, b2⟩ | ⟨a1, a2, b1, b2⟩
    · have hu_eq : (⟨q.1.val, by omega⟩, ⟨q.2.val, by omega⟩) = u :=
        Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      have hv_eq : (⟨q.1.val + 1, by omega⟩, ⟨q.2.val + 1, by omega⟩) = v :=
        Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      have h1 := h.1
      rw [hu_eq, hv_eq, hu, hv] at h1
      simp only [Bool.and_self, Bool.not_true, Bool.false_or, beq_iff_eq] at h1
      exact h1
    · have hv_eq : (⟨q.1.val, by omega⟩, ⟨q.2.val, by omega⟩) = v :=
        Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      have hu_eq : (⟨q.1.val + 1, by omega⟩, ⟨q.2.val + 1, by omega⟩) = u :=
        Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      have h1 := h.1
      rw [hv_eq, hu_eq, hv, hu] at h1
      simp only [Bool.and_self, Bool.not_true, Bool.false_or, beq_iff_eq] at h1
      exact h1.symm
    · have hv_eq : (⟨q.1.val + 1, by omega⟩, ⟨q.2.val, by omega⟩) = v :=
        Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      have hu_eq : (⟨q.1.val, by omega⟩, ⟨q.2.val + 1, by omega⟩) = u :=
        Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      have h2 := h.2
      rw [hv_eq, hu_eq, hv, hu] at h2
      simp only [Bool.and_self, Bool.not_true, Bool.false_or, beq_iff_eq] at h2
      exact h2.symm
    · have hu_eq : (⟨q.1.val + 1, by omega⟩, ⟨q.2.val, by omega⟩) = u :=
        Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      have hv_eq : (⟨q.1.val, by omega⟩, ⟨q.2.val + 1, by omega⟩) = v :=
        Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      have h2 := h.2
      rw [hu_eq, hv_eq, hu, hv] at h2
      simp only [Bool.and_self, Bool.not_true, Bool.false_or, beq_iff_eq] at h2
      exact h2

theorem lblAt_eq_of_tileReach {Lx Ly : ℕ} {sm qm L : ℕ}
    (hchk : checkLabelEdges Lx Ly sm qm L = true)
    {u v : TileSite Lx Ly} (hr : tileReach (cfgOfMasks Lx Ly sm qm) u v) :
    lblAt L u = lblAt L v := by
  obtain ⟨_, hpath⟩ := hr
  induction hpath with
  | refl => rfl
  | tail _ hadj ih => exact ih.trans (lblAt_eq_of_tileAdj hchk hadj)

/-- Helper: `tileReach` is symmetric. -/
theorem tileReach_symm {Lx Ly : ℕ} {τ : TileCfg Lx Ly} {u v : TileSite Lx Ly}
    (hr : tileReach τ u v) : tileReach τ v u := by
  obtain ⟨hu, hpath⟩ := hr
  induction hpath with
  | refl => exact ⟨hu, Relation.ReflTransGen.refl⟩
  | @tail b c _ hadj ih =>
    have hadj_symm : tileAdj τ c b := by
      refine ⟨hadj.2.1, hadj.1, ?_⟩
      rcases hadj.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨q, hq, hd⟩
      · exact Or.inr (Or.inl ⟨h1, h2.symm⟩)
      · exact Or.inl ⟨h1, h2.symm⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1.symm, h2⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨h1.symm, h2⟩))
      · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨q, hq, ?_⟩)))
        rcases hd with h | h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr (Or.inl h))
    exact ⟨hadj.2.1, Relation.ReflTransGen.head hadj_symm ih.2⟩

/-- Complete BFS-free witness check certifying `g (cfgOfMasks Lx Ly sm qm) = orbitVal Lx Ly g C`.
Checks:
1. `checkLabelEdges`: `L` is constant on every open edge of `(sm, qm)`.
2. Boundary consistency: for each `b < B`, `sm` open at `bdy[b]` iff `nibble C (π[b]) ≠ 0`,
   and `lblAt L (bdy[b]) = nibble C (π[b])` (with `1 ≤ lbl ≤ B` when open).
3. Spanning-forest check: for every site `v` with `1 ≤ lblAt L v ≤ B`, either `v` is the
   canonical root `bdy[π[lblAt L v - 1]]` (and `sm` is open at `v`), or `checkParentEdge`
   succeeds with neighbor `u` having `lblAt L u = lblAt L v` and `depAt P u < depAt P v`. -/
def checkWitness (Lx Ly : ℕ) (f : Fin 4) (sm qm C L P : ℕ) : Bool :=
  let bdy := bdyList Lx Ly
  let B := bdy.length
  let π := flipPerm Lx Ly f
  let bdyOk := (List.range B).all fun b ↦
    match bdy[b]?, π[b]? with
    | some v, some pb =>
      let c := nibble C pb
      if sm.testBit (siteIdx v) then
        (1 ≤ c && c ≤ B) && lblAt L v == c
      else
        c == 0 && lblAt L v == 0
    | _, _ => false
  let forestOk := (allSites Lx Ly).all fun v ↦
    let c := lblAt L v
    if c == 0 || B < c then true
    else
      match π[c - 1]? with
      | none => false
      | some rootIdx =>
        match bdy[rootIdx]? with
        | none => false
        | some rootV =>
          if v == rootV then sm.testBit (siteIdx v)
          else
            match checkParentEdge sm qm v (dirAt P v) with
            | none => false
            | some u => lblAt L u == c && depAt P u < depAt P v
  checkLabelEdges Lx Ly sm qm L && bdyOk && forestOk

/-- **BFS-Free Witness Soundness Theorem**:
If `checkWitness Lx Ly f sm qm C L P = true`, then `g (cfgOfMasks Lx Ly sm qm) = orbitVal Lx Ly g C`,
WITHOUT running BFS or computing `partCode`! -/
theorem orbitVal_eq_g_of_witness {Lx Ly : ℕ} (hB : (bdyList Lx Ly).length < 16)
    {g : TileCfg Lx Ly → ℝ}
    (hg_mono : ∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂)
    (hgX : ∀ τ, g (tileFlipX τ) = g τ) (hgY : ∀ τ, g (tileFlipY τ) = g τ)
    {sm : Fin (2 ^ (Lx * Ly))} {qm : Fin (2 ^ ((Lx - 1) * (Ly - 1)))}
    {f : Fin 4} {C L P : ℕ}
    (hchk : checkWitness Lx Ly f sm.val qm.val C L P = true) :
    g (cfgOfMasks Lx Ly sm.val qm.val) = orbitVal Lx Ly g C := by
  unfold checkWitness at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hchk
  obtain ⟨⟨hedges, hbdy⟩, hforest⟩ := hchk
  set bdy := bdyList Lx Ly
  set B := bdy.length
  set π := flipPerm Lx Ly f
  set τ := cfgOfMasks Lx Ly sm.val qm.val
  have hπ_len : π.length = B := flipPerm_length Lx Ly f
  -- Helper: π.getD k 0 = π[k] when k < B
  have hπ_getD : ∀ (k : ℕ) (hk : k < B), π.getD k 0 = π[k]'(by omega) := by
    intro k hk
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < π.length)]
  -- Helper: boundary site properties from hbdy
  have hbdy_prop : ∀ (b : ℕ) (hb : b < B),
      let v := bdy[b]'hb
      let pb := π.getD b 0
      let c := nibble C pb
      (sm.val.testBit (siteIdx v) = true → 1 ≤ c ∧ c ≤ B ∧ lblAt L v = c) ∧
      (sm.val.testBit (siteIdx v) = false → c = 0 ∧ lblAt L v = 0) := by
    intro b hb
    have h := hbdy b hb
    have hb1 : bdy[b]? = some (bdy[b]'hb) := List.getElem?_eq_getElem hb
    have hb2 : π[b]? = some (π[b]'(by omega)) := List.getElem?_eq_getElem (by omega)
    rw [hb1, hb2] at h
    dsimp only at h ⊢
    rw [hπ_getD b hb]
    constructor
    · intro hs
      simp only [hs, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      exact ⟨h.1.1, h.1.2, h.2⟩
    · intro hs
      simp only [hs, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
      exact h
  -- Helper: strong induction on depAt P v proves every site v with lblAt L v = c (1 ≤ c ≤ B)
  -- reaches the canonical root bdy[π.getD (c - 1) 0] in τ.
  have hreach_root : ∀ (k c : ℕ) (hc1 : 1 ≤ c) (hc2 : c ≤ B)
      (hroot : π.getD (c - 1) 0 < B) (v : TileSite Lx Ly),
      lblAt L v = c → depAt P v ≤ k →
      tileReach τ v (bdy[π.getD (c - 1) 0]'hroot) := by
    intro k
    induction k with
    | zero =>
      intro c hc1 hc2 hroot v hlv hdep
      have hf := hforest v (mem_allSites v)
      rw [hlv] at hf
      have hnc : (c == 0 || decide (B < c)) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
        exact ⟨by omega, by omega⟩
      rw [hnc] at hf
      simp only [Bool.false_eq_true, ↓reduceIte] at hf
      have hπ1 : π[c - 1]? = some (π.getD (c - 1) 0) := by
        rw [hπ_getD (c - 1) (by omega), List.getElem?_eq_getElem (by omega)]
      have hbd1 : bdy[π.getD (c - 1) 0]? = some (bdy[π.getD (c - 1) 0]'hroot) :=
        List.getElem?_eq_getElem hroot
      rw [hπ1] at hf; dsimp only at hf; rw [hbd1] at hf; dsimp only at hf
      by_cases hv : v = bdy[π.getD (c - 1) 0]'hroot
      · simp only [hv, beq_self_eq_true, ↓reduceIte] at hf
        rw [hv]; exact ⟨hf, Relation.ReflTransGen.refl⟩
      · have hvf : (v == bdy[π.getD (c - 1) 0]'hroot) = false := beq_false_of_ne hv
        rw [hvf] at hf
        simp only [Bool.false_eq_true, ↓reduceIte] at hf
        cases hpe : checkParentEdge sm.val qm.val v (dirAt P v) with
        | none => rw [hpe] at hf; simp at hf
        | some u =>
          rw [hpe] at hf
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
          omega
    | succ k ih =>
      intro c hc1 hc2 hroot v hlv hdep
      have hf := hforest v (mem_allSites v)
      rw [hlv] at hf
      have hnc : (c == 0 || decide (B < c)) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
        exact ⟨by omega, by omega⟩
      rw [hnc] at hf
      simp only [Bool.false_eq_true, ↓reduceIte] at hf
      have hπ1 : π[c - 1]? = some (π.getD (c - 1) 0) := by
        rw [hπ_getD (c - 1) (by omega), List.getElem?_eq_getElem (by omega)]
      have hbd1 : bdy[π.getD (c - 1) 0]? = some (bdy[π.getD (c - 1) 0]'hroot) :=
        List.getElem?_eq_getElem hroot
      rw [hπ1] at hf; dsimp only at hf; rw [hbd1] at hf; dsimp only at hf
      by_cases hv : v = bdy[π.getD (c - 1) 0]'hroot
      · simp only [hv, beq_self_eq_true, ↓reduceIte] at hf
        rw [hv]; exact ⟨hf, Relation.ReflTransGen.refl⟩
      · have hvf : (v == bdy[π.getD (c - 1) 0]'hroot) = false := beq_false_of_ne hv
        rw [hvf] at hf
        simp only [Bool.false_eq_true, ↓reduceIte] at hf
        cases hpe : checkParentEdge sm.val qm.val v (dirAt P v) with
        | none => rw [hpe] at hf; simp at hf
        | some u =>
          rw [hpe] at hf
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hf
          have hadj : tileAdj τ v u := tileAdj_of_checkParentEdge hpe
          have hru : tileReach τ u (bdy[π.getD (c - 1) 0]'hroot) :=
            ih c hc1 hc2 hroot u hf.1 (by omega)
          exact ⟨hadj.1, Relation.ReflTransGen.head hadj hru.2⟩
  -- Direction 1: CodeLeFlip Lx Ly f (partCode Lx Ly sm.val qm.val) C
  have hle1 : CodeLeFlip Lx Ly f (partCode Lx Ly sm.val qm.val) C := by
    refine ⟨?_, ?_⟩
    · intro b hb hnz
      have hπb : π.getD b 0 < B := (bdyList_flipPerm f b hb).1
      set j := π.getD b 0
      have hinv : π.getD j 0 = b := flipPerm_invol f b hb
      have hj_open : sm.val.testBit (siteIdx (bdy[j]'hπb)) = true := by
        by_contra hcl
        have hcl' : sm.val.testBit (siteIdx (bdy[j]'hπb)) = false := Bool.eq_false_iff.mpr hcl
        exact hnz ((nibble_partCode (Lx := Lx) (Ly := Ly) (sm := sm.val) (qm := qm.val) hB j hπb).1.mpr hcl')
      have hbp := (hbdy_prop j hπb).1 hj_open
      rw [hinv] at hbp
      omega
    · intro b₁ hb₁ b₂ hb₂ hnz hEq
      have hπb1 : π.getD b₁ 0 < B := (bdyList_flipPerm f b₁ hb₁).1
      have hπb2 : π.getD b₂ 0 < B := (bdyList_flipPerm f b₂ hb₂).1
      set j₁ := π.getD b₁ 0
      set j₂ := π.getD b₂ 0
      have hinv1 : π.getD j₁ 0 = b₁ := flipPerm_invol f b₁ hb₁
      have hinv2 : π.getD j₂ 0 = b₂ := flipPerm_invol f b₂ hb₂
      have hj1_open : sm.val.testBit (siteIdx (bdy[j₁]'hπb1)) = true := by
        by_contra hcl
        have hcl' : sm.val.testBit (siteIdx (bdy[j₁]'hπb1)) = false := Bool.eq_false_iff.mpr hcl
        exact hnz ((nibble_partCode (Lx := Lx) (Ly := Ly) (sm := sm.val) (qm := qm.val) hB j₁ hπb1).1.mpr hcl')
      have hj2_open : sm.val.testBit (siteIdx (bdy[j₂]'hπb2)) = true := by
        by_contra hcl
        have hcl' : sm.val.testBit (siteIdx (bdy[j₂]'hπb2)) = false := Bool.eq_false_iff.mpr hcl
        have h0 := (nibble_partCode (Lx := Lx) (Ly := Ly) (sm := sm.val) (qm := qm.val) hB j₂ hπb2).1.mpr hcl'
        exact hnz (hEq.trans h0)
      -- Both j₁ and j₂ have the same nonzero nibble c + 1 in partCode, so both reach bdy[c]
      obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero hnz
      have hr1 := (nibble_partCode (Lx := Lx) (Ly := Ly) (sm := sm.val) (qm := qm.val) hB j₁ hπb1).2 c hc
      have hr2 := (nibble_partCode (Lx := Lx) (Ly := Ly) (sm := sm.val) (qm := qm.val) hB j₂ hπb2).2 c (hEq.symm.trans hc)
      obtain ⟨hc_lt, hreach1, _⟩ := hr1
      obtain ⟨_, hreach2, _⟩ := hr2
      have hreach12 : tileReach τ (bdy[j₁]'hπb1) (bdy[j₂]'hπb2) :=
        ⟨hreach1.1, hreach1.2.trans (tileReach_symm hreach2).2⟩
      have hlbl := lblAt_eq_of_tileReach hedges hreach12
      have hp1 := (hbdy_prop j₁ hπb1).1 hj1_open
      have hp2 := (hbdy_prop j₂ hπb2).1 hj2_open
      rw [hinv1] at hp1
      rw [hinv2] at hp2
      exact ⟨by omega, hp1.2.2.symm.trans (hlbl.trans hp2.2.2)⟩
  -- Direction 2: CodeLeFlip Lx Ly f C (partCode Lx Ly sm.val qm.val)
  have hle2 : CodeLeFlip Lx Ly f C (partCode Lx Ly sm.val qm.val) := by
    refine ⟨?_, ?_⟩
    · intro b hb hnz
      have hb_open : sm.val.testBit (siteIdx (bdy[b]'hb)) = true := by
        by_contra hcl
        have hcl' : sm.val.testBit (siteIdx (bdy[b]'hb)) = false := Bool.eq_false_iff.mpr hcl
        exact hnz ((hbdy_prop b hb).2 hcl').1
      intro h0
      have hcl := (nibble_partCode (Lx := Lx) (Ly := Ly) (sm := sm.val) (qm := qm.val) hB b hb).1.mp h0
      change sm.val.testBit (siteIdx (bdy[b]'hb)) = false at hcl
      rw [hb_open] at hcl; exact Bool.noConfusion hcl
    · intro b₁ hb₁ b₂ hb₂ hnz hEq
      have hb1_open : sm.val.testBit (siteIdx (bdy[b₁]'hb₁)) = true := by
        by_contra hcl
        have hcl' : sm.val.testBit (siteIdx (bdy[b₁]'hb₁)) = false := Bool.eq_false_iff.mpr hcl
        exact hnz ((hbdy_prop b₁ hb₁).2 hcl').1
      have hb2_open : sm.val.testBit (siteIdx (bdy[b₂]'hb₂)) = true := by
        by_contra hcl
        have hcl' : sm.val.testBit (siteIdx (bdy[b₂]'hb₂)) = false := Bool.eq_false_iff.mpr hcl
        exact hnz (hEq.trans ((hbdy_prop b₂ hb₂).2 hcl').1)
      have hp1 := (hbdy_prop b₁ hb₁).1 hb1_open
      have hp2 := (hbdy_prop b₂ hb₂).1 hb2_open
      set c := nibble C (π.getD b₁ 0)
      have hroot_lt : π.getD (c - 1) 0 < B :=
        (bdyList_flipPerm (Lx := Lx) (Ly := Ly) f (c - 1) (by change c - 1 < B; omega)).1
      have hr1 : tileReach τ (bdy[b₁]'hb₁) (bdy[π.getD (c - 1) 0]'hroot_lt) :=
        hreach_root (depAt P (bdy[b₁]'hb₁)) c hp1.1 hp1.2.1 hroot_lt (bdy[b₁]'hb₁) hp1.2.2 le_rfl
      have hr2 : tileReach τ (bdy[b₂]'hb₂) (bdy[π.getD (c - 1) 0]'hroot_lt) :=
        hreach_root (depAt P (bdy[b₂]'hb₂)) c hp1.1 hp1.2.1 hroot_lt (bdy[b₂]'hb₂) (hp2.2.2.trans hEq.symm) le_rfl
      have hr12 : tileReach τ (bdy[b₁]'hb₁) (bdy[b₂]'hb₂) :=
        ⟨hr1.1, hr1.2.trans (tileReach_symm hr2).2⟩
      have hnz1 : nibble (partCode Lx Ly sm.val qm.val) b₁ ≠ 0 := by
        intro h0
        have hcl := (nibble_partCode (Lx := Lx) (Ly := Ly) (sm := sm.val) (qm := qm.val) hB b₁ hb₁).1.mp h0
        change sm.val.testBit (siteIdx (bdy[b₁]'hb₁)) = false at hcl
        rw [hb1_open] at hcl; exact Bool.noConfusion hcl
      have hnz2 : nibble (partCode Lx Ly sm.val qm.val) b₂ ≠ 0 := by
        intro h0
        have hcl := (nibble_partCode (Lx := Lx) (Ly := Ly) (sm := sm.val) (qm := qm.val) hB b₂ hb₂).1.mp h0
        change sm.val.testBit (siteIdx (bdy[b₂]'hb₂)) = false at hcl
        rw [hb2_open] at hcl; exact Bool.noConfusion hcl
      obtain ⟨c₁, hc₁⟩ := Nat.exists_eq_succ_of_ne_zero hnz1
      obtain ⟨c₂, hc₂⟩ := Nat.exists_eq_succ_of_ne_zero hnz2
      obtain ⟨hc1_lt, hreach1c, hmin1⟩ := (nibble_partCode (Lx := Lx) (Ly := Ly) (sm := sm.val) (qm := qm.val) hB b₁ hb₁).2 c₁ hc₁
      obtain ⟨hc2_lt, hreach2c, hmin2⟩ := (nibble_partCode (Lx := Lx) (Ly := Ly) (sm := sm.val) (qm := qm.val) hB b₂ hb₂).2 c₂ hc₂
      have hle_c : c₁ ≤ c₂ := hmin1 c₂ hc2_lt ⟨hr12.1, hr12.2.trans hreach2c.2⟩
      have hge_c : c₂ ≤ c₁ := hmin2 c₁ hc1_lt ⟨(tileReach_symm hr12).1, (tileReach_symm hr12).2.trans hreach1c.2⟩
      exact ⟨hnz1, by omega⟩
  -- Combine hle1 and hle2 exactly like orbitVal_eq_g!
  apply le_antisymm
  · exact le_csSup (by
      refine (Set.Finite.bddAbove ?_)
      refine (Set.finite_range (fun p : Fin (2 ^ (Lx * Ly)) × Fin (2 ^ ((Lx - 1) * (Ly - 1))) ↦
        g (cfgOfMasks Lx Ly p.1.val p.2.val))).subset ?_
      rintro x ⟨sm', qm', _, _, rfl⟩
      exact ⟨(sm', qm'), rfl⟩) ⟨sm, qm, f, hle1, rfl⟩
  · have hne : ({ x : ℝ | ∃ (sm' : Fin (2 ^ (Lx * Ly))) (qm' : Fin (2 ^ ((Lx - 1) * (Ly - 1)))) (f' : Fin 4),
        CodeLeFlip Lx Ly f' (partCode Lx Ly sm'.val qm'.val) C ∧
        x = g (cfgOfMasks Lx Ly sm'.val qm'.val) }).Nonempty :=
      ⟨g τ, sm, qm, f, hle1, rfl⟩
    apply csSup_le hne
    rintro x ⟨sm', qm', f', h', rfl⟩
    have hcomp : CodeLeFlip Lx Ly (d2Mul f' f) (partCode Lx Ly sm'.val qm'.val) (partCode Lx Ly sm.val qm.val) :=
      codeLeFlip_trans h' hle2
    have hpart : PartLe (d2TileFlip (d2Mul f' f) (cfgOfMasks Lx Ly sm'.val qm'.val)) τ :=
      partLe_of_codeLeFlip hB hcomp
    calc g (cfgOfMasks Lx Ly sm'.val qm'.val)
        = g (d2TileFlip (d2Mul f' f) (cfgOfMasks Lx Ly sm'.val qm'.val)) := (g_d2TileFlip hgX hgY _ _).symm
      _ ≤ g τ := hg_mono _ _ hpart

end Witness

/-! ### Part 3: `(n₁, a₁, a₀)` Basis-Polynomial Factorization -/

section Factorization

/-- Product of `if f u then a else b` over a finite type equals `a^n1 * b^n0`. -/
theorem prod_bool_eq_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → Bool) (a b : ℝ) :
    (∏ u : ι, if f u then a else b) =
    a ^ (Finset.univ.filter (fun u ↦ f u = true)).card *
    b ^ (Finset.univ.filter (fun u ↦ f u = false)).card := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun u ↦ f u = true)]
  congr 1
  · calc (∏ u ∈ Finset.univ.filter (fun u ↦ f u = true), if f u = true then a else b)
        = ∏ _u ∈ Finset.univ.filter (fun u ↦ f u = true), a :=
          Finset.prod_congr rfl fun u hu ↦ by simp [(Finset.mem_filter.mp hu).2]
      _ = a ^ (Finset.univ.filter (fun u ↦ f u = true)).card := Finset.prod_const _
  · have hfilt : Finset.univ.filter (fun u ↦ ¬ f u = true) = Finset.univ.filter (fun u ↦ f u = false) := by
      ext u; simp
    rw [hfilt]
    calc (∏ u ∈ Finset.univ.filter (fun u ↦ f u = false), if f u = true then a else b)
        = ∏ _u ∈ Finset.univ.filter (fun u ↦ f u = false), b :=
          Finset.prod_congr rfl fun u hu ↦ by simp [(Finset.mem_filter.mp hu).2]
      _ = b ^ (Finset.univ.filter (fun u ↦ f u = false)).card := Finset.prod_const _

/-- Product of `if f u then a else b` over `univ.erase i`. -/
theorem prod_bool_erase_eq_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → Bool) (i : ι) (a b : ℝ) :
    (∏ u ∈ Finset.univ.erase i, if f u then a else b) =
    if f i = true then
      a ^ ((Finset.univ.filter (fun u ↦ f u = true)).card - 1) *
      b ^ (Finset.univ.filter (fun u ↦ f u = false)).card
    else
      a ^ (Finset.univ.filter (fun u ↦ f u = true)).card *
      b ^ ((Finset.univ.filter (fun u ↦ f u = false)).card - 1) := by
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase i) (fun u ↦ f u = true)]
  have hnot : (Finset.univ.erase i).filter (fun u ↦ ¬ f u = true) =
      (Finset.univ.erase i).filter (fun u ↦ f u = false) := by
    ext u; simp
  rw [hnot]
  have hp1 : (∏ u ∈ (Finset.univ.erase i).filter (fun u ↦ f u = true), if f u = true then a else b) =
      a ^ ((Finset.univ.erase i).filter (fun u ↦ f u = true)).card := by
    calc (∏ u ∈ (Finset.univ.erase i).filter (fun u ↦ f u = true), if f u = true then a else b)
        = ∏ _u ∈ (Finset.univ.erase i).filter (fun u ↦ f u = true), a :=
          Finset.prod_congr rfl fun u hu ↦ by simp [(Finset.mem_filter.mp hu).2]
      _ = _ := Finset.prod_const _
  have hp0 : (∏ u ∈ (Finset.univ.erase i).filter (fun u ↦ f u = false), if f u = true then a else b) =
      b ^ ((Finset.univ.erase i).filter (fun u ↦ f u = false)).card := by
    calc (∏ u ∈ (Finset.univ.erase i).filter (fun u ↦ f u = false), if f u = true then a else b)
        = ∏ _u ∈ (Finset.univ.erase i).filter (fun u ↦ f u = false), b :=
          Finset.prod_congr rfl fun u hu ↦ by simp [(Finset.mem_filter.mp hu).2]
      _ = _ := Finset.prod_const _
  rw [hp1, hp0]
  have hf1 : (Finset.univ.erase i).filter (fun u ↦ f u = true) =
      (Finset.univ.filter (fun u ↦ f u = true)).erase i := by
    ext u; simp [and_comm]
  have hf0 : (Finset.univ.erase i).filter (fun u ↦ f u = false) =
      (Finset.univ.filter (fun u ↦ f u = false)).erase i := by
    ext u; simp [and_comm]
  rw [hf1, hf0]
  cases hfi : f i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hni : i ∉ Finset.univ.filter (fun u ↦ f u = true) := by simp [hfi]
    have hmi : i ∈ Finset.univ.filter (fun u ↦ f u = false) := by simp [hfi]
    rw [Finset.erase_eq_of_notMem hni, Finset.card_erase_of_mem hmi]
  · simp only [↓reduceIte]
    have hmi : i ∈ Finset.univ.filter (fun u ↦ f u = true) := by simp [hfi]
    have hni : i ∉ Finset.univ.filter (fun u ↦ f u = false) := by simp [hfi]
    rw [Finset.card_erase_of_mem hmi, Finset.erase_eq_of_notMem hni]

/-- Exact monomial form of `activeDWeightSite` in terms of `(n1, n0, a1, a0)`. -/
theorem activeDWeightSite_eq_pow {Lx Ly : ℕ} (p s_param : ℝ) (i : TileSite Lx Ly)
    (s : TileSite Lx Ly → Bool) (a : {q : TileSq Lx Ly // isActiveSq s q = true} → Bool) :
    activeDWeightSite p s_param i s a =
    let n1 := (Finset.univ.filter (fun u ↦ s u = true)).card
    let n0 := (Finset.univ.filter (fun u ↦ s u = false)).card
    let a1 := (Finset.univ.filter (fun q ↦ a q = true)).card
    let a0 := (Finset.univ.filter (fun q ↦ a q = false)).card
    if s i = true then
      (p ^ (n1 - 1) * (1 - p) ^ n0) * (s_param ^ a1 * (1 - s_param) ^ a0)
    else
      -((p ^ n1 * (1 - p) ^ (n0 - 1)) * (s_param ^ a1 * (1 - s_param) ^ a0)) := by
  unfold activeDWeightSite
  rw [prod_bool_erase_eq_pow s i p (1 - p), prod_bool_eq_pow a s_param (1 - s_param)]
  cases s i <;> simp

/-- Exact monomial form of `activeDWeightSq` in terms of `(n1, n0, a1, a0)`. -/
theorem activeDWeightSq_eq_pow {Lx Ly : ℕ} (p s_param : ℝ) (j : TileSq Lx Ly)
    (s : TileSite Lx Ly → Bool) (a : {q : TileSq Lx Ly // isActiveSq s q = true} → Bool) :
    activeDWeightSq p s_param j s a =
    let n1 := (Finset.univ.filter (fun u ↦ s u = true)).card
    let n0 := (Finset.univ.filter (fun u ↦ s u = false)).card
    let a1 := (Finset.univ.filter (fun q ↦ a q = true)).card
    let a0 := (Finset.univ.filter (fun q ↦ a q = false)).card
    if hj : isActiveSq s j = true then
      if a ⟨j, hj⟩ = true then
        (p ^ n1 * (1 - p) ^ n0) * (s_param ^ (a1 - 1) * (1 - s_param) ^ a0)
      else
        -((p ^ n1 * (1 - p) ^ n0) * (s_param ^ a1 * (1 - s_param) ^ (a0 - 1)))
    else 0 := by
  unfold activeDWeightSq
  dsimp only
  by_cases hj : isActiveSq s j = true
  · simp [hj]
    rw [prod_bool_eq_pow s p (1 - p), prod_bool_erase_eq_pow a ⟨j, hj⟩ s_param (1 - s_param)]
    cases a ⟨j, hj⟩ <;> simp
  · simp [hj]

end Factorization

/-! ### Part 4: Rounded Packed-Flow Bernstein Domination -/

section RoundedFlow

/-- **Rounded Packed-Flow Bernstein Domination Theorem**:
Given:
- `M` orbits with `f : Fin M → ℝ`, `0 ≤ f v`,
- exact integer Bernstein coefficient lists `Δ : Fin M → List ℤ` (each of length `L`),
- a positive rounding scale `R : ℕ` (`0 < R`),
- packed `ℕ` arrays `dPlus dMinus : List ℕ` and flow edges `edges : List (ℕ × ℕ × ℕ)` passing
  `checkPackedFlow d M W G L dPlus dMinus edges = true`,
- monotonicity of `f` on every edge `(u, v, _) ∈ edges`,
- and mode-by-mode rounding soundness:
  `Δ v [m] ≤ ((lane (W+G) m (dPlus[v]) : ℤ) - (lane (W+G) m (dMinus[v]) : ℤ)) * R`,
then for every `x ∈ [0, 1]`, `∑ v : Fin M, f v * evalHomog (Δ v) x ≤ 0`. -/
theorem bernstein_sum_nonpos_of_rounded_flow {d M W G L R : ℕ}
    (dPlus dMinus : List ℕ) (edges : List (ℕ × ℕ × ℕ))
    (hchk : checkPackedFlow d M W G L dPlus dMinus edges = true)
    (f : Fin M → ℝ) (hf0 : ∀ v, 0 ≤ f v)
    (hf_edge : ∀ e ∈ edges, (hu : e.1 < M) → (hv : e.2.1 < M) → f ⟨e.1, hu⟩ ≤ f ⟨e.2.1, hv⟩)
    (Δ : Fin M → List ℤ) (hΔ_len : ∀ v, (Δ v).length = L)
    (hround : ∀ (v : Fin M) (m : Fin L),
      (Δ v).getD m.val 0 ≤
        (((lane (W + G) m.val (dPlus.getD v.val 0) : ℤ) -
          (lane (W + G) m.val (dMinus.getD v.val 0) : ℤ)) * (R : ℤ)))
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∑ v : Fin M, f v * evalHomog (Δ v) x ≤ 0 := by
  obtain ⟨_, _, hEdgeBounds, hbal⟩ := flow_balance_of_checkPackedFlow hchk
  -- For each Bernstein mode m : Fin L, prove ∑ v, f v * (Δ v).getD m 0 ≤ 0
  have hmode : ∀ m : Fin L, ∑ v : Fin M, f v * ((Δ v).getD m.val 0 : ℝ) ≤ 0 := by
    intro m
    have h1 : ∑ v : Fin M, f v * ((Δ v).getD m.val 0 : ℝ) ≤
        (R : ℝ) * ∑ v : Fin M, f v *
          ((lane (W + G) m.val (dPlus.getD v.val 0) : ℝ) -
           (lane (W + G) m.val (dMinus.getD v.val 0) : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro v _
      have hr : ((Δ v).getD m.val 0 : ℝ) ≤
          ((lane (W + G) m.val (dPlus.getD v.val 0) : ℝ) -
           (lane (W + G) m.val (dMinus.getD v.val 0) : ℝ)) * (R : ℝ) := by
        exact_mod_cast hround v m
      have hmul := mul_le_mul_of_nonneg_left hr (hf0 v)
      linarith
    have h2 : ∑ v : Fin M, f v *
        ((lane (W + G) m.val (dPlus.getD v.val 0) : ℝ) -
         (lane (W + G) m.val (dMinus.getD v.val 0) : ℝ)) ≤ 0 := by
      have hbal_m : ∀ v : Fin M,
          (lane (W + G) m.val (dPlus.getD v.val 0) : ℝ) -
          (lane (W + G) m.val (dMinus.getD v.val 0) : ℝ) =
          ((edges.filter (fun e ↦ e.1 == v.val)).map (fun e ↦ (lane (W + G) m.val e.2.2 : ℝ))).sum -
          ((edges.filter (fun e ↦ e.2.1 == v.val)).map (fun e ↦ (lane (W + G) m.val e.2.2 : ℝ))).sum :=
        fun v ↦ hbal m.val m.isLt v.val v.isLt
      simp_rw [hbal_m]
      have hswap : ∀ (es : List (ℕ × ℕ × ℕ)),
          (∀ e ∈ es, e.1 < M ∧ e.2.1 < M) →
          (∀ e ∈ es, (hu : e.1 < M) → (hv : e.2.1 < M) → f ⟨e.1, hu⟩ ≤ f ⟨e.2.1, hv⟩) →
          ∑ v : Fin M, f v *
            (((es.filter (fun e ↦ e.1 == v.val)).map (fun e ↦ (lane (W + G) m.val e.2.2 : ℝ))).sum -
             ((es.filter (fun e ↦ e.2.1 == v.val)).map (fun e ↦ (lane (W + G) m.val e.2.2 : ℝ))).sum) ≤ 0 := by
        intro es
        induction es with
        | nil => intro _ _; simp
        | cons e es ih =>
          intro hbd hedge
          have he_bd := hbd e (List.mem_cons_self ..)
          have hterm : ∑ v : Fin M, f v *
              ((((e :: es).filter (fun e' ↦ e'.1 == v.val)).map (fun e' ↦ (lane (W + G) m.val e'.2.2 : ℝ))).sum -
               (((e :: es).filter (fun e' ↦ e'.2.1 == v.val)).map (fun e' ↦ (lane (W + G) m.val e'.2.2 : ℝ))).sum) =
              (f ⟨e.1, he_bd.1⟩ - f ⟨e.2.1, he_bd.2⟩) * (lane (W + G) m.val e.2.2 : ℝ) +
              ∑ v : Fin M, f v *
                (((es.filter (fun e' ↦ e'.1 == v.val)).map (fun e' ↦ (lane (W + G) m.val e'.2.2 : ℝ))).sum -
                 ((es.filter (fun e' ↦ e'.2.1 == v.val)).map (fun e' ↦ (lane (W + G) m.val e'.2.2 : ℝ))).sum) := by
            have h1 : ∀ v : Fin M,
                f v * ((((e :: es).filter (fun e' ↦ e'.1 == v.val)).map (fun e' ↦ (lane (W + G) m.val e'.2.2 : ℝ))).sum -
                       (((e :: es).filter (fun e' ↦ e'.2.1 == v.val)).map (fun e' ↦ (lane (W + G) m.val e'.2.2 : ℝ))).sum) =
                (if e.1 = v.val then f v * (lane (W + G) m.val e.2.2 : ℝ) else 0) -
                (if e.2.1 = v.val then f v * (lane (W + G) m.val e.2.2 : ℝ) else 0) +
                f v * (((es.filter (fun e' ↦ e'.1 == v.val)).map (fun e' ↦ (lane (W + G) m.val e'.2.2 : ℝ))).sum -
                       ((es.filter (fun e' ↦ e'.2.1 == v.val)).map (fun e' ↦ (lane (W + G) m.val e'.2.2 : ℝ))).sum) := by
              intro v
              simp only [List.filter_cons]
              by_cases h1 : e.1 = v.val <;> by_cases h2 : e.2.1 = v.val <;>
                simp [h1, h2] <;> ring
            simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
            congr 1
            have hs1 : (∑ v : Fin M, if e.1 = v.val then f v * (lane (W + G) m.val e.2.2 : ℝ) else 0) =
                f ⟨e.1, he_bd.1⟩ * (lane (W + G) m.val e.2.2 : ℝ) := by
              rw [Finset.sum_eq_single ⟨e.1, he_bd.1⟩]
              · simp
              · intro v _ hne; simp [show e.1 ≠ v.val from fun h ↦ hne (Fin.ext h.symm)]
              · intro h; exact absurd (Finset.mem_univ _) h
            have hs2 : (∑ v : Fin M, if e.2.1 = v.val then f v * (lane (W + G) m.val e.2.2 : ℝ) else 0) =
                f ⟨e.2.1, he_bd.2⟩ * (lane (W + G) m.val e.2.2 : ℝ) := by
              rw [Finset.sum_eq_single ⟨e.2.1, he_bd.2⟩]
              · simp
              · intro v _ hne; simp [show e.2.1 ≠ v.val from fun h ↦ hne (Fin.ext h.symm)]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hs1, hs2]; ring
          rw [hterm]
          have hle_e : (f ⟨e.1, he_bd.1⟩ - f ⟨e.2.1, he_bd.2⟩) * (lane (W + G) m.val e.2.2 : ℝ) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hedge e (List.mem_cons_self ..) he_bd.1 he_bd.2)) (Nat.cast_nonneg _)
          have hle_rest := ih (fun e' he' ↦ hbd e' (List.mem_cons_of_mem _ he'))
            (fun e' he' ↦ hedge e' (List.mem_cons_of_mem _ he'))
          linarith
      exact hswap edges hEdgeBounds hf_edge
    exact le_trans h1 (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg R) h2)
  have heval : ∀ v : Fin M,
      evalHomog (Δ v) x =
      ∑ m : Fin L, ((Δ v).getD m.val 0 : ℝ) * x ^ m.val * (1 - x) ^ (L - 1 - m.val) := by
    intro v
    have hlen := hΔ_len v
    cases hΔ : Δ v with
    | nil =>
      rw [hΔ] at hlen
      have : L = 0 := hlen.symm
      subst this; simp [evalHomog]
    | cons hd tl =>
      unfold evalHomog
      dsimp only
      have hlen' : (hd :: tl).length = L := hΔ ▸ hlen
      rw [hlen']
      have hzip : (hd :: tl).zipIdx.map (fun (c, k) ↦ (c : ℝ) * x ^ k * (1 - x) ^ (L - 1 - k)) =
          (List.range L).map (fun k ↦ ((hd :: tl).getD k 0 : ℝ) * x ^ k * (1 - x) ^ (L - 1 - k)) := by
        apply List.ext_getElem
        · simpa using hlen'
        · intro i h1 h2
          simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_range, zero_add]
          have hi : i < (hd :: tl).length := by simp at h1 ⊢; omega
          congr 2
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
      have hrange : ∀ (n : ℕ) (g : ℕ → ℝ), ((List.range n).map g).sum = ∑ k ∈ Finset.range n, g k := by
        intro n g
        induction n with
        | zero => simp
        | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
      rw [hzip, hrange, ← Fin.sum_univ_eq_sum_range]
  simp_rw [heval, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_nonpos
  intro m _
  have hfac : ∑ v : Fin M, f v * (((Δ v).getD m.val 0 : ℝ) * x ^ m.val * (1 - x) ^ (L - 1 - m.val)) =
      (∑ v : Fin M, f v * ((Δ v).getD m.val 0 : ℝ)) * (x ^ m.val * (1 - x) ^ (L - 1 - m.val)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro v _; ring
  rw [hfac]
  exact mul_nonpos_of_nonpos_of_nonneg (hmode m)
    (mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _))

end RoundedFlow

end SquareSite.Upper.TileCertBridge
