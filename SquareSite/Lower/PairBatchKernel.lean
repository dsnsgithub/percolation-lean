module

public import SquareSite.Core.Base
public import SquareSite.Lower.PairParams
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! ### Physical layer transitions and batch coupling kernels for the 3-type `(F, L, P)` exploration

Connects `PairParams` to the physical two-layer graph `layerAdjacent` in `SquareSite.Core.Base`,
including shared-parent reachability for `u = maj2 y₁ dir = maj1 y₂ dir` of a paired item
`Pair(y₁, y₂)` and all exact rational pushforward identities. -/

@[expose] public section

open scoped BigOperators

namespace SquareSite.Comparison.PairType

/-- The weak layer index for a given incoming step orientation (`true` = `+`, `false` = `-`). -/
def weakLayer (dir : Bool) : Fin 2 := if dir then 0 else 1

/-- The strong layer index for a given incoming step orientation (`true` = `+`, `false` = `-`). -/
def strongLayer (dir : Bool) : Fin 2 := if dir then 1 else 0

/-- Whether layer `j` of a column with incoming orientation `dir` is included in mark `m`. -/
def hasLayer (dir : Bool) (m : Mark0) (j : Fin 2) : Bool :=
  match m with
  | .zero => false
  | .W => j == weakLayer dir
  | .S => j == strongLayer dir
  | .C => true

theorem hasLayer_mono {dir : Bool} {m₁ m₂ : Mark0} (h : Mark0.le m₁ m₂ = true)
    {j : Fin 2} (hj : hasLayer dir m₁ j = true) : hasLayer dir m₂ j = true := by
  cases dir <;> cases m₁ <;> cases m₂ <;> fin_cases j <;> simp_all [Mark0.le, hasLayer, weakLayer, strongLayer]

theorem exists_hasLayer (dir : Bool) (m : Mark) : ∃ j : Fin 2, hasLayer dir m.toMark0 j = true := by
  cases dir <;> cases m
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩

/-- First majority neighbor of `x` relative to incoming orientation `dir`. -/
def maj1 (x : Site) (dir : Bool) : Site :=
  if dir then (x.1 + 1, x.2) else (x.1 - 1, x.2)

/-- Second majority neighbor of `x` relative to incoming orientation `dir`. -/
def maj2 (x : Site) (dir : Bool) : Site :=
  if dir then (x.1, x.2 + 1) else (x.1, x.2 - 1)

/-- First minority neighbor of `x` relative to incoming orientation `dir`. -/
def min1 (x : Site) (dir : Bool) : Site :=
  if dir then (x.1 - 1, x.2) else (x.1 + 1, x.2)

/-- Second minority neighbor of `x` relative to incoming orientation `dir`. -/
def min2 (x : Site) (dir : Bool) : Site :=
  if dir then (x.1, x.2 - 1) else (x.1, x.2 + 1)

/-- The four neighbors of `x` ordered as `[maj1, maj2, min1, min2]`. -/
def orderedNeighbors (x : Site) (dir : Bool) : List Site :=
  [maj1 x dir, maj2 x dir, min1 x dir, min2 x dir]

theorem orderedNeighbors_nodup (x : Site) (dir : Bool) : (orderedNeighbors x dir).Nodup := by
  cases dir <;> simp [orderedNeighbors, maj1, maj2, min1, min2, Prod.ext_iff] <;> omega

theorem mem_orderedNeighbors_iff (x : Site) (dir : Bool) (y : Site) :
    y ∈ orderedNeighbors x dir ↔ y ∈ neighbors x := by
  cases dir <;>
    simp only [orderedNeighbors, maj1, maj2, min1, min2, neighbors,
      List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton] <;>
    tauto

/-- Whether a parent mark `m` is favorable along a majority step (`S` or `C`). -/
def favorableMaj : Mark → Bool
  | .W => false
  | .S => true
  | .C => true

/-- Whether a parent mark `m` is favorable along a minority step (`W` or `C`). -/
def favorableMin : Mark → Bool
  | .W => true
  | .S => false
  | .C => true

/-- Whether a paired parent `(m₁, m₂)` is favorable for its shared majority child `u`:
favorable whenever at least one of `m₁, m₂` is in `{S, C}`. -/
def favorableShared (m₁ m₂ : Mark) : Bool :=
  favorableMaj m₁ || favorableMaj m₂

/-- Reachable mark in a child column with incoming orientation `childDir`, given favorability
and the two physical layer openness bits `(b0, b1)` for layers `0` and `1`. -/
def colMark (childDir favorable b0 b1 : Bool) : Mark0 :=
  let bw := if childDir then b0 else b1
  let bs := if childDir then b1 else b0
  if favorable then
    match bw, bs with
    | true, true => .C
    | true, false => .W
    | false, true => .S
    | false, false => .zero
  else
    match bw, bs with
    | true, true => .C
    | true, false => .W
    | false, _ => .zero

/-- Probability of physical layer bits `(b0, b1)` in a single column at density `p₀`. -/
def colProb (b0 b1 : Bool) : ℚ :=
  (if b0 then p₀Rat else q₀Rat) * (if b1 then p₀Rat else q₀Rat)

theorem colProb_nonneg (b0 b1 : Bool) : 0 ≤ colProb b0 b1 := by
  cases b0 <;> cases b1 <;> decide +kernel

theorem sum_colProb : ∑ b0 : Bool, ∑ b1 : Bool, colProb b0 b1 = 1 := by
  decide +kernel

private theorem layerAdj_same {x y : Site} (hxy : y ∈ neighbors x) (j : Fin 2) :
    layerAdjacent (x, j) (y, j) :=
  Or.inl ⟨rfl, hxy⟩

private theorem layerAdj_vert (x : Site) {i j : Fin 2} (hij : i ≠ j) :
    layerAdjacent (x, i) (x, j) :=
  Or.inr (Or.inl ⟨rfl, hij⟩)

private theorem layerAdj_fwd {x y : Site} (h : y = (x.1 + 1, x.2) ∨ y = (x.1, x.2 + 1)) :
    layerAdjacent (x, 1) (y, 0) :=
  Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h⟩))

private theorem layerAdj_bwd {x y : Site} (h : y = (x.1 - 1, x.2) ∨ y = (x.1, x.2 - 1)) :
    layerAdjacent (x, 0) (y, 1) := by
  refine Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ?_⟩))
  rcases h with rfl | rfl
  · left; exact Prod.ext (by dsimp; omega) rfl
  · right; exact Prod.ext rfl (by dsimp; omega)

private theorem openPath_step {occ : LayerSite → Prop} {a b : LayerSite}
    (ha : openPath layerAdjacent occ ((0, 0), 0) a)
    (he : layerAdjacent a b) (hb : occ b) :
    openPath layerAdjacent occ ((0, 0), 0) b :=
  ⟨ha.1, ha.2.tail ⟨he, hb⟩⟩

private theorem reachable_of_fwd {occ : LayerSite → Prop} {x y : Site}
    (hnbr : y ∈ neighbors x) (hfwd : y = (x.1 + 1, x.2) ∨ y = (x.1, x.2 + 1))
    (hx1 : openPath layerAdjacent occ ((0, 0), 0) (x, 1))
    {b0 b1 : Bool} (hb0 : b0 = true → occ (y, 0)) (hb1 : b1 = true → occ (y, 1))
    {j : Fin 2} (hj : hasLayer true (colMark true true b0 b1) j = true) :
    openPath layerAdjacent occ ((0, 0), 0) (y, j) := by
  fin_cases j
  · have h0 : b0 = true := by cases b0 <;> cases b1 <;> simp [colMark, hasLayer, weakLayer, strongLayer] at hj ⊢
    exact openPath_step hx1 (layerAdj_fwd hfwd) (hb0 h0)
  · have h1 : b1 = true := by cases b0 <;> cases b1 <;> simp [colMark, hasLayer, weakLayer, strongLayer] at hj ⊢
    exact openPath_step hx1 (layerAdj_same hnbr 1) (hb1 h1)

private theorem reachable_of_bwd {occ : LayerSite → Prop} {x y : Site}
    (hnbr : y ∈ neighbors x) (hbwd : y = (x.1 - 1, x.2) ∨ y = (x.1, x.2 - 1))
    (hx0 : openPath layerAdjacent occ ((0, 0), 0) (x, 0))
    {b0 b1 : Bool} (hb0 : b0 = true → occ (y, 0)) (hb1 : b1 = true → occ (y, 1))
    {j : Fin 2} (hj : hasLayer false (colMark false true b0 b1) j = true) :
    openPath layerAdjacent occ ((0, 0), 0) (y, j) := by
  fin_cases j
  · have h0 : b0 = true := by cases b0 <;> cases b1 <;> simp [colMark, hasLayer, weakLayer, strongLayer] at hj ⊢
    exact openPath_step hx0 (layerAdj_same hnbr 0) (hb0 h0)
  · have h1 : b1 = true := by cases b0 <;> cases b1 <;> simp [colMark, hasLayer, weakLayer, strongLayer] at hj ⊢
    exact openPath_step hx0 (layerAdj_bwd hbwd) (hb1 h1)

private theorem reachable_of_unfav_fwd {occ : LayerSite → Prop} {x y : Site}
    (hnbr : y ∈ neighbors x)
    (hx0 : openPath layerAdjacent occ ((0, 0), 0) (x, 0))
    {b0 b1 : Bool} (hb0 : b0 = true → occ (y, 0)) (hb1 : b1 = true → occ (y, 1))
    {j : Fin 2} (hj : hasLayer true (colMark true false b0 b1) j = true) :
    openPath layerAdjacent occ ((0, 0), 0) (y, j) := by
  have h0 : b0 = true := by cases b0 <;> cases b1 <;> fin_cases j <;> simp [colMark, hasLayer, weakLayer] at hj ⊢
  fin_cases j
  · exact openPath_step hx0 (layerAdj_same hnbr 0) (hb0 h0)
  · have h1 : b1 = true := by subst h0; cases b1 <;> simp [colMark, hasLayer, weakLayer] at hj ⊢
    exact openPath_step (openPath_step hx0 (layerAdj_same hnbr 0) (hb0 h0))
      (layerAdj_vert y (by decide)) (hb1 h1)

private theorem reachable_of_unfav_bwd {occ : LayerSite → Prop} {x y : Site}
    (hnbr : y ∈ neighbors x)
    (hx1 : openPath layerAdjacent occ ((0, 0), 0) (x, 1))
    {b0 b1 : Bool} (hb0 : b0 = true → occ (y, 0)) (hb1 : b1 = true → occ (y, 1))
    {j : Fin 2} (hj : hasLayer false (colMark false false b0 b1) j = true) :
    openPath layerAdjacent occ ((0, 0), 0) (y, j) := by
  have h1 : b1 = true := by cases b0 <;> cases b1 <;> fin_cases j <;> simp [colMark, hasLayer, weakLayer] at hj ⊢
  fin_cases j
  · have h0 : b0 = true := by subst h1; cases b0 <;> simp [colMark, hasLayer, weakLayer] at hj ⊢
    exact openPath_step (openPath_step hx1 (layerAdj_same hnbr 1) (hb1 h1))
      (layerAdj_vert y (by decide)) (hb0 h0)
  · exact openPath_step hx1 (layerAdj_same hnbr 1) (hb1 h1)

/-- Physical reachability along a majority step. -/
theorem colMark_reachable_maj {occ : LayerSite → Prop} {x y : Site} {dir : Bool} {m : Mark}
    {b0 b1 : Bool}
    (hy : y = maj1 x dir ∨ y = maj2 x dir)
    (hx : ∀ i : Fin 2, hasLayer dir m.toMark0 i = true → openPath layerAdjacent occ ((0, 0), 0) (x, i))
    (hb0 : b0 = true → occ (y, 0)) (hb1 : b1 = true → occ (y, 1))
    {j : Fin 2} (hj : hasLayer dir (colMark dir (favorableMaj m) b0 b1) j = true) :
    openPath layerAdjacent occ ((0, 0), 0) (y, j) := by
  have hnbr : y ∈ neighbors x := by
    rw [← mem_orderedNeighbors_iff x dir]
    rcases hy with rfl | rfl <;> simp [orderedNeighbors]
  cases dir
  · have hbwd : y = (x.1 - 1, x.2) ∨ y = (x.1, x.2 - 1) := by simpa [maj1, maj2] using hy
    cases m
    · exact reachable_of_unfav_bwd hnbr (hx 1 rfl) hb0 hb1 hj
    · exact reachable_of_bwd hnbr hbwd (hx 0 rfl) hb0 hb1 hj
    · exact reachable_of_bwd hnbr hbwd (hx 0 rfl) hb0 hb1 hj
  · have hfwd : y = (x.1 + 1, x.2) ∨ y = (x.1, x.2 + 1) := by simpa [maj1, maj2] using hy
    cases m
    · exact reachable_of_unfav_fwd hnbr (hx 0 rfl) hb0 hb1 hj
    · exact reachable_of_fwd hnbr hfwd (hx 1 rfl) hb0 hb1 hj
    · exact reachable_of_fwd hnbr hfwd (hx 1 rfl) hb0 hb1 hj

/-- Physical reachability along a minority step. -/
theorem colMark_reachable_min {occ : LayerSite → Prop} {x y : Site} {dir : Bool} {m : Mark}
    {b0 b1 : Bool}
    (hy : y = min1 x dir ∨ y = min2 x dir)
    (hx : ∀ i : Fin 2, hasLayer dir m.toMark0 i = true → openPath layerAdjacent occ ((0, 0), 0) (x, i))
    (hb0 : b0 = true → occ (y, 0)) (hb1 : b1 = true → occ (y, 1))
    {j : Fin 2} (hj : hasLayer (!dir) (colMark (!dir) (favorableMin m) b0 b1) j = true) :
    openPath layerAdjacent occ ((0, 0), 0) (y, j) := by
  have hnbr : y ∈ neighbors x := by
    rw [← mem_orderedNeighbors_iff x dir]
    rcases hy with rfl | rfl <;> simp [orderedNeighbors]
  cases dir
  · have hfwd : y = (x.1 + 1, x.2) ∨ y = (x.1, x.2 + 1) := by simpa [min1, min2] using hy
    cases m
    · exact reachable_of_fwd hnbr hfwd (hx 1 rfl) hb0 hb1 hj
    · exact reachable_of_unfav_fwd hnbr (hx 0 rfl) hb0 hb1 hj
    · exact reachable_of_fwd hnbr hfwd (hx 1 rfl) hb0 hb1 hj
  · have hbwd : y = (x.1 - 1, x.2) ∨ y = (x.1, x.2 - 1) := by simpa [min1, min2] using hy
    cases m
    · exact reachable_of_bwd hnbr hbwd (hx 0 rfl) hb0 hb1 hj
    · exact reachable_of_unfav_bwd hnbr (hx 1 rfl) hb0 hb1 hj
    · exact reachable_of_bwd hnbr hbwd (hx 0 rfl) hb0 hb1 hj

/-- Shared-parent physical reachability for `u = maj2 s₁ dir = maj1 s₂ dir`:
if either `s₁` or `s₂` carries a favorable mark (`S` or `C`), `u` is favorably reachable. -/
theorem colMark_reachable_shared {occ : LayerSite → Prop} {s₁ s₂ u : Site} {dir : Bool}
    {m₁ m₂ : Mark} {b0 b1 : Bool}
    (hu₁ : u = maj2 s₁ dir) (hu₂ : u = maj1 s₂ dir)
    (hs₁ : ∀ i : Fin 2, hasLayer dir m₁.toMark0 i = true → openPath layerAdjacent occ ((0, 0), 0) (s₁, i))
    (hs₂ : ∀ i : Fin 2, hasLayer dir m₂.toMark0 i = true → openPath layerAdjacent occ ((0, 0), 0) (s₂, i))
    (hb0 : b0 = true → occ (u, 0)) (hb1 : b1 = true → occ (u, 1))
    {j : Fin 2} (hj : hasLayer dir (colMark dir (favorableShared m₁ m₂) b0 b1) j = true) :
    openPath layerAdjacent occ ((0, 0), 0) (u, j) := by
  cases hm₁ : favorableMaj m₁
  · have heq : favorableShared m₁ m₂ = favorableMaj m₂ := by simp [favorableShared, hm₁]
    rw [heq] at hj
    exact colMark_reachable_maj (Or.inl hu₂) hs₂ hb0 hb1 hj
  · have heq : favorableShared m₁ m₂ = favorableMaj m₁ := by simp [favorableShared, hm₁]
    rw [heq] at hj
    exact colMark_reachable_maj (Or.inr hu₁) hs₁ hb0 hb1 hj

/-- Physical reachability from the two-open root `(0, 0)` to any of its four neighbors. -/
theorem colMark_reachable_root {occ : LayerSite → Prop} {y : Site} {childDir : Bool}
    {b0 b1 : Bool}
    (hy : if childDir then y = (1, 0) ∨ y = (0, 1) else y = (-1, 0) ∨ y = (0, -1))
    (h0 : occ ((0, 0), 0)) (h1 : occ ((0, 0), 1))
    (hb0 : b0 = true → occ (y, 0)) (hb1 : b1 = true → occ (y, 1))
    {j : Fin 2} (hj : hasLayer childDir (colMark childDir true b0 b1) j = true) :
    openPath layerAdjacent occ ((0, 0), 0) (y, j) := by
  have hx0 : openPath layerAdjacent occ ((0, 0), 0) ((0, 0), 0) := ⟨h0, .refl⟩
  have hx1 : openPath layerAdjacent occ ((0, 0), 0) ((0, 0), 1) :=
    openPath_step hx0 (layerAdj_vert (0, 0) (by decide)) h1
  cases childDir
  · have hbwd : y = ((0 : ℤ) - 1, (0 : ℤ)) ∨ y = ((0 : ℤ), (0 : ℤ) - 1) := by simpa using hy
    have hnbr : y ∈ neighbors (0, 0) := by rcases hy with rfl | rfl <;> simp [neighbors]
    exact reachable_of_bwd hnbr hbwd hx0 hb0 hb1 hj
  · have hfwd : y = ((0 : ℤ) + 1, (0 : ℤ)) ∨ y = ((0 : ℤ), (0 : ℤ) + 1) := by simpa using hy
    have hnbr : y ∈ neighbors (0, 0) := by rcases hy with rfl | rfl <;> simp [neighbors]
    exact reachable_of_fwd hnbr hfwd hx1 hb0 hb1 hj

/-! #### Concrete single-site and pair kernels -/

/-- Minority child kernel given whether the parent mark is `W`.
Because `F`, `L`, and `P` all share `z_P = 53/100`, this kernel is independent of parent type. -/
def minKernel (isW : Bool) (r out : Mark0) : ℚ :=
  if isW then singleKernel 1 .L r out else singleKernel zPRat .L r out

/-- Single majority child kernel for an `F` or `L` parent. -/
def maj1Kernel (typ : SlotType) (r out : Mark0) : ℚ :=
  singleKernel (match typ with | .F => 1 - wRat | .L => 1 - vRat) .F r out

/-- Root child kernel (`z = 1`, target `F`). -/
def rootChildKernel (r out : Mark0) : ℚ :=
  singleKernel 1 .F r out

/-- Single remaining majority child kernel for a `Pair` when `u` is already assigned. -/
def pUncondMaj1Kernel (r out : Mark0) : ℚ :=
  singleKernel (1 - aRat - bRat) .F r out

/-- Single remaining majority child kernel for a `Pair` given Stage 1 output `outU`. -/
def pStage2Maj1Kernel (outU : Mark0) (r out : Mark0) : ℚ :=
  singleKernel (1 - aPost outU - bPost outU) (stage2Type outU) r out

theorem minKernel_nonneg (isW : Bool) (r out : Mark0) : 0 ≤ minKernel isW r out := by
  revert isW r out; decide +kernel
theorem minKernel_row_sum (isW : Bool) (r : Mark0) : ∑ out : Mark0, minKernel isW r out = 1 := by
  revert isW r; decide +kernel
theorem minKernel_monotone (isW : Bool) (r out : Mark0) :
    minKernel isW r out ≠ 0 → Mark0.le out r = true := by
  revert isW r out; decide +kernel

theorem maj1Kernel_nonneg (typ : SlotType) (r out : Mark0) : 0 ≤ maj1Kernel typ r out := by
  revert typ r out; decide +kernel
theorem maj1Kernel_row_sum (typ : SlotType) (r : Mark0) : ∑ out : Mark0, maj1Kernel typ r out = 1 := by
  revert typ r; decide +kernel
theorem maj1Kernel_monotone (typ : SlotType) (r out : Mark0) :
    maj1Kernel typ r out ≠ 0 → Mark0.le out r = true := by
  revert typ r out; decide +kernel

theorem rootChildKernel_nonneg (r out : Mark0) : 0 ≤ rootChildKernel r out := by
  revert r out; decide +kernel
theorem rootChildKernel_row_sum (r : Mark0) : ∑ out : Mark0, rootChildKernel r out = 1 := by
  revert r; decide +kernel
theorem rootChildKernel_monotone (r out : Mark0) :
    rootChildKernel r out ≠ 0 → Mark0.le out r = true := by
  revert r out; decide +kernel

theorem pUncondMaj1Kernel_nonneg (r out : Mark0) : 0 ≤ pUncondMaj1Kernel r out := by
  revert r out; decide +kernel
theorem pUncondMaj1Kernel_row_sum (r : Mark0) : ∑ out : Mark0, pUncondMaj1Kernel r out = 1 := by
  revert r; decide +kernel
theorem pUncondMaj1Kernel_monotone (r out : Mark0) :
    pUncondMaj1Kernel r out ≠ 0 → Mark0.le out r = true := by
  revert r out; decide +kernel

theorem pStage2Maj1Kernel_nonneg (outU r out : Mark0) : 0 ≤ pStage2Maj1Kernel outU r out := by
  revert outU r out; decide +kernel
theorem pStage2Maj1Kernel_row_sum (outU r : Mark0) :
    ∑ out : Mark0, pStage2Maj1Kernel outU r out = 1 := by
  revert outU r; decide +kernel
theorem pStage2Maj1Kernel_monotone (outU r out : Mark0) :
    pStage2Maj1Kernel outU r out ≠ 0 → Mark0.le out r = true := by
  revert outU r out; decide +kernel

theorem stage1Kernel_nonneg (cat : PairCat) (r out : Mark0) : 0 ≤ stage1Kernel cat r out :=
  stage1Kernel_valid.1 cat r out
theorem stage1Kernel_row_sum (cat : PairCat) (r : Mark0) :
    ∑ out : Mark0, stage1Kernel cat r out = 1 :=
  stage1Kernel_valid.2.1 cat r
theorem stage1Kernel_monotone (cat : PairCat) (r out : Mark0) :
    stage1Kernel cat r out ≠ 0 → Mark0.le out r = true :=
  stage1Kernel_valid.2.2.1 cat r out

theorem fMaj2Kernel_nonneg (r₁ r₂ out₁ out₂ : Mark0) : 0 ≤ fMaj2Kernel r₁ r₂ out₁ out₂ :=
  fMaj2Kernel_valid.1 r₁ r₂ out₁ out₂
theorem fMaj2Kernel_row_sum (r₁ r₂ : Mark0) :
    ∑ out₁ : Mark0, ∑ out₂ : Mark0, fMaj2Kernel r₁ r₂ out₁ out₂ = 1 :=
  fMaj2Kernel_valid.2.1 r₁ r₂
theorem fMaj2Kernel_monotone (r₁ r₂ out₁ out₂ : Mark0) :
    fMaj2Kernel r₁ r₂ out₁ out₂ ≠ 0 → Mark0.le out₁ r₁ = true ∧ Mark0.le out₂ r₂ = true :=
  fMaj2Kernel_valid.2.2.1 r₁ r₂ out₁ out₂

theorem pUncondMaj2Kernel_nonneg (r₁ r₂ out₁ out₂ : Mark0) : 0 ≤ pUncondMaj2Kernel r₁ r₂ out₁ out₂ :=
  pUncondMaj2Kernel_valid.1 r₁ r₂ out₁ out₂
theorem pUncondMaj2Kernel_row_sum (r₁ r₂ : Mark0) :
    ∑ out₁ : Mark0, ∑ out₂ : Mark0, pUncondMaj2Kernel r₁ r₂ out₁ out₂ = 1 :=
  pUncondMaj2Kernel_valid.2.1 r₁ r₂
theorem pUncondMaj2Kernel_monotone (r₁ r₂ out₁ out₂ : Mark0) :
    pUncondMaj2Kernel r₁ r₂ out₁ out₂ ≠ 0 → Mark0.le out₁ r₁ = true ∧ Mark0.le out₂ r₂ = true :=
  pUncondMaj2Kernel_valid.2.2.1 r₁ r₂ out₁ out₂

theorem pStage2Maj2Kernel_nonneg (outU r₁ r₂ out₁ out₂ : Mark0) :
    0 ≤ pStage2Maj2Kernel outU r₁ r₂ out₁ out₂ :=
  (pStage2Maj2Kernel_valid outU).1 r₁ r₂ out₁ out₂
theorem pStage2Maj2Kernel_row_sum (outU r₁ r₂ : Mark0) :
    ∑ out₁ : Mark0, ∑ out₂ : Mark0, pStage2Maj2Kernel outU r₁ r₂ out₁ out₂ = 1 :=
  (pStage2Maj2Kernel_valid outU).2.1 r₁ r₂
theorem pStage2Maj2Kernel_monotone (outU r₁ r₂ out₁ out₂ : Mark0) :
    pStage2Maj2Kernel outU r₁ r₂ out₁ out₂ ≠ 0 → Mark0.le out₁ r₁ = true ∧ Mark0.le out₂ r₂ = true :=
  (pStage2Maj2Kernel_valid outU).2.2.1 r₁ r₂ out₁ out₂

/-! #### Exact rational pushforward identities for single-site (`F`, `L`, root) parents -/

theorem rootChild_pushforward (childDir : Bool) (out : Mark0) :
    (∑ b0 : Bool, ∑ b1 : Bool,
      colProb b0 b1 * rootChildKernel (colMark childDir true b0 b1) out) =
      targetLaw .F out := by
  revert childDir out; decide +kernel

theorem min_pushforward_W (childDir : Bool) (out : Mark0) :
    (∑ b0 : Bool, ∑ b1 : Bool,
      colProb b0 b1 * minKernel true (colMark childDir (favorableMin .W) b0 b1) out) =
      targetLaw .L out := by
  revert childDir out; decide +kernel

theorem min_pushforward_notW_zP (childDir : Bool) (out : Mark0) :
    ((1 - zPRat) *
        ∑ b0 : Bool, ∑ b1 : Bool,
          colProb b0 b1 * minKernel false (colMark childDir (favorableMin .S) b0 b1) out +
      zPRat *
        ∑ b0 : Bool, ∑ b1 : Bool,
          colProb b0 b1 * minKernel false (colMark childDir (favorableMin .C) b0 b1) out) =
      targetLaw .L out := by
  revert childDir out; decide +kernel

theorem min_pushforward_notW (typ : SlotType) (childDir : Bool) (out : Mark0) :
    (typeLaw typ .S *
        ∑ b0 : Bool, ∑ b1 : Bool,
          colProb b0 b1 * minKernel false (colMark childDir (favorableMin .S) b0 b1) out +
      typeLaw typ .C *
        ∑ b0 : Bool, ∑ b1 : Bool,
          colProb b0 b1 * minKernel false (colMark childDir (favorableMin .C) b0 b1) out) =
      (typeLaw typ .S + typeLaw typ .C) * targetLaw .L out := by
  revert typ childDir out; decide +kernel

theorem maj1_pushforward (typ : SlotType) (dir : Bool) (out : Mark0) :
    (∑ m : Mark, typeLaw typ m *
      ∑ b0 : Bool, ∑ b1 : Bool,
        colProb b0 b1 * maj1Kernel typ (colMark dir (favorableMaj m) b0 b1) out) =
      targetLaw .F out := by
  revert typ dir out; decide +kernel

theorem colMark_sum_single (dir fav : Bool) (f : Mark0 → ℚ) :
    (∑ b0 : Bool, ∑ b1 : Bool, colProb b0 b1 * f (colMark dir fav b0 b1)) =
      ∑ r : Mark0, (if fav then muPlus r else muMinus r) * f r := by
  have h4 : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
  rw [h4]
  cases dir <;> cases fav <;>
    simp only [Fintype.sum_bool, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, reduceCtorEq, or_self, not_false_eq_true, colMark, colProb,
      muPlus, muMinus, ↓reduceIte, Bool.false_eq_true, p₀Rat] <;>
    ring

theorem colMark_sum_pair (dir fav₁ fav₂ : Bool) (f : Mark0 → Mark0 → ℚ) :
    (∑ a0 : Bool, ∑ a1 : Bool, ∑ c0 : Bool, ∑ c1 : Bool,
      colProb a0 a1 * colProb c0 c1 * f (colMark dir fav₁ a0 a1) (colMark dir fav₂ c0 c1)) =
    ∑ r₁ : Mark0, ∑ r₂ : Mark0,
      (if fav₁ then muPlus r₁ else muMinus r₁) * (if fav₂ then muPlus r₂ else muMinus r₂) *
        f r₁ r₂ := by
  have h1 :
      (∑ a0 : Bool, ∑ a1 : Bool, ∑ c0 : Bool, ∑ c1 : Bool,
        colProb a0 a1 * colProb c0 c1 * f (colMark dir fav₁ a0 a1) (colMark dir fav₂ c0 c1)) =
      ∑ a0 : Bool, ∑ a1 : Bool, colProb a0 a1 *
        (∑ c0 : Bool, ∑ c1 : Bool, colProb c0 c1 * f (colMark dir fav₁ a0 a1) (colMark dir fav₂ c0 c1)) := by
    refine Finset.sum_congr rfl fun a0 _ ↦ Finset.sum_congr rfl fun a1 _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c0 _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c1 _ ↦ ?_; ring
  rw [h1]
  simp_rw [colMark_sum_single dir fav₂]
  rw [colMark_sum_single dir fav₁ (fun r₁ ↦ ∑ r₂ : Mark0, (if fav₂ then muPlus r₂ else muMinus r₂) * f r₁ r₂)]
  refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₂ _ ↦ ?_; ring

theorem maj2_pushforward (dir : Bool) (out₁ out₂ : Mark0) :
    (∑ m : Mark, typeLaw .F m *
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ c0 : Bool, ∑ c1 : Bool,
        colProb b0 b1 * colProb c0 c1 *
          fMaj2Kernel (colMark dir (favorableMaj m) b0 b1)
            (colMark dir (favorableMaj m) c0 c1) out₁ out₂) =
      fMaj2Target out₁ out₂ := by
  have hcp : ∀ m : Mark,
      (∑ b0 : Bool, ∑ b1 : Bool, ∑ c0 : Bool, ∑ c1 : Bool,
        colProb b0 b1 * colProb c0 c1 *
          fMaj2Kernel (colMark dir (favorableMaj m) b0 b1)
            (colMark dir (favorableMaj m) c0 c1) out₁ out₂) =
      ∑ r₁ : Mark0, ∑ r₂ : Mark0,
        (if favorableMaj m then muPlus r₁ else muMinus r₁) *
          (if favorableMaj m then muPlus r₂ else muMinus r₂) *
          fMaj2Kernel r₁ r₂ out₁ out₂ := fun m ↦
    colMark_sum_pair dir (favorableMaj m) (favorableMaj m) (fun r₁ r₂ ↦ fMaj2Kernel r₁ r₂ out₁ out₂)
  simp_rw [hcp]
  rw [← fMaj2Kernel_valid.2.2.2 out₁ out₂]
  have h3 : (Finset.univ : Finset Mark) = {.W, .S, .C} := rfl
  rw [h3]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    reduceCtorEq, or_self, not_false_eq_true, favorableMaj, Bool.false_eq_true, ↓reduceIte,
    typeLaw, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
  have hsc : sRat + cRat = 1 - wRat := by unfold sRat; ring
  simp only [pairInputLaw]
  linear_combination (muPlus r₁ * muPlus r₂ * fMaj2Kernel r₁ r₂ out₁ out₂) * hsc

theorem maj1_min1_pushforward (typ : SlotType) (dir : Bool) (outMaj outMin : Mark0) :
    (∑ m : Mark, typeLaw typ m *
      (∑ b0 : Bool, ∑ b1 : Bool,
        colProb b0 b1 * maj1Kernel typ (colMark dir (favorableMaj m) b0 b1) outMaj) *
      (∑ c0 : Bool, ∑ c1 : Bool,
        colProb c0 c1 * minKernel m.isW (colMark (!dir) (favorableMin m) c0 c1) outMin)) =
      targetLaw .F outMaj * targetLaw .L outMin := by
  have h1 :
      (∑ m : Mark, typeLaw typ m *
        (∑ b0 : Bool, ∑ b1 : Bool,
          colProb b0 b1 * maj1Kernel typ (colMark dir (favorableMaj m) b0 b1) outMaj) *
        (∑ c0 : Bool, ∑ c1 : Bool,
          colProb c0 c1 * minKernel m.isW (colMark (!dir) (favorableMin m) c0 c1) outMin)) =
      typeLaw typ .W *
        (∑ b0 : Bool, ∑ b1 : Bool,
          colProb b0 b1 * maj1Kernel typ (colMark dir false b0 b1) outMaj) *
        (∑ c0 : Bool, ∑ c1 : Bool,
          colProb c0 c1 * minKernel true (colMark (!dir) (favorableMin .W) c0 c1) outMin) +
      (∑ b0 : Bool, ∑ b1 : Bool,
          colProb b0 b1 * maj1Kernel typ (colMark dir true b0 b1) outMaj) *
        (typeLaw typ .S *
          (∑ c0 : Bool, ∑ c1 : Bool,
            colProb c0 c1 * minKernel false (colMark (!dir) (favorableMin .S) c0 c1) outMin) +
        typeLaw typ .C *
          (∑ c0 : Bool, ∑ c1 : Bool,
            colProb c0 c1 * minKernel false (colMark (!dir) (favorableMin .C) c0 c1) outMin)) := by
    have : (Finset.univ : Finset Mark) = {.W, .S, .C} := rfl
    rw [this]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      favorableMaj, Mark.isW, reduceCtorEq, or_self, not_false_eq_true]
    ring
  rw [h1, min_pushforward_W, min_pushforward_notW]
  have h2 := maj1_pushforward typ dir outMaj
  have : (Finset.univ : Finset Mark) = {.W, .S, .C} := rfl
  rw [this] at h2
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    favorableMaj, reduceCtorEq, or_self, not_false_eq_true] at h2
  calc
    _ = (typeLaw typ .W *
          (∑ b0 : Bool, ∑ b1 : Bool, colProb b0 b1 * maj1Kernel typ (colMark dir false b0 b1) outMaj) +
        (typeLaw typ .S + typeLaw typ .C) *
          (∑ b0 : Bool, ∑ b1 : Bool, colProb b0 b1 * maj1Kernel typ (colMark dir true b0 b1) outMaj)) *
        targetLaw .L outMin := by ring
    _ = targetLaw .F outMaj * targetLaw .L outMin := by
      congr 1; linarith

theorem maj2_min1_pushforward (dir : Bool) (out₁ out₂ outMin : Mark0) :
    (∑ m : Mark, typeLaw .F m *
      (∑ b0 : Bool, ∑ b1 : Bool, ∑ c0 : Bool, ∑ c1 : Bool,
        colProb b0 b1 * colProb c0 c1 *
          fMaj2Kernel (colMark dir (favorableMaj m) b0 b1)
            (colMark dir (favorableMaj m) c0 c1) out₁ out₂) *
      (∑ d0 : Bool, ∑ d1 : Bool,
        colProb d0 d1 * minKernel m.isW (colMark (!dir) (favorableMin m) d0 d1) outMin)) =
      fMaj2Target out₁ out₂ * targetLaw .L outMin := by
  have h1 :
      (∑ m : Mark, typeLaw .F m *
        (∑ b0 : Bool, ∑ b1 : Bool, ∑ c0 : Bool, ∑ c1 : Bool,
          colProb b0 b1 * colProb c0 c1 *
            fMaj2Kernel (colMark dir (favorableMaj m) b0 b1)
              (colMark dir (favorableMaj m) c0 c1) out₁ out₂) *
        (∑ d0 : Bool, ∑ d1 : Bool,
          colProb d0 d1 * minKernel m.isW (colMark (!dir) (favorableMin m) d0 d1) outMin)) =
      typeLaw .F .W *
        (∑ b0 : Bool, ∑ b1 : Bool, ∑ c0 : Bool, ∑ c1 : Bool,
          colProb b0 b1 * colProb c0 c1 *
            fMaj2Kernel (colMark dir false b0 b1) (colMark dir false c0 c1) out₁ out₂) *
        (∑ d0 : Bool, ∑ d1 : Bool,
          colProb d0 d1 * minKernel true (colMark (!dir) (favorableMin .W) d0 d1) outMin) +
      (∑ b0 : Bool, ∑ b1 : Bool, ∑ c0 : Bool, ∑ c1 : Bool,
          colProb b0 b1 * colProb c0 c1 *
            fMaj2Kernel (colMark dir true b0 b1) (colMark dir true c0 c1) out₁ out₂) *
        (typeLaw .F .S *
          (∑ d0 : Bool, ∑ d1 : Bool,
            colProb d0 d1 * minKernel false (colMark (!dir) (favorableMin .S) d0 d1) outMin) +
        typeLaw .F .C *
          (∑ d0 : Bool, ∑ d1 : Bool,
            colProb d0 d1 * minKernel false (colMark (!dir) (favorableMin .C) d0 d1) outMin)) := by
    have : (Finset.univ : Finset Mark) = {.W, .S, .C} := rfl
    rw [this]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      favorableMaj, Mark.isW, reduceCtorEq, or_self, not_false_eq_true]
    ring
  rw [h1, min_pushforward_W, min_pushforward_notW]
  have h2 := maj2_pushforward dir out₁ out₂
  have : (Finset.univ : Finset Mark) = {.W, .S, .C} := rfl
  rw [this] at h2
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    favorableMaj, reduceCtorEq, or_self, not_false_eq_true] at h2
  calc
    _ = (typeLaw .F .W *
          (∑ b0 : Bool, ∑ b1 : Bool, ∑ c0 : Bool, ∑ c1 : Bool,
            colProb b0 b1 * colProb c0 c1 *
              fMaj2Kernel (colMark dir false b0 b1) (colMark dir false c0 c1) out₁ out₂) +
        (typeLaw .F .S + typeLaw .F .C) *
          (∑ b0 : Bool, ∑ b1 : Bool, ∑ c0 : Bool, ∑ c1 : Bool,
            colProb b0 b1 * colProb c0 c1 *
              fMaj2Kernel (colMark dir true b0 b1) (colMark dir true c0 c1) out₁ out₂)) *
        targetLaw .L outMin := by ring
    _ = fMaj2Target out₁ out₂ * targetLaw .L outMin := by
      congr 1; linarith

theorem min1_pushforward (typ : SlotType) (dir : Bool) (outMin : Mark0) :
    (∑ m : Mark, typeLaw typ m *
      ∑ d0 : Bool, ∑ d1 : Bool,
        colProb d0 d1 * minKernel m.isW (colMark (!dir) (favorableMin m) d0 d1) outMin) =
      targetLaw .L outMin := by
  have : (Finset.univ : Finset Mark) = {.W, .S, .C} := rfl
  rw [this]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Mark.isW, reduceCtorEq, or_self, not_false_eq_true]
  rw [min_pushforward_W, min_pushforward_notW]
  have hsum := typeLaw_sum typ
  rw [this] at hsum
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    reduceCtorEq, or_self, not_false_eq_true] at hsum
  calc
    _ = (typeLaw typ .W + (typeLaw typ .S + typeLaw typ .C)) * targetLaw .L outMin := by ring
    _ = 1 * targetLaw .L outMin := by rw [hsum]
    _ = targetLaw .L outMin := one_mul _

/-! #### Exact rational pushforward identities for paired (`P`) parents -/

/-- Category weight of `(isW₁, isW₂)` under `pairLaw`. -/
def catWeight : Bool → Bool → ℚ
  | true, true => aRat
  | true, false => bRat
  | false, true => bRat
  | false, false => cPRat

/-- Separating minority children `w₁, w₂` from any function `g` that depends only on
`(m₁.isW, m₂.isW)`. -/
theorem pair_separate_mins
    (g : Bool → Bool → ℝ)
    (f₁ : Mark → ℝ) (f₂ : Mark → ℝ)
    (hf₁_W : f₁ .W = (1 : ℝ)) (hf₁_notW : ((1 - zPRat : ℚ) : ℝ) * f₁ .S + (zPRat : ℝ) * f₁ .C = 1)
    (hf₂_W : f₂ .W = (1 : ℝ)) (hf₂_notW : ((1 - zPRat : ℚ) : ℝ) * f₂ .S + (zPRat : ℝ) * f₂ .C = 1) :
    (∑ m₁ : Mark, ∑ m₂ : Mark, (pairLaw m₁ m₂ : ℝ) * g m₁.isW m₂.isW * f₁ m₁ * f₂ m₂) =
      ∑ b₁ : Bool, ∑ b₂ : Bool, (catWeight b₁ b₂ : ℝ) * g b₁ b₂ := by
  have h3 : (Finset.univ : Finset Mark) = {.W, .S, .C} := rfl
  rw [h3]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    reduceCtorEq, or_self, not_false_eq_true, pairLaw, Mark.isW, catWeight, Fintype.sum_bool]
  push_cast
  have h1 : (1 - (zPRat : ℝ)) * f₁ .S + (zPRat : ℝ) * f₁ .C = 1 := by simpa using hf₁_notW
  have h2 : (1 - (zPRat : ℝ)) * f₂ .S + (zPRat : ℝ) * f₂ .C = 1 := by simpa using hf₂_notW
  rw [hf₁_W, hf₂_W]
  have hfac :
      (aRat : ℝ) * g true true * 1 * 1 +
      ((bRat : ℝ) * (1 - (zPRat : ℝ)) * g true false * 1 * f₂ .S +
        (bRat : ℝ) * (zPRat : ℝ) * g true false * 1 * f₂ .C) +
      (((bRat : ℝ) * (1 - (zPRat : ℝ)) * g false true * f₁ .S * 1 +
        ((cPRat : ℝ) * (1 - (zPRat : ℝ)) ^ 2 * g false false * f₁ .S * f₂ .S +
          (cPRat : ℝ) * (zPRat : ℝ) * (1 - (zPRat : ℝ)) * g false false * f₁ .S * f₂ .C)) +
      ((bRat : ℝ) * (zPRat : ℝ) * g false true * f₁ .C * 1 +
        ((cPRat : ℝ) * (zPRat : ℝ) * (1 - (zPRat : ℝ)) * g false false * f₁ .C * f₂ .S +
          (cPRat : ℝ) * (zPRat : ℝ) ^ 2 * g false false * f₁ .C * f₂ .C))) =
      (aRat : ℝ) * g true true +
      (bRat : ℝ) * g true false * ((1 - (zPRat : ℝ)) * f₂ .S + (zPRat : ℝ) * f₂ .C) +
      (bRat : ℝ) * g false true * ((1 - (zPRat : ℝ)) * f₁ .S + (zPRat : ℝ) * f₁ .C) +
      (cPRat : ℝ) * g false false * ((1 - (zPRat : ℝ)) * f₁ .S + (zPRat : ℝ) * f₁ .C) *
        ((1 - (zPRat : ℝ)) * f₂ .S + (zPRat : ℝ) * f₂ .C) := by ring
  rw [hfac, h1, h2]
  ring

/-- Helper: `PairCat` from `(isW₁, isW₂)`. -/
def catOfBools : Bool → Bool → PairCat
  | true, true => .WW
  | true, false => .Wbar
  | false, true => .Wbar
  | false, false => .bar2

theorem pairCat_eq_catOfBools (m₁ m₂ : Mark) : pairCat m₁ m₂ = catOfBools m₁.isW m₂.isW := by
  cases m₁ <;> cases m₂ <;> rfl

theorem pStage1_pushforward (dir : Bool) (outU : Mark0) :
    (∑ b₁ : Bool, ∑ b₂ : Bool, catWeight b₁ b₂ *
      ∑ u0 : Bool, ∑ u1 : Bool,
        colProb u0 u1 * stage1Kernel (catOfBools b₁ b₂) (colMark dir (!b₁ || !b₂) u0 u1) outU) =
      targetLaw .F outU := by
  revert dir outU; decide +kernel

theorem pStage1_maj1_left_pushforward (dir : Bool) (outU outV : Mark0) :
    (∑ b₁ : Bool, ∑ b₂ : Bool, catWeight b₁ b₂ *
      (∑ u0 : Bool, ∑ u1 : Bool,
        colProb u0 u1 * stage1Kernel (catOfBools b₁ b₂) (colMark dir (!b₁ || !b₂) u0 u1) outU) *
      (∑ v0 : Bool, ∑ v1 : Bool,
        colProb v0 v1 * pStage2Maj1Kernel outU (colMark dir (!b₁) v0 v1) outV)) =
      targetLaw .F outU * targetLaw (stage2Type outU) outV := by
  revert dir outU outV; decide +kernel

theorem pStage1_maj1_right_pushforward (dir : Bool) (outU outV : Mark0) :
    (∑ b₁ : Bool, ∑ b₂ : Bool, catWeight b₁ b₂ *
      (∑ u0 : Bool, ∑ u1 : Bool,
        colProb u0 u1 * stage1Kernel (catOfBools b₁ b₂) (colMark dir (!b₁ || !b₂) u0 u1) outU) *
      (∑ v0 : Bool, ∑ v1 : Bool,
        colProb v0 v1 * pStage2Maj1Kernel outU (colMark dir (!b₂) v0 v1) outV)) =
      targetLaw .F outU * targetLaw (stage2Type outU) outV := by
  revert dir outU outV; decide +kernel

private theorem stage1_cat_mass (dir : Bool) (b₁ b₂ : Bool) (outU : Mark0) :
    catWeight b₁ b₂ *
      (∑ u0 : Bool, ∑ u1 : Bool,
        colProb u0 u1 * stage1Kernel (catOfBools b₁ b₂) (colMark dir (!b₁ || !b₂) u0 u1) outU) =
    targetLaw .F outU * (match b₁, b₂ with
      | true, true => aPost outU
      | true, false => bPost outU
      | false, true => bPost outU
      | false, false => cPost outU) := by
  cases dir <;> cases b₁ <;> cases b₂ <;> cases outU <;>
    simp only [Fintype.sum_bool, catWeight, colProb, stage1Kernel, catOfBools, colMark,
      targetLaw, typeLaw, aPost, bPost, cPost, muPlus, muMinus, aRat, bRat, cPRat,
      wRat, sRat, cRat, zPRat, p₀Rat, q₀Rat, Bool.not_true, Bool.not_false,
      Bool.or_true, Bool.or_false, ↓reduceIte] <;>
    norm_num

theorem pStage1_maj2_pushforward (dir : Bool) (outU out₁ out₂ : Mark0) :
    (∑ b₁ : Bool, ∑ b₂ : Bool, catWeight b₁ b₂ *
      (∑ u0 : Bool, ∑ u1 : Bool,
        colProb u0 u1 * stage1Kernel (catOfBools b₁ b₂) (colMark dir (!b₁ || !b₂) u0 u1) outU) *
      (∑ a0 : Bool, ∑ a1 : Bool, ∑ c0 : Bool, ∑ c1 : Bool,
        colProb a0 a1 * colProb c0 c1 *
          pStage2Maj2Kernel outU (colMark dir (!b₁) a0 a1) (colMark dir (!b₂) c0 c1) out₁ out₂)) =
      targetLaw .F outU * prodTarget (stage2Type outU) out₁ out₂ := by
  have hcp : ∀ b₁ b₂ : Bool,
      (∑ a0 : Bool, ∑ a1 : Bool, ∑ c0 : Bool, ∑ c1 : Bool,
        colProb a0 a1 * colProb c0 c1 *
          pStage2Maj2Kernel outU (colMark dir (!b₁) a0 a1) (colMark dir (!b₂) c0 c1) out₁ out₂) =
      ∑ r₁ : Mark0, ∑ r₂ : Mark0,
        (if !b₁ then muPlus r₁ else muMinus r₁) * (if !b₂ then muPlus r₂ else muMinus r₂) *
          pStage2Maj2Kernel outU r₁ r₂ out₁ out₂ := fun b₁ b₂ ↦
    colMark_sum_pair dir (!b₁) (!b₂) (fun r₁ r₂ ↦ pStage2Maj2Kernel outU r₁ r₂ out₁ out₂)
  simp_rw [stage1_cat_mass, hcp]
  rw [← (pStage2Maj2Kernel_valid outU).2.2.2 out₁ out₂]
  simp only [Fintype.sum_bool, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
  simp only [pairInputLaw]
  generalize pStage2Maj2Kernel outU r₁ r₂ out₁ out₂ = k
  generalize targetLaw .F outU = tF
  generalize aPost outU = aP
  generalize bPost outU = bP
  generalize cPost outU = cP
  generalize muPlus r₁ = p1
  generalize muMinus r₁ = m1
  generalize muPlus r₂ = p2
  generalize muMinus r₂ = m2
  ring

theorem pUncond_maj1_left_pushforward (dir : Bool) (outV : Mark0) :
    (∑ b₁ : Bool, ∑ b₂ : Bool, catWeight b₁ b₂ *
      ∑ v0 : Bool, ∑ v1 : Bool,
        colProb v0 v1 * pUncondMaj1Kernel (colMark dir (!b₁) v0 v1) outV) =
      targetLaw .F outV := by
  revert dir outV; decide +kernel

theorem pUncond_maj1_right_pushforward (dir : Bool) (outV : Mark0) :
    (∑ b₁ : Bool, ∑ b₂ : Bool, catWeight b₁ b₂ *
      ∑ v0 : Bool, ∑ v1 : Bool,
        colProb v0 v1 * pUncondMaj1Kernel (colMark dir (!b₂) v0 v1) outV) =
      targetLaw .F outV := by
  revert dir outV; decide +kernel

theorem pUncond_maj2_pushforward (dir : Bool) (out₁ out₂ : Mark0) :
    (∑ b₁ : Bool, ∑ b₂ : Bool, catWeight b₁ b₂ *
      ∑ a0 : Bool, ∑ a1 : Bool, ∑ c0 : Bool, ∑ c1 : Bool,
        colProb a0 a1 * colProb c0 c1 *
          pUncondMaj2Kernel (colMark dir (!b₁) a0 a1) (colMark dir (!b₂) c0 c1) out₁ out₂) =
      prodTarget .F out₁ out₂ := by
  have hcp : ∀ b₁ b₂ : Bool,
      (∑ a0 : Bool, ∑ a1 : Bool, ∑ c0 : Bool, ∑ c1 : Bool,
        colProb a0 a1 * colProb c0 c1 *
          pUncondMaj2Kernel (colMark dir (!b₁) a0 a1) (colMark dir (!b₂) c0 c1) out₁ out₂) =
      ∑ r₁ : Mark0, ∑ r₂ : Mark0,
        (if !b₁ then muPlus r₁ else muMinus r₁) * (if !b₂ then muPlus r₂ else muMinus r₂) *
          pUncondMaj2Kernel r₁ r₂ out₁ out₂ := fun b₁ b₂ ↦
    colMark_sum_pair dir (!b₁) (!b₂) (fun r₁ r₂ ↦ pUncondMaj2Kernel r₁ r₂ out₁ out₂)
  simp_rw [hcp]
  rw [← pUncondMaj2Kernel_valid.2.2.2 out₁ out₂]
  simp only [Fintype.sum_bool, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    catWeight, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r₁ _ ↦ Finset.sum_congr rfl fun r₂ _ ↦ ?_
  simp only [pairInputLaw]
  generalize pUncondMaj2Kernel r₁ r₂ out₁ out₂ = k
  generalize muPlus r₁ = p1
  generalize muMinus r₁ = m1
  generalize muPlus r₂ = p2
  generalize muMinus r₂ = m2
  ring

theorem sum_catWeight : ∑ b₁ : Bool, ∑ b₂ : Bool, catWeight b₁ b₂ = 1 := by
  decide +kernel

end SquareSite.Comparison.PairType
