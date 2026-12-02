module

public import SquareSite.Core.Base
public import SquareSite.Lower.TwoTypeParams
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! ### Physical layer transitions and batch coupling kernels

Connects the abstract two-type rational kernels in `TwoTypeParams` to the physical two-layer
column graph `layerAdjacent` in `SquareSite.Core.Base`. Proves:
1. Reachable marks computed from open sites in a fresh child column are genuinely reachable
   in `layerAdjacent` from any retained parent mark.
2. Independent Bernoulli(`p₀`) layer sites induce the exact laws `μ_+` and `μ_-`.
3. Combining the minority coupling (conditioned on `m = W` vs `m ≠ W`) with the majority
   coupling (0, 1, or 2 slots) gives an exact monotone probability kernel whose averaged
   pushforward equals the target product law on bits, ordering coin, and retained marks. -/

@[expose] public section

open scoped BigOperators

namespace SquareSite.Comparison.TwoType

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

/-- Definitional test for whether a mark is `W`. -/
def Mark.isW : Mark → Bool
  | .W => true
  | .S => false
  | .C => false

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

theorem colMark_law_plus (childDir : Bool) (r : Mark0) :
    (∑ b0 : Bool, ∑ b1 : Bool, if colMark childDir true b0 b1 = r then colProb b0 b1 else 0) =
      muPlus r := by
  revert childDir r; decide +kernel

theorem colMark_law_minus (childDir : Bool) (r : Mark0) :
    (∑ b0 : Bool, ∑ b1 : Bool, if colMark childDir false b0 b1 = r then colProb b0 b1 else 0) =
      muMinus r := by
  revert childDir r; decide +kernel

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

/-- Physical reachability along a majority step: every layer in `colMark dir (favorableMaj m) b0 b1`
is open and connected to `((0, 0), 0)` whenever the parent's retained layers are. -/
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

/-- Physical reachability along a minority step: every layer in
`colMark (!dir) (favorableMin m) b0 b1` is open and connected to `((0, 0), 0)`. -/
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

/-! #### Averaged single-column and pair-column identities over physical layer bits -/

/-- Conditional minority kernel given parent type `typ` and whether parent is `W`. -/
def minKernel (typ : SlotType) (isW : Bool) (r out : Mark0) : ℚ :=
  if isW then
    singleKernel 1 .L r out
  else
    singleKernel (match typ with | .F => zMinF | .L => zMinL) .L r out

/-- Single majority child kernel given parent type `typ`. -/
def maj1Kernel (typ : SlotType) (r out : Mark0) : ℚ :=
  singleKernel (match typ with | .F => zMajF | .L => zMajL) .F r out

/-- Root child kernel (`z = 1`, target `F`). -/
def rootChildKernel (r out : Mark0) : ℚ :=
  singleKernel 1 .F r out

theorem minKernel_nonneg (typ : SlotType) (isW : Bool) (r out : Mark0) :
    0 ≤ minKernel typ isW r out := by
  revert typ isW r out; decide +kernel

theorem minKernel_row_sum (typ : SlotType) (isW : Bool) (r : Mark0) :
    ∑ out : Mark0, minKernel typ isW r out = 1 := by
  revert typ isW r; decide +kernel

theorem minKernel_monotone (typ : SlotType) (isW : Bool) (r out : Mark0) :
    minKernel typ isW r out ≠ 0 → Mark0.le out r = true := by
  revert typ isW r out; decide +kernel

theorem maj1Kernel_nonneg (typ : SlotType) (r out : Mark0) :
    0 ≤ maj1Kernel typ r out := by
  revert typ r out; decide +kernel

theorem maj1Kernel_row_sum (typ : SlotType) (r : Mark0) :
    ∑ out : Mark0, maj1Kernel typ r out = 1 := by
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

/-- Root child averaged pushforward over physical column bits equals `targetLaw .F`. -/
theorem rootChild_pushforward (childDir : Bool) (out : Mark0) :
    (∑ b0 : Bool, ∑ b1 : Bool,
      colProb b0 b1 * rootChildKernel (colMark childDir true b0 b1) out) =
      targetLaw .F out := by
  revert childDir out; decide +kernel

/-- Minority child pushforward conditional on `m = W` equals `targetLaw .L`. -/
theorem min_pushforward_W (typ : SlotType) (childDir : Bool) (out : Mark0) :
    (∑ b0 : Bool, ∑ b1 : Bool,
      colProb b0 b1 * minKernel typ true (colMark childDir (favorableMin .W) b0 b1) out) =
      targetLaw .L out := by
  revert typ childDir out; decide +kernel

/-- Minority child pushforward conditional on `m ∈ {S, C}` equals `(1 - u) * targetLaw .L`. -/
theorem min_pushforward_notW (typ : SlotType) (childDir : Bool) (out : Mark0) :
    (typeLaw typ .S *
        ∑ b0 : Bool, ∑ b1 : Bool,
          colProb b0 b1 * minKernel typ false (colMark childDir (favorableMin .S) b0 b1) out +
      typeLaw typ .C *
        ∑ b0 : Bool, ∑ b1 : Bool,
          colProb b0 b1 * minKernel typ false (colMark childDir (favorableMin .C) b0 b1) out) =
      (typeLaw typ .S + typeLaw typ .C) * targetLaw .L out := by
  revert typ childDir out; decide +kernel

/-- Single majority child averaged over parent type `typ` and physical bits equals `targetLaw .F`. -/
theorem maj1_pushforward (typ : SlotType) (dir : Bool) (out : Mark0) :
    (∑ m : Mark, typeLaw typ m *
      ∑ b0 : Bool, ∑ b1 : Bool,
        colProb b0 b1 * maj1Kernel typ (colMark dir (favorableMaj m) b0 b1) out) =
      targetLaw .F out := by
  revert typ dir out; decide +kernel

/-- Two majority children of an `F` parent averaged over parent mark and physical bits
equals `pairTargetOrd`. -/
theorem maj2_pushforward (dir : Bool) (out₁ out₂ : Mark0) (ord : Bool) :
    (∑ m : Mark, typeLaw .F m *
      ∑ b0 : Bool, ∑ b1 : Bool, ∑ c0 : Bool, ∑ c1 : Bool,
        colProb b0 b1 * colProb c0 c1 *
          pairKernel (colMark dir (favorableMaj m) b0 b1)
            (colMark dir (favorableMaj m) c0 c1) out₁ out₂ ord) =
      pairTargetOrd out₁ out₂ ord := by
  revert dir out₁ out₂ ord; decide +kernel

/-- Separating the minority child (Section 3): for 1 majority + 1 minority child,
averaging over parent mark `m ~ typeLaw typ` and independent physical column bits yields
the exact product `targetLaw .F outMaj * targetLaw .L outMin`. -/
theorem maj1_min1_pushforward (typ : SlotType) (dir : Bool) (outMaj outMin : Mark0) :
    (∑ m : Mark, typeLaw typ m *
      (∑ b0 : Bool, ∑ b1 : Bool,
        colProb b0 b1 * maj1Kernel typ (colMark dir (favorableMaj m) b0 b1) outMaj) *
      (∑ c0 : Bool, ∑ c1 : Bool,
        colProb c0 c1 * minKernel typ m.isW (colMark (!dir) (favorableMin m) c0 c1) outMin)) =
      targetLaw .F outMaj * targetLaw .L outMin := by
  have h1 :
      (∑ m : Mark, typeLaw typ m *
        (∑ b0 : Bool, ∑ b1 : Bool,
          colProb b0 b1 * maj1Kernel typ (colMark dir (favorableMaj m) b0 b1) outMaj) *
        (∑ c0 : Bool, ∑ c1 : Bool,
          colProb c0 c1 * minKernel typ m.isW (colMark (!dir) (favorableMin m) c0 c1) outMin)) =
      typeLaw typ .W *
        (∑ b0 : Bool, ∑ b1 : Bool,
          colProb b0 b1 * maj1Kernel typ (colMark dir false b0 b1) outMaj) *
        (∑ c0 : Bool, ∑ c1 : Bool,
          colProb c0 c1 * minKernel typ true (colMark (!dir) (favorableMin .W) c0 c1) outMin) +
      (∑ b0 : Bool, ∑ b1 : Bool,
          colProb b0 b1 * maj1Kernel typ (colMark dir true b0 b1) outMaj) *
        (typeLaw typ .S *
          (∑ c0 : Bool, ∑ c1 : Bool,
            colProb c0 c1 * minKernel typ false (colMark (!dir) (favorableMin .S) c0 c1) outMin) +
        typeLaw typ .C *
          (∑ c0 : Bool, ∑ c1 : Bool,
            colProb c0 c1 * minKernel typ false (colMark (!dir) (favorableMin .C) c0 c1) outMin)) := by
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
      congr 1
      linarith

/-- Separating the minority child for 2 majority + 1 minority child of an `F` parent:
averaging over `m ~ typeLaw .F` and independent physical column bits yields
`pairTargetOrd out₁ out₂ ord * targetLaw .L outMin`. -/
theorem maj2_min1_pushforward (dir : Bool) (out₁ out₂ outMin : Mark0) (ord : Bool) :
    (∑ m : Mark, typeLaw .F m *
      (∑ b0 : Bool, ∑ b1 : Bool, ∑ c0 : Bool, ∑ c1 : Bool,
        colProb b0 b1 * colProb c0 c1 *
          pairKernel (colMark dir (favorableMaj m) b0 b1)
            (colMark dir (favorableMaj m) c0 c1) out₁ out₂ ord) *
      (∑ d0 : Bool, ∑ d1 : Bool,
        colProb d0 d1 * minKernel .F m.isW (colMark (!dir) (favorableMin m) d0 d1) outMin)) =
      pairTargetOrd out₁ out₂ ord * targetLaw .L outMin := by
  have h1 :
      (∑ m : Mark, typeLaw .F m *
        (∑ b0 : Bool, ∑ b1 : Bool, ∑ c0 : Bool, ∑ c1 : Bool,
          colProb b0 b1 * colProb c0 c1 *
            pairKernel (colMark dir (favorableMaj m) b0 b1)
              (colMark dir (favorableMaj m) c0 c1) out₁ out₂ ord) *
        (∑ d0 : Bool, ∑ d1 : Bool,
          colProb d0 d1 * minKernel .F m.isW (colMark (!dir) (favorableMin m) d0 d1) outMin)) =
      typeLaw .F .W *
        (∑ b0 : Bool, ∑ b1 : Bool, ∑ c0 : Bool, ∑ c1 : Bool,
          colProb b0 b1 * colProb c0 c1 *
            pairKernel (colMark dir false b0 b1) (colMark dir false c0 c1) out₁ out₂ ord) *
        (∑ d0 : Bool, ∑ d1 : Bool,
          colProb d0 d1 * minKernel .F true (colMark (!dir) (favorableMin .W) d0 d1) outMin) +
      (∑ b0 : Bool, ∑ b1 : Bool, ∑ c0 : Bool, ∑ c1 : Bool,
          colProb b0 b1 * colProb c0 c1 *
            pairKernel (colMark dir true b0 b1) (colMark dir true c0 c1) out₁ out₂ ord) *
        (typeLaw .F .S *
          (∑ d0 : Bool, ∑ d1 : Bool,
            colProb d0 d1 * minKernel .F false (colMark (!dir) (favorableMin .S) d0 d1) outMin) +
        typeLaw .F .C *
          (∑ d0 : Bool, ∑ d1 : Bool,
            colProb d0 d1 * minKernel .F false (colMark (!dir) (favorableMin .C) d0 d1) outMin)) := by
    have : (Finset.univ : Finset Mark) = {.W, .S, .C} := rfl
    rw [this]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      favorableMaj, Mark.isW, reduceCtorEq, or_self, not_false_eq_true]
    ring
  rw [h1, min_pushforward_W, min_pushforward_notW]
  have h2 := maj2_pushforward dir out₁ out₂ ord
  have : (Finset.univ : Finset Mark) = {.W, .S, .C} := rfl
  rw [this] at h2
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    favorableMaj, reduceCtorEq, or_self, not_false_eq_true] at h2
  calc
    _ = (typeLaw .F .W *
          (∑ b0 : Bool, ∑ b1 : Bool, ∑ c0 : Bool, ∑ c1 : Bool,
            colProb b0 b1 * colProb c0 c1 *
              pairKernel (colMark dir false b0 b1) (colMark dir false c0 c1) out₁ out₂ ord) +
        (typeLaw .F .S + typeLaw .F .C) *
          (∑ b0 : Bool, ∑ b1 : Bool, ∑ c0 : Bool, ∑ c1 : Bool,
            colProb b0 b1 * colProb c0 c1 *
              pairKernel (colMark dir true b0 b1) (colMark dir true c0 c1) out₁ out₂ ord)) *
        targetLaw .L outMin := by ring
    _ = pairTargetOrd out₁ out₂ ord * targetLaw .L outMin := by
      congr 1
      linarith

/-- Pure minority child (0 majority slots): averaging over `m ~ typeLaw typ` and physical bits
equals `targetLaw .L`. -/
theorem min1_pushforward (typ : SlotType) (dir : Bool) (outMin : Mark0) :
    (∑ m : Mark, typeLaw typ m *
      ∑ d0 : Bool, ∑ d1 : Bool,
        colProb d0 d1 * minKernel typ m.isW (colMark (!dir) (favorableMin m) d0 d1) outMin) =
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

end SquareSite.Comparison.TwoType
