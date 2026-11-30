module

public import SquareSite.Duality.Crossing
public import SquareSite.Duality.Local
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.WalkCounting
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Planar duality on rectangles (existence half)

For every colouring of the board `[0,m] × [0,n]` there is an open nearest-neighbour
left-right crossing or a closed `*`-crossing from the bottom row to the top row.

Proof (a Gale/Hex-style parity argument, adapted to the square lattice with the
nearest-neighbour/matching pair). Surround the board by a frame: the columns `x = -1` and
`x = m+1` are open, the rows `y = -1` and `y = n+1` (between them) are closed. Consider the
unit edges of the framed box whose endpoints have different colours (*mixed* edges). In every
unit cell the mixed sides come in pairs: if the cell has two mixed sides they are paired; a
checkerboard cell has four mixed sides and these are paired around the two open corners.
Joining paired sides gives a graph on mixed edges in which every edge has degree equal to the
number of cells of the box containing it. So all degrees are `0` or `2` except for the four
mixed edges of the outer frame, which have degree `1`. By the handshake lemma the connected
component of the bottom-left frame edge contains another odd-degree edge. Along a component,
open endpoints are joined by open nearest-neighbour paths and closed endpoints by closed
`*`-paths (checked cell by cell). The three possible partners give an open left-right or a
closed bottom-top crossing of the framed box, which restricts to a crossing of the board. -/

@[expose] public section

namespace SquareSite.Duality

open SquareSite.Comparison Finset

abbrev Edge := Site × Bool

/-- Corners of the unit cell with lower-left corner `c`, counter-clockwise. -/
def corner (c : Site) : Fin 4 → Site :=
  ![c, (c.1+1, c.2), (c.1+1, c.2+1), (c.1, c.2+1)]

/-- Sides of the unit cell; side `i` joins corners `i` and `i+1`. An edge `(p, false)` is the
horizontal edge from `p` to `p + (1,0)`; `(p, true)` the vertical edge from `p` to `p + (0,1)`. -/
def side (c : Site) : Fin 4 → Edge :=
  ![(c, false), ((c.1+1, c.2), true), ((c.1, c.2+1), false), (c, true)]

def ep0 (e : Edge) : Site := e.1
def ep1 (e : Edge) : Site := if e.2 then (e.1.1, e.1.2+1) else (e.1.1+1, e.1.2)

/-- The other cell containing an edge besides the one with the same base point. -/
def otherCell (e : Edge) : Site := if e.2 then (e.1.1-1, e.1.2) else (e.1.1, e.1.2-1)

/-- Cells of the framed box `[-1,m+1] × [-1,n+1]`, indexed by lower-left corners. -/
def cells (m n : ℕ) : Finset Site := Finset.Icc (-1 : ℤ) m ×ˢ Finset.Icc (-1 : ℤ) n

def edgesFS (m n : ℕ) : Finset Edge := (cells m n).biUnion fun c ↦ Finset.univ.image (side c)

def inBox (m n : ℕ) (v : Site) : Prop :=
  -1 ≤ v.1 ∧ v.1 ≤ (m : ℤ)+1 ∧ -1 ≤ v.2 ∧ v.2 ≤ (n : ℤ)+1

/-- The colouring of the framed box: open side columns, closed top and bottom rows. -/
def aug (c : Site → Bool) (m n : ℕ) (v : Site) : Bool :=
  if v.1 = -1 ∨ v.1 = (m : ℤ)+1 then true else if v.2 = -1 ∨ v.2 = (n : ℤ)+1 then false else c v

def colorsAt (col : Site → Bool) (c : Site) : Fin 4 → Bool := fun i ↦ col (corner c i)

def openEndG (col : Site → Bool) (e : Edge) : Site := if col (ep0 e) then ep0 e else ep1 e
def closedEndG (col : Site → Bool) (e : Edge) : Site := if col (ep0 e) then ep1 e else ep0 e
def mixedG (col : Site → Bool) (e : Edge) : Prop := col (ep0 e) ≠ col (ep1 e)

def sideIndex (c : Site) (e : Edge) : Fin 4 :=
  if side c 0 = e then 0 else if side c 1 = e then 1 else if side c 2 = e then 2 else 3

def partnerIndex (b : Fin 4 → Bool) (i : Fin 4) : Fin 4 :=
  if pairB b i 0 then 0 else if pairB b i 1 then 1 else if pairB b i 2 then 2 else 3

/-- Mixed-edge pairing graph on the edges of the framed box. -/
def pairGraph (col : Site → Bool) (m n : ℕ) : SimpleGraph {e // e ∈ edgesFS m n} where
  Adj e f := e ≠ f ∧ ∃ c ∈ cells m n, ∃ i j, side c i = e.1 ∧ side c j = f.1 ∧
    pairB (colorsAt col c) i j = true
  symm := fun _ _ ⟨h, c, hc, i, j, hi, hj, hp⟩ ↦
    ⟨h.symm, c, hc, j, i, hj, hi, by rw [pairB_symm]; exact hp⟩
  loopless := fun _ h ↦ h.1 rfl

/-- Open nearest-neighbour connection inside the framed box. -/
def openConn (col : Site → Bool) (m n : ℕ) : Site → Site → Prop :=
  Relation.ReflTransGen fun u v ↦ v ∈ neighbors u ∧ inBox m n v ∧ col v = true

/-- Closed `*`-connection inside the framed box. -/
def closedConn (col : Site → Bool) (m n : ℕ) : Site → Site → Prop :=
  Relation.ReflTransGen fun u v ↦ matchingAdjacent u v ∧ inBox m n v ∧ col v = false

/-! ### Cell geometry -/

theorem side_ends (c : Site) (i : Fin 4) :
    (i.val < 2 → ep0 (side c i) = corner c i ∧ ep1 (side c i) = corner c (i+1)) ∧
    (2 ≤ i.val → ep0 (side c i) = corner c (i+1) ∧ ep1 (side c i) = corner c i) := by
  fin_cases i <;> simp [side, corner, ep0, ep1] <;> rfl

theorem openEndG_side (col : Site → Bool) (c : Site) (i : Fin 4)
    (h : mixedB (colorsAt col c) i = true) :
    openEndG col (side c i) = corner c (openEnd (colorsAt col c) i) ∧
    closedEndG col (side c i) = corner c (closedEnd (colorsAt col c) i) := by
  have hs := side_ends c i
  simp only [mixedB, colorsAt, bne_iff_ne, ne_eq] at h
  by_cases hi : i.val < 2
  · obtain ⟨h0, h1⟩ := hs.1 hi
    simp only [openEndG, closedEndG, openEnd, closedEnd, colorsAt, h0, h1]
    cases hb : col (corner c i) <;> simp
  · obtain ⟨h0, h1⟩ := hs.2 (by omega)
    simp only [openEndG, closedEndG, openEnd, closedEnd, colorsAt, h0, h1]
    cases hb : col (corner c i) <;> cases hb' : col (corner c (i+1)) <;> simp_all

theorem mixed_side (col : Site → Bool) (c : Site) (i : Fin 4) :
    mixedB (colorsAt col c) i = true ↔ mixedG col (side c i) := by
  have hs := side_ends c i
  simp only [mixedB, colorsAt, bne_iff_ne, ne_eq, mixedG]
  by_cases hi : i.val < 2
  · obtain ⟨h0, h1⟩ := hs.1 hi; rw [h0, h1]
  · obtain ⟨h0, h1⟩ := hs.2 (by omega); rw [h0, h1]; exact ⟨fun h e ↦ h e.symm, fun h e ↦ h e.symm⟩

theorem side_inj (c : Site) {i j : Fin 4} (h : side c i = side c j) : i = j := by
  fin_cases i <;> fin_cases j <;> simp_all [side, Prod.ext_iff] <;> omega

theorem side_cell {c : Site} {i : Fin 4} {e : Edge} (h : side c i = e) :
    c = e.1 ∨ c = otherCell e := by
  subst h
  fin_cases i <;> simp [side, otherCell, Prod.ext_iff]

theorem side_of_cell (e : Edge) : (∃ i, side e.1 i = e) ∧ ∃ i, side (otherCell e) i = e := by
  obtain ⟨⟨x, y⟩, d⟩ := e
  cases d
  · exact ⟨⟨0, by simp [side]⟩, ⟨2, by simp [side, otherCell]⟩⟩
  · exact ⟨⟨3, by simp [side]⟩, ⟨1, by simp [side, otherCell]⟩⟩

theorem otherCell_ne (e : Edge) : e.1 ≠ otherCell e := by
  obtain ⟨⟨x, y⟩, d⟩ := e
  cases d <;> simp [otherCell]

theorem two_cells {c₁ c₂ : Site} {i₁ i₂ j₁ j₂ : Fin 4}
    (he : side c₂ i₂ = side c₁ i₁) (hf : side c₂ j₂ = side c₁ j₁) (hne : i₁ ≠ j₁) :
    c₁ = c₂ := by
  obtain ⟨x, y⟩ := c₁
  obtain ⟨z, w⟩ := c₂
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp_all [side, Prod.ext_iff] <;> omega

theorem sideIndex_spec {c : Site} {i : Fin 4} {e : Edge} (h : side c i = e) :
    sideIndex c e = i := by
  subst h
  apply side_inj c
  unfold sideIndex
  split_ifs with h0 h1 h2 <;> first | exact h0 | exact h1 | exact h2 | skip
  have := side_inj c (show side c i = side c i from rfl)
  fin_cases i <;> simp_all

theorem partnerIndex_spec : ∀ (b : Fin 4 → Bool) (i : Fin 4), mixedB b i = true →
    pairB b i (partnerIndex b i) = true := by
  unfold partnerIndex; decide

theorem corner_mem_box {m n : ℕ} {c : Site} (hc : c ∈ cells m n) (k : Fin 4) :
    inBox m n (corner c k) := by
  simp only [cells, Finset.mem_product, Finset.mem_Icc] at hc
  obtain ⟨x, y⟩ := c
  fin_cases k <;> simp [corner, inBox] <;> omega

theorem corner_neighbor (c : Site) (k : Fin 4) : corner c (k+1) ∈ neighbors (corner c k) := by
  obtain ⟨x, y⟩ := c
  fin_cases k <;> simp [corner, neighbors] <;> first | rfl | decide | omega | skip

theorem corner_neighbor' (c : Site) (k : Fin 4) : corner c k ∈ neighbors (corner c (k+1)) := by
  obtain ⟨x, y⟩ := c
  fin_cases k <;> simp [corner, neighbors] <;> first | rfl | decide | omega | skip

theorem corner_matching (c : Site) {k l : Fin 4} (h : k ≠ l) :
    matchingAdjacent (corner c k) (corner c l) := by
  obtain ⟨x, y⟩ := c
  fin_cases k <;> fin_cases l <;> simp_all [corner, matchingAdjacent, Prod.ext_iff] <;> omega

end SquareSite.Duality
