module

public import SquareSite.Duality.Crossing
public import SquareSite.Duality.Local
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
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
  symm := ⟨fun _ _ ⟨h, c, hc, i, j, hi, hj, hp⟩ ↦
    ⟨h.symm, c, hc, j, i, hj, hi, by rw [pairB_symm]; exact hp⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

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
    by_cases hb : col (corner c i) = true <;> simp [hb]
  · obtain ⟨h0, h1⟩ := hs.2 (by omega)
    simp only [openEndG, closedEndG, openEnd, closedEnd, colorsAt, h0, h1]
    by_cases hb : col (corner c i) = true <;> by_cases hb' : col (corner c (i+1)) = true <;>
      simp_all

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
  fin_cases i <;> simp [side, otherCell, Prod.ext_iff] <;> omega

theorem side_of_cell (e : Edge) : (∃ i, side e.1 i = e) ∧ ∃ i, side (otherCell e) i = e := by
  obtain ⟨⟨x, y⟩, d⟩ := e
  cases d
  · exact ⟨⟨0, by simp [side]⟩, ⟨2, by simp [side, otherCell]⟩⟩
  · exact ⟨⟨3, by simp [side]⟩, ⟨1, by simp [side, otherCell]⟩⟩

theorem otherCell_ne (e : Edge) : e.1 ≠ otherCell e := by
  obtain ⟨⟨x, y⟩, d⟩ := e
  cases d <;> simp [otherCell] <;> omega

theorem two_cells {c₁ c₂ : Site} {i₁ i₂ j₁ j₂ : Fin 4}
    (he : side c₂ i₂ = side c₁ i₁) (hf : side c₂ j₂ = side c₁ j₁) (hne : i₁ ≠ j₁) :
    c₁ = c₂ := by
  obtain ⟨x, y⟩ := c₁
  obtain ⟨z, w⟩ := c₂
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [side, Prod.ext_iff] at he hf hne ⊢ <;> omega

theorem sideIndex_spec {c : Site} {i : Fin 4} {e : Edge} (h : side c i = e) :
    sideIndex c e = i := by
  subst h
  obtain ⟨x, y⟩ := c
  fin_cases i <;> simp [sideIndex, side, Prod.ext_iff] <;> omega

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


/-! ### Degrees in the pairing graph -/

def cellsOf (m n : ℕ) (e : Edge) : Finset Site :=
  (cells m n).filter fun c ↦ ∃ i, side c i = e

def partner (col : Site → Bool) (c : Site) (e : Edge) : Edge :=
  side c (partnerIndex (colorsAt col c) (sideIndex c e))

theorem side_mem_edges {m n : ℕ} {c : Site} (hc : c ∈ cells m n) (i : Fin 4) :
    side c i ∈ edgesFS m n := by
  simp only [edgesFS, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨c, hc, i, rfl⟩

open Classical in
theorem degree_eq (col : Site → Bool) (m n : ℕ) (e : {e // e ∈ edgesFS m n}) :
    (pairGraph col m n).degree e = if mixedG col e.1 then (cellsOf m n e.1).card else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  split_ifs with hmix
  · symm
    refine Finset.card_bij
      (fun c hc ↦ ⟨partner col c e.1, side_mem_edges (Finset.mem_filter.1 hc).1 _⟩) ?_ ?_ ?_
    · intro c hc
      obtain ⟨hc, i, hi⟩ := Finset.mem_filter.1 hc
      have hm : mixedB (colorsAt col c) i = true := (mixed_side col c i).2 (by rw [hi]; exact hmix)
      have hp := partnerIndex_spec _ i hm
      rw [SimpleGraph.mem_neighborFinset]
      refine ⟨fun h ↦ ?_, c, hc, i, _, hi, ?_, hp⟩
      · have h' := congrArg Subtype.val h
        simp only [partner, sideIndex_spec hi] at h'
        exact pairB_ne _ _ _ hp (side_inj c (hi.trans h'))
      · simp only [partner, sideIndex_spec hi]
    · intro c₁ hc₁ c₂ hc₂ h
      obtain ⟨-, i₁, hi₁⟩ := Finset.mem_filter.1 hc₁
      obtain ⟨-, i₂, hi₂⟩ := Finset.mem_filter.1 hc₂
      have h' := congrArg Subtype.val h
      simp only [partner, sideIndex_spec hi₁, sideIndex_spec hi₂] at h'
      have hm := (mixed_side col c₁ i₁).2 (by rw [hi₁]; exact hmix)
      exact two_cells (hi₂.trans hi₁.symm) h'.symm (pairB_ne _ _ _ (partnerIndex_spec _ _ hm))
    · intro f hf
      rw [SimpleGraph.mem_neighborFinset] at hf
      obtain ⟨-, c, hc, i, j, hi, hj, hp⟩ := hf
      refine ⟨c, Finset.mem_filter.2 ⟨hc, i, hi⟩, Subtype.ext ?_⟩
      have hm := (pairB_mixed _ _ _ hp).1
      simp only [partner, sideIndex_spec hi]
      rw [pairB_unique _ _ _ _ (partnerIndex_spec _ _ hm) hp, hj]
  · rw [Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro f hf
    rw [SimpleGraph.mem_neighborFinset] at hf
    obtain ⟨-, c, hc, i, j, hi, hj, hp⟩ := hf
    exact hmix (hi ▸ (mixed_side col c i).1 (pairB_mixed _ _ _ hp).1)

theorem cellsOf_eq (m n : ℕ) (e : Edge) :
    cellsOf m n e = ({e.1, otherCell e} : Finset Site).filter (· ∈ cells m n) := by
  ext c
  simp only [cellsOf, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hc, i, hi⟩; exact ⟨side_cell hi, hc⟩
  · rintro ⟨h | h, hc⟩ <;> subst h
    · exact ⟨hc, (side_of_cell e).1⟩
    · exact ⟨hc, (side_of_cell e).2⟩

theorem odd_card_pair {a b : Site} (hab : a ≠ b) (s : Finset Site)
    (h : Odd (({a, b} : Finset Site).filter (· ∈ s)).card) :
    (a ∈ s ∧ b ∉ s) ∨ (a ∉ s ∧ b ∈ s) := by
  rw [Finset.filter_insert, Finset.filter_singleton] at h
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s <;> simp_all [Finset.card_insert_of_notMem, Nat.odd_iff]

/-- A finite graph: the component of an odd-degree vertex contains another one. -/
theorem exists_odd_reachable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (h : Odd (G.degree v)) : ∃ w, w ≠ v ∧ G.Reachable v w ∧ Odd (G.degree w) := by
  classical
  let G' : SimpleGraph V :=
    { Adj := fun a b ↦ G.Adj a b ∧ G.Reachable v a
      symm := ⟨fun a b ⟨hab, hr⟩ ↦ ⟨hab.symm, hr.trans hab.reachable⟩⟩
      loopless := ⟨fun a h ↦ G.ne_of_adj h.1 rfl⟩ }
  have hdeg : ∀ a, G'.degree a = if G.Reachable v a then G.degree a else 0 := by
    intro a
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    split_ifs with hr
    · congr 1
      ext b
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hr⟩⟩
    · rw [Finset.card_eq_zero]
      apply Finset.eq_empty_of_forall_notMem
      intro b hb
      rw [SimpleGraph.mem_neighborFinset] at hb
      exact hr hb.2
  have hv : Odd (G'.degree v) := by
    rw [hdeg, if_pos (SimpleGraph.Reachable.refl v)]; exact h
  obtain ⟨w, hw, hodd⟩ := G'.exists_ne_odd_degree_of_exists_odd_degree v hv
  rw [hdeg] at hodd
  split_ifs at hodd with hr
  · exact ⟨w, hw, hr, hodd⟩
  · exact absurd hodd (by decide)

/-! ### Odd-degree edges of the framed box -/

theorem aug_true {c : Site → Bool} {m n : ℕ} {v : Site} (h : aug c m n v = true)
    (h1 : v.1 ≠ -1) (h2 : v.1 ≠ (m : ℤ)+1) : c v = true ∧ v.2 ≠ -1 ∧ v.2 ≠ (n : ℤ)+1 := by
  unfold aug at h
  by_cases ha : v.1 = -1 ∨ v.1 = (m : ℤ)+1
  · exact absurd ha (by omega)
  · rw [if_neg ha] at h
    by_cases hb : v.2 = -1 ∨ v.2 = (n : ℤ)+1
    · rw [if_pos hb] at h; exact absurd h (by decide)
    · rw [if_neg hb] at h; exact ⟨h, fun e ↦ hb (.inl e), fun e ↦ hb (.inr e)⟩

theorem aug_false {c : Site → Bool} {m n : ℕ} {v : Site} (h : aug c m n v = false) :
    v.1 ≠ -1 ∧ v.1 ≠ (m : ℤ)+1 ∧ (v.2 = -1 ∨ v.2 = (n : ℤ)+1 ∨ c v = false) := by
  unfold aug at h
  by_cases ha : v.1 = -1 ∨ v.1 = (m : ℤ)+1
  · rw [if_pos ha] at h; exact absurd h (by decide)
  · rw [if_neg ha] at h
    refine ⟨fun e ↦ ha (.inl e), fun e ↦ ha (.inr e), ?_⟩
    by_cases hb : v.2 = -1 ∨ v.2 = (n : ℤ)+1
    · rcases hb with hb | hb
      · exact .inl hb
      · exact .inr (.inl hb)
    · rw [if_neg hb] at h; exact .inr (.inr h)

theorem odd_edges (c : Site → Bool) (m n : ℕ) (e : Edge) (hmix : mixedG (aug c m n) e)
    (hodd : (e.1 ∈ cells m n ∧ otherCell e ∉ cells m n) ∨
      (e.1 ∉ cells m n ∧ otherCell e ∈ cells m n)) :
    e = (((m : ℤ), -1), false) ∨ e = ((-1, (n : ℤ)+1), false) ∨
      e = (((m : ℤ), (n : ℤ)+1), false) ∨ e = ((-1, -1), false) := by
  obtain ⟨⟨x, y⟩, d⟩ := e
  simp only [mixedG, ep0, ep1, otherCell, cells, Finset.mem_product, Finset.mem_Icc] at hmix hodd
  cases d <;> simp only [Bool.false_eq_true, if_false, if_true, Prod.mk.injEq, and_true,
    reduceCtorEq, and_false, or_false] at hmix hodd ⊢ <;> unfold aug at hmix <;>
    split_ifs at hmix <;> simp_all <;> omega

/-! ### Links along the pairing graph -/

theorem adj_links {col : Site → Bool} {m n : ℕ} {e f : {e // e ∈ edgesFS m n}}
    (h : (pairGraph col m n).Adj e f) :
    openConn col m n (openEndG col e.1) (openEndG col f.1) ∧
      closedConn col m n (closedEndG col e.1) (closedEndG col f.1) := by
  obtain ⟨-, c, hc, i, j, hi, hj, hp⟩ := h
  obtain ⟨hmi, hmj⟩ := pairB_mixed _ _ _ hp
  rw [← hi, ← hj, (openEndG_side col c i hmi).1, (openEndG_side col c j hmj).1,
    (openEndG_side col c i hmi).2, (openEndG_side col c j hmj).2]
  have hopen := openEnd_open _ j hmj
  have hclosed := closedEnd_closed _ j hmj
  constructor
  · rcases pairB_openLink _ i j hp with h | h | h | ⟨h, h' | h'⟩
    · rw [h]; exact .refl
    · rw [h] at hopen ⊢
      exact .single ⟨corner_neighbor c _, corner_mem_box hc _, hopen⟩
    · refine .single ⟨?_, corner_mem_box hc _, hopen⟩
      rw [h]; exact corner_neighbor' c _
    · have e2 : openEnd (colorsAt col c) j = openEnd (colorsAt col c) i + 1 + 1 := by
        rw [h, add_assoc]; rfl
      refine Relation.ReflTransGen.head ⟨corner_neighbor c _, corner_mem_box hc _, h'⟩
        (.single ⟨?_, corner_mem_box hc _, hopen⟩)
      rw [e2]; exact corner_neighbor c _
    · have e2 : openEnd (colorsAt col c) j = openEnd (colorsAt col c) i - 1 - 1 := by
        rw [h]; generalize openEnd (colorsAt col c) i = k; revert k; decide
      have s1 := corner_neighbor' c (openEnd (colorsAt col c) i - 1)
      rw [sub_add_cancel] at s1
      have s2 := corner_neighbor' c (openEnd (colorsAt col c) i - 1 - 1)
      rw [sub_add_cancel] at s2
      refine Relation.ReflTransGen.head ⟨s1, corner_mem_box hc _, h'⟩
        (.single ⟨?_, corner_mem_box hc _, hopen⟩)
      rw [e2]; exact s2
  · by_cases hkl : closedEnd (colorsAt col c) i = closedEnd (colorsAt col c) j
    · rw [hkl]; exact .refl
    · exact .single ⟨corner_matching c hkl, corner_mem_box hc _, hclosed⟩

theorem reach_links {col : Site → Bool} {m n : ℕ} {e w : {e // e ∈ edgesFS m n}}
    (h : (pairGraph col m n).Reachable e w) :
    openConn col m n (openEndG col e.1) (openEndG col w.1) ∧
      closedConn col m n (closedEndG col e.1) (closedEndG col w.1) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨.refl, .refl⟩
  | tail _ hab ih =>
    exact ⟨Relation.ReflTransGen.trans ih.1 (adj_links hab).1,
      Relation.ReflTransGen.trans ih.2 (adj_links hab).2⟩

/-! ### From the framed box to the board -/

theorem open_extract (c : Site → Bool) (m n : ℕ) {a b : Site} (ha : a.1 = -1)
    (hb : b.1 = (m : ℤ)+1) (h : openConn (aug c m n) m n a b) : openCrossingLR c m n := by
  suffices H : ∀ w, openConn (aug c m n) m n a w → openCrossingLR c m n ∨ w.1 = -1 ∨
      (inBoard m n w ∧ ∃ s, inBoard m n s ∧ s.1 = 0 ∧ c s = true ∧
        Relation.ReflTransGen (openStep c m n) s w) by
    rcases H b h with h | h | ⟨hw, -⟩
    · exact h
    · omega
    · exact absurd hw.2.1 (by omega)
  intro w hw
  induction hw with
  | refl => exact .inr (.inl ha)
  | @tail u v _ hstep ih =>
    obtain ⟨hnb, hbox, hcol⟩ := hstep
    obtain ⟨x, y⟩ := u
    obtain ⟨z, t⟩ := v
    simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hnb
    simp only [inBox] at hbox
    rcases ih with h | hu | ⟨hu, s, hs, hs0, hsc, hpath⟩
    · exact .inl h
    · by_cases hz : z = -1
      · exact .inr (.inl hz)
      · simp only at hu
        have hz0 : z = 0 := by omega
        obtain ⟨hc, h1, h2⟩ := aug_true hcol (by simp; omega) (by simp; omega)
        have hv : inBoard m n (z, t) := by simp only [inBoard]; simp at h1 h2; omega
        exact .inr (.inr ⟨hv, (z, t), hv, hz0, hc, .refl⟩)
    · simp only [inBoard] at hu
      by_cases hz : z = -1
      · exact .inr (.inl hz)
      by_cases hz' : z = (m : ℤ)+1
      · exact .inl ⟨s, (x, y), hs, hs0, hsc, by simp only; omega, hpath⟩
      obtain ⟨hc, h1, h2⟩ := aug_true hcol (by simpa using hz) (by simpa using hz')
      have hv : inBoard m n (z, t) := by simp only [inBoard]; simp at h1 h2; omega
      refine .inr (.inr ⟨hv, s, hs, hs0, hsc, hpath.tail ⟨?_, hv, hc⟩⟩)
      simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      omega

theorem closed_extract (c : Site → Bool) (m n : ℕ) {a b : Site} (ha : a.2 = -1)
    (hb : b.2 = (n : ℤ)+1) (h : closedConn (aug c m n) m n a b) : closedStarCrossingBT c m n := by
  suffices H : ∀ w, closedConn (aug c m n) m n a w → closedStarCrossingBT c m n ∨ w.2 = -1 ∨
      (inBoard m n w ∧ ∃ s, inBoard m n s ∧ s.2 = 0 ∧ c s = false ∧
        Relation.ReflTransGen (closedStarStep c m n) s w) by
    rcases H b h with h | h | ⟨hw, -⟩
    · exact h
    · omega
    · exact absurd hw.2.2.2 (by omega)
  intro w hw
  induction hw with
  | refl => exact .inr (.inl ha)
  | @tail u v _ hstep ih =>
    obtain ⟨hadj, hbox, hcol⟩ := hstep
    obtain ⟨x, y⟩ := u
    obtain ⟨z, t⟩ := v
    simp only [matchingAdjacent, ne_eq, Prod.mk.injEq] at hadj
    simp only [inBox] at hbox
    obtain ⟨h1, h2, h3⟩ := aug_false hcol
    simp only at h1 h2 h3
    rcases ih with h | hu | ⟨hu, s, hs, hs0, hsc, hpath⟩
    · exact .inl h
    · by_cases ht : t = -1
      · exact .inr (.inl ht)
      · simp only at hu
        have hc : c (z, t) = false := by
          rcases h3 with h3 | h3 | h3
          · omega
          · omega
          · exact h3
        have hv : inBoard m n (z, t) := by simp only [inBoard]; omega
        exact .inr (.inr ⟨hv, (z, t), hv, by simp only; omega, hc, .refl⟩)
    · simp only [inBoard] at hu
      by_cases ht : t = -1
      · exact .inr (.inl ht)
      by_cases ht' : t = (n : ℤ)+1
      · exact .inl ⟨s, (x, y), hs, hs0, hsc, by simp only; omega, hpath⟩
      have hc : c (z, t) = false := by
        rcases h3 with h3 | h3 | h3
        · omega
        · omega
        · exact h3
      have hv : inBoard m n (z, t) := by simp only [inBoard]; omega
      refine .inr (.inr ⟨hv, s, hs, hs0, hsc, hpath.tail ⟨?_, hv, hc⟩⟩)
      simp only [matchingAdjacent, ne_eq, Prod.mk.injEq]
      omega

/-! ### The dichotomy -/

/-- **Planar duality on rectangles (existence half).** For every colouring of the board
`[0,m] × [0,n]`, there is an open nearest-neighbour left-right crossing or a closed
`*`-crossing (matching graph) from the bottom row to the top row. -/
theorem crossing_dichotomy (c : Site → Bool) (m n : ℕ) :
    openCrossingLR c m n ∨ closedStarCrossingBT c m n := by
  classical
  have hm : (m : ℤ) ≥ 0 := by positivity
  have hn : (n : ℤ) ≥ 0 := by positivity
  have hcell : ((-1 : ℤ), (-1 : ℤ)) ∈ cells m n := by
    simp only [cells, Finset.mem_product, Finset.mem_Icc]; omega
  let e0 : {e // e ∈ edgesFS m n} := ⟨side (-1, -1) 0, side_mem_edges hcell 0⟩
  have he0 : e0.1 = ((-1, -1), false) := rfl
  have hmix0 : mixedG (aug c m n) e0.1 := by
    rw [he0]; simp only [mixedG, ep0, ep1, aug]; split_ifs <;> simp_all <;> omega
  have hodd0 : Odd ((pairGraph (aug c m n) m n).degree e0) := by
    rw [degree_eq, if_pos hmix0, cellsOf_eq, he0, Finset.filter_insert, Finset.filter_singleton,
      if_pos (by simpa using hcell), if_neg (by simp [otherCell, cells])]
    simp
  obtain ⟨w, hw, hr, hodd⟩ := exists_odd_reachable _ e0 hodd0
  rw [degree_eq] at hodd
  split_ifs at hodd with hmix
  swap
  · exact absurd hodd (by decide)
  rw [cellsOf_eq] at hodd
  have hcases := odd_edges c m n w.1 hmix (odd_card_pair (otherCell_ne _) _ hodd)
  obtain ⟨hlo, hlc⟩ := reach_links hr
  have o0 : openEndG (aug c m n) e0.1 = (-1, -1) := by
    rw [he0]; simp [openEndG, ep0, aug]
  have c0 : closedEndG (aug c m n) e0.1 = (0, -1) := by
    rw [he0]; simp [closedEndG, ep0, ep1, aug]
  rw [o0] at hlo
  rw [c0] at hlc
  rcases hcases with h | h | h | h
  · left
    have : openEndG (aug c m n) w.1 = ((m : ℤ)+1, -1) := by
      rw [h]; simp only [openEndG, ep0, ep1, aug]; split_ifs <;> simp_all <;> omega
    exact open_extract c m n (a := (-1, -1)) rfl rfl (this ▸ hlo)
  · right
    have : closedEndG (aug c m n) w.1 = (0, (n : ℤ)+1) := by
      rw [h]; simp only [closedEndG, ep0, ep1, aug]; split_ifs <;> simp_all <;> omega
    exact closed_extract c m n (a := (0, -1)) rfl rfl (this ▸ hlc)
  · left
    have : openEndG (aug c m n) w.1 = ((m : ℤ)+1, (n : ℤ)+1) := by
      rw [h]; simp only [openEndG, ep0, ep1, aug]; split_ifs <;> simp_all <;> omega
    exact open_extract c m n (a := (-1, -1)) rfl rfl (this ▸ hlo)
  · exact absurd (Subtype.ext h) hw

end SquareSite.Duality
