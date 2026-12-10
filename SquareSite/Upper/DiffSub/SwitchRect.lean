module

public import SquareSite.Duality.Rectangle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Planar duality on rectangles with per-cell diagonal switches

Generalizes `SquareSite.Duality.Rectangle` by assigning each unit cell `c : Site` a Boolean
switch `sw c : Bool`:
* When `sw c = false`, a checkerboard cell pairs mixed sides around its **open** corners,
  blocking open diagonal steps and allowing closed diagonal steps.
* When `sw c = true`, a checkerboard cell pairs mixed sides around its **closed** corners,
  allowing open diagonal steps across `c` and blocking closed diagonal steps.

Consequently, flipping `(col, sw) ↦ (!col, !sw)` exchanges open and closed adjacency identically.
-/

@[expose] public section

namespace SquareSite.Upper.DiffSub

open SquareSite.Comparison SquareSite.Duality Finset

/-! ### 1. Local cell pairing with a switch bit -/

/-- Pairing of mixed sides inside a cell with switch `sw`:
* `sw = false`: checkerboard pairs around open corners (`b = true`).
* `sw = true`: checkerboard pairs around closed corners (`b = false`). -/
def pairBSw (sw : Bool) (b : Fin 4 → Bool) (i j : Fin 4) : Bool :=
  (i != j) && mixedB b i && mixedB b j &&
    (!(checkerB b) || (j == i + 1 && (b j != sw)) || (i == j + 1 && (b i != sw)))

theorem pairBSw_symm : ∀ (sw : Bool) (b : Fin 4 → Bool) (i j : Fin 4),
    pairBSw sw b i j = pairBSw sw b j i := by decide

theorem pairBSw_mixed : ∀ (sw : Bool) (b : Fin 4 → Bool) (i j : Fin 4),
    pairBSw sw b i j = true → mixedB b i = true ∧ mixedB b j = true := by decide

theorem pairBSw_ne : ∀ (sw : Bool) (b : Fin 4 → Bool) (i j : Fin 4),
    pairBSw sw b i j = true → i ≠ j := by decide

theorem pairBSw_exists : ∀ (sw : Bool) (b : Fin 4 → Bool) (i : Fin 4),
    mixedB b i = true → ∃ j, pairBSw sw b i j = true := by decide

theorem pairBSw_unique : ∀ (sw : Bool) (b : Fin 4 → Bool) (i j k : Fin 4),
    pairBSw sw b i j = true → pairBSw sw b i k = true → j = k := by decide

/-- Open link across a cell: if `sw = false`, paired open endpoints are linked by nearest-neighbor
open corners inside the cell; if `sw = true`, they may also jump diagonally across the cell. -/
theorem pairBSw_openLink : ∀ (sw : Bool) (b : Fin 4 → Bool) (i j : Fin 4),
    pairBSw sw b i j = true →
    openEnd b i = openEnd b j ∨
    openEnd b j = openEnd b i + 1 ∨
    openEnd b i = openEnd b j + 1 ∨
    (openEnd b j = openEnd b i + 2 ∧
      (b (openEnd b i + 1) = true ∨ b (openEnd b i - 1) = true ∨ sw = true)) := by decide

/-- Closed link across a cell (dual to `pairBSw_openLink` with `!sw`). -/
theorem pairBSw_closedLink : ∀ (sw : Bool) (b : Fin 4 → Bool) (i j : Fin 4),
    pairBSw sw b i j = true →
    closedEnd b i = closedEnd b j ∨
    closedEnd b j = closedEnd b i + 1 ∨
    closedEnd b i = closedEnd b j + 1 ∨
    (closedEnd b j = closedEnd b i + 2 ∧
      (b (closedEnd b i + 1) = false ∨ b (closedEnd b i - 1) = false ∨ sw = false)) := by decide

def partnerIndexSw (sw : Bool) (b : Fin 4 → Bool) (i : Fin 4) : Fin 4 :=
  if pairBSw sw b i 0 then 0 else if pairBSw sw b i 1 then 1 else if pairBSw sw b i 2 then 2 else 3

theorem partnerIndexSw_spec : ∀ (sw : Bool) (b : Fin 4 → Bool) (i : Fin 4),
    mixedB b i = true → pairBSw sw b i (partnerIndexSw sw b i) = true := by
  unfold partnerIndexSw; decide

/-! ### 2. Switched adjacency and crossings -/

/-- Switched adjacency on `ℤ²`: nearest neighbors, plus opposite corners of any unit cell `c`
with `sw c = true`. -/
def adjSw (sw : Site → Bool) (u v : Site) : Prop :=
  v ∈ neighbors u ∨ ∃ c : Site, sw c = true ∧ ∃ k : Fin 4, corner c k = u ∧ corner c (k + 2) = v

theorem adjSw_false_iff (u v : Site) : adjSw (fun _ ↦ false) u v ↔ v ∈ neighbors u := by
  simp [adjSw]

theorem adjSw_symm {sw : Site → Bool} {u v : Site} (h : adjSw sw u v) : adjSw sw v u := by
  rcases h with h | ⟨c, hsw, k, hk1, hk2⟩
  · left
    obtain ⟨x, y⟩ := u; obtain ⟨z, w⟩ := v
    simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢
    omega
  · right
    refine ⟨c, hsw, k + 2, hk2, ?_⟩
    have : k + 2 + 2 = k := by fin_cases k <;> rfl
    rw [this]; exact hk1

theorem adjSw_dx_dy {sw : Site → Bool} {u v : Site} (h : adjSw sw u v) :
    |v.1 - u.1| ≤ 1 ∧ |v.2 - u.2| ≤ 1 := by
  rcases h with h | ⟨c, -, k, rfl, rfl⟩
  · obtain ⟨x, y⟩ := u; obtain ⟨z, w⟩ := v
    simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · obtain ⟨x, y⟩ := c
    fin_cases k <;> simp [corner]

/-- Switched open step inside `[0, m] × [0, n]`. -/
def openStepSw (col sw : Site → Bool) (m n : ℕ) (u v : Site) : Prop :=
  adjSw sw u v ∧ inBoard m n v ∧ col v = true

/-- Switched closed step inside `[0, m] × [0, n]` (uses `!sw`). -/
def closedStepSw (col sw : Site → Bool) (m n : ℕ) (u v : Site) : Prop :=
  adjSw (fun c ↦ !sw c) u v ∧ inBoard m n v ∧ col v = false

def openCrossingSwLR (col sw : Site → Bool) (m n : ℕ) : Prop :=
  ∃ a b, inBoard m n a ∧ a.1 = 0 ∧ col a = true ∧ b.1 = (m : ℤ) ∧
    Relation.ReflTransGen (openStepSw col sw m n) a b

def closedCrossingSwBT (col sw : Site → Bool) (m n : ℕ) : Prop :=
  ∃ a b, inBoard m n a ∧ a.2 = 0 ∧ col a = false ∧ b.2 = (n : ℤ) ∧
    Relation.ReflTransGen (closedStepSw col sw m n) a b

/-! ### 3. Pairing graph on framed box -/

def pairGraphSw (col sw : Site → Bool) (m n : ℕ) : SimpleGraph {e // e ∈ edgesFS m n} where
  Adj e f := e ≠ f ∧ ∃ c ∈ cells m n, ∃ i j, side c i = e.1 ∧ side c j = f.1 ∧
    pairBSw (sw c) (colorsAt col c) i j = true
  symm := ⟨fun _ _ ⟨h, c, hc, i, j, hi, hj, hp⟩ ↦
    ⟨h.symm, c, hc, j, i, hj, hi, by rw [pairBSw_symm]; exact hp⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

def partnerSw (col sw : Site → Bool) (c : Site) (e : Edge) : Edge :=
  side c (partnerIndexSw (sw c) (colorsAt col c) (sideIndex c e))

def openConnSw (col sw : Site → Bool) (m n : ℕ) : Site → Site → Prop :=
  Relation.ReflTransGen fun u v ↦ adjSw sw u v ∧ inBox m n v ∧ col v = true

def closedConnSw (col sw : Site → Bool) (m n : ℕ) : Site → Site → Prop :=
  Relation.ReflTransGen fun u v ↦ adjSw (fun c ↦ !sw c) u v ∧ inBox m n v ∧ col v = false

open Classical in
theorem degree_eq_sw (col sw : Site → Bool) (m n : ℕ) (e : {e // e ∈ edgesFS m n}) :
    (pairGraphSw col sw m n).degree e = if mixedG col e.1 then (cellsOf m n e.1).card else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  split_ifs with hmix
  · symm
    refine Finset.card_bij
      (fun c hc ↦ ⟨partnerSw col sw c e.1, side_mem_edges (Finset.mem_filter.1 hc).1 _⟩) ?_ ?_ ?_
    · intro c hc
      obtain ⟨hc, i, hi⟩ := Finset.mem_filter.1 hc
      have hm : mixedB (colorsAt col c) i = true := (mixed_side col c i).2 (by rw [hi]; exact hmix)
      have hp := partnerIndexSw_spec (sw c) _ i hm
      rw [SimpleGraph.mem_neighborFinset]
      refine ⟨fun h ↦ ?_, c, hc, i, _, hi, ?_, hp⟩
      · have h' := congrArg Subtype.val h
        simp only [partnerSw, sideIndex_spec hi] at h'
        exact pairBSw_ne _ _ _ _ hp (side_inj c (hi.trans h'))
      · simp only [partnerSw, sideIndex_spec hi]
    · intro c₁ hc₁ c₂ hc₂ h
      obtain ⟨-, i₁, hi₁⟩ := Finset.mem_filter.1 hc₁
      obtain ⟨-, i₂, hi₂⟩ := Finset.mem_filter.1 hc₂
      have h' := congrArg Subtype.val h
      simp only [partnerSw, sideIndex_spec hi₁, sideIndex_spec hi₂] at h'
      have hm := (mixed_side col c₁ i₁).2 (by rw [hi₁]; exact hmix)
      exact two_cells (hi₂.trans hi₁.symm) h'.symm
        (pairBSw_ne _ _ _ _ (partnerIndexSw_spec (sw c₁) _ _ hm))
    · intro f hf
      rw [SimpleGraph.mem_neighborFinset] at hf
      obtain ⟨-, c, hc, i, j, hi, hj, hp⟩ := hf
      refine ⟨c, Finset.mem_filter.2 ⟨hc, i, hi⟩, Subtype.ext ?_⟩
      have hm := (pairBSw_mixed _ _ _ _ hp).1
      simp only [partnerSw, sideIndex_spec hi]
      rw [pairBSw_unique _ _ _ _ _ (partnerIndexSw_spec (sw c) _ _ hm) hp, hj]
  · rw [Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro f hf
    rw [SimpleGraph.mem_neighborFinset] at hf
    obtain ⟨-, c, hc, i, j, hi, hj, hp⟩ := hf
    exact hmix (hi ▸ (mixed_side col c i).1 (pairBSw_mixed _ _ _ _ hp).1)

theorem adj_links_sw {col sw : Site → Bool} {m n : ℕ} {e f : {e // e ∈ edgesFS m n}}
    (h : (pairGraphSw col sw m n).Adj e f) :
    openConnSw col sw m n (openEndG col e.1) (openEndG col f.1) ∧
      closedConnSw col sw m n (closedEndG col e.1) (closedEndG col f.1) := by
  obtain ⟨-, c, hc, i, j, hi, hj, hp⟩ := h
  obtain ⟨hmi, hmj⟩ := pairBSw_mixed _ _ _ _ hp
  rw [← hi, ← hj, (openEndG_side col c i hmi).1, (openEndG_side col c j hmj).1,
    (openEndG_side col c i hmi).2, (openEndG_side col c j hmj).2]
  have hopen := openEnd_open _ j hmj
  have hclosed := closedEnd_closed _ j hmj
  constructor
  · rcases pairBSw_openLink _ _ i j hp with h | h | h | ⟨h, h' | h' | hsw⟩
    · rw [h]; exact .refl
    · rw [h] at hopen ⊢
      exact .single ⟨Or.inl (corner_neighbor c _), corner_mem_box hc _, hopen⟩
    · refine .single ⟨Or.inl ?_, corner_mem_box hc _, hopen⟩
      rw [h]; exact corner_neighbor' c _
    · have e2 : openEnd (colorsAt col c) j = openEnd (colorsAt col c) i + 1 + 1 := by
        rw [h, add_assoc]; rfl
      refine Relation.ReflTransGen.head ⟨Or.inl (corner_neighbor c _), corner_mem_box hc _, h'⟩
        (.single ⟨Or.inl ?_, corner_mem_box hc _, hopen⟩)
      rw [e2]; exact corner_neighbor c _
    · have e2 : openEnd (colorsAt col c) j = openEnd (colorsAt col c) i - 1 - 1 := by
        rw [h]; generalize openEnd (colorsAt col c) i = k; revert k; decide
      have s1 := corner_neighbor' c (openEnd (colorsAt col c) i - 1)
      rw [sub_add_cancel] at s1
      have s2 := corner_neighbor' c (openEnd (colorsAt col c) i - 1 - 1)
      rw [sub_add_cancel] at s2
      refine Relation.ReflTransGen.head ⟨Or.inl s1, corner_mem_box hc _, h'⟩
        (.single ⟨Or.inl ?_, corner_mem_box hc _, hopen⟩)
      rw [e2]; exact s2
    · exact .single ⟨Or.inr ⟨c, hsw, openEnd (colorsAt col c) i, rfl, h ▸ rfl⟩,
        corner_mem_box hc _, hopen⟩
  · rcases pairBSw_closedLink _ _ i j hp with h | h | h | ⟨h, h' | h' | hsw⟩
    · rw [h]; exact .refl
    · rw [h] at hclosed ⊢
      exact .single ⟨Or.inl (corner_neighbor c _), corner_mem_box hc _, hclosed⟩
    · refine .single ⟨Or.inl ?_, corner_mem_box hc _, hclosed⟩
      rw [h]; exact corner_neighbor' c _
    · have e2 : closedEnd (colorsAt col c) j = closedEnd (colorsAt col c) i + 1 + 1 := by
        rw [h, add_assoc]; rfl
      refine Relation.ReflTransGen.head ⟨Or.inl (corner_neighbor c _), corner_mem_box hc _, h'⟩
        (.single ⟨Or.inl ?_, corner_mem_box hc _, hclosed⟩)
      rw [e2]; exact corner_neighbor c _
    · have e2 : closedEnd (colorsAt col c) j = closedEnd (colorsAt col c) i - 1 - 1 := by
        rw [h]; generalize closedEnd (colorsAt col c) i = k; revert k; decide
      have s1 := corner_neighbor' c (closedEnd (colorsAt col c) i - 1)
      rw [sub_add_cancel] at s1
      have s2 := corner_neighbor' c (closedEnd (colorsAt col c) i - 1 - 1)
      rw [sub_add_cancel] at s2
      refine Relation.ReflTransGen.head ⟨Or.inl s1, corner_mem_box hc _, h'⟩
        (.single ⟨Or.inl ?_, corner_mem_box hc _, hclosed⟩)
      rw [e2]; exact s2
    · exact .single ⟨Or.inr ⟨c, by simp [hsw], closedEnd (colorsAt col c) i, rfl, h ▸ rfl⟩,
        corner_mem_box hc _, hclosed⟩

theorem reach_links_sw {col sw : Site → Bool} {m n : ℕ} {e w : {e // e ∈ edgesFS m n}}
    (h : (pairGraphSw col sw m n).Reachable e w) :
    openConnSw col sw m n (openEndG col e.1) (openEndG col w.1) ∧
      closedConnSw col sw m n (closedEndG col e.1) (closedEndG col w.1) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨.refl, .refl⟩
  | tail _ hab ih =>
    exact ⟨Relation.ReflTransGen.trans ih.1 (adj_links_sw hab).1,
      Relation.ReflTransGen.trans ih.2 (adj_links_sw hab).2⟩

theorem open_extract_sw (col sw : Site → Bool) (m n : ℕ) {a b : Site} (ha : a.1 = -1)
    (hb : b.1 = (m : ℤ) + 1) (h : openConnSw (aug col m n) sw m n a b) :
    openCrossingSwLR col sw m n := by
  suffices H : ∀ w, openConnSw (aug col m n) sw m n a w → openCrossingSwLR col sw m n ∨
      w.1 = -1 ∨ (inBoard m n w ∧ ∃ s, inBoard m n s ∧ s.1 = 0 ∧ col s = true ∧
        Relation.ReflTransGen (openStepSw col sw m n) s w) by
    rcases H b h with h | h | ⟨hw, -⟩
    · exact h
    · omega
    · exact absurd hw.2.1 (by omega)
  intro w hw
  induction hw with
  | refl => exact .inr (.inl ha)
  | @tail u v _ hstep ih =>
    obtain ⟨hadj, hbox, hcol⟩ := hstep
    obtain ⟨hdx, hdy⟩ := adjSw_dx_dy hadj
    obtain ⟨x, y⟩ := u; obtain ⟨z, t⟩ := v
    simp only [inBox] at hbox
    simp only at hdx hdy
    rcases ih with h | hu | ⟨hu, s, hs, hs0, hsc, hpath⟩
    · exact .inl h
    · by_cases hz : z = -1
      · exact .inr (.inl hz)
      · simp only at hu
        have hz0 : z = 0 := by
          have := abs_le.mp hdx
          omega
        obtain ⟨hc, h1, h2⟩ := aug_true hcol (by simp; omega) (by simp; omega)
        have hv : inBoard m n (z, t) := by simp only [inBoard]; simp at h1 h2; omega
        exact .inr (.inr ⟨hv, (z, t), hv, hz0, hc, .refl⟩)
    · simp only [inBoard] at hu
      by_cases hz : z = -1
      · exact .inr (.inl hz)
      by_cases hz' : z = (m : ℤ) + 1
      · have hx : x = (m : ℤ) := by
          have := abs_le.mp hdx
          omega
        exact .inl ⟨s, (x, y), hs, hs0, hsc, hx, hpath⟩
      obtain ⟨hc, h1, h2⟩ := aug_true hcol (by simpa using hz) (by simpa using hz')
      have hv : inBoard m n (z, t) := by simp only [inBoard]; simp at h1 h2; omega
      exact .inr (.inr ⟨hv, s, hs, hs0, hsc, hpath.tail ⟨hadj, hv, hc⟩⟩)

theorem closed_extract_sw (col sw : Site → Bool) (m n : ℕ) {a b : Site} (ha : a.2 = -1)
    (hb : b.2 = (n : ℤ) + 1) (h : closedConnSw (aug col m n) sw m n a b) :
    closedCrossingSwBT col sw m n := by
  suffices H : ∀ w, closedConnSw (aug col m n) sw m n a w → closedCrossingSwBT col sw m n ∨
      w.2 = -1 ∨ (inBoard m n w ∧ ∃ s, inBoard m n s ∧ s.2 = 0 ∧ col s = false ∧
        Relation.ReflTransGen (closedStepSw col sw m n) s w) by
    rcases H b h with h | h | ⟨hw, -⟩
    · exact h
    · omega
    · exact absurd hw.2.2.2 (by omega)
  intro w hw
  induction hw with
  | refl => exact .inr (.inl ha)
  | @tail u v _ hstep ih =>
    obtain ⟨hadj, hbox, hcol⟩ := hstep
    obtain ⟨hdx, hdy⟩ := adjSw_dx_dy hadj
    obtain ⟨x, y⟩ := u; obtain ⟨z, t⟩ := v
    simp only [inBox] at hbox
    simp only at hdx hdy
    obtain ⟨h1, h2, h3⟩ := aug_false hcol
    simp only at h1 h2 h3
    rcases ih with h | hu | ⟨hu, s, hs, hs0, hsc, hpath⟩
    · exact .inl h
    · by_cases ht : t = -1
      · exact .inr (.inl ht)
      · simp only at hu
        have ht0 : t = 0 := by
          have := abs_le.mp hdy
          omega
        have hc : col (z, t) = false := by
          rcases h3 with h3 | h3 | h3 <;> first | omega | exact h3
        have hv : inBoard m n (z, t) := by simp only [inBoard]; omega
        exact .inr (.inr ⟨hv, (z, t), hv, ht0, hc, .refl⟩)
    · simp only [inBoard] at hu
      by_cases ht : t = -1
      · exact .inr (.inl ht)
      by_cases ht' : t = (n : ℤ) + 1
      · have hy : y = (n : ℤ) := by
          have := abs_le.mp hdy
          omega
        exact .inl ⟨s, (x, y), hs, hs0, hsc, hy, hpath⟩
      have hc : col (z, t) = false := by
        rcases h3 with h3 | h3 | h3 <;> first | omega | exact h3
      have hv : inBoard m n (z, t) := by simp only [inBoard]; omega
      exact .inr (.inr ⟨hv, s, hs, hs0, hsc, hpath.tail ⟨hadj, hv, hc⟩⟩)

/-- **Switched-cell planar duality on rectangles**: for every site coloring `col` and switch
configuration `sw`, the board `[0, m] × [0, n]` has either an `adjSw sw`-open left-right crossing
or an `adjSw (!sw)`-closed bottom-top crossing. -/
theorem switch_crossing_dichotomy (col sw : Site → Bool) (m n : ℕ) :
    openCrossingSwLR col sw m n ∨ closedCrossingSwBT col sw m n := by
  classical
  have hcell : ((-1 : ℤ), (-1 : ℤ)) ∈ cells m n := by
    simp only [cells, Finset.mem_product, Finset.mem_Icc]; omega
  let e0 : {e // e ∈ edgesFS m n} := ⟨side (-1, -1) 0, side_mem_edges hcell 0⟩
  have he0 : e0.1 = ((-1, -1), false) := rfl
  have hmix0 : mixedG (aug col m n) e0.1 := by
    rw [he0]; simp only [mixedG, ep0, ep1, aug]; (split_ifs <;> simp_all); omega
  have hodd0 : Odd ((pairGraphSw (aug col m n) sw m n).degree e0) := by
    rw [degree_eq_sw]; split_ifs
    rw [cellsOf_eq, he0, Finset.filter_insert, Finset.filter_singleton]
    simp [otherCell, cells]
  obtain ⟨w, hw, hr, hodd⟩ := exists_odd_reachable _ e0 hodd0
  rw [degree_eq_sw] at hodd
  split_ifs at hodd with hmix
  swap
  · exact absurd hodd (by decide)
  rw [cellsOf_eq] at hodd
  have hcases := odd_edges col m n w.1 hmix (odd_card_pair (otherCell_ne _) _ hodd)
  obtain ⟨hlo, hlc⟩ := reach_links_sw hr
  have o0 : openEndG (aug col m n) e0.1 = (-1, -1) := by
    rw [he0]; simp [openEndG, ep0, aug]
  have c0 : closedEndG (aug col m n) e0.1 = (0, -1) := by
    rw [he0]; simp [closedEndG, ep0, ep1, aug]
  rw [o0] at hlo
  rw [c0] at hlc
  rcases hcases with h | h | h | h
  · left
    have : openEndG (aug col m n) w.1 = ((m : ℤ) + 1, -1) := by
      rw [h]; simp only [openEndG, ep0, ep1, aug]; split_ifs <;> simp_all
    exact open_extract_sw col sw m n (a := (-1, -1)) rfl rfl (this ▸ hlo)
  · right
    have : closedEndG (aug col m n) w.1 = (0, (n : ℤ) + 1) := by
      rw [h]; simp only [closedEndG, ep0, ep1, aug]; split_ifs <;> simp_all
    exact closed_extract_sw col sw m n (a := (0, -1)) rfl rfl (this ▸ hlc)
  · left
    have : openEndG (aug col m n) w.1 = ((m : ℤ) + 1, (n : ℤ) + 1) := by
      rw [h]; simp only [openEndG, ep0, ep1, aug]; split_ifs <;> simp_all
    exact open_extract_sw col sw m n (a := (-1, -1)) rfl rfl (this ▸ hlo)
  · exact absurd (Subtype.ext h) hw

end SquareSite.Upper.DiffSub
