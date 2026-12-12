module

public import Statements
public import SquareSite.Core.Base
public import SquareSite.Core.Bernoulli
public import SquareSite.Core.ClusterTail
public import SquareSite.Duality.Rectangle
public import SquareSite.Duality.SubcriticalCrossing
public import SquareSite.Upper.Susceptibility
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # 2-Parameter Self-Dual Percolation on the Torus `𝕋_n`

Defines the 2-parameter percolation model `(p, s)` on `𝕋_n = (ZMod n)²`, where each site is
open i.i.d. `Bernoulli(p)` and each unit square has an independent `Bernoulli(s)` switch
turning both diagonals ON/OFF together.

Proves:
1. 2-parameter rectangle crossing dichotomy (`crossing_dichotomy2`) by adapting `Rectangle.lean`.
2. Exact torus self-duality (`torus_dichotomy` and `torusProb_half_ge_half`):
   `ℙ_{1/2, 1/2}(TorusCycle n) ≥ 1/2` for all `n ≥ 1`.
3. Subcritical contradiction (`critical_le_of_torusProb_ge_half`):
   if `ℙ_{p₀, 0}(TorusCycle n) ≥ 1/2` for all sufficiently large `n`, then `p_c ≤ p₀`. -/

@[expose] public section

open MeasureTheory Filter Set Finset
open scoped BigOperators Topology

namespace SquareSite.Upper.TorusDuality

open SquareSite.Comparison SquareSite.Duality

/-! ### Part 1: Local 2-parameter cell pairing -/

/-- Mixed-side pairing in a unit cell with diagonal switch `sw`.
When `sw = false`, checkerboard cells pair around open corners (closed uses diagonals).
When `sw = true`, checkerboard cells pair around closed corners (open uses diagonals). -/
def pairB2 (sw : Bool) (b : Fin 4 → Bool) (i j : Fin 4) : Bool :=
  if sw then pairB (fun k ↦ !b k) i j else pairB b i j

theorem pairB2_symm : ∀ (sw : Bool) (b : Fin 4 → Bool) (i j : Fin 4),
    pairB2 sw b i j = pairB2 sw b j i := by decide

theorem pairB2_mixed : ∀ (sw : Bool) (b : Fin 4 → Bool) (i j : Fin 4),
    pairB2 sw b i j = true → mixedB b i = true ∧ mixedB b j = true := by decide

theorem pairB2_ne : ∀ (sw : Bool) (b : Fin 4 → Bool) (i j : Fin 4),
    pairB2 sw b i j = true → i ≠ j := by decide

theorem pairB2_exists : ∀ (sw : Bool) (b : Fin 4 → Bool) (i : Fin 4),
    mixedB b i = true → ∃ j, pairB2 sw b i j = true := by decide

theorem pairB2_unique : ∀ (sw : Bool) (b : Fin 4 → Bool) (i j k : Fin 4),
    pairB2 sw b i j = true → pairB2 sw b i k = true → j = k := by decide

/-- Paired sides have open endpoints linked inside the cell: by an `S`-step or, when `sw = true`,
by a diagonal of the cell. -/
theorem pairB2_openLink : ∀ (sw : Bool) (b : Fin 4 → Bool) (i j : Fin 4),
    pairB2 sw b i j = true →
    openEnd b i = openEnd b j ∨ openEnd b j = openEnd b i + 1 ∨ openEnd b i = openEnd b j + 1 ∨
      (openEnd b j = openEnd b i + 2 ∧
        (sw = true ∨ b (openEnd b i + 1) = true ∨ b (openEnd b i - 1) = true)) := by decide

/-- Paired sides have closed endpoints linked inside the cell: by an `S`-step or, when `sw = false`,
by a diagonal of the cell. -/
theorem pairB2_closedLink : ∀ (sw : Bool) (b : Fin 4 → Bool) (i j : Fin 4),
    pairB2 sw b i j = true →
    closedEnd b i = closedEnd b j ∨ closedEnd b j = closedEnd b i + 1 ∨ closedEnd b i = closedEnd b j + 1 ∨
      (closedEnd b j = closedEnd b i + 2 ∧
        (sw = false ∨ b (closedEnd b i + 1) = false ∨ b (closedEnd b i - 1) = false)) := by decide

/-! ### Part 2: 2-parameter adjacency and rectangle crossing dichotomy -/

/-- 2-parameter adjacency on `ℤ²` with switch field `sw : Site → Bool` indexed by lower-left
corners of unit squares. -/
def adj2 (sw : Site → Bool) (u v : Site) : Prop :=
  v ∈ neighbors u ∨
  (v = (u.1 + 1, u.2 + 1) ∧ sw u = true) ∨
  (u = (v.1 + 1, v.2 + 1) ∧ sw v = true) ∨
  (v = (u.1 + 1, u.2 - 1) ∧ sw (u.1, u.2 - 1) = true) ∨
  (u = (v.1 + 1, v.2 - 1) ∧ sw (v.1, v.2 - 1) = true)

theorem adj2_symm {sw : Site → Bool} {u v : Site} (h : adj2 sw u v) : adj2 sw v u := by
  rcases h with h | h | h | h | h
  · left; obtain ⟨x, y⟩ := u; obtain ⟨z, w⟩ := v
    simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢; omega
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

theorem adj2_false {u v : Site} : adj2 (fun _ ↦ false) u v ↔ v ∈ neighbors u := by
  simp [adj2]

theorem adj2_dx_dy {sw : Site → Bool} {u v : Site} (h : adj2 sw u v) :
    |v.1 - u.1| ≤ 1 ∧ |v.2 - u.2| ≤ 1 := by
  obtain ⟨x, y⟩ := u; obtain ⟨z, w⟩ := v
  rcases h with h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
  · simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; simp
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; simp
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; simp
  · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; simp

theorem adj2_corner_step (sw : Site → Bool) (c : Site) (i : Fin 4) :
    adj2 sw (corner c i) (corner c (i + 1)) ∧ adj2 sw (corner c (i + 1)) (corner c i) := by
  have h1 : corner c (i + 1) ∈ neighbors (corner c i) := by
    fin_cases i <;> simp [corner, neighbors]
  exact ⟨Or.inl h1, adj2_symm (Or.inl h1)⟩

theorem adj2_corner_diag (sw : Site → Bool) (c : Site) (hc : sw c = true) (i : Fin 4) :
    adj2 sw (corner c i) (corner c (i + 2)) := by
  fin_cases i
  · exact Or.inr (Or.inl ⟨by simp [corner], hc⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by simp [corner], by simpa [corner] using hc⟩)))
  · exact Or.inr (Or.inr (Or.inl ⟨by simp [corner], by simpa [corner] using hc⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [corner], by simpa [corner] using hc⟩)))

/-- Partner index for `pairB2`. -/
def partnerIndex2 (sw : Bool) (b : Fin 4 → Bool) (i : Fin 4) : Fin 4 :=
  if pairB2 sw b i 0 then 0 else if pairB2 sw b i 1 then 1 else if pairB2 sw b i 2 then 2 else 3

theorem partnerIndex2_spec (sw : Bool) (b : Fin 4 → Bool) (i : Fin 4) (hm : mixedB b i = true) :
    pairB2 sw b i (partnerIndex2 sw b i) = true := by
  obtain ⟨j, hj⟩ := pairB2_exists sw b i hm
  unfold partnerIndex2
  split_ifs with h0 h1 h2
  · exact h0
  · exact h1
  · exact h2
  · have : j = 3 := by fin_cases j <;> simp_all
    exact this ▸ hj

/-- 2-parameter mixed-edge pairing graph on the framed box `[-1, m+1] × [-1, n+1]`. -/
def pairGraph2 (col sw : Site → Bool) (m n : ℕ) : SimpleGraph {e // e ∈ edgesFS m n} where
  Adj e f := e ≠ f ∧ ∃ c ∈ cells m n, ∃ i j, side c i = e.1 ∧ side c j = f.1 ∧
    pairB2 (sw c) (colorsAt col c) i j = true
  symm := ⟨fun _ _ ⟨h, c, hc, i, j, hi, hj, hp⟩ ↦
    ⟨h.symm, c, hc, j, i, hj, hi, by rw [pairB2_symm]; exact hp⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Open `adj2 sw`-connection inside the framed box. -/
def openConn2 (col sw : Site → Bool) (m n : ℕ) : Site → Site → Prop :=
  Relation.ReflTransGen fun u v ↦ adj2 sw u v ∧ inBox m n v ∧ col v = true

/-- Closed `adj2 (!sw)`-connection inside the framed box. -/
def closedConn2 (col sw : Site → Bool) (m n : ℕ) : Site → Site → Prop :=
  Relation.ReflTransGen fun u v ↦ adj2 (fun q ↦ !sw q) u v ∧ inBox m n v ∧ col v = false

private theorem corner_inBox {m n : ℕ} {c : Site} (hc : c ∈ cells m n) (i : Fin 4) :
    inBox m n (corner c i) := by
  simp only [cells, Finset.mem_product, Finset.mem_Icc] at hc
  fin_cases i <;> simp [corner, inBox] <;> omega

private theorem degree_eq2 (col sw : Site → Bool) (m n : ℕ) (e : {e // e ∈ edgesFS m n})
    [DecidableRel (pairGraph2 col sw m n).Adj] [Decidable (mixedG col e.1)] :
    (pairGraph2 col sw m n).degree e = if mixedG col e.1 then (cellsOf m n e.1).card else 0 := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  split_ifs with hmix
  · let partner : Site → {f // f ∈ edgesFS m n} := fun c ↦
      if hc : c ∈ cells m n then
        ⟨side c (partnerIndex2 (sw c) (colorsAt col c) (sideIndex c e.1)),
          side_mem_edges hc _⟩
      else e
    symm
    refine Finset.card_bij (fun c _ ↦ partner c) ?_ ?_ ?_
    · intro c hc
      rw [SimpleGraph.mem_neighborFinset]
      obtain ⟨hcm, i, hi⟩ := Finset.mem_filter.1 hc
      have hsi : sideIndex c e.1 = i := sideIndex_spec hi
      have hm : mixedB (colorsAt col c) i = true := (mixed_side col c i).2 (hi ▸ hmix)
      have hp : pairB2 (sw c) (colorsAt col c) i (partnerIndex2 (sw c) (colorsAt col c) i) = true :=
        partnerIndex2_spec (sw c) (colorsAt col c) i hm
      have hne : e ≠ partner c := by
        intro heq
        have h1 : e.1 = (partner c).1 := congrArg Subtype.val heq
        simp only [partner, dite_eq_left hcm, hsi] at h1
        exact pairB2_ne _ _ _ _ hp (side_inj c (hi.trans h1))
      exact ⟨hne, c, hcm, i, partnerIndex2 (sw c) (colorsAt col c) i, hi,
        by simp [partner, hcm, hsi], hp⟩
    · intro c₁ hc₁ c₂ hc₂ hpeq
      obtain ⟨hcm₁, i₁, hi₁⟩ := Finset.mem_filter.1 hc₁
      obtain ⟨hcm₂, i₂, hi₂⟩ := Finset.mem_filter.1 hc₂
      have h1 : (partner c₁).1 = (partner c₂).1 := congrArg Subtype.val hpeq
      simp only [partner, dite_eq_left hcm₁, dite_eq_left hcm₂, sideIndex_spec hi₁, sideIndex_spec hi₂] at h1
      have hm₁ : mixedB (colorsAt col c₁) i₁ = true := (mixed_side col c₁ i₁).2 (hi₁ ▸ hmix)
      have hp₁ := partnerIndex2_spec (sw c₁) (colorsAt col c₁) i₁ hm₁
      have hne₁ : side c₁ i₁ ≠ side c₁ (partnerIndex2 (sw c₁) (colorsAt col c₁) i₁) :=
        fun h ↦ pairB2_ne _ _ _ _ hp₁ (side_inj c₁ h)
      by_contra hne_c
      have hcell_e : c₁ = e.1.1 ∨ c₁ = otherCell e.1 := side_cell hi₁
      have hcell_e2 : c₂ = e.1.1 ∨ c₂ = otherCell e.1 := side_cell hi₂
      have hcell_f1 : c₁ = (partner c₁).1.1 ∨ c₁ = otherCell (partner c₁).1 :=
        side_cell (i := partnerIndex2 (sw c₁) (colorsAt col c₁) i₁)
          (by simp [partner, dite_eq_left, hcm₁, sideIndex_spec hi₁])
      have hcell_f2 : c₂ = (partner c₁).1.1 ∨ c₂ = otherCell (partner c₁).1 :=
        side_cell (i := partnerIndex2 (sw c₂) (colorsAt col c₂) i₂)
          (by simp only [partner, dite_eq_left, hcm₁, sideIndex_spec hi₁]; exact h1.symm)
      have hf_ne_e : (partner c₁).1 ≠ e.1 := by
        simp only [partner, dite_eq_left hcm₁, sideIndex_spec hi₁]
        exact fun h ↦ hne₁ (hi₁.trans h.symm)
      have : ∀ (a b : Edge), a ≠ b → ∀ (x y : Site), x ≠ y →
          (x = a.1 ∨ x = otherCell a) → (y = a.1 ∨ y = otherCell a) →
          (x = b.1 ∨ x = otherCell b) → (y = b.1 ∨ y = otherCell b) → False := by
        rintro ⟨⟨x1, y1⟩, d1⟩ ⟨⟨x2, y2⟩, d2⟩ hab x y hxy hx1 hy1 hx2 hy2
        cases d1 <;> cases d2 <;> simp only [otherCell, Bool.false_eq_true, ↓reduceIte] at hx1 hy1 hx2 hy2 <;>
          rcases hx1 with rfl | rfl <;> rcases hy1 with rfl | rfl <;>
          rcases hx2 with h1 | h1 <;> rcases hy2 with h2 | h2 <;>
          simp only [Prod.mk.injEq] at h1 h2 <;>
          (try exact hxy rfl) <;>
          rcases h1 with ⟨_, _⟩ <;> rcases h2 with ⟨_, _⟩ <;>
          first | omega | exact hab (Prod.ext (Prod.ext (by omega) (by omega)) rfl)
      exact this e.1 (partner c₁).1 hf_ne_e.symm c₁ c₂ hne_c hcell_e hcell_e2 hcell_f1 hcell_f2
    · intro f hf
      rw [SimpleGraph.mem_neighborFinset] at hf
      obtain ⟨-, c, hcm, i, j, hi, hj, hp⟩ := hf
      refine ⟨c, Finset.mem_filter.2 ⟨hcm, i, hi⟩, Subtype.ext ?_⟩
      have hm := (pairB2_mixed _ _ _ _ hp).1
      simp only [partner, dite_eq_left hcm, sideIndex_spec hi]
      rw [pairB2_unique _ _ _ _ _ (partnerIndex2_spec _ _ _ hm) hp, hj]
  · rw [Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro f hf
    rw [SimpleGraph.mem_neighborFinset] at hf
    obtain ⟨-, c, _, i, _, hi, _, hp⟩ := hf
    exact hmix (hi ▸ (mixed_side col c i).1 (pairB2_mixed _ _ _ _ hp).1)

private theorem adj_links2 {col sw : Site → Bool} {m n : ℕ} {e f : {e // e ∈ edgesFS m n}}
    (h : (pairGraph2 col sw m n).Adj e f) :
    openConn2 col sw m n (openEndG col e.1) (openEndG col f.1) ∧
      closedConn2 col sw m n (closedEndG col e.1) (closedEndG col f.1) := by
  obtain ⟨-, c, hc, i, j, hi, hj, hp⟩ := h
  have ⟨hmi, hmj⟩ := pairB2_mixed _ _ _ _ hp
  have ⟨hoi, hci⟩ := openEndG_side col c i hmi
  have ⟨hoj, hcj⟩ := openEndG_side col c j hmj
  rw [← hi, hoi, hci, ← hj, hoj, hcj]
  have hopen_j : col (corner c (openEnd (colorsAt col c) j)) = true := openEnd_open _ _ hmj
  have hclosed_j : col (corner c (closedEnd (colorsAt col c) j)) = false := closedEnd_closed _ _ hmj
  constructor
  · rcases pairB2_openLink _ _ _ _ hp with heq | hplus | hminus | ⟨hdiag, hmid⟩
    · rw [heq]; exact .refl
    · rw [hplus]
      exact Relation.ReflTransGen.single
        ⟨(adj2_corner_step sw c _).1, corner_inBox hc _, hplus ▸ hopen_j⟩
    · rw [hminus]
      exact Relation.ReflTransGen.single
        ⟨(adj2_corner_step sw c _).2, corner_inBox hc _, hopen_j⟩
    · rw [hdiag]
      rcases hmid with hsw | h1 | h2
      · exact Relation.ReflTransGen.single
          ⟨adj2_corner_diag sw c hsw _, corner_inBox hc _, hdiag ▸ hopen_j⟩
      · refine Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single ⟨(adj2_corner_step sw c _).1, corner_inBox hc _, h1⟩)
          (Relation.ReflTransGen.single ⟨?_, corner_inBox hc _, hdiag ▸ hopen_j⟩)
        have h' : openEnd (colorsAt col c) i + 2 = (openEnd (colorsAt col c) i + 1) + 1 := by
          abel
        rw [h']; exact (adj2_corner_step sw c _).1
      · refine Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single ⟨?_, corner_inBox hc _, h2⟩)
          (Relation.ReflTransGen.single ⟨?_, corner_inBox hc _, hdiag ▸ hopen_j⟩)
        · have h' : openEnd (colorsAt col c) i = (openEnd (colorsAt col c) i - 1) + 1 := by abel
          conv_lhs => rw [h']
          exact (adj2_corner_step sw c _).2
        · have h' : openEnd (colorsAt col c) i - 1 = (openEnd (colorsAt col c) i + 2) + 1 := by
            generalize openEnd (colorsAt col c) i = k; fin_cases k <;> decide
          rw [h']; exact (adj2_corner_step sw c _).2
  · rcases pairB2_closedLink _ _ _ _ hp with heq | hplus | hminus | ⟨hdiag, hmid⟩
    · rw [heq]; exact .refl
    · rw [hplus]
      exact Relation.ReflTransGen.single
        ⟨(adj2_corner_step (fun q ↦ !sw q) c _).1, corner_inBox hc _, hplus ▸ hclosed_j⟩
    · rw [hminus]
      exact Relation.ReflTransGen.single
        ⟨(adj2_corner_step (fun q ↦ !sw q) c _).2, corner_inBox hc _, hclosed_j⟩
    · rw [hdiag]
      rcases hmid with hsw | h1 | h2
      · exact Relation.ReflTransGen.single
          ⟨adj2_corner_diag (fun q ↦ !sw q) c (by simp [hsw]) _, corner_inBox hc _,
            hdiag ▸ hclosed_j⟩
      · refine Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single
            ⟨(adj2_corner_step (fun q ↦ !sw q) c _).1, corner_inBox hc _, h1⟩)
          (Relation.ReflTransGen.single ⟨?_, corner_inBox hc _, hdiag ▸ hclosed_j⟩)
        have h' : closedEnd (colorsAt col c) i + 2 = (closedEnd (colorsAt col c) i + 1) + 1 := by
          abel
        rw [h']; exact (adj2_corner_step (fun q ↦ !sw q) c _).1
      · refine Relation.ReflTransGen.trans
          (Relation.ReflTransGen.single ⟨?_, corner_inBox hc _, h2⟩)
          (Relation.ReflTransGen.single ⟨?_, corner_inBox hc _, hdiag ▸ hclosed_j⟩)
        · have h' : closedEnd (colorsAt col c) i = (closedEnd (colorsAt col c) i - 1) + 1 := by abel
          conv_lhs => rw [h']
          exact (adj2_corner_step (fun q ↦ !sw q) c _).2
        · have h' : closedEnd (colorsAt col c) i - 1 = (closedEnd (colorsAt col c) i + 2) + 1 := by
            generalize closedEnd (colorsAt col c) i = k; fin_cases k <;> decide
          rw [h']; exact (adj2_corner_step (fun q ↦ !sw q) c _).2

private theorem reach_links2 {col sw : Site → Bool} {m n : ℕ} {e f : {e // e ∈ edgesFS m n}}
    (h : (pairGraph2 col sw m n).Reachable e f) :
    openConn2 col sw m n (openEndG col e.1) (openEndG col f.1) ∧
      closedConn2 col sw m n (closedEndG col e.1) (closedEndG col f.1) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ⟨.refl, .refl⟩
  | cons hadj _ ih =>
    exact ⟨(adj_links2 hadj).1.trans ih.1, (adj_links2 hadj).2.trans ih.2⟩

/-- An open `adj2 sw`-crossing of `[0, m] × [0, n]` from left (`x = 0`) to right (`x = m`). -/
def openCrossingLR2 (c sw : Site → Bool) (m n : ℕ) : Prop :=
  ∃ a b : Site, inBoard m n a ∧ a.1 = 0 ∧ c a = true ∧ b.1 = m ∧
    Relation.ReflTransGen (fun u v ↦ adj2 sw u v ∧ inBoard m n v ∧ c v = true) a b

/-- A closed `adj2 (!sw)`-crossing of `[0, m] × [0, n]` from bottom (`y = 0`) to top (`y = n`). -/
def closedCrossingBT2 (c sw : Site → Bool) (m n : ℕ) : Prop :=
  ∃ a b : Site, inBoard m n a ∧ a.2 = 0 ∧ c a = false ∧ b.2 = n ∧
    Relation.ReflTransGen (fun u v ↦ adj2 (fun q ↦ !sw q) u v ∧ inBoard m n v ∧ c v = false) a b

private theorem open_extract2 (c sw : Site → Bool) (m n : ℕ) {a b : Site}
    (ha : a.1 = -1) (hb : b.1 = (m : ℤ) + 1) (h : openConn2 (aug c m n) sw m n a b) :
    openCrossingLR2 c sw m n := by
  suffices ∀ w, openConn2 (aug c m n) sw m n a w →
      openCrossingLR2 c sw m n ∨ w.1 = -1 ∨
        (inBoard m n w ∧ ∃ s, inBoard m n s ∧ s.1 = 0 ∧ c s = true ∧
          Relation.ReflTransGen (fun u v ↦ adj2 sw u v ∧ inBoard m n v ∧ c v = true) s w) by
    rcases this b h with hcr | hneg | ⟨hw, _⟩
    · exact hcr
    · omega
    · exact absurd hw.2.1 (by omega)
  intro w hw
  induction hw with
  | refl => exact .inr (.inl ha)
  | @tail u v _ hstep ih =>
    obtain ⟨hadj, hbox, hcol⟩ := hstep
    have hdx := abs_le.mp (adj2_dx_dy hadj).1
    obtain ⟨x, y⟩ := u; obtain ⟨z, t⟩ := v
    simp only [inBox] at hbox
    simp only at hdx
    rcases ih with h | hu | ⟨hu, s, hs, hs0, hsc, hpath⟩
    · exact .inl h
    · by_cases hz : z = -1
      · exact .inr (.inl hz)
      · simp only at hu
        have hz0 : z = 0 := by omega
        have ⟨hc, ht1, ht2⟩ := aug_true hcol hz (by omega)
        have hv : inBoard m n (z, t) := by simp only [inBoard]; omega
        exact .inr (.inr ⟨hv, (z, t), hv, hz0, hc, .refl⟩)
    · simp only [inBoard] at hu
      by_cases hz : z = -1
      · exact .inr (.inl hz)
      by_cases hz' : z = (m : ℤ) + 1
      · exact .inl ⟨s, (x, y), hs, hs0, hsc, by simp only; omega, hpath⟩
      have ⟨hc, ht1, ht2⟩ := aug_true hcol hz hz'
      have hv : inBoard m n (z, t) := by simp only [inBoard]; omega
      exact .inr (.inr ⟨hv, s, hs, hs0, hsc, hpath.tail ⟨hadj, hv, hc⟩⟩)

private theorem closed_extract2 (c sw : Site → Bool) (m n : ℕ) {a b : Site}
    (ha : a.2 = -1) (hb : b.2 = (n : ℤ) + 1) (h : closedConn2 (aug c m n) sw m n a b) :
    closedCrossingBT2 c sw m n := by
  suffices ∀ w, closedConn2 (aug c m n) sw m n a w →
      closedCrossingBT2 c sw m n ∨ w.2 = -1 ∨
        (inBoard m n w ∧ ∃ s, inBoard m n s ∧ s.2 = 0 ∧ c s = false ∧
          Relation.ReflTransGen
            (fun u v ↦ adj2 (fun q ↦ !sw q) u v ∧ inBoard m n v ∧ c v = false) s w) by
    rcases this b h with hcr | hneg | ⟨hw, _⟩
    · exact hcr
    · omega
    · exact absurd hw.2.2.2 (by omega)
  intro w hw
  induction hw with
  | refl => exact .inr (.inl ha)
  | @tail u v _ hstep ih =>
    obtain ⟨hadj, hbox, hcol⟩ := hstep
    have hdy := abs_le.mp (adj2_dx_dy hadj).2
    obtain ⟨x, y⟩ := u; obtain ⟨z, t⟩ := v
    simp only [inBox] at hbox
    simp only at hdy
    obtain ⟨h1, h2, h3⟩ := aug_false hcol
    simp only at h1 h2 h3
    rcases ih with h | hu | ⟨hu, s, hs, hs0, hsc, hpath⟩
    · exact .inl h
    · by_cases ht : t = -1
      · exact .inr (.inl ht)
      · simp only at hu
        have ht0 : t = 0 := by omega
        have hc : c (z, t) = false := by rcases h3 with h3 | h3 | h3 <;> [omega; omega; exact h3]
        have hv : inBoard m n (z, t) := by simp only [inBoard]; omega
        exact .inr (.inr ⟨hv, (z, t), hv, ht0, hc, .refl⟩)
    · simp only [inBoard] at hu
      by_cases ht : t = -1
      · exact .inr (.inl ht)
      by_cases ht' : t = (n : ℤ) + 1
      · exact .inl ⟨s, (x, y), hs, hs0, hsc, by simp only; omega, hpath⟩
      have hc : c (z, t) = false := by rcases h3 with h3 | h3 | h3 <;> [omega; omega; exact h3]
      have hv : inBoard m n (z, t) := by simp only [inBoard]; omega
      exact .inr (.inr ⟨hv, s, hs, hs0, hsc, hpath.tail ⟨hadj, hv, hc⟩⟩)

/-- **2-Parameter Planar Duality on Rectangles**: for every `(c, sw)` on `[0, m] × [0, n]`,
either there is an open `adj2 sw` left-right crossing or a closed `adj2 (!sw)` bottom-top crossing. -/
theorem crossing_dichotomy2 (c sw : Site → Bool) (m n : ℕ) :
    openCrossingLR2 c sw m n ∨ closedCrossingBT2 c sw m n := by
  classical
  have hcell : ((-1 : ℤ), (-1 : ℤ)) ∈ cells m n := by
    simp only [cells, Finset.mem_product, Finset.mem_Icc]; omega
  let e0 : {e // e ∈ edgesFS m n} := ⟨side (-1, -1) 0, side_mem_edges hcell 0⟩
  have he0 : e0.1 = ((-1, -1), false) := rfl
  have hmix0 : mixedG (aug c m n) e0.1 := by
    rw [he0]; simp only [mixedG, ep0, ep1, aug]; (split_ifs <;> simp_all); omega
  have hodd0 : Odd ((pairGraph2 (aug c m n) sw m n).degree e0) := by
    rw [degree_eq2]; split_ifs
    rw [cellsOf_eq, he0, Finset.filter_insert, Finset.filter_singleton]
    simp [otherCell, cells]
  obtain ⟨w, hw, hr, hodd⟩ := exists_odd_reachable _ e0 hodd0
  rw [degree_eq2] at hodd
  split_ifs at hodd with hmix
  swap
  · exact absurd hodd (by decide)
  rw [cellsOf_eq] at hodd
  have hcases := odd_edges c m n w.1 hmix (odd_card_pair (otherCell_ne _) _ hodd)
  obtain ⟨hlo, hlc⟩ := reach_links2 hr
  have o0 : openEndG (aug c m n) e0.1 = (-1, -1) := by
    rw [he0]; simp [openEndG, ep0, aug]
  have c0 : closedEndG (aug c m n) e0.1 = (0, -1) := by
    rw [he0]; simp [closedEndG, ep0, ep1, aug]
  rw [o0] at hlo; rw [c0] at hlc
  rcases hcases with h | h | h | h
  · left
    have : openEndG (aug c m n) w.1 = ((m : ℤ) + 1, -1) := by
      rw [h]; simp only [openEndG, ep0, ep1, aug]; split_ifs <;> simp_all
    exact open_extract2 c sw m n (a := (-1, -1)) rfl rfl (this ▸ hlo)
  · right
    have : closedEndG (aug c m n) w.1 = (0, (n : ℤ) + 1) := by
      rw [h]; simp only [closedEndG, ep0, ep1, aug]; split_ifs <;> simp_all
    exact closed_extract2 c sw m n (a := (0, -1)) rfl rfl (this ▸ hlc)
  · left
    have : openEndG (aug c m n) w.1 = ((m : ℤ) + 1, (n : ℤ) + 1) := by
      rw [h]; simp only [openEndG, ep0, ep1, aug]; split_ifs <;> simp_all
    exact open_extract2 c sw m n (a := (-1, -1)) rfl rfl (this ▸ hlo)
  · exact absurd (Subtype.ext h) hw

/-! ### Part 3: Torus `𝕋_n`, `TorusCycle`, and Exact Self-Duality -/

/-- Sites (and unit squares, indexed by lower-left corner) of the `n × n` torus `𝕋_n`. -/
abbrev TSite (n : ℕ) := ZMod n × ZMod n

/-- Configuration `(c, sw)` on `𝕋_n`: open sites `c` and paired-diagonal square switches `sw`. -/
abbrev TConfig (n : ℕ) := (TSite n → Bool) × (TSite n → Bool)

/-- Dual configuration `(¬c, ¬sw)` on `𝕋_n`. -/
def dualCfg {n : ℕ} (ω : TConfig n) : TConfig n :=
  (fun v ↦ !ω.1 v, fun q ↦ !ω.2 q)

theorem dualCfg_involutive {n : ℕ} (ω : TConfig n) : dualCfg (dualCfg ω) = ω := by
  ext v <;> simp [dualCfg]

/-- Projection from `ℤ²` to `𝕋_n`. -/
def projT (n : ℕ) (z : Site) : TSite n := ((z.1 : ZMod n), (z.2 : ZMod n))

/-- Periodic lift of a torus configuration to `ℤ²`. -/
def liftOpen (n : ℕ) (ω : TConfig n) (z : Site) : Bool := ω.1 (projT n z)
def liftSw (n : ℕ) (ω : TConfig n) (q : Site) : Bool := ω.2 (projT n q)

/-- Open connectivity in the periodic lift of `ω` to `ℤ²`. -/
def LiftReach (n : ℕ) (ω : TConfig n) (a b : Site) : Prop :=
  liftOpen n ω a = true ∧
    Relation.ReflTransGen (fun u v ↦ adj2 (liftSw n ω) u v ∧ liftOpen n ω v = true) a b

/-- Existence of a non-null-homotopic open cycle on `𝕋_n` (equivalently, two distinct
`nℤ × nℤ`-translates in the same open cluster of the universal cover `ℤ²`). -/
def TorusCycle (n : ℕ) (ω : TConfig n) : Prop :=
  ∃ (v : Site) (k₁ k₂ : ℤ), (k₁ ≠ 0 ∨ k₂ ≠ 0) ∧ LiftReach n ω v (v + (k₁ * n, k₂ * n))

theorem LiftReach.symm {n : ℕ} {ω : TConfig n} {a b : Site} (h : LiftReach n ω a b) :
    LiftReach n ω b a := by
  obtain ⟨ha, hpath⟩ := h
  induction hpath with
  | refl => exact ⟨ha, .refl⟩
  | @tail u v hau huv ih =>
    obtain ⟨hu, hvu⟩ := ih
    exact ⟨huv.2, Relation.ReflTransGen.head ⟨adj2_symm huv.1, hu⟩ hvu⟩

theorem LiftReach.trans {n : ℕ} {ω : TConfig n} {a b c : Site}
    (h1 : LiftReach n ω a b) (h2 : LiftReach n ω b c) : LiftReach n ω a c :=
  ⟨h1.1, h1.2.trans h2.2⟩

private theorem path_x_intermediate {R : Site → Site → Prop}
    (hR : ∀ u v, R u v → |v.1 - u.1| ≤ 1) {a b : Site}
    (h : Relation.ReflTransGen R a b) :
    ∀ x, a.1 ≤ x → x ≤ b.1 → ∃ w, Relation.ReflTransGen R a w ∧ w.1 = x := by
  induction h with
  | refl => exact fun x h1 h2 ↦ ⟨a, .refl, le_antisymm h1 h2⟩
  | @tail u v hau huv ih =>
    intro x h1 h2
    by_cases hx : x ≤ u.1
    · exact ih x h1 hx
    · refine ⟨v, hau.tail huv, ?_⟩
      have hd := abs_le.mp (hR u v huv)
      omega

private theorem path_y_intermediate {R : Site → Site → Prop}
    (hR : ∀ u v, R u v → |v.2 - u.2| ≤ 1) {a b : Site}
    (h : Relation.ReflTransGen R a b) :
    ∀ y, a.2 ≤ y → y ≤ b.2 → ∃ w, Relation.ReflTransGen R a w ∧ w.2 = y := by
  induction h with
  | refl => exact fun y h1 h2 ↦ ⟨a, .refl, le_antisymm h1 h2⟩
  | @tail u v hau huv ih =>
    intro y h1 h2
    by_cases hy : y ≤ u.2
    · exact ih y h1 hy
    · refine ⟨v, hau.tail huv, ?_⟩
      have hd := abs_le.mp (hR u v huv)
      omega

/-- **Exact Torus Self-Duality**: for every configuration `ω` on `𝕋_n` (`n ≥ 1`), either `ω` or
`dualCfg ω` contains a non-null-homotopic open cycle. -/
theorem torus_dichotomy (n : ℕ) [NeZero n] (ω : TConfig n) :
    TorusCycle n ω ∨ TorusCycle n (dualCfg ω) := by
  have hn : 0 < n := NeZero.pos n
  rcases crossing_dichotomy2 (liftOpen n ω) (liftSw n ω) (n * n) (n * n) with hLR | hBT
  · left
    obtain ⟨a, b, _, ha0, hac, hb, hpath⟩ := hLR
    have hex : ∀ j : Fin (n + 1), ∃ w : Site,
        LiftReach n ω a w ∧ w.1 = (j.val : ℤ) * n := by
      intro j
      have hj1 : a.1 ≤ (j.val : ℤ) * n := by rw [ha0]; positivity
      have hj2 : (j.val : ℤ) * n ≤ b.1 := by
        rw [hb]; push_cast
        have : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
        nlinarith
      obtain ⟨w, hw, hwx⟩ := path_x_intermediate (fun _ _ h ↦ (adj2_dx_dy h.1).1) hpath _ hj1 hj2
      exact ⟨w, ⟨hac, Relation.ReflTransGen.mono (fun _ _ h ↦ ⟨h.1, h.2.2⟩) _ _ hw⟩, hwx⟩
    choose W hW using hex
    have hcard : Fintype.card (ZMod n) < Fintype.card (Fin (n + 1)) := by
      simp [ZMod.card]
    obtain ⟨i, j, hij, hmod⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (n + 1) ↦ ((W k).2 : ZMod n)) hcard
    have hsub : (((W j).2 - (W i).2 : ℤ) : ZMod n) = 0 := by
      push_cast; exact sub_eq_zero.mpr hmod.symm
    obtain ⟨k₂, hk₂⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp hsub
    refine ⟨W i, (j.val : ℤ) - (i.val : ℤ), k₂, Or.inl ?_, ?_⟩
    · intro h0
      have : (j.val : ℤ) = (i.val : ℤ) := sub_eq_zero.mp h0
      exact hij (Fin.ext (by omega)).symm
    · have hreach : LiftReach n ω (W i) (W j) := (hW i).1.symm.trans (hW j).1
      have heq : W j = W i + (((j.val : ℤ) - (i.val : ℤ)) * n, k₂ * n) := by
        ext
        · simp only [Prod.fst_add, (hW i).2, (hW j).2]; ring
        · simp only [Prod.snd_add]; linarith
      exact heq ▸ hreach
  · right
    obtain ⟨a, b, _, ha0, hac, hb, hpath⟩ := hBT
    have hex : ∀ j : Fin (n + 1), ∃ w : Site,
        LiftReach n (dualCfg ω) a w ∧ w.2 = (j.val : ℤ) * n := by
      intro j
      have hj1 : a.2 ≤ (j.val : ℤ) * n := by rw [ha0]; positivity
      have hj2 : (j.val : ℤ) * n ≤ b.2 := by
        rw [hb]; push_cast
        have : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
        nlinarith
      obtain ⟨w, hw, hwy⟩ := path_y_intermediate (fun _ _ h ↦ (adj2_dx_dy h.1).2) hpath _ hj1 hj2
      refine ⟨w, ⟨?_, ?_⟩, hwy⟩
      · simp only [liftOpen, dualCfg, Bool.not_eq_true']; exact hac
      · exact Relation.ReflTransGen.mono (fun _ _ h ↦ ⟨h.1, by
          simp only [liftOpen, dualCfg, Bool.not_eq_true']; exact h.2.2⟩) _ _ hw
    choose W hW using hex
    have hcard : Fintype.card (ZMod n) < Fintype.card (Fin (n + 1)) := by
      simp [ZMod.card]
    obtain ⟨i, j, hij, hmod⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (n + 1) ↦ ((W k).1 : ZMod n)) hcard
    have hsub : (((W j).1 - (W i).1 : ℤ) : ZMod n) = 0 := by
      push_cast; exact sub_eq_zero.mpr hmod.symm
    obtain ⟨k₁, hk₁⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp hsub
    refine ⟨W i, k₁, (j.val : ℤ) - (i.val : ℤ), Or.inr ?_, ?_⟩
    · intro h0
      have : (j.val : ℤ) = (i.val : ℤ) := sub_eq_zero.mp h0
      exact hij (Fin.ext (by omega)).symm
    · have hreach : LiftReach n (dualCfg ω) (W i) (W j) := (hW i).1.symm.trans (hW j).1
      have heq : W j = W i + (k₁ * n, ((j.val : ℤ) - (i.val : ℤ)) * n) := by
        ext
        · simp only [Prod.fst_add]; linarith
        · simp only [Prod.snd_add, (hW i).2, (hW j).2]; ring
      exact heq ▸ hreach

/-! ### Part 4: Finite-sum torus probability and `ℙ_{1/2, 1/2}(TorusCycle n) ≥ 1/2` -/

/-- Product Bernoulli`(p, s)` weight of a torus configuration `ω = (c, sw)`. -/
def torusWeight (n : ℕ) [NeZero n] (p s : ℝ) (ω : TConfig n) : ℝ :=
  (∏ v : TSite n, if ω.1 v then p else 1 - p) *
  (∏ q : TSite n, if ω.2 q then s else 1 - s)

/-- Probability of an event `E` on `𝕋_n` under `Bernoulli(p, s)`. -/
noncomputable def torusProb (n : ℕ) [NeZero n] (p s : ℝ) (E : TConfig n → Prop) : ℝ :=
  by classical exact ∑ ω : TConfig n, if E ω then torusWeight n p s ω else 0

theorem sum_prod_bernoulli {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) :
    ∑ f : ι → Bool, ∏ i : ι, (if f i then p else 1 - p) = 1 := by
  have h := Fintype.prod_sum (fun (_ : ι) (b : Bool) ↦ if b then p else 1 - p)
  rw [← h]
  apply Finset.prod_eq_one
  intro i _
  simp

theorem sum_torusWeight (n : ℕ) [NeZero n] (p s : ℝ) :
    ∑ ω : TConfig n, torusWeight n p s ω = 1 := by
  unfold torusWeight
  rw [Fintype.sum_prod_type]
  have h1 : ∀ c : TSite n → Bool,
      (∑ sw : TSite n → Bool, (∏ v : TSite n, if c v then p else 1 - p) *
        (∏ q : TSite n, if sw q then s else 1 - s)) =
      ∏ v : TSite n, if c v then p else 1 - p := fun c ↦ by
    rw [← Finset.mul_sum, sum_prod_bernoulli, mul_one]
  simp_rw [h1]
  exact sum_prod_bernoulli p

theorem torusWeight_nonneg {n : ℕ} [NeZero n] {p s : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ω : TConfig n) :
    0 ≤ torusWeight n p s ω := by
  unfold torusWeight
  apply mul_nonneg <;> apply Finset.prod_nonneg <;> intro v _ <;> split_ifs <;> linarith

theorem torusWeight_dual_half (n : ℕ) [NeZero n] (ω : TConfig n) :
    torusWeight n (1 / 2) (1 / 2) (dualCfg ω) = torusWeight n (1 / 2) (1 / 2) ω := by
  unfold torusWeight dualCfg
  congr 1 <;> apply Finset.prod_congr rfl <;> intro v _ <;> cases ω.1 v <;> cases ω.2 v <;> norm_num

/-- At the self-dual point `(1/2, 1/2)`, `TorusCycle n` has probability at least `1/2`. -/
theorem torusProb_half_ge_half (n : ℕ) [NeZero n] :
    (1 / 2 : ℝ) ≤ torusProb n (1 / 2) (1 / 2) (TorusCycle n) := by
  classical
  have hsum :
      1 ≤ torusProb n (1 / 2) (1 / 2) (TorusCycle n) +
      torusProb n (1 / 2) (1 / 2) (fun ω ↦ TorusCycle n (dualCfg ω)) := by
    unfold torusProb
    rw [← Finset.sum_add_distrib]
    calc (1 : ℝ) = ∑ ω : TConfig n, torusWeight n (1 / 2) (1 / 2) ω :=
          (sum_torusWeight n (1 / 2) (1 / 2)).symm
      _ ≤ _ := by
          apply Finset.sum_le_sum
          intro ω _
          have hw : 0 ≤ torusWeight n (1 / 2) (1 / 2) ω :=
            torusWeight_nonneg (by norm_num) (by norm_num) (by norm_num) (by norm_num) ω
          rcases torus_dichotomy n ω with h | h <;> split_ifs <;> linarith
  have hsym :
      torusProb n (1 / 2) (1 / 2) (fun ω ↦ TorusCycle n (dualCfg ω)) =
      torusProb n (1 / 2) (1 / 2) (TorusCycle n) := by
    unfold torusProb
    let e : TConfig n ≃ TConfig n :=
      { toFun := dualCfg, invFun := dualCfg,
        left_inv := dualCfg_involutive, right_inv := dualCfg_involutive }
    refine Fintype.sum_equiv e _ _ fun ω ↦ ?_
    change (if TorusCycle n (dualCfg ω) then torusWeight n (1 / 2) (1 / 2) ω else 0) =
      if TorusCycle n (dualCfg ω) then torusWeight n (1 / 2) (1 / 2) (dualCfg ω) else 0
    rw [torusWeight_dual_half]
  linarith

/-! ### Part 5: Subcritical contradiction at `s = 0` -/

/-- At `s = 0`, `torusProb n p 0 E` reduces to a sum over site configurations `c` with `sw ≡ false`. -/
theorem torusProb_s_zero (n : ℕ) [NeZero n] (p : ℝ) (E : TConfig n → Prop) :
    torusProb n p 0 E =
      by classical
      exact ∑ c : TSite n → Bool,
        if E (c, fun _ ↦ false) then ∏ v : TSite n, (if c v then p else 1 - p) else 0 := by
  classical
  unfold torusProb torusWeight
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_eq_single (fun _ ↦ false)]
  · simp
  · intro sw _ hsw
    have : ∃ q, sw q = true := by
      by_contra h
      push Not at h
      exact hsw (funext fun q ↦ by cases hq : sw q <;> simp_all)
    obtain ⟨q, hq⟩ := this
    have hprod : (∏ q' : TSite n, if sw q' then (0 : ℝ) else 1 - 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])
    simp only [hprod, mul_zero, ite_self]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem liftReach_shift {n : ℕ} {ω : TConfig n} {a b : Site} (k₁ k₂ : ℤ)
    (h : LiftReach n ω a b) :
    LiftReach n ω (a + (k₁ * n, k₂ * n)) (b + (k₁ * n, k₂ * n)) := by
  have hproj : ∀ z : Site, projT n (z + (k₁ * n, k₂ * n)) = projT n z := by
    intro z; ext <;> simp [projT]
  refine ⟨by simp only [liftOpen, hproj]; exact h.1, ?_⟩
  exact Relation.ReflTransGen.lift (fun z : Site ↦ z + (k₁ * n, k₂ * n)) (by
    intro u v ⟨hadj, hv⟩
    refine ⟨?_, by simp only [liftOpen, hproj]; exact hv⟩
    rcases hadj with hnb | ⟨heq, hsw⟩ | ⟨heq, hsw⟩ | ⟨heq, hsw⟩ | ⟨heq, hsw⟩
    · left
      obtain ⟨x, y⟩ := u; obtain ⟨z, w⟩ := v
      simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
        Prod.mk_add_mk] at hnb ⊢
      omega
    · right; left; exact ⟨by rw [heq]; ext <;> simp <;> ring, by simp only [liftSw, hproj]; exact hsw⟩
    · right; right; left
      exact ⟨by rw [heq]; ext <;> simp <;> ring, by simp only [liftSw, hproj]; exact hsw⟩
    · right; right; right; left
      refine ⟨by rw [heq]; ext <;> simp <;> ring, ?_⟩
      have : ((u + (k₁ * n, k₂ * n)).1, (u + (k₁ * n, k₂ * n)).2 - 1) = (u.1, u.2 - 1) + (k₁ * n, k₂ * n) := by
        ext
        · rfl
        · dsimp; ring
      dsimp only; rw [this]; simp only [liftSw, hproj]; exact hsw
    · right; right; right; right
      refine ⟨by rw [heq]; ext <;> simp <;> ring, ?_⟩
      have : ((v + (k₁ * n, k₂ * n)).1, (v + (k₁ * n, k₂ * n)).2 - 1) = (v.1, v.2 - 1) + (k₁ * n, k₂ * n) := by
        ext
        · rfl
        · dsimp; ring
      dsimp only; rw [this]; simp only [liftSw, hproj]; exact hsw) a b h.2

/-- A nearest-neighbor open path from `a` to `b` with `max |b.1 - a.1| |b.2 - a.2| ≥ m`
yields a connected open set of `> m` sites inside the box `a + [-m, m]²`. -/
private theorem path_box_cluster {o : Site → Bool} {a b : Site} (m : ℕ)
    (hpath : Relation.ReflTransGen (fun u v ↦ v ∈ neighbors u ∧ o v = true) a b)
    (hdist : (m : ℤ) ≤ max |b.1 - a.1| |b.2 - a.2|) :
    ∃ s : Finset Site, m < s.card ∧
      ∀ w ∈ s, |w.1 - a.1| ≤ m ∧ |w.2 - a.2| ≤ m ∧
        Relation.ReflTransGen
          (fun u v ↦ v ∈ neighbors u ∧ |v.1 - a.1| ≤ m ∧ |v.2 - a.2| ≤ m ∧ o v = true) a w := by
  classical
  have hnb_d : ∀ u v : Site, v ∈ neighbors u → |v.1 - u.1| ≤ 1 ∧ |v.2 - u.2| ≤ 1 :=
    fun u v h ↦ adj2_dx_dy (sw := fun _ ↦ false) (Or.inl h)
  suffices ∀ b, Relation.ReflTransGen (fun u v ↦ v ∈ neighbors u ∧ o v = true) a b →
      (m : ℤ) ≤ max |b.1 - a.1| |b.2 - a.2| →
      ∃ b', max |b'.1 - a.1| |b'.2 - a.2| = m ∧
        Relation.ReflTransGen
          (fun u v ↦ v ∈ neighbors u ∧ |v.1 - a.1| ≤ m ∧ |v.2 - a.2| ≤ m ∧ o v = true) a b' by
    obtain ⟨b', hb'd, hb'p⟩ := this b hpath hdist
    rcases le_total |b'.1 - a.1| |b'.2 - a.2| with hxy | hxy
    · have hby : |b'.2 - a.2| = m := by rwa [max_eq_right hxy] at hb'd
      have hR : ∀ u v, (v ∈ neighbors u ∧ |v.1 - a.1| ≤ m ∧ |v.2 - a.2| ≤ m ∧ o v = true) →
          |v.2 - u.2| ≤ 1 := fun u v h ↦ (hnb_d u v h.1).2
      rcases le_total a.2 b'.2 with hy | hy
      · have hy' : b'.2 - a.2 = m := by rwa [abs_of_nonneg (by linarith)] at hby
        have pick : ∀ k : Fin (m + 1), ∃ w,
            Relation.ReflTransGen
              (fun u v ↦ v ∈ neighbors u ∧ |v.1 - a.1| ≤ m ∧ |v.2 - a.2| ≤ m ∧ o v = true) a w ∧
            w.2 = a.2 + k.val := fun k ↦
          path_y_intermediate hR hb'p (a.2 + k.val) (by omega) (by omega)
        choose W hW using pick
        refine ⟨Finset.univ.image W, ?_, ?_⟩
        · rw [Finset.card_image_of_injective _ (fun i j hij ↦ by
            have := congrArg Prod.snd hij; rw [(hW i).2, (hW j).2] at this; exact Fin.ext (by omega))]
          simp
        · intro w hw
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hw
          cases h1 : (hW k).1 with
          | refl => exact ⟨by simp, by simp, .refl⟩
          | tail hprev hlast => exact ⟨hlast.2.1, hlast.2.2.1, hprev.tail hlast⟩
      · have hy' : a.2 - b'.2 = m := by rw [abs_of_nonpos (by linarith)] at hby; linarith
        have aux : ∀ c, Relation.ReflTransGen
            (fun u v ↦ v ∈ neighbors u ∧ |v.1 - a.1| ≤ m ∧ |v.2 - a.2| ≤ m ∧ o v = true) a c →
            ∀ y, c.2 ≤ y → y ≤ a.2 → ∃ w,
            Relation.ReflTransGen
              (fun u v ↦ v ∈ neighbors u ∧ |v.1 - a.1| ≤ m ∧ |v.2 - a.2| ≤ m ∧ o v = true) a w ∧
            w.2 = y := by
          intro c hc
          induction hc with
          | refl => exact fun y h1 h2 ↦ ⟨a, .refl, le_antisymm h1 h2⟩
          | @tail u v hau huv ih =>
            intro y h1 h2
            by_cases hyu : u.2 ≤ y
            · exact ih y hyu h2
            · refine ⟨v, hau.tail huv, ?_⟩
              have hd := abs_le.mp (hR u v huv)
              omega
        have pick : ∀ k : Fin (m + 1), ∃ w,
            Relation.ReflTransGen
              (fun u v ↦ v ∈ neighbors u ∧ |v.1 - a.1| ≤ m ∧ |v.2 - a.2| ≤ m ∧ o v = true) a w ∧
            w.2 = a.2 - k.val := fun k ↦ aux b' hb'p (a.2 - k.val) (by omega) (by omega)
        choose W hW using pick
        refine ⟨Finset.univ.image W, ?_, ?_⟩
        · rw [Finset.card_image_of_injective _ (fun i j hij ↦ by
            have := congrArg Prod.snd hij; rw [(hW i).2, (hW j).2] at this; exact Fin.ext (by omega))]
          simp
        · intro w hw
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hw
          cases h1 : (hW k).1 with
          | refl => exact ⟨by simp, by simp, .refl⟩
          | tail hprev hlast => exact ⟨hlast.2.1, hlast.2.2.1, hprev.tail hlast⟩
    · have hbx : |b'.1 - a.1| = m := by rwa [max_eq_left hxy] at hb'd
      have hR : ∀ u v, (v ∈ neighbors u ∧ |v.1 - a.1| ≤ m ∧ |v.2 - a.2| ≤ m ∧ o v = true) →
          |v.1 - u.1| ≤ 1 := fun u v h ↦ (hnb_d u v h.1).1
      rcases le_total a.1 b'.1 with hx | hx
      · have hx' : b'.1 - a.1 = m := by rwa [abs_of_nonneg (by linarith)] at hbx
        have pick : ∀ k : Fin (m + 1), ∃ w,
            Relation.ReflTransGen
              (fun u v ↦ v ∈ neighbors u ∧ |v.1 - a.1| ≤ m ∧ |v.2 - a.2| ≤ m ∧ o v = true) a w ∧
            w.1 = a.1 + k.val := fun k ↦
          path_x_intermediate hR hb'p (a.1 + k.val) (by omega) (by omega)
        choose W hW using pick
        refine ⟨Finset.univ.image W, ?_, ?_⟩
        · rw [Finset.card_image_of_injective _ (fun i j hij ↦ by
            have := congrArg Prod.fst hij; rw [(hW i).2, (hW j).2] at this; exact Fin.ext (by omega))]
          simp
        · intro w hw
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hw
          cases h1 : (hW k).1 with
          | refl => exact ⟨by simp, by simp, .refl⟩
          | tail hprev hlast => exact ⟨hlast.2.1, hlast.2.2.1, hprev.tail hlast⟩
      · have hx' : a.1 - b'.1 = m := by rw [abs_of_nonpos (by linarith)] at hbx; linarith
        have aux : ∀ c, Relation.ReflTransGen
            (fun u v ↦ v ∈ neighbors u ∧ |v.1 - a.1| ≤ m ∧ |v.2 - a.2| ≤ m ∧ o v = true) a c →
            ∀ x, c.1 ≤ x → x ≤ a.1 → ∃ w,
            Relation.ReflTransGen
              (fun u v ↦ v ∈ neighbors u ∧ |v.1 - a.1| ≤ m ∧ |v.2 - a.2| ≤ m ∧ o v = true) a w ∧
            w.1 = x := by
          intro c hc
          induction hc with
          | refl => exact fun x h1 h2 ↦ ⟨a, .refl, le_antisymm h1 h2⟩
          | @tail u v hau huv ih =>
            intro x h1 h2
            by_cases hxu : u.1 ≤ x
            · exact ih x hxu h2
            · refine ⟨v, hau.tail huv, ?_⟩
              have hd := abs_le.mp (hR u v huv)
              omega
        have pick : ∀ k : Fin (m + 1), ∃ w,
            Relation.ReflTransGen
              (fun u v ↦ v ∈ neighbors u ∧ |v.1 - a.1| ≤ m ∧ |v.2 - a.2| ≤ m ∧ o v = true) a w ∧
            w.1 = a.1 - k.val := fun k ↦ aux b' hb'p (a.1 - k.val) (by omega) (by omega)
        choose W hW using pick
        refine ⟨Finset.univ.image W, ?_, ?_⟩
        · rw [Finset.card_image_of_injective _ (fun i j hij ↦ by
            have := congrArg Prod.fst hij; rw [(hW i).2, (hW j).2] at this; exact Fin.ext (by omega))]
          simp
        · intro w hw
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hw
          cases h1 : (hW k).1 with
          | refl => exact ⟨by simp, by simp, .refl⟩
          | tail hprev hlast => exact ⟨hlast.2.1, hlast.2.2.1, hprev.tail hlast⟩
  intro b hp hd
  have hstay : ∀ c, Relation.ReflTransGen (fun u v ↦ v ∈ neighbors u ∧ o v = true) a c →
      (∃ b', max |b'.1 - a.1| |b'.2 - a.2| = m ∧
        Relation.ReflTransGen
          (fun u v ↦ v ∈ neighbors u ∧ |v.1 - a.1| ≤ m ∧ |v.2 - a.2| ≤ m ∧ o v = true) a b') ∨
      (max |c.1 - a.1| |c.2 - a.2| < m ∧
        Relation.ReflTransGen
          (fun u v ↦ v ∈ neighbors u ∧ |v.1 - a.1| ≤ m ∧ |v.2 - a.2| ≤ m ∧ o v = true) a c) := by
    intro c hc
    induction hc with
    | refl =>
      by_cases hm0 : m = 0
      · exact .inl ⟨a, by simp [hm0], .refl⟩
      · exact .inr ⟨by simp; omega, .refl⟩
    | @tail u v hau huv ih =>
      rcases ih with hfound | ⟨hdu, hinside⟩
      · exact .inl hfound
      · have hs := hnb_d u v huv.1
        have hu1 := abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hdu)
        have hu2 := abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hdu)
        have hs1 := abs_le.mp hs.1; have hs2 := abs_le.mp hs.2
        have hv1 : |v.1 - a.1| ≤ m := abs_le.mpr ⟨by omega, by omega⟩
        have hv2 : |v.2 - a.2| ≤ m := abs_le.mpr ⟨by omega, by omega⟩
        have hstep : Relation.ReflTransGen
            (fun u v ↦ v ∈ neighbors u ∧ |v.1 - a.1| ≤ m ∧ |v.2 - a.2| ≤ m ∧ o v = true) a v :=
          hinside.tail ⟨huv.1, hv1, hv2, huv.2⟩
        by_cases hdv : (m : ℤ) ≤ max |v.1 - a.1| |v.2 - a.2|
        · exact .inl ⟨v, le_antisymm (max_le hv1 hv2) hdv, hstep⟩
        · exact .inr ⟨lt_of_not_ge hdv, hstep⟩
  rcases hstay b hp with hfound | ⟨hdb, _⟩
  · exact hfound
  · exact absurd hd (not_le_of_gt hdb)

/-- Box-local cluster event of size `> m` at `a` for a configuration `o : Site → Bool`. -/
def boxCluster (o : Site → Bool) (a : Site) (m : ℕ) : Prop :=
  o a = true ∧ ∃ s : Finset Site, m < s.card ∧
    ∀ w ∈ s, |w.1 - a.1| ≤ m ∧ |w.2 - a.2| ≤ m ∧
      Relation.ReflTransGen
        (fun u v ↦ v ∈ neighbors u ∧ |v.1 - a.1| ≤ m ∧ |v.2 - a.2| ≤ m ∧ o v = true) a w

/-- At `s = 0`, `TorusCycle n` implies `boxCluster` at some site on the two coordinate axes. -/
private theorem torusCycle_zero_implies_axis_cluster (n : ℕ) [NeZero n] (hn : 6 ≤ n)
    (c : TSite n → Bool) (h : TorusCycle n (c, fun _ ↦ false)) :
    ∃ a ∈ ((Finset.range n).image (fun y : ℕ ↦ ((0 : ℤ), (y : ℤ))) ∪
            (Finset.range n).image (fun x : ℕ ↦ ((x : ℤ), (0 : ℤ)))),
      boxCluster (liftOpen n (c, fun _ ↦ false)) a (n / 3) := by
  obtain ⟨v, k₁, k₂, hne, hreach⟩ := h
  set m := n / 3
  have hhit : ∃ a : Site, (a.1 = 0 ∧ 0 ≤ a.2 ∧ a.2 < n ∨ a.2 = 0 ∧ 0 ≤ a.1 ∧ a.1 < n) ∧
      LiftReach n (c, fun _ ↦ false) a (a + (k₁ * n, k₂ * n)) := by
    have hR : ∀ u w, (adj2 (liftSw n (c, fun _ ↦ false)) u w ∧
        liftOpen n (c, fun _ ↦ false) w = true) → |w.1 - u.1| ≤ 1 ∧ |w.2 - u.2| ≤ 1 :=
      fun _ _ h ↦ adj2_dx_dy h.1
    rcases hne with hk1 | hk2
    · have hcross : ∃ w, LiftReach n (c, fun _ ↦ false) v w ∧ (n : ℤ) ∣ w.1 := by
        rcases lt_or_gt_of_ne hk1 with hneg | hpos
        · have hx : v.1 + k₁ * n ≤ (v.1 / n) * n := by
            have := Int.lt_ediv_add_one_mul_self v.1 (by omega : (0 : ℤ) < n); nlinarith
          have hx2 : (v.1 / n) * n ≤ v.1 := Int.ediv_mul_le v.1 (by omega)
          obtain ⟨w, hw, hwx⟩ := path_x_intermediate (fun u w h ↦ (hR u w h).1)
            hreach.symm.2 ((v.1 / n) * n) hx hx2
          exact ⟨w, hreach.trans ⟨hreach.symm.1, hw⟩, ⟨v.1 / n, by linarith⟩⟩
        · have hx1 : v.1 ≤ (v.1 / n + 1) * n := by
            have := Int.lt_ediv_add_one_mul_self v.1 (by omega : (0 : ℤ) < n); linarith
          have hx2 : (v.1 / n + 1) * n ≤ v.1 + k₁ * n := by
            have := Int.ediv_mul_le v.1 (by omega : (n : ℤ) ≠ 0); nlinarith
          obtain ⟨w, hw, hwx⟩ := path_x_intermediate (fun u w h ↦ (hR u w h).1)
            hreach.2 ((v.1 / n + 1) * n) hx1 hx2
          exact ⟨w, ⟨hreach.1, hw⟩, ⟨v.1 / n + 1, by linarith⟩⟩
      obtain ⟨w, hvw, ⟨q₁, hq1⟩⟩ := hcross
      have hww : LiftReach n (c, fun _ ↦ false) w (w + (k₁ * n, k₂ * n)) :=
        hvw.symm.trans (hreach.trans (liftReach_shift k₁ k₂ hvw))
      let q₂ : ℤ := w.2 / n
      let a : Site := w + (-q₁ * n, -q₂ * n)
      refine ⟨a, Or.inl ⟨?_, ?_, ?_⟩, ?_⟩
      · simp [a, hq1]; ring
      · simp only [a, Prod.snd_add]
        have := Int.ediv_mul_le w.2 (by omega : (n : ℤ) ≠ 0); nlinarith
      · simp only [a, Prod.snd_add]
        have := Int.lt_ediv_add_one_mul_self w.2 (by omega : (0 : ℤ) < n); nlinarith
      · have hs := liftReach_shift (-q₁) (-q₂) hww
        have heq : w + (k₁ * n, k₂ * n) + (-q₁ * n, -q₂ * n) = a + (k₁ * n, k₂ * n) := by
          ext <;> simp [a] <;> ring
        exact heq ▸ hs
    · have hcross : ∃ w, LiftReach n (c, fun _ ↦ false) v w ∧ (n : ℤ) ∣ w.2 := by
        rcases lt_or_gt_of_ne hk2 with hneg | hpos
        · have hy : v.2 + k₂ * n ≤ (v.2 / n) * n := by
            have := Int.lt_ediv_add_one_mul_self v.2 (by omega : (0 : ℤ) < n); nlinarith
          have hy2 : (v.2 / n) * n ≤ v.2 := Int.ediv_mul_le v.2 (by omega)
          obtain ⟨w, hw, hwy⟩ := path_y_intermediate (fun u w h ↦ (hR u w h).2)
            hreach.symm.2 ((v.2 / n) * n) hy hy2
          exact ⟨w, hreach.trans ⟨hreach.symm.1, hw⟩, ⟨v.2 / n, by linarith⟩⟩
        · have hy1 : v.2 ≤ (v.2 / n + 1) * n := by
            have := Int.lt_ediv_add_one_mul_self v.2 (by omega : (0 : ℤ) < n); linarith
          have hy2 : (v.2 / n + 1) * n ≤ v.2 + k₂ * n := by
            have := Int.ediv_mul_le v.2 (by omega : (n : ℤ) ≠ 0); nlinarith
          obtain ⟨w, hw, hwy⟩ := path_y_intermediate (fun u w h ↦ (hR u w h).2)
            hreach.2 ((v.2 / n + 1) * n) hy1 hy2
          exact ⟨w, ⟨hreach.1, hw⟩, ⟨v.2 / n + 1, by linarith⟩⟩
      obtain ⟨w, hvw, ⟨q₂, hq2⟩⟩ := hcross
      have hww : LiftReach n (c, fun _ ↦ false) w (w + (k₁ * n, k₂ * n)) :=
        hvw.symm.trans (hreach.trans (liftReach_shift k₁ k₂ hvw))
      let q₁ : ℤ := w.1 / n
      let a : Site := w + (-q₁ * n, -q₂ * n)
      refine ⟨a, Or.inr ⟨?_, ?_, ?_⟩, ?_⟩
      · simp [a, hq2]; ring
      · simp only [a, Prod.fst_add]
        have := Int.ediv_mul_le w.1 (by omega : (n : ℤ) ≠ 0); nlinarith
      · simp only [a, Prod.fst_add]
        have := Int.lt_ediv_add_one_mul_self w.1 (by omega : (0 : ℤ) < n); nlinarith
      · have hs := liftReach_shift (-q₁) (-q₂) hww
        have heq : w + (k₁ * n, k₂ * n) + (-q₁ * n, -q₂ * n) = a + (k₁ * n, k₂ * n) := by
          ext <;> simp [a] <;> ring
        exact heq ▸ hs
  obtain ⟨a, ha_axis, ha_loop⟩ := hhit
  refine ⟨a, ?_, ha_loop.1, ?_⟩
  · rcases ha_axis with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · apply Finset.mem_union_left
      refine Finset.mem_image.2 ⟨a.2.toNat, Finset.mem_range.2 (by omega), ?_⟩
      ext <;> simp [h1]; omega
    · apply Finset.mem_union_right
      refine Finset.mem_image.2 ⟨a.1.toNat, Finset.mem_range.2 (by omega), ?_⟩
      ext <;> simp [h1]; omega
  · have hnn : Relation.ReflTransGen
        (fun u w ↦ w ∈ neighbors u ∧ liftOpen n (c, fun _ ↦ false) w = true)
        a (a + (k₁ * n, k₂ * n)) :=
      Relation.ReflTransGen.mono (fun _ _ h ↦ ⟨adj2_false.mp h.1, h.2⟩) _ _ ha_loop.2
    have hdist : (m : ℤ) ≤ max |(a + (k₁ * n, k₂ * n)).1 - a.1| |(a + (k₁ * n, k₂ * n)).2 - a.2| := by
      simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_left]
      rcases hne with hk1 | hk2
      · refine le_trans ?_ (le_max_left _ _)
        have h1 : (1 : ℤ) ≤ |k₁| := by
          rcases lt_or_gt_of_ne hk1 with h | h <;> [rw [abs_of_neg h]; rw [abs_of_pos h]] <;> omega
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ n)]
        have hm : (m : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.div_le_self n 3
        nlinarith
      · refine le_trans ?_ (le_max_right _ _)
        have h2 : (1 : ℤ) ≤ |k₂| := by
          rcases lt_or_gt_of_ne hk2 with h | h <;> [rw [abs_of_neg h]; rw [abs_of_pos h]] <;> omega
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ n)]
        have hm : (m : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.div_le_self n 3
        nlinarith
    exact path_box_cluster m hnn hdist

/-- Marginalizing a Bernoulli`(p)` sum over `ι → Bool` onto an injectively embedded finset `B`. -/
theorem sum_bernoulli_embed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Finset Site) (emb : Site → ι) (hinj : Set.InjOn emb (B : Set Site))
    (p : ℝ) (f : Finset Site → ℝ) :
    (∑ c : ι → Bool, f (B.filter fun z ↦ c (emb z) = true) *
      ∏ v : ι, (if c v then p else 1 - p)) = maskMean B p f := by
  classical
  let BT : Finset ι := B.image emb
  let eSplit : (ι → Bool) ≃ ({v // v ∈ BT} → Bool) × ({v // v ∉ BT} → Bool) :=
    { toFun := fun c ↦ (fun v ↦ c v.1, fun v ↦ c v.1)
      invFun := fun fg v ↦ if h : v ∈ BT then fg.1 ⟨v, h⟩ else fg.2 ⟨v, h⟩
      left_inv := fun c ↦ funext fun v ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨g1, g2⟩ ↦ Prod.ext (funext fun ⟨v, hv⟩ ↦ by simp [hv])
        (funext fun ⟨v, hv⟩ ↦ by simp [hv]) }
  rw [Fintype.sum_equiv eSplit _ (fun fg ↦
    f (B.filter fun z ↦ (eSplit.symm fg) (emb z) = true) *
      ((∏ v : {v // v ∈ BT}, if fg.1 v then p else 1 - p) *
       (∏ v : {v // v ∉ BT}, if fg.2 v then p else 1 - p)))]
  swap
  · intro c
    congr 1
    · simp [eSplit]
    · rw [← Finset.prod_mul_prod_compl BT (fun v ↦ if c v then p else 1 - p)]
      congr 1
      · exact (Finset.prod_coe_sort BT (fun v ↦ if c v then p else 1 - p)).symm
      · rw [← Finset.prod_coe_sort BTᶜ (fun v ↦ if c v then p else 1 - p)]
        refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun v ↦ Finset.mem_compl) _ _ fun _ ↦ rfl
  rw [Fintype.sum_prod_type]
  have hindep : ∀ g1 : {v // v ∈ BT} → Bool,
      (∑ g2 : {v // v ∉ BT} → Bool,
        f (B.filter fun z ↦ (eSplit.symm (g1, g2)) (emb z) = true) *
          ((∏ v : {v // v ∈ BT}, if g1 v then p else 1 - p) *
           (∏ v : {v // v ∉ BT}, if g2 v then p else 1 - p))) =
      f (B.filter fun z ↦ if h : emb z ∈ BT then g1 ⟨emb z, h⟩ = true else false) *
        (∏ v : {v // v ∈ BT}, if g1 v then p else 1 - p) := by
    intro g1
    have hfilt : ∀ g2, (B.filter fun z ↦ (eSplit.symm (g1, g2)) (emb z) = true) =
        B.filter fun z ↦ if h : emb z ∈ BT then g1 ⟨emb z, h⟩ = true else false := by
      intro g2; ext z; simp only [Finset.mem_filter, eSplit, Equiv.coe_fn_symm_mk]
      constructor <;> rintro ⟨hz, h⟩ <;> refine ⟨hz, ?_⟩ <;>
        simpa [BT, Finset.mem_image_of_mem emb hz] using h
    simp_rw [hfilt, ← mul_assoc, ← Finset.mul_sum, sum_prod_bernoulli, mul_one]
  simp_rw [hindep]
  -- Biject `g1 : {v // v ∈ BT} → Bool` with `A ∈ B.powerset`!
  unfold maskMean
  let toSub : ({v // v ∈ BT} → Bool) → {A // A ∈ B.powerset} := fun g1 ↦
    ⟨B.filter fun z ↦ if h : emb z ∈ BT then g1 ⟨emb z, h⟩ = true else false,
      Finset.mem_powerset.2 (Finset.filter_subset _ _)⟩
  have hbij : Function.Bijective toSub := by
    constructor
    · intro g1 g1' heq
      have hs : (toSub g1).1 = (toSub g1').1 := congrArg Subtype.val heq
      funext ⟨v, hv⟩
      obtain ⟨z, hzB, rfl⟩ := Finset.mem_image.1 hv
      have h1 : z ∈ (toSub g1).1 ↔ z ∈ (toSub g1').1 := by rw [hs]
      simp only [toSub, Finset.mem_filter, hzB, true_and, dite_eq_left hv] at h1
      cases hg1 : g1 ⟨emb z, hv⟩ <;> cases hg2 : g1' ⟨emb z, hv⟩ <;> simp_all
    · rintro ⟨A, hA⟩
      have hAB : A ⊆ B := Finset.mem_powerset.1 hA
      refine ⟨fun ⟨v, _⟩ ↦ decide (v ∈ A.image emb), Subtype.ext ?_⟩
      ext z
      simp only [toSub, Finset.mem_filter]
      constructor
      · rintro ⟨hzB, h⟩
        rw [dite_eq_left (Finset.mem_image_of_mem emb hzB)] at h
        simp only [decide_eq_true_eq, Finset.mem_image] at h
        obtain ⟨z', hz', heq⟩ := h
        exact hinj (hAB hz') hzB heq ▸ hz'
      · intro hzA
        refine ⟨hAB hzA, ?_⟩
        rw [dite_eq_left (Finset.mem_image_of_mem emb (hAB hzA))]
        simp only [decide_eq_true_eq]
        exact Finset.mem_image_of_mem emb hzA
  rw [← Finset.sum_attach B.powerset]
  refine Fintype.sum_bijective toSub hbij _ _ fun g1 ↦ ?_
  rw [mul_comm]
  congr 1
  -- Show `∏ v : {v // v ∈ BT}, (if g1 v then p else 1 - p) = p ^ A.card * (1 - p) ^ (B \ A).card`
  set A := (toSub g1).1
  have hcardA : A.card = (Finset.univ.filter fun v : {v // v ∈ BT} ↦ g1 v = true).card := by
    refine Finset.card_bij (fun z hz ↦ ⟨emb z, Finset.mem_image_of_mem emb (Finset.mem_filter.1 hz).1⟩)
      ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 := (Finset.mem_filter.1 hz).2
      rwa [dite_eq_left (Finset.mem_image_of_mem emb (Finset.mem_filter.1 hz).1)] at h1
    · intro z1 hz1 z2 hz2 heq
      exact hinj (Finset.mem_filter.1 hz1).1 (Finset.mem_filter.1 hz2).1 (congrArg Subtype.val heq)
    · intro ⟨v, hv⟩ hvf
      obtain ⟨z, hzB, rfl⟩ := Finset.mem_image.1 hv
      have hgv : g1 ⟨emb z, hv⟩ = true := (Finset.mem_filter.1 hvf).2
      exact ⟨z, Finset.mem_filter.2 ⟨hzB, by rw [dite_eq_left hv]; exact hgv⟩, rfl⟩
  have hcardBA : (B \ A).card = (Finset.univ.filter fun v : {v // v ∈ BT} ↦ g1 v = false).card := by
    refine Finset.card_bij (fun z hz ↦ ⟨emb z, Finset.mem_image_of_mem emb (Finset.mem_sdiff.1 hz).1⟩)
      ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have ⟨hzB, hzA⟩ := Finset.mem_sdiff.1 hz
      have hmem : emb z ∈ BT := Finset.mem_image_of_mem emb hzB
      simp only [A, toSub, Finset.mem_filter, hzB, true_and, hmem, dite_true] at hzA
      cases hg : g1 ⟨emb z, hmem⟩ <;> simp_all
    · intro z1 hz1 z2 hz2 heq
      exact hinj (Finset.mem_sdiff.1 hz1).1 (Finset.mem_sdiff.1 hz2).1 (congrArg Subtype.val heq)
    · intro ⟨v, hv⟩ hvf
      obtain ⟨z, hzB, rfl⟩ := Finset.mem_image.1 hv
      have hgv : g1 ⟨emb z, hv⟩ = false := (Finset.mem_filter.1 hvf).2
      refine ⟨z, Finset.mem_sdiff.2 ⟨hzB, ?_⟩, rfl⟩
      simp [A, toSub, hzB, hv, hgv]
  have hneg : (Finset.univ.filter fun v : {v // v ∈ BT} ↦ ¬ g1 v = true) =
      Finset.univ.filter fun v : {v // v ∈ BT} ↦ g1 v = false := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, hneg, hcardA, hcardBA]

/-- For `2 * m + 1 ≤ n`, the box `a + [-m, m]²` embeds injectively into `𝕋_n`, so the probability
of `boxCluster` under the torus Bernoulli`(p)` measure is at most `clusterTail m p`. -/
private theorem torus_boxCluster_le (n m : ℕ) [NeZero n] (hmn : 2 * m + 1 ≤ n)
    (p : unitInterval) (a : Site) :
    (by classical exact ∑ c : TSite n → Bool,
      if boxCluster (liftOpen n (c, fun _ ↦ false)) a m
      then ∏ v : TSite n, (if c v then (p : ℝ) else 1 - (p : ℝ)) else 0) ≤
    clusterTail m p := by
  classical
  let B : Finset Site := Finset.Icc (a.1 - m) (a.1 + m) ×ˢ Finset.Icc (a.2 - m) (a.2 + m)
  have hB_inj : Set.InjOn (projT n) (B : Set Site) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, B, Finset.mem_product, Finset.mem_Icc] at hx hy
    simp only [projT, Prod.mk.injEq] at hxy
    have h1 : ((x.1 - y.1 : ℤ) : ZMod n) = 0 := by push_cast; exact sub_eq_zero.mpr hxy.1
    have h2 : ((x.2 - y.2 : ℤ) : ZMod n) = 0 := by push_cast; exact sub_eq_zero.mpr hxy.2
    obtain ⟨k1, hk1⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp h1
    obtain ⟨k2, hk2⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp h2
    have h1z : k1 = 0 := by nlinarith
    have h2z : k2 = 0 := by nlinarith
    ext <;> [rw [h1z] at hk1; rw [h2z] at hk2] <;> linarith
  let evB : Finset Site → Prop := fun openSet ↦
    boxCluster (fun z ↦ decide (z ∈ openSet)) a m
  have hdep : ∀ c : TSite n → Bool,
      boxCluster (liftOpen n (c, fun _ ↦ false)) a m ↔
      evB (B.filter fun z ↦ c (projT n z) = true) := by
    intro c
    have hag : ∀ z, |z.1 - a.1| ≤ m → |z.2 - a.2| ≤ m →
        liftOpen n (c, fun _ ↦ false) z = decide (z ∈ B.filter fun z ↦ c (projT n z) = true) := by
      intro z hz1 hz2
      have hzB : z ∈ B := by
        simp only [B, Finset.mem_product, Finset.mem_Icc]
        have := abs_le.mp hz1; have := abs_le.mp hz2; omega
      simp [liftOpen, hzB]
    have ha0 : liftOpen n (c, fun _ ↦ false) a =
        decide (a ∈ B.filter fun z ↦ c (projT n z) = true) :=
      hag a (by simp) (by simp)
    unfold evB boxCluster
    rw [ha0]
    constructor <;> rintro ⟨h1, s, hs, hw⟩ <;> refine ⟨h1, s, hs, fun w hws ↦ ?_⟩
    · obtain ⟨hw1, hw2, hp⟩ := hw w hws
      exact ⟨hw1, hw2, Relation.ReflTransGen.mono
        (fun u v hv ↦ ⟨hv.1, hv.2.1, hv.2.2.1, by dsimp only; rw [← hag v hv.2.1 hv.2.2.1]; exact hv.2.2.2⟩)
        _ _ hp⟩
    · obtain ⟨hw1, hw2, hp⟩ := hw w hws
      exact ⟨hw1, hw2, Relation.ReflTransGen.mono
        (fun u v hv ↦ ⟨hv.1, hv.2.1, hv.2.2.1, by rw [hag v hv.2.1 hv.2.2.1]; exact hv.2.2.2⟩)
        _ _ hp⟩
  have hsum_eq :
      (∑ c : TSite n → Bool,
        if boxCluster (liftOpen n (c, fun _ ↦ false)) a m
        then ∏ v : TSite n, (if c v then (p : ℝ) else 1 - (p : ℝ)) else 0) =
      maskMean B (p : ℝ) (fun A ↦ if evB A then 1 else 0) := by
    rw [← sum_bernoulli_embed B (projT n) hB_inj (p : ℝ) (fun A ↦ if evB A then 1 else 0)]
    apply Finset.sum_congr rfl
    intro c _
    rw [hdep c]
    split_ifs <;> ring
  rw [hsum_eq, maskMean_event]
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (bigClusterAt_le p m a)
  intro u hu
  obtain ⟨ha, s, hs, hw⟩ := hu
  have ha' : occupiedAt p u a = true := by
    simp only [decide_eq_true_eq, Finset.mem_filter] at ha; exact ha.2
  refine ⟨s, hs, fun w hws ↦ ⟨ha', ?_⟩⟩
  exact Relation.ReflTransGen.mono (fun _ v hv ↦ ⟨hv.1, by
    have := hv.2.2.2
    simp only [decide_eq_true_eq, Finset.mem_filter] at this
    exact this.2⟩) _ _ (hw w hws).2.2

/-- **Subcritical Contradiction**: if `ℙ_{p₀, 0}(TorusCycle n) ≥ 1/2` for all `n ≥ 10`,
then `criticalProbability ≤ p₀`. -/
theorem critical_le_of_torusProb_ge_half (p₀ : unitInterval)
    (hge : ∀ n : ℕ, [NeZero n] → 10 ≤ n → (1 / 2 : ℝ) ≤ torusProb n p₀ 0 (TorusCycle n)) :
    (criticalProbability : ℝ) ≤ (p₀ : ℝ) := by
  by_contra hlt
  push Not at hlt
  have hp : p₀ < criticalProbability := hlt
  have htend := subcritical_scaled_tail p₀ hp
  have hbound : ∀ n : ℕ, 10 ≤ n → (1 / 2 : ℝ) ≤ 2 * (n : ℝ) * clusterTail (n / 3) p₀ := by
    intro n hn
    have : NeZero n := ⟨by omega⟩
    have h1 := hge n hn
    rw [torusProb_s_zero] at h1
    let axes : Finset Site :=
      (Finset.range n).image (fun y : ℕ ↦ ((0 : ℤ), (y : ℤ))) ∪
      (Finset.range n).image (fun x : ℕ ↦ ((x : ℤ), (0 : ℤ)))
    have haxes_card : (axes.card : ℝ) ≤ 2 * n := by
      have hc : axes.card ≤ 2 * n :=
        (Finset.card_union_le _ _).trans (by
          have h1' := Finset.card_image_le (s := Finset.range n) (f := fun y : ℕ ↦ ((0 : ℤ), (y : ℤ)))
          have h2' := Finset.card_image_le (s := Finset.range n) (f := fun x : ℕ ↦ ((x : ℤ), (0 : ℤ)))
          simp only [Finset.card_range] at h1' h2'
          omega)
      exact_mod_cast hc
    classical
    have hle1 :
        (∑ c : TSite n → Bool,
          if TorusCycle n (c, fun _ ↦ false)
          then ∏ v : TSite n, (if c v then (p₀ : ℝ) else 1 - (p₀ : ℝ)) else 0) ≤
        ∑ a ∈ axes, ∑ c : TSite n → Bool,
          if boxCluster (liftOpen n (c, fun _ ↦ false)) a (n / 3)
          then ∏ v : TSite n, (if c v then (p₀ : ℝ) else 1 - (p₀ : ℝ)) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro c _
      have hw : 0 ≤ ∏ v : TSite n, (if c v then (p₀ : ℝ) else 1 - (p₀ : ℝ)) :=
        Finset.prod_nonneg fun v _ ↦ by split_ifs <;> [exact p₀.2.1; exact sub_nonneg.mpr p₀.2.2]
      split_ifs with hcyc
      · obtain ⟨a, ha, hbc⟩ := torusCycle_zero_implies_axis_cluster n (by omega) c hcyc
        calc ∏ v : TSite n, (if c v then (p₀ : ℝ) else 1 - (p₀ : ℝ))
            = if boxCluster (liftOpen n (c, fun _ ↦ false)) a (n / 3)
              then ∏ v : TSite n, (if c v then (p₀ : ℝ) else 1 - (p₀ : ℝ)) else 0 := by simp [hbc]
          _ ≤ _ := Finset.single_le_sum (f := fun x ↦ if boxCluster (liftOpen n (c, fun _ ↦ false)) x (n / 3) then ∏ v : TSite n, (if c v then (p₀ : ℝ) else 1 - (p₀ : ℝ)) else 0) (fun x _ ↦ by split_ifs; exact hw; exact le_rfl) ha
      · exact Finset.sum_nonneg fun x _ ↦ by split_ifs; exact hw; exact le_rfl
    have hle2 :
        (∑ a ∈ axes, ∑ c : TSite n → Bool,
          if boxCluster (liftOpen n (c, fun _ ↦ false)) a (n / 3)
          then ∏ v : TSite n, (if c v then (p₀ : ℝ) else 1 - (p₀ : ℝ)) else 0) ≤
        (axes.card : ℝ) * clusterTail (n / 3) p₀ := by
      calc _ ≤ ∑ _a ∈ axes, clusterTail (n / 3) p₀ :=
            Finset.sum_le_sum fun a _ ↦ torus_boxCluster_le n (n / 3) (by omega) p₀ a
        _ = (axes.card : ℝ) * clusterTail (n / 3) p₀ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hct : 0 ≤ clusterTail (n / 3) p₀ := by
      rw [clusterTail_eq_measure]; exact measureReal_nonneg
    nlinarith
  have hsubseq : Tendsto (fun k : ℕ ↦ 6 * ((k : ℝ) * clusterTail k p₀)) atTop (𝓝 0) := by
    simpa using htend.const_mul 6
  have hge_half : ∀ k : ℕ, 4 ≤ k → (1 / 2 : ℝ) ≤ 6 * ((k : ℝ) * clusterTail k p₀) := by
    intro k hk
    have hb := hbound (3 * k) (by omega)
    have hdiv : 3 * k / 3 = k := Nat.mul_div_right k (by decide)
    rw [hdiv] at hb
    push_cast at hb
    linarith
  have hlim : (1 / 2 : ℝ) ≤ 0 :=
    ge_of_tendsto hsubseq (eventually_atTop.2 ⟨4, hge_half⟩)
  linarith

end SquareSite.Upper.TorusDuality
