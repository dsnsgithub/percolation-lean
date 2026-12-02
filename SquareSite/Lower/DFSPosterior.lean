module

public import SquareSite.Lower.DFSExplore

namespace SquareSite.Comparison.DFS

noncomputable section

open SquareSite
open SquareSite.History
open SquareSite.Exploration
open SquareSite.Comparison.Local
open SquareSite.Comparison.Posterior

section Helpers

private lemma sdiff_sdiff_eq_union (a b c : Finset Site) :
    (a \ b) \ c = a \ (b ∪ c) := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

private lemma getD_eq_getElem {α : Type*} (xs : List α) (d : α) {i : ℕ} (hi : i < xs.length) :
    xs.getD i d = xs[i] := by
  rw [List.getD_eq_getElem?_getD, (List.getElem_eq_iff hi).mp rfl]
  rfl

private lemma list_map_snd_zipIdx {α : Type*} (xs : List α) :
    ∀ k : ℕ, (xs.zipIdx k).map Prod.snd = (List.range xs.length).map (· + k) := by
  induction xs with
  | nil => intro k; simp
  | cons x xs ih =>
    intro k
    rw [List.length_cons, List.range_succ_eq_map]
    change k :: (xs.zipIdx (k + 1)).map Prod.snd =
      (0 + k) :: ((List.range xs.length).map Nat.succ).map (· + k)
    rw [ih (k + 1), zero_add, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    dsimp
    omega

private lemma mem_zipIdx_self {α : Type*} (xs : List α) {i : ℕ} (hi : i < xs.length) :
    (xs[i], i) ∈ xs.zipIdx := by
  have hi' : i < xs.zipIdx.length := by simp [hi]
  have heq : xs.zipIdx[i] = (xs[i], i) := by simp
  rw [← heq]
  exact List.getElem_mem hi'

private def swapBit (j : Fin 2) : Fin 2 :=
  if j = 0 then 1 else 0

private lemma swapBit_involutive : Function.Involutive swapBit := by
  intro j
  fin_cases j <;> rfl

private lemma swapBit_injective : Function.Injective swapBit :=
  swapBit_involutive.injective

@[simp]
private lemma colParent_parentColumn (o : Bool) (a : Local.Parent) :
    colParent o (parentColumn a o) = a := by
  cases a <;> cases o <;> rfl

@[simp]
private lemma majEdge_ff (o : Bool) (x : Local.Column) :
    majEdge o x (false, false) = 0 := by
  cases o <;> cases x with
  | mk x1 x2 => cases x1 <;> cases x2 <;> decide

@[simp]
private lemma minEdge_ff (o : Bool) (h : ℚ) (x : Local.Column) :
    minEdge o h x (false, false) = 0 := by
  cases o <;> cases x with
  | mk x1 x2 => cases x1 <;> cases x2 <;> simp [minEdge, connects]

private lemma columnMass_ff :
    (columnMass q₀Rat (false, false) : ℝ) = (q₀Rat : ℝ) ^ 2 := by
  simp [columnMass, sq]

private lemma columnMass_parentColumn_eq_prior (a : Local.Parent) (o : Bool) :
    (columnMass q₀Rat (parentColumn a o) : ℝ) = (1 - (q₀Rat : ℝ) ^ 2) * prior 1 a := by
  cases a <;> cases o <;>
    simp only [columnMass, parentColumn, prior, ↓reduceIte] <;>
    norm_num [q₀Rat]

private lemma one_sub_q₀_sq_pos : (0 : ℝ) < 1 - (q₀Rat : ℝ) ^ 2 := by
  norm_num [q₀Rat]

private lemma prodMass_one_sub_q₀_sq_pos (R y : Finset Site) :
    0 < prodMass (1 - (q₀Rat : ℝ) ^ 2) R y := by
  unfold prodMass
  refine Finset.prod_pos fun v _ => ?_
  split_ifs
  · exact one_sub_q₀_sq_pos
  · norm_num [q₀Rat]

private lemma sum_powerset_union {α : Type*} [DecidableEq α] {A C : Finset α}
    (hdisj : Disjoint A C) (f : Finset α → ℝ) :
    ∑ s ∈ (A ∪ C).powerset, f s =
      ∑ s₁ ∈ A.powerset, ∑ s₂ ∈ C.powerset, f (s₁ ∪ s₂) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp ⊢
    exact Finset.union_subset (hp.1.trans Finset.subset_union_left)
      (hp.2.trans Finset.subset_union_right)
  · intro p₁ hp₁ p₂ hp₂ h
    simp only [Finset.mem_product, Finset.mem_powerset] at hp₁ hp₂
    have h1 : p₁.1 = p₂.1 := by
      ext x
      have hx := Finset.ext_iff.mp h x
      simp only [Finset.mem_union] at hx
      constructor
      · intro hxp
        rcases hx.mp (Or.inl hxp) with h' | h'
        · exact h'
        · exact absurd (hp₁.1 hxp) (fun hA => Finset.disjoint_left.mp hdisj hA (hp₂.2 h'))
      · intro hxp
        rcases hx.mpr (Or.inl hxp) with h' | h'
        · exact h'
        · exact absurd (hp₂.1 hxp) (fun hA => Finset.disjoint_left.mp hdisj hA (hp₁.2 h'))
    have h2 : p₁.2 = p₂.2 := by
      ext x
      have hx := Finset.ext_iff.mp h x
      simp only [Finset.mem_union] at hx
      constructor
      · intro hxp
        rcases hx.mp (Or.inr hxp) with h' | h'
        · exact absurd (hp₁.2 hxp) (fun hC => Finset.disjoint_left.mp hdisj (hp₂.1 h') hC)
        · exact h'
      · intro hxp
        rcases hx.mpr (Or.inr hxp) with h' | h'
        · exact absurd (hp₂.2 hxp) (fun hC => Finset.disjoint_left.mp hdisj (hp₁.1 h') hC)
        · exact h'
    exact Prod.ext h1 h2
  · intro s hs
    simp only [Finset.mem_powerset] at hs
    refine ⟨(s ∩ A, s ∩ C), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_powerset]
      exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
    · rw [← Finset.inter_union_distrib_left]
      exact Finset.inter_eq_left.mpr hs
  · intro _ _; rfl

private lemma disjoint_product_univ {α β : Type*} [DecidableEq α] [DecidableEq β]
    [Fintype β] {A C : Finset α} (h : Disjoint A C) :
    Disjoint (A ×ˢ (Finset.univ : Finset β)) (C ×ˢ (Finset.univ : Finset β)) := by
  rw [Finset.disjoint_left]
  intro p hpA hpC
  rw [Finset.mem_product] at hpA hpC
  exact Finset.disjoint_left.mp h hpA.1 hpC.1

private lemma prodMass_layer_union {A C : Finset Site} (hdisj : Disjoint A C)
    {η₁ η₂ : Finset LayerSite} (h₁ : η₁ ⊆ A ×ˢ Finset.univ) (h₂ : η₂ ⊆ C ×ˢ Finset.univ) :
    prodMass (1 - (q₀Rat : ℝ)) ((A ∪ C) ×ˢ Finset.univ) (η₁ ∪ η₂) =
      prodMass (1 - (q₀Rat : ℝ)) (A ×ˢ Finset.univ) η₁ *
        prodMass (1 - (q₀Rat : ℝ)) (C ×ˢ Finset.univ) η₂ := by
  rw [prodMass_split (1 - (q₀Rat : ℝ)) (B := A ×ˢ Finset.univ)
    (Finset.product_subset_product_left Finset.subset_union_left) (η₁ ∪ η₂)]
  have hrest : ((A ∪ C) ×ˢ (Finset.univ : Finset (Fin 2))) \ (A ×ˢ Finset.univ) = C ×ˢ Finset.univ := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_product, Finset.mem_union, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨hAC | hC, hnotA⟩
      · exact absurd hAC hnotA
      · exact hC
    · intro hC
      exact ⟨Or.inr hC, fun hA => Finset.disjoint_left.mp hdisj hA hC⟩
  rw [hrest]
  have hi1 : (η₁ ∪ η₂) ∩ (A ×ˢ Finset.univ) = η₁ := by
    rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h₁,
      Finset.disjoint_iff_inter_eq_empty.mp ((disjoint_product_univ hdisj).symm.mono_left h₂),
      Finset.union_empty]
  have hsdiff : (η₁ ∪ η₂) \ (A ×ˢ Finset.univ) = η₂ := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hp₁ | hp₂, hnotA⟩
      · exact absurd (h₁ hp₁) hnotA
      · exact hp₂
    · intro hp₂
      refine ⟨Or.inr hp₂, fun hA => ?_⟩
      exact Finset.disjoint_left.mp (disjoint_product_univ hdisj) hA (h₂ hp₂)
  rw [hi1, hsdiff]

private lemma colAt_union_disjoint {η₁ η₂ : Finset LayerSite} {R : Finset Site}
    (hdisj : Disjoint η₂ (R ×ˢ Finset.univ)) {z : Site} (hz : z ∈ R) :
    colAt (η₁ ∪ η₂) z = colAt η₁ z := by
  refine colAt_union_of_not_mem ?_ ?_
  · intro h0
    exact Finset.disjoint_left.mp hdisj h0 (Finset.mem_product.mpr ⟨hz, Finset.mem_univ 0⟩)
  · intro h1
    exact Finset.disjoint_left.mp hdisj h1 (Finset.mem_product.mpr ⟨hz, Finset.mem_univ 1⟩)

private lemma colAt_union_disjoint_left {η₁ η₂ : Finset LayerSite} {R : Finset Site}
    (hdisj : Disjoint η₁ (R ×ˢ Finset.univ)) {z : Site} (hz : z ∈ R) :
    colAt (η₁ ∪ η₂) z = colAt η₂ z := by
  rw [Finset.union_comm]
  exact colAt_union_disjoint hdisj hz

private lemma colOfBits_union_of_not_mem {η₁ η₂ : Finset (ℕ × Fin 2)} {i : ℕ}
    (h0 : (i, (0 : Fin 2)) ∉ η₂) (h1 : (i, (1 : Fin 2)) ∉ η₂) :
    colOfBits (η₁ ∪ η₂) i = colOfBits η₁ i := by
  simp [colOfBits, h0, h1]

private lemma colOfBits_union_disjoint {η₁ η₂ : Finset (ℕ × Fin 2)} {S : Finset ℕ}
    (hdisj : Disjoint η₂ (S ×ˢ Finset.univ)) {i : ℕ} (hi : i ∈ S) :
    colOfBits (η₁ ∪ η₂) i = colOfBits η₁ i := by
  refine colOfBits_union_of_not_mem ?_ ?_
  · intro h0
    exact Finset.disjoint_left.mp hdisj h0 (Finset.mem_product.mpr ⟨hi, Finset.mem_univ 0⟩)
  · intro h1
    exact Finset.disjoint_left.mp hdisj h1 (Finset.mem_product.mpr ⟨hi, Finset.mem_univ 1⟩)

private def bitsOfCol {α : Type*} [DecidableEq α] (x : α) (c : Bool × Bool) : Finset (α × Fin 2) :=
  (if c.1 = true then {(x, 0)} else ∅) ∪ (if c.2 = true then {(x, 1)} else ∅)

private lemma mem_bitsOfCol {α : Type*} [DecidableEq α] (x y : α) (c : Bool × Bool) (b : Fin 2) :
    (y, b) ∈ bitsOfCol x c ↔ y = x ∧ (if b = 0 then c.1 else c.2) = true := by
  cases c with
  | mk c1 c2 =>
    fin_cases b <;> cases c1 <;> cases c2 <;> simp [bitsOfCol]

private lemma bitsOfCol_subset {α : Type*} [DecidableEq α] (x : α) (c : Bool × Bool) :
    bitsOfCol x c ⊆ {x} ×ˢ (Finset.univ : Finset (Fin 2)) := by
  intro ⟨y, b⟩ hy
  rw [mem_bitsOfCol] at hy
  simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true]
  exact hy.1

private lemma sum_singleton_colOfBits (i : ℕ) (f : Local.Column → ℝ) :
    ∑ η ∈ ({i} ×ˢ (Finset.univ : Finset (Fin 2))).powerset, f (colOfBits η i) =
      f (false, false) + f (true, false) + f (false, true) + f (true, true) := by
  have hbij :
      ∑ η ∈ ({i} ×ˢ (Finset.univ : Finset (Fin 2))).powerset, f (colOfBits η i) =
        ∑ c ∈ (Finset.univ : Finset (Bool × Bool)), f c := by
    symm
    refine Finset.sum_bij (fun c _ => bitsOfCol i c) ?_ ?_ ?_ ?_
    · intro c _
      exact Finset.mem_powerset.mpr (bitsOfCol_subset i c)
    · intro c₁ _ c₂ _ h
      have h0 := congrArg (fun s => decide ((i, (0 : Fin 2)) ∈ s)) h
      have h1 := congrArg (fun s => decide ((i, (1 : Fin 2)) ∈ s)) h
      simp only [mem_bitsOfCol, true_and] at h0 h1
      cases c₁ with | mk a₁ b₁ => cases c₂ with | mk a₂ b₂ =>
      cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp_all
    · intro η hη
      simp only [Finset.mem_powerset] at hη
      refine ⟨colOfBits η i, Finset.mem_univ _, ?_⟩
      ext ⟨k, b⟩
      rw [mem_bitsOfCol]
      constructor
      · rintro ⟨rfl, hb⟩
        fin_cases b <;> dsimp <;> simpa [colOfBits] using hb
      · intro hkb
        have hk : k = i := Finset.mem_singleton.mp (Finset.mem_product.mp (hη hkb)).1
        subst hk
        refine ⟨rfl, ?_⟩
        fin_cases b <;> dsimp <;> simpa [colOfBits] using hkb
    · intro c _
      cases c with | mk a b =>
      cases a <;> cases b <;> simp [colOfBits, mem_bitsOfCol]
  rw [hbij]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  ring

private lemma sum_singleton_colAt (z : Site) (f : Local.Column → ℝ) :
    ∑ η ∈ ({z} ×ˢ (Finset.univ : Finset (Fin 2))).powerset, f (colAt η z) =
      f (false, false) + f (true, false) + f (false, true) + f (true, true) := by
  have hbij :
      ∑ η ∈ ({z} ×ˢ (Finset.univ : Finset (Fin 2))).powerset, f (colAt η z) =
        ∑ c ∈ (Finset.univ : Finset (Bool × Bool)), f c := by
    symm
    refine Finset.sum_bij (fun c _ => bitsOfCol z (c.2, c.1)) ?_ ?_ ?_ ?_
    · intro c _
      exact Finset.mem_powerset.mpr (bitsOfCol_subset z (c.2, c.1))
    · intro c₁ _ c₂ _ h
      have h0 := congrArg (fun s => decide ((z, (0 : Fin 2)) ∈ s)) h
      have h1 := congrArg (fun s => decide ((z, (1 : Fin 2)) ∈ s)) h
      simp only [mem_bitsOfCol, true_and] at h0 h1
      cases c₁ with | mk a₁ b₁ => cases c₂ with | mk a₂ b₂ =>
      cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;> simp_all
    · intro η hη
      simp only [Finset.mem_powerset] at hη
      refine ⟨colAt η z, Finset.mem_univ _, ?_⟩
      ext ⟨k, b⟩
      rw [mem_bitsOfCol]
      constructor
      · rintro ⟨rfl, hb⟩
        fin_cases b <;> dsimp <;> simpa [colAt] using hb
      · intro hkb
        have hk : k = z := Finset.mem_singleton.mp (Finset.mem_product.mp (hη hkb)).1
        subst hk
        refine ⟨rfl, ?_⟩
        fin_cases b <;> dsimp <;> simpa [colAt] using hkb
    · intro c _
      cases c with | mk a b =>
      cases a <;> cases b <;> simp [colAt, mem_bitsOfCol]
  rw [hbij]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  ring

private lemma sum_col_eq_majEdgeLift (i : ℕ) (o : Bool) (a_p : Local.Parent)
    (g : Local.Parent → ℝ) :
    ∑ η ∈ ({i} ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
      (columnMass q₀Rat (colOfBits η i) : ℝ) *
        (majEdge o (parentColumn a_p o) (colOfBits η i) : ℝ) *
        g (colParent o (colOfBits η i)) =
      majEdgeLift a_p g := by
  rw [sum_singleton_colOfBits i (fun c =>
    (columnMass q₀Rat c : ℝ) * (majEdge o (parentColumn a_p o) c : ℝ) * g (colParent o c))]
  simp only [majEdge_ff, Rat.cast_zero, mul_zero, zero_mul, zero_add]
  have hmaj := majEdgeLift_eq_sum a_p o g
  have hsum :
      ∑ a_c ∈ ({Local.Parent.weak, Local.Parent.strong, Local.Parent.both} : Finset Local.Parent),
        (columnMass q₀Rat (parentColumn a_c o) : ℝ) *
          (parentEdge false 1 a_p a_c : ℝ) * g a_c =
        (columnMass q₀Rat (parentColumn .weak o) : ℝ) *
          (parentEdge false 1 a_p .weak : ℝ) * g .weak +
        (columnMass q₀Rat (parentColumn .strong o) : ℝ) *
          (parentEdge false 1 a_p .strong : ℝ) * g .strong +
        (columnMass q₀Rat (parentColumn .both o) : ℝ) *
          (parentEdge false 1 a_p .both : ℝ) * g .both := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  rw [hmaj, hsum]
  have hw := majEdge_parentColumn a_p (by cases a_p <;> simp) .weak (by simp) o (by cases o; simp; simp)
  have hs := majEdge_parentColumn a_p (by cases a_p <;> simp) .strong (by simp) o (by cases o; simp; simp)
  have hb := majEdge_parentColumn a_p (by cases a_p <;> simp) .both (by simp) o (by cases o; simp; simp)
  cases o
  · simp only [parentColumn, colParent] at hw hs hb ⊢; simp [← hw, ← hs, ← hb]
  · simp only [parentColumn, colParent] at hw hs hb ⊢; simp [← hw, ← hs, ← hb]; ring

private lemma sum_col_eq_minEdgeLift (i : ℕ) (o : Bool) (h_q : ℚ) (a_p : Local.Parent)
    (g : Local.Parent → ℝ) :
    ∑ η ∈ ({i} ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
      (columnMass q₀Rat (colOfBits η i) : ℝ) *
        (minEdge o h_q (parentColumn a_p o) (colOfBits η i) : ℝ) *
        g (colParent (!o) (colOfBits η i)) =
      minEdgeLift (h_q : ℝ) a_p g := by
  rw [sum_singleton_colOfBits i (fun c =>
    (columnMass q₀Rat c : ℝ) * (minEdge o h_q (parentColumn a_p o) c : ℝ) * g (colParent (!o) c))]
  simp only [minEdge_ff, Rat.cast_zero, mul_zero, zero_mul, zero_add]
  have hmin := minEdgeLift_eq_sum h_q a_p o g
  have hsum :
      ∑ a_c ∈ ({Local.Parent.weak, Local.Parent.strong, Local.Parent.both} : Finset Local.Parent),
        (columnMass q₀Rat (parentColumn a_c (!o)) : ℝ) *
          (parentEdge true h_q a_p a_c : ℝ) * g a_c =
        (columnMass q₀Rat (parentColumn .weak (!o)) : ℝ) *
          (parentEdge true h_q a_p .weak : ℝ) * g .weak +
        (columnMass q₀Rat (parentColumn .strong (!o)) : ℝ) *
          (parentEdge true h_q a_p .strong : ℝ) * g .strong +
        (columnMass q₀Rat (parentColumn .both (!o)) : ℝ) *
          (parentEdge true h_q a_p .both : ℝ) * g .both := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  rw [hmin, hsum]
  have hw := minEdge_parentColumn h_q a_p .weak o
  have hs := minEdge_parentColumn h_q a_p .strong o
  have hb := minEdge_parentColumn h_q a_p .both o
  cases o
  · simp only [parentColumn, colParent, Bool.not_false] at hw hs hb ⊢
    simp [← hw, ← hs, ← hb]; ring
  · simp only [parentColumn, colParent, Bool.not_true] at hw hs hb ⊢
    simp [← hw, ← hs, ← hb]

private lemma sum_col_root_nonzero (z : Site) (o : Bool) (g : Local.Parent → ℝ) :
    ∑ η ∈ ({z} ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
      (if colAt η z ≠ (false, false) then
        (columnMass q₀Rat (colAt η z) : ℝ) * g (colParent o (colAt η z))
      else 0) =
      (1 - (q₀Rat : ℝ) ^ 2) * sumPrior 1 g := by
  rw [sum_singleton_colAt z (fun c =>
    if c ≠ (false, false) then (columnMass q₀Rat c : ℝ) * g (colParent o c) else 0)]
  have hw := columnMass_parentColumn_eq_prior .weak o
  have hs := columnMass_parentColumn_eq_prior .strong o
  have hb := columnMass_parentColumn_eq_prior .both o
  cases o <;>
    simp only [parentColumn, colParent, Bool.true_eq_false, ↓reduceIte, ne_eq, not_true_eq_false,
      Prod.mk.injEq, and_self, Bool.false_eq_true, not_false_eq_true, and_true, true_and,
      sumPrior] at hw hs hb ⊢ <;>
    (rw [hw, hs, hb]; ring)

private lemma sum_col_root_zero (z : Site) :
    ∑ η ∈ ({z} ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
      (if colAt η z = (false, false) then (columnMass q₀Rat (colAt η z) : ℝ) else 0) =
      (q₀Rat : ℝ) ^ 2 := by
  rw [sum_singleton_colAt z (fun c => if c = (false, false) then (columnMass q₀Rat c : ℝ) else 0)]
  simp [columnMass_ff]

end Helpers

section SlotsAndShapes

private lemma majorityDirs_length_le_two (d : Site) : (majorityDirs d).length ≤ 2 := by
  have hb : ∀ b : Bool, (allDirs.filter (fun x => positive x == b)).length ≤ 2 := by decide
  simpa [majorityDirs] using hb (positive d)

private lemma freeDirs_length_le {A : Finset Site} {pos : Site} {L : List Site} :
    (freeDirs A pos L).length ≤ L.length :=
  List.length_filter_le _ _

private lemma shapeOf_maj_le_two (A : Finset Site) (e : Entry) :
    (shapeOf A e).majority ≤ 2 :=
  freeDirs_length_le.trans (majorityDirs_length_le_two e.dir)

private lemma shapeOf_eq_len {n k : ℕ} {s : State} {sp : List Frame}
    (hinv : DFSInv n k s sp) {e : Entry} {rest : List Entry} (hst : s.stack = e :: rest) :
    (shapeOf s.assigned e).majority + (shapeOf s.assigned e).minority.toNat =
      (slotDirs s.assigned e).length := by
  have hle : (freeDirs s.assigned e.pos (minorityDirs e.dir)).length ≤ 1 :=
    minority_le_one hinv.inv hst
  unfold shapeOf slotDirs
  rw [List.length_append]
  cases hlen : (freeDirs s.assigned e.pos (minorityDirs e.dir)).length with
  | zero => simp
  | succ m =>
    have hm : m = 0 := by omega
    subst hm
    simp

private lemma slotDirs_nonempty_iff_shape {n k : ℕ} {s : State} {sp : List Frame}
    (hinv : DFSInv n k s sp) {e : Entry} {rest : List Entry} (hst : s.stack = e :: rest) :
    slotDirs s.assigned e ≠ [] ↔
      shapeOf s.assigned e ∈ Local.shapes ∧
        (shapeOf s.assigned e).majority + (shapeOf s.assigned e).minority.toNat =
          (slotDirs s.assigned e).length := by
  have heq := shapeOf_eq_len hinv hst
  have hmaj := shapeOf_maj_le_two s.assigned e
  constructor
  · intro hne
    refine ⟨?_, heq⟩
    have hpos : 0 < (shapeOf s.assigned e).majority + (shapeOf s.assigned e).minority.toNat := by
      rw [heq]
      exact List.length_pos_of_ne_nil hne
    rcases hm : shapeOf s.assigned e with ⟨maj, min⟩
    rw [hm] at hmaj hpos
    dsimp only at hmaj hpos
    cases min
    · simp only [Bool.toNat_false, add_zero] at hpos
      interval_cases maj <;> decide
    · interval_cases maj <;> decide
  · rintro ⟨hsh, _⟩ hnil
    rw [hnil, List.length_nil] at heq
    rcases hm : shapeOf s.assigned e with ⟨maj, min⟩
    rw [hm] at hsh heq
    dsimp only at heq
    have : maj = 0 ∧ min = false := by
      cases min
      · simp only [Bool.toNat_false, add_zero] at heq; exact ⟨heq, rfl⟩
      · simp only [Bool.toNat_true] at heq; omega
    rw [this.1, this.2] at hsh
    revert hsh; decide

private lemma nodup_slotDirs (A : Finset Site) (e : Entry) : (slotDirs A e).Nodup := by
  have hnodup_all :
      ∀ b : Bool, (allDirs.filter (fun x => positive x == b) ++
        allDirs.filter (fun x => positive x != b)).Nodup := by decide
  have hall := hnodup_all (positive e.dir)
  unfold slotDirs freeDirs majorityDirs minorityDirs
  exact (List.Pairwise.sublist
    (List.Sublist.append List.filter_sublist List.filter_sublist) hall)

private lemma slotPos_mem_slotSites (A : Finset Site) (e : Entry) {i : ℕ}
    (hi : i < (slotDirs A e).length) :
    slotPos e (slotDirs A e) i ∈ slotSites A e := by
  rw [slotSites_eq_image]
  exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)

end SlotsAndShapes

section StackExpectation

private def expectRoot : ℕ → (List Local.Parent → ℝ) → ℝ
  | 0, Φ => Φ []
  | k + 1, Φ => sumPrior 1 (fun a => expectRoot k (fun as => Φ (a :: as)))

private def majFold : ℕ → Local.Parent → (List Local.Parent → ℝ) → ℝ
  | 0, _, g => g []
  | k + 1, a, g => majEdgeLift a (fun b => majFold k a (fun bs => g (b :: bs)))

private lemma majFold_succ (k : ℕ) (a : Local.Parent) (g : List Local.Parent → ℝ) :
    majFold (k + 1) a g = majEdgeLift a (fun b => majFold k a (fun bs => g (b :: bs))) := rfl

private def frameSlots (f : Frame) : ℕ :=
  (successes f.shape f.y - f.doneMaj.length) +
    if minorityBit f.shape f.y = some true then 1 else 0

private def frameEval (f : Frame) (g : List Local.Parent → ℝ) (a : Local.Parent) : ℝ :=
  let h := retention h₀Rat f.shape.majority (successes f.shape f.y)
  let recF : ℝ :=
    recordFactor q₀Rat h f.shape.majority
      (successes f.shape f.y) (minorityBit f.shape f.y) a tunedSettings
  let doneP := (f.doneMaj.map (fun w => w a)).prod
  let kMaj := successes f.shape f.y - f.doneMaj.length
  recF * doneP *
    majFold kMaj a (fun ms =>
      if minorityBit f.shape f.y = some true then
        minEdgeLift (h : ℝ) a (fun m => g (ms ++ [m]))
      else
        g ms)

private def peelAllSlots (f : Frame) (Φ : List Local.Parent → ℝ) :
    Local.Parent → List Local.Parent → ℝ :=
  fun a rest => frameEval f (fun cs => Φ (cs ++ rest)) a

private def plugChildFrame (f : Frame) (G : Local.Parent → List Local.Parent → ℝ) :
    Local.Parent → List Local.Parent → ℝ :=
  fun a_f rest =>
    let h := retention h₀Rat f.shape.majority (successes f.shape f.y)
    let recF : ℝ :=
      recordFactor q₀Rat h f.shape.majority
        (successes f.shape f.y) (minorityBit f.shape f.y) a_f tunedSettings
    let doneP := (f.doneMaj.map (fun w => w a_f)).prod
    let kMaj := successes f.shape f.y - f.doneMaj.length
    if 0 < kMaj then
      recF * doneP *
        majEdgeLift a_f (fun b_first =>
          majFold (kMaj - 1) a_f (fun ms =>
            if minorityBit f.shape f.y = some true then
              minEdgeLift (h : ℝ) a_f (fun m => G b_first (ms ++ [m] ++ rest))
            else
              G b_first (ms ++ rest)))
    else
      recF * doneP * minEdgeLift (h : ℝ) a_f (fun m_first => G m_first rest)

private def evalFrom : List Frame → (Local.Parent → List Local.Parent → ℝ) → ℕ → ℝ
  | [], G, kRoot => sumPrior 1 (fun a => expectRoot kRoot (G a))
  | f :: tail, G, kRoot => evalFrom tail (plugChildFrame f G) kRoot

private def evalStack : List Frame → ℕ → (List Local.Parent → ℝ) → ℝ
  | [], kRoot, Φ => expectRoot kRoot Φ
  | f₀ :: fs, kRoot, Φ => evalFrom fs (peelAllSlots f₀ Φ) kRoot

private def kRootOf (stk : List Entry) (sp : List Frame) : ℕ :=
  match sp with
  | [] => stk.length
  | _ :: _ => stk.tail.length - (sp.flatMap frameTailMinList).length

private def totalSlots : List Frame → ℕ → ℕ
  | [], kRoot => kRoot
  | f₀ :: fs, kRoot => frameSlots f₀ + (fs.map (fun f => frameSlots f - 1)).sum + kRoot

private lemma majEdgeLift_const_mul (a : Local.Parent) (c : ℝ) (g : Local.Parent → ℝ) :
    majEdgeLift a (fun b => c * g b) = c * majEdgeLift a g := by
  unfold majEdgeLift
  split_ifs <;> ring

private lemma minEdgeLift_const_mul (h : ℝ) (a : Local.Parent) (c : ℝ) (g : Local.Parent → ℝ) :
    minEdgeLift h a (fun b => c * g b) = c * minEdgeLift h a g := by
  unfold minEdgeLift
  split_ifs <;> ring

private lemma majEdgeLift_mul_right (a : Local.Parent) (c : ℝ) (g : Local.Parent → ℝ) :
    majEdgeLift a (fun b => g b * c) = majEdgeLift a g * c := by
  unfold majEdgeLift
  split_ifs <;> ring

private lemma minEdgeLift_mul_right (h : ℝ) (a : Local.Parent) (c : ℝ) (g : Local.Parent → ℝ) :
    minEdgeLift h a (fun b => g b * c) = minEdgeLift h a g * c := by
  unfold minEdgeLift
  split_ifs <;> ring

private lemma sumPrior_mul_left (v c : ℝ) (g : Local.Parent → ℝ) :
    sumPrior v (fun a => c * g a) = c * sumPrior v g := by
  unfold sumPrior
  ring

private lemma sumPrior_mul_right (v c : ℝ) (g : Local.Parent → ℝ) :
    sumPrior v (fun a => g a * c) = sumPrior v g * c := by
  unfold sumPrior
  ring

private lemma majEdgeLift_const (a : Local.Parent) (c : ℝ) :
    majEdgeLift a (fun _ => c) = c * majEdgeLift a (fun _ => 1) := by
  simpa using majEdgeLift_const_mul a c (fun _ => 1)

private lemma minEdgeLift_const (h : ℝ) (a : Local.Parent) (c : ℝ) :
    minEdgeLift h a (fun _ => c) = c * minEdgeLift h a (fun _ => 1) := by
  simpa using minEdgeLift_const_mul h a c (fun _ => 1)

private lemma majEdgeLift_add (a : Local.Parent) (g₁ g₂ : Local.Parent → ℝ) :
    majEdgeLift a (fun b => g₁ b + g₂ b) = majEdgeLift a g₁ + majEdgeLift a g₂ := by
  unfold majEdgeLift
  split_ifs <;> ring

private lemma minEdgeLift_add (h : ℝ) (a : Local.Parent) (g₁ g₂ : Local.Parent → ℝ) :
    minEdgeLift h a (fun b => g₁ b + g₂ b) = minEdgeLift h a g₁ + minEdgeLift h a g₂ := by
  unfold minEdgeLift
  split_ifs <;> ring

private lemma sumPrior_add (v : ℝ) (g₁ g₂ : Local.Parent → ℝ) :
    sumPrior v (fun a => g₁ a + g₂ a) = sumPrior v g₁ + sumPrior v g₂ := by
  unfold sumPrior
  ring

private lemma expectRoot_const (k : ℕ) (c : ℝ) :
    expectRoot k (fun _ => c) = c := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold expectRoot
    simp only [ih, sumPrior_const (c := c) (hv := zero_le_one)]

private lemma expectRoot_mul_right (k : ℕ) (c : ℝ) (Φ : List Local.Parent → ℝ) :
    expectRoot k (fun as => Φ as * c) = expectRoot k Φ * c := by
  induction k generalizing Φ with
  | zero => rfl
  | succ k ih =>
    unfold expectRoot
    simp only [ih, sumPrior_mul_right]

private lemma expectRoot_mul_left (k : ℕ) (c : ℝ) (Φ : List Local.Parent → ℝ) :
    expectRoot k (fun as => c * Φ as) = c * expectRoot k Φ := by
  have h1 : (fun as => c * Φ as) = fun as => Φ as * c := by ext as; ring
  rw [h1, expectRoot_mul_right]
  ring

private lemma expectRoot_congr (k : ℕ) {Φ₁ Φ₂ : List Local.Parent → ℝ}
    (h : ∀ as, as.length = k → Φ₁ as = Φ₂ as) :
    expectRoot k Φ₁ = expectRoot k Φ₂ := by
  induction k generalizing Φ₁ Φ₂ with
  | zero => exact h [] rfl
  | succ k ih =>
    unfold expectRoot
    congr 1
    ext a
    exact ih (fun as has => h (a :: as) (by simp [has]))

private lemma expectRoot_add (k : ℕ) (Φ₁ Φ₂ : List Local.Parent → ℝ) :
    expectRoot k (fun as => Φ₁ as + Φ₂ as) = expectRoot k Φ₁ + expectRoot k Φ₂ := by
  induction k generalizing Φ₁ Φ₂ with
  | zero => rfl
  | succ k ih =>
    unfold expectRoot
    have hfun : (fun a => expectRoot k (fun as => Φ₁ (a :: as) + Φ₂ (a :: as))) =
        fun a => expectRoot k (fun as => Φ₁ (a :: as)) + expectRoot k (fun as => Φ₂ (a :: as)) := by
      ext a; exact ih (fun as => Φ₁ (a :: as)) (fun as => Φ₂ (a :: as))
    rw [hfun, sumPrior_add]

private lemma expectRoot_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) (k : ℕ)
    (F : ι → List Local.Parent → ℝ) :
    expectRoot k (fun as => ∑ x ∈ S, F x as) = ∑ x ∈ S, expectRoot k (F x) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact expectRoot_const k 0
  | @insert y S hy ih =>
    have hfun : (fun as => ∑ x ∈ insert y S, F x as) =
        fun as => F y as + ∑ x ∈ S, F x as := by
      ext as; rw [Finset.sum_insert hy]
    rw [hfun, Finset.sum_insert hy, ← ih]
    exact expectRoot_add k (F y) (fun as => ∑ x ∈ S, F x as)

private lemma majFold_congr (k : ℕ) (a : Local.Parent) {g₁ g₂ : List Local.Parent → ℝ}
    (h : ∀ bs, bs.length = k → g₁ bs = g₂ bs) :
    majFold k a g₁ = majFold k a g₂ := by
  induction k generalizing g₁ g₂ with
  | zero => exact h [] rfl
  | succ k ih =>
    unfold majFold
    congr 1
    ext b
    exact ih (fun bs hbs => h (b :: bs) (by simp [hbs]))

private lemma majFold_const (k : ℕ) (a : Local.Parent) (c : ℝ) :
    majFold k a (fun _ => c) = c * (majEdgeLift a (fun _ => 1)) ^ k := by
  induction k with
  | zero => simp [majFold]
  | succ k ih =>
    unfold majFold
    simp only [ih, majEdgeLift_mul_right, majEdgeLift_const a c]
    ring

private lemma majFold_mul_right (k : ℕ) (a : Local.Parent) (c : ℝ) (g : List Local.Parent → ℝ) :
    majFold k a (fun bs => g bs * c) = majFold k a g * c := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    unfold majFold
    simp only [ih, majEdgeLift_mul_right]

private lemma majFold_mul_const_left (k : ℕ) (a : Local.Parent) (c : ℝ) (g : List Local.Parent → ℝ) :
    majFold k a (fun bs => c * g bs) = c * majFold k a g := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    unfold majFold
    simp only [ih, majEdgeLift_const_mul]

private lemma majFold_add (k : ℕ) (a : Local.Parent) (g₁ g₂ : List Local.Parent → ℝ) :
    majFold k a (fun bs => g₁ bs + g₂ bs) = majFold k a g₁ + majFold k a g₂ := by
  induction k generalizing g₁ g₂ with
  | zero => rfl
  | succ k ih =>
    unfold majFold
    have hfun :
        (fun b => majFold k a fun bs => g₁ (b :: bs) + g₂ (b :: bs)) =
          fun b => majFold k a (fun bs => g₁ (b :: bs)) + majFold k a (fun bs => g₂ (b :: bs)) := by
      ext b
      exact ih (fun bs => g₁ (b :: bs)) (fun bs => g₂ (b :: bs))
    rw [hfun, majEdgeLift_add]

private lemma frameEval_congr (f : Frame) (a : Local.Parent) {g₁ g₂ : List Local.Parent → ℝ}
    (h : ∀ cs, cs.length = frameSlots f → g₁ cs = g₂ cs) :
    frameEval f g₁ a = frameEval f g₂ a := by
  unfold frameEval
  dsimp only
  congr 1
  refine majFold_congr _ _ fun ms hms => ?_
  split_ifs with hmin
  · congr 1
    ext m
    exact h (ms ++ [m]) (by simp [frameSlots, hms, hmin])
  · exact h ms (by simp [frameSlots, hms, hmin])

private lemma frameEval_const (f : Frame) (hf : FrameInv f) (a : Local.Parent) (c : ℝ) :
    frameEval f (fun _ => c) a = c * f.factor (fun _ => 1) a := by
  unfold frameEval Frame.factor
  dsimp only
  have hmin_if := hf.h_min_if
  have hd_len := hf.hd_len
  by_cases hlt : f.doneMaj.length < successes f.shape f.y
  · have hrem : successes f.shape f.y - f.doneMaj.length = f.remMajCount + 1 := by
      unfold Frame.remMajCount; omega
    simp only [hlt, ↓reduceIte, hrem]
    by_cases hmin : minorityBit f.shape f.y = some true
    · have hinner :
          (fun ms : List Local.Parent =>
            if minorityBit f.shape f.y = some true then
              minEdgeLift (retention h₀Rat f.shape.majority (successes f.shape f.y) : ℝ) a (fun _ => c)
            else c) =
            fun _ =>
              c * minEdgeLift (retention h₀Rat f.shape.majority (successes f.shape f.y) : ℝ) a (fun _ => 1) := by
        ext _
        simp only [hmin, ↓reduceIte]
        exact minEdgeLift_const _ a c
      rw [hinner, majFold_const, majEdgeLift_const a 1, one_mul, pow_succ']
      simp only [hmin, ↓reduceIte]
      ring
    · have hinner :
          (fun ms : List Local.Parent =>
            if minorityBit f.shape f.y = some true then
              minEdgeLift (retention h₀Rat f.shape.majority (successes f.shape f.y) : ℝ) a (fun _ => c)
            else c) = fun _ => c := by
        ext _; simp only [hmin, ↓reduceIte]
      rw [hinner, majFold_const, majEdgeLift_const a 1, one_mul, pow_succ']
      simp only [hmin, ↓reduceIte]
      ring
  · have heq : f.doneMaj.length = successes f.shape f.y := by omega
    have hmin : minorityBit f.shape f.y = some true := hmin_if heq
    have hsub : successes f.shape f.y - f.doneMaj.length = 0 := by omega
    simp only [hlt, ↓reduceIte, hsub, majFold, hmin]
    rw [minEdgeLift_const]
    ring

private lemma frameEval_mul_left (f : Frame) (a : Local.Parent) (c : ℝ)
    (g : List Local.Parent → ℝ) :
    frameEval f (fun cs => c * g cs) a = c * frameEval f g a := by
  unfold frameEval
  dsimp only
  have h1 :
      (fun ms =>
        if minorityBit f.shape f.y = some true then
          minEdgeLift (retention h₀Rat f.shape.majority (successes f.shape f.y) : ℝ) a
            (fun m => c * g (ms ++ [m]))
        else c * g ms) =
      fun ms =>
        c * if minorityBit f.shape f.y = some true then
          minEdgeLift (retention h₀Rat f.shape.majority (successes f.shape f.y) : ℝ) a
            (fun m => g (ms ++ [m]))
        else g ms := by
    ext ms
    split_ifs
    · exact minEdgeLift_const_mul _ _ _ _
    · rfl
  rw [h1, majFold_mul_const_left]
  ring

private lemma frameEval_add (f : Frame) (a : Local.Parent) (g₁ g₂ : List Local.Parent → ℝ) :
    frameEval f (fun cs => g₁ cs + g₂ cs) a = frameEval f g₁ a + frameEval f g₂ a := by
  unfold frameEval
  dsimp only
  have h1 :
      (fun ms =>
        if minorityBit f.shape f.y = some true then
          minEdgeLift (retention h₀Rat f.shape.majority (successes f.shape f.y) : ℝ) a
            (fun m => g₁ (ms ++ [m]) + g₂ (ms ++ [m]))
        else g₁ ms + g₂ ms) =
      fun ms =>
        (if minorityBit f.shape f.y = some true then
          minEdgeLift (retention h₀Rat f.shape.majority (successes f.shape f.y) : ℝ) a
            (fun m => g₁ (ms ++ [m]))
        else g₁ ms) +
        (if minorityBit f.shape f.y = some true then
          minEdgeLift (retention h₀Rat f.shape.majority (successes f.shape f.y) : ℝ) a
            (fun m => g₂ (ms ++ [m]))
        else g₂ ms) := by
    ext ms
    split_ifs
    · exact minEdgeLift_add _ _ _ _
    · rfl
  rw [h1, majFold_add]
  ring

private lemma plugChildFrame_const (f : Frame) (hf : FrameInv f) (G : Local.Parent → ℝ)
    (a_f : Local.Parent) (rest : List Local.Parent) :
    plugChildFrame f (fun b _ => G b) a_f rest = f.factor G a_f := by
  unfold plugChildFrame Frame.factor
  dsimp only
  have hmin_if := hf.h_min_if
  have hd_len := hf.hd_len
  by_cases hlt : f.doneMaj.length < successes f.shape f.y
  · have hpos : 0 < successes f.shape f.y - f.doneMaj.length := by omega
    have hrem : successes f.shape f.y - f.doneMaj.length - 1 = f.remMajCount := by
      unfold Frame.remMajCount; omega
    simp only [hlt, ↓reduceIte, hpos, hrem]
    by_cases hmin : minorityBit f.shape f.y = some true
    · have hinner :
          (fun b_first =>
            majFold f.remMajCount a_f (fun ms =>
              if minorityBit f.shape f.y = some true then
                minEdgeLift (retention h₀Rat f.shape.majority (successes f.shape f.y) : ℝ) a_f
                  (fun _ => G b_first)
              else G b_first)) =
            fun b_first =>
              G b_first * (minEdgeLift (retention h₀Rat f.shape.majority (successes f.shape f.y) : ℝ) a_f (fun _ => 1) *
                (majEdgeLift a_f (fun _ => 1)) ^ f.remMajCount) := by
        ext b_first
        have hconst :
            (fun ms : List Local.Parent =>
              if minorityBit f.shape f.y = some true then
                minEdgeLift (retention h₀Rat f.shape.majority (successes f.shape f.y) : ℝ) a_f
                  (fun _ => G b_first)
              else G b_first) =
              fun _ => G b_first *
                minEdgeLift (retention h₀Rat f.shape.majority (successes f.shape f.y) : ℝ) a_f (fun _ => 1) := by
          ext _
          simp only [hmin, ↓reduceIte]
          exact minEdgeLift_const _ a_f (G b_first)
        rw [hconst, majFold_const]
        ring
      rw [hinner, majEdgeLift_mul_right]
      simp only [hmin, ↓reduceIte]
      ring
    · have hinner :
          (fun b_first =>
            majFold f.remMajCount a_f (fun ms =>
              if minorityBit f.shape f.y = some true then
                minEdgeLift (retention h₀Rat f.shape.majority (successes f.shape f.y) : ℝ) a_f
                  (fun _ => G b_first)
              else G b_first)) =
            fun b_first => G b_first * (majEdgeLift a_f (fun _ => 1)) ^ f.remMajCount := by
        ext b_first
        have hconst :
            (fun ms : List Local.Parent =>
              if minorityBit f.shape f.y = some true then
                minEdgeLift (retention h₀Rat f.shape.majority (successes f.shape f.y) : ℝ) a_f
                  (fun _ => G b_first)
              else G b_first) = fun _ => G b_first := by
          ext _; simp only [hmin, ↓reduceIte]
        rw [hconst, majFold_const]
      rw [hinner, majEdgeLift_mul_right]
      simp only [hmin, ↓reduceIte, mul_one]
      ring
  · have heq : f.doneMaj.length = successes f.shape f.y := by omega
    have hpos : ¬ (0 < successes f.shape f.y - f.doneMaj.length) := by omega
    simp only [hlt, ↓reduceIte, hpos]

private lemma plugChildFrame_mul_left (f : Frame) (G : Local.Parent → List Local.Parent → ℝ)
    (c : ℝ) (a_f : Local.Parent) (rest : List Local.Parent) :
    plugChildFrame f (fun b r => c * G b r) a_f rest = c * plugChildFrame f G a_f rest := by
  unfold plugChildFrame
  dsimp only
  by_cases hpos : 0 < successes f.shape f.y - f.doneMaj.length
  · simp only [hpos, ↓reduceIte]
    have h1 :
        (fun b_first =>
          majFold (successes f.shape f.y - f.doneMaj.length - 1) a_f (fun ms =>
            if minorityBit f.shape f.y = some true then
              minEdgeLift (retention h₀Rat f.shape.majority (successes f.shape f.y) : ℝ) a_f
                (fun m => c * G b_first (ms ++ [m] ++ rest))
            else c * G b_first (ms ++ rest))) =
          fun b_first =>
            c * majFold (successes f.shape f.y - f.doneMaj.length - 1) a_f (fun ms =>
              if minorityBit f.shape f.y = some true then
                minEdgeLift (retention h₀Rat f.shape.majority (successes f.shape f.y) : ℝ) a_f
                  (fun m => G b_first (ms ++ [m] ++ rest))
              else G b_first (ms ++ rest)) := by
      ext b_first
      rw [← majFold_mul_const_left]
      congr 1; ext ms
      by_cases hmin : minorityBit f.shape f.y = some true
      · simp only [hmin, ↓reduceIte, minEdgeLift_const_mul]
      · simp only [hmin, ↓reduceIte]
    rw [h1, majEdgeLift_const_mul]
    ring
  · simp only [hpos, ↓reduceIte, minEdgeLift_const_mul]
    ring

private lemma plugChildFrame_add (f : Frame) (G₁ G₂ : Local.Parent → List Local.Parent → ℝ)
    (a_f : Local.Parent) (rest : List Local.Parent) :
    plugChildFrame f (fun b r => G₁ b r + G₂ b r) a_f rest =
      plugChildFrame f G₁ a_f rest + plugChildFrame f G₂ a_f rest := by
  unfold plugChildFrame
  dsimp only
  by_cases hpos : 0 < successes f.shape f.y - f.doneMaj.length
  · simp only [hpos, ↓reduceIte]
    have h1 :
        (fun b_first =>
          majFold (successes f.shape f.y - f.doneMaj.length - 1) a_f (fun ms =>
            if minorityBit f.shape f.y = some true then
              minEdgeLift (retention h₀Rat f.shape.majority (successes f.shape f.y) : ℝ) a_f
                (fun m => G₁ b_first (ms ++ [m] ++ rest) + G₂ b_first (ms ++ [m] ++ rest))
            else G₁ b_first (ms ++ rest) + G₂ b_first (ms ++ rest))) =
          fun b_first =>
            majFold (successes f.shape f.y - f.doneMaj.length - 1) a_f (fun ms =>
              if minorityBit f.shape f.y = some true then
                minEdgeLift (retention h₀Rat f.shape.majority (successes f.shape f.y) : ℝ) a_f
                  (fun m => G₁ b_first (ms ++ [m] ++ rest))
              else G₁ b_first (ms ++ rest)) +
            majFold (successes f.shape f.y - f.doneMaj.length - 1) a_f (fun ms =>
              if minorityBit f.shape f.y = some true then
                minEdgeLift (retention h₀Rat f.shape.majority (successes f.shape f.y) : ℝ) a_f
                  (fun m => G₂ b_first (ms ++ [m] ++ rest))
              else G₂ b_first (ms ++ rest)) := by
      ext b_first
      rw [← majFold_add]
      congr 1; ext ms
      by_cases hmin : minorityBit f.shape f.y = some true
      · simp only [hmin, ↓reduceIte, minEdgeLift_add]
      · simp only [hmin, ↓reduceIte]
    rw [h1, majEdgeLift_add]
    ring
  · simp only [hpos, ↓reduceIte, minEdgeLift_add]
    ring

private lemma evalFrom_const_cur (fs : List Frame) (hfs : SpineInv fs)
    (G : Local.Parent → ℝ) (kRoot : ℕ) :
    evalFrom fs (fun a _ => G a) kRoot = sumPrior 1 (spineLift fs G) := by
  induction fs generalizing G with
  | nil =>
    simp [evalFrom, spineLift, expectRoot_const]
  | cons f tail ih =>
    simp only [SpineInv] at hfs
    simp only [evalFrom, spineLift]
    have hplug :
        plugChildFrame f (fun a _ => G a) = fun a_f _ => f.factor G a_f := by
      ext a_f rest
      exact plugChildFrame_const f hfs.1 G a_f rest
    rw [hplug]
    exact ih hfs.2.2 (f.factor G)

private lemma evalFrom_mul_left (fs : List Frame) (G : Local.Parent → List Local.Parent → ℝ)
    (c : ℝ) (kRoot : ℕ) :
    evalFrom fs (fun a r => c * G a r) kRoot = c * evalFrom fs G kRoot := by
  induction fs generalizing G with
  | nil =>
    simp [evalFrom, expectRoot_mul_left, sumPrior_mul_left]
  | cons f tail ih =>
    simp only [evalFrom]
    have h1 :
        plugChildFrame f (fun a r => c * G a r) = fun a r => c * plugChildFrame f G a r := by
      ext a r
      exact plugChildFrame_mul_left f G c a r
    rw [h1]
    exact ih (plugChildFrame f G)

private lemma evalFrom_add (fs : List Frame) (G₁ G₂ : Local.Parent → List Local.Parent → ℝ)
    (kRoot : ℕ) :
    evalFrom fs (fun a r => G₁ a r + G₂ a r) kRoot = evalFrom fs G₁ kRoot + evalFrom fs G₂ kRoot := by
  induction fs generalizing G₁ G₂ with
  | nil =>
    simp only [evalFrom, ← sumPrior_add]
    congr 1; ext a
    exact expectRoot_add kRoot (G₁ a) (G₂ a)
  | cons f tail ih =>
    simp only [evalFrom]
    have h1 :
        plugChildFrame f (fun a r => G₁ a r + G₂ a r) =
          fun a r => plugChildFrame f G₁ a r + plugChildFrame f G₂ a r := by
      ext a r
      exact plugChildFrame_add f G₁ G₂ a r
    rw [h1]
    exact ih (plugChildFrame f G₁) (plugChildFrame f G₂)

private lemma evalStack_const (sp : List Frame) (hsp : SpineInv sp) (kRoot : ℕ) (c : ℝ) :
    evalStack sp kRoot (fun _ => c) = c * sumPrior 1 (spineLift sp (fun _ => 1)) := by
  cases sp with
  | nil =>
    simp [evalStack, spineLift, expectRoot_const, sumPrior_const (c := (1 : ℝ)) (hv := zero_le_one)]
  | cons f₀ fs =>
    simp only [SpineInv] at hsp
    simp only [evalStack, spineLift]
    have hpeel :
        peelAllSlots f₀ (fun _ => c) = fun a _ => c * f₀.factor (fun _ => 1) a := by
      ext a rest
      exact frameEval_const f₀ hsp.1 a c
    rw [hpeel, evalFrom_mul_left, evalFrom_const_cur fs hsp.2.2]

private lemma evalStack_mul_left (sp : List Frame) (kRoot : ℕ) (c : ℝ)
    (Φ : List Local.Parent → ℝ) :
    evalStack sp kRoot (fun as => c * Φ as) = c * evalStack sp kRoot Φ := by
  cases sp with
  | nil => exact expectRoot_mul_left kRoot c Φ
  | cons f₀ fs =>
    simp only [evalStack]
    have hpeel :
        peelAllSlots f₀ (fun as => c * Φ as) = fun a r => c * peelAllSlots f₀ Φ a r := by
      ext a r
      exact frameEval_mul_left f₀ a c (fun cs => Φ (cs ++ r))
    rw [hpeel, evalFrom_mul_left]

private lemma evalStack_add (sp : List Frame) (kRoot : ℕ) (Φ₁ Φ₂ : List Local.Parent → ℝ) :
    evalStack sp kRoot (fun as => Φ₁ as + Φ₂ as) =
      evalStack sp kRoot Φ₁ + evalStack sp kRoot Φ₂ := by
  cases sp with
  | nil => exact expectRoot_add kRoot Φ₁ Φ₂
  | cons f₀ fs =>
    simp only [evalStack]
    have hpeel :
        peelAllSlots f₀ (fun as => Φ₁ as + Φ₂ as) =
          fun a r => peelAllSlots f₀ Φ₁ a r + peelAllSlots f₀ Φ₂ a r := by
      ext a r
      exact frameEval_add f₀ a _ _
    rw [hpeel, evalFrom_add]

private lemma evalStack_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) (sp : List Frame) (kRoot : ℕ)
    (F : ι → List Local.Parent → ℝ) :
    evalStack sp kRoot (fun as => ∑ x ∈ S, F x as) = ∑ x ∈ S, evalStack sp kRoot (F x) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : (fun _ : List Local.Parent => (0 : ℝ)) = fun as => (0 : ℝ) * (1 : ℝ) := by
      ext _; ring
    rw [h0, evalStack_mul_left, zero_mul]
  | @insert y S hy ih =>
    have hfun : (fun as => ∑ x ∈ insert y S, F x as) =
        fun as => F y as + ∑ x ∈ S, F x as := by
      ext as; rw [Finset.sum_insert hy]
    rw [hfun, Finset.sum_insert hy, ← ih]
    exact evalStack_add sp kRoot (F y) (fun as => ∑ x ∈ S, F x as)

private lemma peelAllSlots_plug_head (f₀ : Frame) (hf₀ : FrameInv f₀)
    (sub : Local.Parent → ℝ) (Ψ : List Local.Parent → ℝ) (a : Local.Parent)
    (rest : List Local.Parent) :
    peelAllSlots f₀ (fun l => match l with | [] => 0 | b :: bs => sub b * Ψ bs) a rest =
      let h := retention h₀Rat f₀.shape.majority (successes f₀.shape f₀.y)
      let recF : ℝ :=
        recordFactor q₀Rat h f₀.shape.majority
          (successes f₀.shape f₀.y) (minorityBit f₀.shape f₀.y) a tunedSettings
      let doneP := (f₀.doneMaj.map (fun w => w a)).prod
      if f₀.doneMaj.length < successes f₀.shape f₀.y then
        let f' : Frame :=
          { shape := f₀.shape
            y := f₀.y
            v := f₀.v
            doneMaj := f₀.doneMaj ++ [fun p => majEdgeLift p sub] }
        if f'.doneMaj.length < successes f₀.shape f₀.y ∨ minorityBit f₀.shape f₀.y = some true then
          peelAllSlots f' Ψ a rest
        else
          (recF * (f'.doneMaj.map (fun w => w a)).prod) * Ψ rest
      else
        (recF * doneP * minEdgeLift (h : ℝ) a sub) * Ψ rest := by
  unfold peelAllSlots frameEval
  dsimp only
  have hmin_if := hf₀.h_min_if
  have hd_len := hf₀.hd_len
  by_cases hlt : f₀.doneMaj.length < successes f₀.shape f₀.y
  · simp only [hlt, ↓reduceIte]
    have hsucc : successes f₀.shape f₀.y - f₀.doneMaj.length =
        (successes f₀.shape f₀.y - (f₀.doneMaj.length + 1)) + 1 := by omega
    have hbody :
        majFold (successes f₀.shape f₀.y - f₀.doneMaj.length) a
          (fun ms =>
            if minorityBit f₀.shape f₀.y = some true then
              minEdgeLift (retention h₀Rat f₀.shape.majority (successes f₀.shape f₀.y) : ℝ) a
                (fun m => match (ms ++ [m]) ++ rest with | [] => 0 | p :: ps => sub p * Ψ ps)
            else match ms ++ rest with | [] => 0 | p :: ps => sub p * Ψ ps) =
          majEdgeLift a sub *
            majFold (successes f₀.shape f₀.y - (f₀.doneMaj.length + 1)) a
              (fun ms' =>
                if minorityBit f₀.shape f₀.y = some true then
                  minEdgeLift (retention h₀Rat f₀.shape.majority (successes f₀.shape f₀.y) : ℝ) a
                    (fun m => Ψ (ms' ++ [m] ++ rest))
                else Ψ (ms' ++ rest)) := by
      rw [hsucc, majFold_succ]
      have hinner :
          (fun b =>
            majFold (successes f₀.shape f₀.y - (f₀.doneMaj.length + 1)) a
              (fun ms =>
                if minorityBit f₀.shape f₀.y = some true then
                  minEdgeLift (retention h₀Rat f₀.shape.majority (successes f₀.shape f₀.y) : ℝ) a
                    (fun m => match ((b :: ms) ++ [m]) ++ rest with | [] => 0 | p :: ps => sub p * Ψ ps)
                else match (b :: ms) ++ rest with | [] => 0 | p :: ps => sub p * Ψ ps)) =
            (fun b =>
              sub b *
                majFold (successes f₀.shape f₀.y - (f₀.doneMaj.length + 1)) a
                  (fun ms' =>
                    if minorityBit f₀.shape f₀.y = some true then
                      minEdgeLift (retention h₀Rat f₀.shape.majority (successes f₀.shape f₀.y) : ℝ) a
                        (fun m => Ψ (ms' ++ [m] ++ rest))
                    else Ψ (ms' ++ rest))) := by
        ext b
        rw [← majFold_mul_const_left]
        congr 1; ext ms
        by_cases hmin : minorityBit f₀.shape f₀.y = some true
        · simp only [hmin, ↓reduceIte]
          refine Eq.trans
            (congrArg (minEdgeLift (retention h₀Rat f₀.shape.majority (successes f₀.shape f₀.y) : ℝ) a)
              (show _ = fun m => sub b * Ψ (ms ++ [m] ++ rest) from funext fun _ => rfl))
            ?_
          rw [minEdgeLift_const_mul]
        · simp only [hmin, ↓reduceIte]
          rfl
      rw [hinner, majEdgeLift_mul_right]
    rw [hbody]
    have hlen_app : (f₀.doneMaj ++ [fun p => majEdgeLift p sub]).length = f₀.doneMaj.length + 1 := by
      simp
    have hdiff_eq : successes f₀.shape f₀.y - (f₀.doneMaj ++ [fun p => majEdgeLift p sub]).length =
        successes f₀.shape f₀.y - (f₀.doneMaj.length + 1) := by
      rw [hlen_app]
    by_cases hmore : f₀.doneMaj.length + 1 < successes f₀.shape f₀.y ∨
        minorityBit f₀.shape f₀.y = some true
    · have hmore' : (f₀.doneMaj ++ [fun p => majEdgeLift p sub]).length < successes f₀.shape f₀.y ∨
          minorityBit f₀.shape f₀.y = some true := hlen_app ▸ hmore
      simp only [hmore', ↓reduceIte, hdiff_eq,
        List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
      ring
    · have hmore' : ¬ ((f₀.doneMaj ++ [fun p => majEdgeLift p sub]).length < successes f₀.shape f₀.y ∨
          minorityBit f₀.shape f₀.y = some true) := hlen_app ▸ hmore
      simp only [hmore', ↓reduceIte, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton]
      have hlen_eq : f₀.doneMaj.length + 1 = successes f₀.shape f₀.y := by omega
      have hdiff0 : successes f₀.shape f₀.y - (f₀.doneMaj.length + 1) = 0 := by omega
      have hmin_false : ¬ minorityBit f₀.shape f₀.y = some true := fun hm => hmore (Or.inr hm)
      simp only [hdiff0, majFold, hmin_false, ↓reduceIte, List.nil_append]
      ring
  · simp only [hlt, ↓reduceIte]
    have heq : f₀.doneMaj.length = successes f₀.shape f₀.y := by omega
    have hmin : minorityBit f₀.shape f₀.y = some true := hmin_if heq
    have hdiff0 : successes f₀.shape f₀.y - f₀.doneMaj.length = 0 := by omega
    simp only [hdiff0, majFold, hmin, ↓reduceIte, List.nil_append, List.singleton_append]
    rw [minEdgeLift_mul_right]
    ring

private lemma evalFrom_mul_tail (fs : List Frame) (hfs : SpineInv fs)
    (sub : Local.Parent → ℝ) (Ψ : List Local.Parent → ℝ) (kRoot : ℕ) :
    evalFrom fs (fun a rest => sub a * Ψ rest) kRoot =
      match popDone fs sub with
      | Sum.inl sp' => evalStack sp' kRoot Ψ
      | Sum.inr rootSub => sumPrior 1 rootSub * expectRoot kRoot Ψ := by
  induction fs generalizing sub with
  | nil =>
    simp only [popDone, evalFrom]
    have hfun : (fun a => expectRoot kRoot (fun rest => sub a * Ψ rest)) =
        fun a => sub a * expectRoot kRoot Ψ := by
      ext a
      exact expectRoot_mul_left kRoot (sub a) Ψ
    rw [hfun, sumPrior_mul_right]
  | cons f fs ih =>
    simp only [SpineInv] at hfs
    simp only [evalFrom]
    have hplug :
        plugChildFrame f (fun a rest => sub a * Ψ rest) =
          fun a_f rest =>
            let h := retention h₀Rat f.shape.majority (successes f.shape f.y)
            let recF : ℝ :=
              recordFactor q₀Rat h f.shape.majority
                (successes f.shape f.y) (minorityBit f.shape f.y) a_f tunedSettings
            let doneP := (f.doneMaj.map (fun w => w a_f)).prod
            if f.doneMaj.length < successes f.shape f.y then
              let f' : Frame :=
                { shape := f.shape
                  y := f.y
                  v := f.v
                  doneMaj := f.doneMaj ++ [fun p => majEdgeLift p sub] }
              if f'.doneMaj.length < successes f.shape f.y ∨ minorityBit f.shape f.y = some true then
                peelAllSlots f' Ψ a_f rest
              else
                (recF * (f'.doneMaj.map (fun w => w a_f)).prod) * Ψ rest
            else
              (recF * doneP * minEdgeLift (h : ℝ) a_f sub) * Ψ rest := by
      ext a_f rest
      unfold plugChildFrame
      dsimp only
      by_cases hlt : f.doneMaj.length < successes f.shape f.y
      · have hpos : 0 < successes f.shape f.y - f.doneMaj.length := by omega
        simp only [hlt, hpos, ↓reduceIte]
        have hdone :
            (fun b_first =>
              majFold (successes f.shape f.y - f.doneMaj.length - 1) a_f (fun ms =>
                if minorityBit f.shape f.y = some true then
                  minEdgeLift (retention h₀Rat f.shape.majority (successes f.shape f.y) : ℝ) a_f
                    (fun m => sub b_first * Ψ (ms ++ [m] ++ rest))
                else sub b_first * Ψ (ms ++ rest))) =
              (fun b_first =>
                sub b_first *
                  majFold (successes f.shape f.y - f.doneMaj.length - 1) a_f (fun ms =>
                    if minorityBit f.shape f.y = some true then
                      minEdgeLift (retention h₀Rat f.shape.majority (successes f.shape f.y) : ℝ) a_f
                        (fun m => Ψ (ms ++ [m] ++ rest))
                    else Ψ (ms ++ rest))) := by
          ext b_first
          rw [← majFold_mul_const_left]
          congr 1; ext ms
          split_ifs
          · exact minEdgeLift_const_mul _ _ _ _
          · rfl
        rw [hdone, majEdgeLift_mul_right]
        have hlen_app : (f.doneMaj ++ [fun p => majEdgeLift p sub]).length = f.doneMaj.length + 1 := by
          simp
        by_cases hmore : f.doneMaj.length + 1 < successes f.shape f.y ∨
            minorityBit f.shape f.y = some true
        · have hmore' : (f.doneMaj ++ [fun p => majEdgeLift p sub]).length < successes f.shape f.y ∨
              minorityBit f.shape f.y = some true := hlen_app ▸ hmore
          simp only [hmore', ↓reduceIte, peelAllSlots, frameEval]
          have hsub : successes f.shape f.y - (f.doneMaj ++ [fun p => majEdgeLift p sub]).length =
              successes f.shape f.y - f.doneMaj.length - 1 := by
            rw [hlen_app]; omega
          simp only [hsub, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
          ring
        · have hmore' : ¬ ((f.doneMaj ++ [fun p => majEdgeLift p sub]).length < successes f.shape f.y ∨
              minorityBit f.shape f.y = some true) := hlen_app ▸ hmore
          simp only [hmore', ↓reduceIte]
          have hdiff0 : successes f.shape f.y - f.doneMaj.length - 1 = 0 := by omega
          have hmin_false : ¬ minorityBit f.shape f.y = some true := fun hm => hmore (Or.inr hm)
          simp only [hdiff0, majFold, hmin_false, ↓reduceIte, List.nil_append,
            List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
          ring
      · have hpos : ¬ (0 < successes f.shape f.y - f.doneMaj.length) := by omega
        simp only [hlt, hpos, ↓reduceIte]
        rw [minEdgeLift_mul_right]
        ring
    rw [hplug]
    by_cases hlt : f.doneMaj.length < successes f.shape f.y
    · by_cases hmore : (f.doneMaj ++ [fun p => majEdgeLift p sub]).length < successes f.shape f.y ∨
          minorityBit f.shape f.y = some true
      · simp only [popDone, hlt, ↓reduceIte, hmore, evalStack]
      · simp only [popDone, hlt, ↓reduceIte, hmore]
        exact ih hfs.2.2 _
    · simp only [popDone, hlt, ↓reduceIte]
      exact ih hfs.2.2 _

private lemma evalStack_plug_head (sp : List Frame) (hsp : SpineInv sp) (kRoot : ℕ)
    (hk : sp = [] → 1 ≤ kRoot) (sub : Local.Parent → ℝ) (Ψ : List Local.Parent → ℝ) :
    evalStack sp kRoot (fun l => match l with | [] => 0 | b :: bs => sub b * Ψ bs) =
      match popDone sp sub with
      | Sum.inl sp' => evalStack sp' (if sp.isEmpty then kRoot - 1 else kRoot) Ψ
      | Sum.inr rootSub => sumPrior 1 rootSub * expectRoot (if sp.isEmpty then kRoot - 1 else kRoot) Ψ := by
  cases sp with
  | nil =>
    cases kRoot with
    | zero => exact absurd (hk rfl) (by decide)
    | succ m =>
      simp only [evalStack, expectRoot, popDone, Nat.succ_sub_one, List.isEmpty_nil, ↓reduceIte]
      have hfun : (fun a => expectRoot m (fun as => sub a * Ψ as)) =
          fun a => sub a * expectRoot m Ψ := by
        ext a; exact expectRoot_mul_left m (sub a) Ψ
      rw [hfun, sumPrior_mul_right]
  | cons f₀ fs =>
    simp only [SpineInv] at hsp
    simp only [evalStack, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    have hpeel :
        peelAllSlots f₀ (fun l => match l with | [] => 0 | b :: bs => sub b * Ψ bs) =
          fun a rest =>
            let h := retention h₀Rat f₀.shape.majority (successes f₀.shape f₀.y)
            let recF : ℝ :=
              recordFactor q₀Rat h f₀.shape.majority
                (successes f₀.shape f₀.y) (minorityBit f₀.shape f₀.y) a tunedSettings
            let doneP := (f₀.doneMaj.map (fun w => w a)).prod
            if f₀.doneMaj.length < successes f₀.shape f₀.y then
              let f' : Frame :=
                { shape := f₀.shape
                  y := f₀.y
                  v := f₀.v
                  doneMaj := f₀.doneMaj ++ [fun p => majEdgeLift p sub] }
              if f'.doneMaj.length < successes f₀.shape f₀.y ∨ minorityBit f₀.shape f₀.y = some true then
                peelAllSlots f' Ψ a rest
              else
                (recF * (f'.doneMaj.map (fun w => w a)).prod) * Ψ rest
            else
              (recF * doneP * minEdgeLift (h : ℝ) a sub) * Ψ rest := by
      ext a rest
      exact peelAllSlots_plug_head f₀ hsp.1 sub Ψ a rest
    rw [hpeel]
    by_cases hlt : f₀.doneMaj.length < successes f₀.shape f₀.y
    · by_cases hmore : (f₀.doneMaj ++ [fun p => majEdgeLift p sub]).length < successes f₀.shape f₀.y ∨
          minorityBit f₀.shape f₀.y = some true
      · simp only [hlt, ↓reduceIte, popDone, hmore]
      · simp only [hlt, ↓reduceIte, popDone, hmore]
        exact evalFrom_mul_tail fs hsp.2.2 _ Ψ kRoot
    · simp only [hlt, ↓reduceIte, popDone]
      exact evalFrom_mul_tail fs hsp.2.2 _ Ψ kRoot

private lemma peelAllSlots_push_frame (f₀ f_new : Frame) (hf₀ : FrameInv f₀)
    (Ψ : List Local.Parent → ℝ) (a : Local.Parent) (rest : List Local.Parent) :
    peelAllSlots f₀ (fun l => match l with | [] => 0 | b :: bs => peelAllSlots f_new Ψ b bs) a rest =
      plugChildFrame f₀ (peelAllSlots f_new Ψ) a rest := by
  unfold peelAllSlots frameEval plugChildFrame
  dsimp only
  have hmin_if := hf₀.h_min_if
  have hd_len := hf₀.hd_len
  by_cases hlt : f₀.doneMaj.length < successes f₀.shape f₀.y
  · have hpos : 0 < successes f₀.shape f₀.y - f₀.doneMaj.length := by omega
    have hsucc : successes f₀.shape f₀.y - f₀.doneMaj.length =
        (successes f₀.shape f₀.y - f₀.doneMaj.length - 1) + 1 := by omega
    simp only [hpos, ↓reduceIte]
    congr 1
    rw [hsucc, majFold_succ]
    congr 1
  · have heq : f₀.doneMaj.length = successes f₀.shape f₀.y := by omega
    have hpos : ¬ (0 < successes f₀.shape f₀.y - f₀.doneMaj.length) := by omega
    have hmin : minorityBit f₀.shape f₀.y = some true := hmin_if heq
    have hdiff0 : successes f₀.shape f₀.y - f₀.doneMaj.length = 0 := by omega
    simp only [↓reduceIte, hdiff0, majFold, hmin, List.nil_append, List.singleton_append]
    rfl

private lemma evalStack_push_frame (sp : List Frame) (hsp : SpineInv sp) (kRoot : ℕ)
    (hk : sp = [] → 1 ≤ kRoot) (f_new : Frame) (Ψ : List Local.Parent → ℝ) :
    evalStack sp kRoot (fun l => match l with | [] => 0 | b :: bs => peelAllSlots f_new Ψ b bs) =
      evalStack (f_new :: sp) (if sp.isEmpty then kRoot - 1 else kRoot) Ψ := by
  cases sp with
  | nil =>
    cases kRoot with
    | zero => exact absurd (hk rfl) (by decide)
    | succ m => rfl
  | cons f₀ fs =>
    simp only [SpineInv] at hsp
    simp only [evalStack, evalFrom, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    have hpeel :
        peelAllSlots f₀ (fun l => match l with | [] => 0 | b :: bs => peelAllSlots f_new Ψ b bs) =
          plugChildFrame f₀ (peelAllSlots f_new Ψ) := by
      ext a rest
      exact peelAllSlots_push_frame f₀ f_new hsp.1 Ψ a rest
    rw [hpeel]

private lemma evalFrom_congr (fs : List Frame) (hfs : SpineInv fs)
    (G₁ G₂ : Local.Parent → List Local.Parent → ℝ) (kRoot : ℕ)
    (h : ∀ a rest, rest.length = (fs.map (fun f => frameSlots f - 1)).sum + kRoot → G₁ a rest = G₂ a rest) :
    evalFrom fs G₁ kRoot = evalFrom fs G₂ kRoot := by
  induction fs generalizing G₁ G₂ with
  | nil =>
    simp only [evalFrom, List.map_nil, List.sum_nil, zero_add] at h ⊢
    congr 1; ext a
    exact expectRoot_congr kRoot (h a)
  | cons f tail ih =>
    simp only [SpineInv] at hfs
    simp only [evalFrom]
    refine ih hfs.2.2 (plugChildFrame f G₁) (plugChildFrame f G₂) fun a_f rest hlen => ?_
    unfold plugChildFrame
    dsimp only
    have hmin_if := hfs.1.h_min_if
    have hd_len := hfs.1.hd_len
    by_cases hlt : f.doneMaj.length < successes f.shape f.y
    · have hpos : 0 < successes f.shape f.y - f.doneMaj.length := by omega
      simp only [hpos, ↓reduceIte]
      congr 1; congr 1
      ext b_first
      refine majFold_congr _ _ fun ms hms => ?_
      split_ifs with hmin
      · congr 1; ext m
        refine h b_first (ms ++ [m] ++ rest) ?_
        simp only [List.length_append, List.length_singleton, hms, hlen, List.map_cons,
          List.sum_cons, frameSlots, hmin, ↓reduceIte]
        omega
      · refine h b_first (ms ++ rest) ?_
        simp only [List.length_append, hms, hlen, List.map_cons, List.sum_cons, frameSlots,
          hmin, ↓reduceIte]
        omega
    · have heq : f.doneMaj.length = successes f.shape f.y := by omega
      have hpos : ¬ (0 < successes f.shape f.y - f.doneMaj.length) := by omega
      have hmin : minorityBit f.shape f.y = some true := hmin_if heq
      simp only [hpos, ↓reduceIte]
      congr 1; congr 1
      ext m_first
      refine h m_first rest ?_
      have hfs_eq : frameSlots f = 1 := by
        simp [frameSlots, heq, hmin]
      simp only [List.map_cons, List.sum_cons, hfs_eq, Nat.sub_self, zero_add]
      exact hlen

private lemma evalStack_congr (sp : List Frame) (hsp : SpineInv sp) (kRoot : ℕ)
    {Φ₁ Φ₂ : List Local.Parent → ℝ}
    (h : ∀ as, as.length = totalSlots sp kRoot → Φ₁ as = Φ₂ as) :
    evalStack sp kRoot Φ₁ = evalStack sp kRoot Φ₂ := by
  cases sp with
  | nil => exact expectRoot_congr kRoot h
  | cons f₀ fs =>
    simp only [SpineInv] at hsp
    simp only [evalStack]
    refine evalFrom_congr fs hsp.2.2 _ _ kRoot fun a rest hlen => ?_
    refine frameEval_congr f₀ a fun cs hcs => ?_
    refine h (cs ++ rest) ?_
    simp only [totalSlots, List.length_append, hcs, hlen]
    omega

private lemma frameTailMinList_length_aux (f : Frame)
    (hlen : f.doneMaj.length ≤ successes f.shape f.y)
    (hmin_if : f.doneMaj.length = successes f.shape f.y → minorityBit f.shape f.y = some true) :
    (frameTailMinList f).length = frameSlots f - 1 ∧ 1 ≤ frameSlots f := by
  unfold frameTailMinList frameSlots
  by_cases hlt : f.doneMaj.length < successes f.shape f.y
  · by_cases hmin : minorityBit f.shape f.y = some true
    · simp only [hlt, hmin, ↓reduceIte, List.length_append, List.length_replicate,
        List.length_singleton, and_true]
      omega
    · simp only [hlt, hmin, ↓reduceIte, and_false, List.append_nil, List.length_replicate]
      omega
  · have heq : f.doneMaj.length = successes f.shape f.y := by omega
    have hmin : minorityBit f.shape f.y = some true := hmin_if heq
    have hsub : successes f.shape f.y - 1 - f.doneMaj.length = 0 := by omega
    simp only [hlt, hmin, ↓reduceIte, false_and, List.append_nil, hsub, List.length_replicate]
    omega

private lemma frameTailMinList_length (f : Frame) (hf : FrameInv f) :
    (frameTailMinList f).length = frameSlots f - 1 ∧ 1 ≤ frameSlots f :=
  frameTailMinList_length_aux f hf.hd_len hf.h_min_if

private lemma flatMap_frameTailMinList_length (sp : List Frame) (hsp : SpineInv sp) :
    (sp.flatMap frameTailMinList).length = (sp.map (fun f => frameSlots f - 1)).sum := by
  induction sp with
  | nil => simp
  | cons f fs ih =>
    simp only [SpineInv] at hsp
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    rw [(frameTailMinList_length f hsp.1).1, ih hsp.2.2]

private lemma dfsInv_totalSlots_eq_stack_len {n k : ℕ} {s : State} {sp : List Frame}
    (hinv : DFSInv n k s sp) :
    totalSlots sp (kRootOf s.stack sp) = s.stack.length := by
  cases sp with
  | nil => simp [totalSlots, kRootOf]
  | cons f₀ fs =>
    have hne : s.stack ≠ [] := fun hnil => by
      have := hinv.stack_empty_sp hnil
      simp at this
    obtain ⟨e, rest, hst⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨kR, hkR⟩ := hinv.tail_match
    have hflat_len : ((f₀ :: fs).flatMap frameTailMinList).length + kR = rest.length := by
      have hl := congrArg List.length hkR
      simp only [List.length_map, hst, List.tail_cons, List.length_append, List.length_replicate] at hl
      omega
    have hkRoot : kRootOf s.stack (f₀ :: fs) = kR := by
      simp only [kRootOf, hst, List.tail_cons]
      omega
    have hsp := hinv.spine_inv
    simp only [SpineInv] at hsp
    have hfl := flatMap_frameTailMinList_length (f₀ :: fs) hinv.spine_inv
    rw [hfl] at hflat_len
    simp only [List.map_cons, List.sum_cons] at hflat_len
    have hf₀_pos := (frameTailMinList_length f₀ hsp.1).2
    rw [hkRoot]
    simp only [totalSlots, hst, List.length_cons]
    omega

private lemma popDone_flatMap_length_aux (fs : List Frame)
    (hfs : ∀ f ∈ fs, f.doneMaj.length ≤ successes f.shape f.y ∧
      (f.doneMaj.length = successes f.shape f.y → minorityBit f.shape f.y = some true))
    (sub : Local.Parent → ℝ) :
    match popDone fs sub with
    | Sum.inl sp' =>
      (sp'.flatMap frameTailMinList).length + 1 = (fs.flatMap frameTailMinList).length
    | Sum.inr _ => (fs.flatMap frameTailMinList).length = 0 := by
  induction fs generalizing sub with
  | nil => simp [popDone]
  | cons f tail ih =>
    have hf := hfs f (by simp)
    have htail : ∀ g ∈ tail, g.doneMaj.length ≤ successes g.shape g.y ∧
        (g.doneMaj.length = successes g.shape g.y → minorityBit g.shape g.y = some true) :=
      fun g hg => hfs g (by simp [hg])
    by_cases hlt : f.doneMaj.length < successes f.shape f.y
    · set f' : Frame :=
        { shape := f.shape
          y := f.y
          v := f.v
          doneMaj := f.doneMaj ++ [fun p => majEdgeLift p sub] }
      have hf'_len : f'.doneMaj.length = f.doneMaj.length + 1 := by simp [f']
      by_cases hmore : f'.doneMaj.length < successes f.shape f.y ∨ minorityBit f.shape f.y = some true
      · simp only [popDone, hlt, ↓reduceIte]
        simp only [f', hmore, ↓reduceIte]
        have hf'1 : f'.doneMaj.length ≤ successes f'.shape f'.y := by rw [hf'_len]; exact hlt
        have hf'2 : f'.doneMaj.length = successes f'.shape f'.y → minorityBit f'.shape f'.y = some true := by
          intro heq
          rcases hmore with hlt' | hm
          · exact absurd heq (Nat.ne_of_lt hlt')
          · exact hm
        have hl1 := (frameTailMinList_length_aux f hf.1 hf.2)
        have hl2 := (frameTailMinList_length_aux f' hf'1 hf'2)
        have hfslots : frameSlots f' + 1 = frameSlots f := by
          simp only [frameSlots, f']
          rw [hf'_len]
          omega
        simp only [List.flatMap_cons, List.length_append]
        change (frameTailMinList f').length + (List.flatMap frameTailMinList tail).length + 1 =
          (frameTailMinList f).length + (List.flatMap frameTailMinList tail).length
        rw [hl2.1, hl1.1]
        have hpos1 := hl1.2
        have hpos2 := hl2.2
        omega
      · simp only [popDone, hlt, ↓reduceIte]
        simp only [f', hmore, ↓reduceIte]
        have hlen_eq : f.doneMaj.length + 1 = successes f.shape f.y := by omega
        have hmin_false : ¬ minorityBit f.shape f.y = some true := fun hm => hmore (Or.inr hm)
        have hft_empty : (frameTailMinList f).length = 0 := by
          unfold frameTailMinList
          simp only [hlt, hmin_false, ↓reduceIte, and_false, List.append_nil, List.length_replicate]
          omega
        simp only [List.flatMap_cons, List.length_append, hft_empty, zero_add]
        exact ih htail _
    · have heq : f.doneMaj.length = successes f.shape f.y := by omega
      have hft_empty : (frameTailMinList f).length = 0 := by
        unfold frameTailMinList
        simp [heq]
      simp only [popDone, hlt, ↓reduceIte, List.flatMap_cons, List.length_append, hft_empty, zero_add]
      exact ih htail _

private lemma popDone_flatMap_length (fs : List Frame) (hfs : SpineInv fs)
    (sub : Local.Parent → ℝ) :
    match popDone fs sub with
    | Sum.inl sp' => (sp'.flatMap frameTailMinList).length + 1 = (fs.flatMap frameTailMinList).length
    | Sum.inr _ => (fs.flatMap frameTailMinList).length = 0 := by
  refine popDone_flatMap_length_aux fs ?_ sub
  clear sub
  induction fs with
  | nil => simp
  | cons f tail ih =>
    simp only [SpineInv] at hfs
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg'
    · exact ⟨hfs.1.hd_len, hfs.1.h_min_if⟩
    · exact ih hfs.2.2 g hg'

private lemma popDone_inl_ne_nil {fs sp' : List Frame} {sub : Local.Parent → ℝ}
    (h : popDone fs sub = Sum.inl sp') : sp' ≠ [] := by
  induction fs generalizing sub with
  | nil => simp [popDone] at h
  | cons f tail ih =>
    by_cases hlt : f.doneMaj.length < successes f.shape f.y
    · set f' : Frame :=
        { shape := f.shape
          y := f.y
          v := f.v
          doneMaj := f.doneMaj ++ [fun p => majEdgeLift p sub] }
      by_cases hmore : f'.doneMaj.length < successes f.shape f.y ∨
          minorityBit f.shape f.y = some true
      · simp only [popDone, hlt, ↓reduceIte] at h
        simp only [f', hmore, ↓reduceIte, Sum.inl.injEq] at h
        rw [← h]
        exact List.cons_ne_nil _ _
      · simp only [popDone, hlt, ↓reduceIte] at h
        simp only [f', hmore, ↓reduceIte] at h
        exact ih h
    · simp only [popDone, hlt, ↓reduceIte] at h
      exact ih h

private lemma kRootOf_popDone {n k : ℕ} {s : State} {sp : List Frame}
    {e : Entry} {rest : List Entry} (hinv : DFSInv n k s sp) (hst : s.stack = e :: rest)
    (sub : Local.Parent → ℝ) :
    match popDone sp sub with
    | Sum.inl sp' =>
      kRootOf rest sp' = if sp.isEmpty then kRootOf s.stack sp - 1 else kRootOf s.stack sp
    | Sum.inr _ =>
      kRootOf rest [] = if sp.isEmpty then kRootOf s.stack sp - 1 else kRootOf s.stack sp := by
  cases sp with
  | nil =>
    simp [popDone, kRootOf, hst]
  | cons f₀ fs =>
    have hpop := popDone_flatMap_length (f₀ :: fs) hinv.spine_inv sub
    obtain ⟨kR, hkR⟩ := hinv.tail_match
    have hflat_len : ((f₀ :: fs).flatMap frameTailMinList).length + kR = rest.length := by
      have hl := congrArg List.length hkR
      simp only [List.length_map, hst, List.tail_cons, List.length_append, List.length_replicate] at hl
      omega
    have hk_before : kRootOf s.stack (f₀ :: fs) = kR := by
      simp only [kRootOf, hst, List.tail_cons]
      omega
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hk_before]
    cases hres : popDone (f₀ :: fs) sub with
    | inl sp' =>
      rw [hres] at hpop
      cases sp' with
      | nil => exact absurd rfl (popDone_inl_ne_nil hres)
      | cons g₀ gs =>
        have hpos_rest : 1 ≤ rest.length := by omega
        obtain ⟨r0, rrest, hr⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hpos_rest)
        simp only [kRootOf, hr, List.tail_cons, List.length_cons] at hflat_len ⊢
        omega
    | inr rootSub =>
      rw [hres] at hpop
      simp only [kRootOf]
      omega

private lemma kRootOf_push {n k : ℕ} {s : State} {sp : List Frame}
    {e : Entry} {rest : List Entry} (hinv : DFSInv n k s sp) (hst : s.stack = e :: rest)
    {f_new : Frame} (hf_new : FrameInv f_new) {ps : List Entry}
    (hps : ps.length = frameSlots f_new) :
    kRootOf (ps ++ rest) (f_new :: sp) =
      if sp.isEmpty then kRootOf s.stack sp - 1 else kRootOf s.stack sp := by
  have hfl_new := frameTailMinList_length f_new hf_new
  have hps_pos : 1 ≤ ps.length := by omega
  obtain ⟨p0, prest, hpcons⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hps_pos)
  cases sp with
  | nil =>
    simp only [kRootOf, hst, List.length_cons, Nat.add_sub_cancel, hpcons, List.cons_append,
      List.tail_cons, List.length_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.isEmpty_nil, ↓reduceIte]
    have hprest : prest.length = frameSlots f_new - 1 := by
      have := congrArg List.length hpcons
      simp only [List.length_cons] at this
      omega
    rw [hfl_new.1, hprest]
    omega
  | cons f₀ fs =>
    obtain ⟨kR, hkR⟩ := hinv.tail_match
    have hflat_len : ((f₀ :: fs).flatMap frameTailMinList).length + kR = rest.length := by
      have hl := congrArg List.length hkR
      simp only [List.length_map, hst, List.tail_cons, List.length_append, List.length_replicate] at hl
      omega
    have hk_before : kRootOf s.stack (f₀ :: fs) = kR := by
      simp only [kRootOf, hst, List.tail_cons]
      omega
    have hprest : prest.length = frameSlots f_new - 1 := by
      have := congrArg List.length hpcons
      simp only [List.length_cons] at this
      omega
    simp only [kRootOf, hst, List.tail_cons, hpcons, List.cons_append, List.length_append,
      List.flatMap_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hfl_new.1, hprest]
    omega

end StackExpectation

section BatchIntegration

private def entryParent (η : Finset LayerSite) (e : Entry) : Local.Parent :=
  colParent (positive e.dir) (colAt η e.pos)

private def stackParents (η : Finset LayerSite) (stk : List Entry) : List Local.Parent :=
  stk.map (entryParent η)

private def layerOfParents : List Entry → List Local.Parent → Finset LayerSite
  | [], _ => ∅
  | _, [] => ∅
  | e :: es, a :: as =>
    let o := positive e.dir
    let c := parentColumn a o
    (if c.1 = true then {(e.pos, (1 : Fin 2))} else ∅) ∪
      (if c.2 = true then {(e.pos, (0 : Fin 2))} else ∅) ∪
      layerOfParents es as

private lemma layerOfParents_subset (stk : List Entry) (as : List Local.Parent) :
    layerOfParents stk as ⊆ (stk.map Entry.pos).toFinset ×ˢ (Finset.univ : Finset (Fin 2)) := by
  induction stk generalizing as with
  | nil => simp [layerOfParents]
  | cons e es ih =>
    cases as with
    | nil => simp [layerOfParents]
    | cons a as =>
      simp only [layerOfParents, List.map_cons, List.toFinset_cons]
      refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
      · split_ifs
        · exact Finset.singleton_subset_iff.mpr (Finset.mem_product.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_univ _⟩)
        · exact Finset.empty_subset _
      · split_ifs
        · exact Finset.singleton_subset_iff.mpr (Finset.mem_product.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_univ _⟩)
        · exact Finset.empty_subset _
      · exact (ih as).trans (Finset.product_subset_product_left (Finset.subset_insert _ _))

private lemma stackParents_layerOfParents (stk : List Entry) (hnodup : (stk.map Entry.pos).Nodup)
    (as : List Local.Parent) (hlen : as.length = stk.length) :
    stackParents (layerOfParents stk as) stk = as := by
  induction stk generalizing as with
  | nil =>
    cases as <;> simp_all [stackParents]
  | cons e es ih =>
    cases as with
    | nil => simp at hlen
    | cons a as =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
      have he_not_mem : e.pos ∉ (es.map Entry.pos).toFinset := by
        simpa [List.mem_toFinset] using hnodup.1
      have hdisj_tail : Disjoint (layerOfParents es as) ({e.pos} ×ˢ (Finset.univ : Finset (Fin 2))) := by
        rw [Finset.disjoint_left]
        intro p hp hpe
        have hp' := layerOfParents_subset es as hp
        have hp_pos : p.1 ∈ (es.map Entry.pos).toFinset := (Finset.mem_product.mp hp').1
        have hpe_pos : p.1 = e.pos := Finset.mem_singleton.mp (Finset.mem_product.mp hpe).1
        rw [hpe_pos] at hp_pos
        exact he_not_mem hp_pos
      have hcol_e : colAt (layerOfParents (e :: es) (a :: as)) e.pos =
          parentColumn a (positive e.dir) := by
        have hloc :
            layerOfParents (e :: es) (a :: as) =
              ((if (parentColumn a (positive e.dir)).1 = true then {(e.pos, (1 : Fin 2))} else ∅) ∪
                (if (parentColumn a (positive e.dir)).2 = true then {(e.pos, (0 : Fin 2))} else ∅)) ∪
                layerOfParents es as := by
          simp [layerOfParents]
        rw [hloc]
        have h0 : (e.pos, (0 : Fin 2)) ∉ layerOfParents es as := fun hm =>
          Finset.disjoint_left.mp hdisj_tail hm (by simp)
        have h1 : (e.pos, (1 : Fin 2)) ∉ layerOfParents es as := fun hm =>
          Finset.disjoint_left.mp hdisj_tail hm (by simp)
        rw [colAt_union_of_not_mem h0 h1]
        cases a <;> cases positive e.dir <;> simp [parentColumn, colAt]
      have hhead : entryParent (layerOfParents (e :: es) (a :: as)) e = a := by
        simp [entryParent, hcol_e]
      have htail : stackParents (layerOfParents (e :: es) (a :: as)) es = as := by
        calc
          stackParents (layerOfParents (e :: es) (a :: as)) es
              = stackParents (layerOfParents es as) es := by
                refine List.map_congr_left fun x hx => ?_
                have hxne : x.pos ≠ e.pos := fun heq => hnodup.1 ⟨x, hx, heq⟩
                have hloc :
                    layerOfParents (e :: es) (a :: as) =
                      layerOfParents es as ∪
                        ((if (parentColumn a (positive e.dir)).1 = true then {(e.pos, (1 : Fin 2))} else ∅) ∪
                          (if (parentColumn a (positive e.dir)).2 = true then {(e.pos, (0 : Fin 2))} else ∅)) := by
                  simp [layerOfParents, Finset.union_comm]
                have h0 : (x.pos, (0 : Fin 2)) ∉
                    (((if (parentColumn a (positive e.dir)).1 = true then {(e.pos, (1 : Fin 2))} else ∅) ∪
                      (if (parentColumn a (positive e.dir)).2 = true then {(e.pos, (0 : Fin 2))} else ∅)) :
                        Finset (Site × Fin 2)) := by
                  split_ifs <;> simp [hxne]
                have h1 : (x.pos, (1 : Fin 2)) ∉
                    (((if (parentColumn a (positive e.dir)).1 = true then {(e.pos, (1 : Fin 2))} else ∅) ∪
                      (if (parentColumn a (positive e.dir)).2 = true then {(e.pos, (0 : Fin 2))} else ∅)) :
                        Finset (Site × Fin 2)) := by
                  split_ifs <;> simp [hxne]
                simp only [entryParent]
                rw [hloc, colAt_union_of_not_mem h0 h1]
          _ = as := ih hnodup.2 as hlen
      simp only [stackParents, List.map_cons]
      exact congrArg₂ List.cons hhead htail

private lemma sum_majIdxs_peel (idxs : List ℕ) (hnodup : idxs.Nodup) (o : Bool)
    (a_e : Local.Parent) (H : List Local.Parent → ℝ) :
    ∑ η ∈ (idxs.toFinset ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
      (∏ i ∈ idxs.toFinset, (columnMass q₀Rat (colOfBits η i) : ℝ) *
        (majEdge o (parentColumn a_e o) (colOfBits η i) : ℝ)) *
      H (idxs.map (fun i => colParent o (colOfBits η i))) =
      majFold idxs.length a_e H := by
  induction idxs generalizing H with
  | nil =>
    simp [majFold]
  | cons i rest ih =>
    simp only [List.nodup_cons, List.toFinset_cons] at hnodup ⊢
    have hi_notin : i ∉ rest.toFinset := by
      simpa [List.mem_toFinset] using hnodup.1
    have hdisj_i : Disjoint ({i} : Finset ℕ) rest.toFinset :=
      Finset.disjoint_singleton_left.mpr hi_notin
    have hprod_split :
        (insert i rest.toFinset) ×ˢ (Finset.univ : Finset (Fin 2)) =
          ({i} ×ˢ (Finset.univ : Finset (Fin 2))) ∪
            (rest.toFinset ×ˢ (Finset.univ : Finset (Fin 2))) := by
      rw [Finset.insert_eq i rest.toFinset, Finset.union_product]
    have hdisj_prod : Disjoint ({i} ×ˢ (Finset.univ : Finset (Fin 2)))
        (rest.toFinset ×ˢ (Finset.univ : Finset (Fin 2))) :=
      disjoint_product_univ hdisj_i
    rw [hprod_split, sum_powerset_union hdisj_prod]
    have hstep :
        ∑ s₁ ∈ ({i} ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
          ∑ s₂ ∈ (rest.toFinset ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
            (∏ k ∈ insert i rest.toFinset,
              (columnMass q₀Rat (colOfBits (s₁ ∪ s₂) k) : ℝ) *
                (majEdge o (parentColumn a_e o) (colOfBits (s₁ ∪ s₂) k) : ℝ)) *
            H ((i :: rest).map (fun k => colParent o (colOfBits (s₁ ∪ s₂) k))) =
          ∑ s₁ ∈ ({i} ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
            (columnMass q₀Rat (colOfBits s₁ i) : ℝ) *
              (majEdge o (parentColumn a_e o) (colOfBits s₁ i) : ℝ) *
              majFold rest.length a_e (fun bs => H (colParent o (colOfBits s₁ i) :: bs)) := by
      refine Finset.sum_congr rfl fun s₁ hs₁ => ?_
      simp only [Finset.mem_powerset] at hs₁
      rw [← ih hnodup.2 (fun bs => H (colParent o (colOfBits s₁ i) :: bs))]
      have hfactor :
          (columnMass q₀Rat (colOfBits s₁ i) : ℝ) *
            (majEdge o (parentColumn a_e o) (colOfBits s₁ i) : ℝ) *
            ∑ s₂ ∈ (rest.toFinset ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
              (∏ k ∈ rest.toFinset,
                (columnMass q₀Rat (colOfBits s₂ k) : ℝ) *
                  (majEdge o (parentColumn a_e o) (colOfBits s₂ k) : ℝ)) *
              H (colParent o (colOfBits s₁ i) :: rest.map (fun k => colParent o (colOfBits s₂ k))) =
            ∑ s₂ ∈ (rest.toFinset ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
              (∏ k ∈ insert i rest.toFinset,
                (columnMass q₀Rat (colOfBits (s₁ ∪ s₂) k) : ℝ) *
                  (majEdge o (parentColumn a_e o) (colOfBits (s₁ ∪ s₂) k) : ℝ)) *
              H ((i :: rest).map (fun k => colParent o (colOfBits (s₁ ∪ s₂) k))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s₂ hs₂ => ?_
        simp only [Finset.mem_powerset] at hs₂
        have hi_disj : Disjoint s₂ ({i} ×ˢ (Finset.univ : Finset (Fin 2))) :=
          hdisj_prod.symm.mono_left hs₂
        have hrest_disj : Disjoint s₁ (rest.toFinset ×ˢ (Finset.univ : Finset (Fin 2))) :=
          hdisj_prod.mono_left hs₁
        have hcol_i : colOfBits (s₁ ∪ s₂) i = colOfBits s₁ i :=
          colOfBits_union_disjoint hi_disj (Finset.mem_singleton_self i)
        have hprod_rest :
            ∏ k ∈ insert i rest.toFinset,
              (columnMass q₀Rat (colOfBits (s₁ ∪ s₂) k) : ℝ) *
                (majEdge o (parentColumn a_e o) (colOfBits (s₁ ∪ s₂) k) : ℝ) =
            (columnMass q₀Rat (colOfBits s₁ i) : ℝ) *
              (majEdge o (parentColumn a_e o) (colOfBits s₁ i) : ℝ) *
              ∏ k ∈ rest.toFinset,
                (columnMass q₀Rat (colOfBits s₂ k) : ℝ) *
                  (majEdge o (parentColumn a_e o) (colOfBits s₂ k) : ℝ) := by
          rw [Finset.prod_insert hi_notin, hcol_i]
          congr 1
          refine Finset.prod_congr rfl fun k hk => ?_
          have hk_col : colOfBits (s₁ ∪ s₂) k = colOfBits s₂ k := by
            rw [Finset.union_comm]
            exact colOfBits_union_disjoint hrest_disj hk
          rw [hk_col]
        have hmap_rest :
            (i :: rest).map (fun k => colParent o (colOfBits (s₁ ∪ s₂) k)) =
              colParent o (colOfBits s₁ i) :: rest.map (fun k => colParent o (colOfBits s₂ k)) := by
          simp only [List.map_cons, hcol_i]
          congr 1
          refine List.map_congr_left fun k hk => ?_
          have hk_mem : k ∈ rest.toFinset := List.mem_toFinset.mpr hk
          have hk_col : colOfBits (s₁ ∪ s₂) k = colOfBits s₂ k := by
            rw [Finset.union_comm]
            exact colOfBits_union_disjoint hrest_disj hk_mem
          rw [hk_col]
        rw [hprod_rest, hmap_rest]
        ring
      exact hfactor.symm
    rw [hstep]
    exact sum_col_eq_majEdgeLift i o a_e
      (fun b => majFold rest.length a_e (fun bs => H (b :: bs)))

private lemma succEdgeProd_eq_maj_min (H : ℚ) (sh : Shape) (a : Local.Parent) (o : Bool)
    (yMask : Local.Mask) (target : ℕ → Local.Column) :
    let majIdxs := (List.range sh.majority).filter (fun i => decide (i ∈ yMask))
    (succEdgeProd H sh a o yMask target : ℝ) =
      (∏ i ∈ majIdxs.toFinset, (majEdge o (parentColumn a o) (target i) : ℝ)) *
        if sh.minority = true ∧ sh.majority ∈ yMask then
          (minEdge o (retention H sh.majority (successes sh yMask))
            (parentColumn a o) (target sh.majority) : ℝ)
        else 1 := by
  intro majIdxs
  unfold succEdgeProd
  have hset : (Finset.range sh.majority).filter (fun i => i ∈ yMask) = majIdxs.toFinset := by
    ext i
    simp [majIdxs, List.mem_toFinset, List.mem_range]
  simp only [Rat.cast_mul, Rat.cast_prod, hset]
  congr 1
  split_ifs <;> simp

private lemma partialHidden_eq_sum_rest (sh : Shape) (hs : sh ∈ shapes) (a : Local.Parent)
    (o : Bool) (yMask : Local.Mask) (hy : yMask ∈ sh.masks)
    (η_in : Finset (ℕ × Fin 2))
    (hη_in : η_in ∈ (yMask ×ˢ (Finset.univ : Finset (Fin 2))).powerset) :
    let n := sh.majority + sh.minority.toNat
    let restIdx := Finset.range n \ yMask
    ∑ η_out ∈ (restIdx ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
      (∏ i ∈ restIdx, (columnMass q₀Rat (colOfBits (η_in ∪ η_out) i) : ℝ)) *
        (stepProbFromCols h₀Rat tunedSettings sh a o
          ((List.range n).map (colOfBits (η_in ∪ η_out))) yMask : ℝ) =
      (recordFactor q₀Rat (retention h₀Rat sh.majority (successes sh yMask))
        sh.majority (successes sh yMask) (minorityBit sh yMask) a tunedSettings : ℝ) *
        (succEdgeProd h₀Rat sh a o yMask (colOfBits η_in) : ℝ) := by
  intro n restIdx
  have hy_sub : yMask ⊆ Finset.range n := Finset.mem_powerset.mp hy
  have hdisj_idx : Disjoint yMask restIdx := disjoint_sdiff_self_right
  have hunion_idx : yMask ∪ restIdx = Finset.range n := Finset.union_sdiff_of_subset hy_sub
  have hdisj_prod := disjoint_product_univ (β := Fin 2) hdisj_idx
  have hchild := childTuples_sum_eq_powerset n (fun cs =>
    if ∀ i ∈ yMask, cs.getD i (false, false) = colOfBits η_in i then
      (∏ i ∈ Finset.range n with i ∉ yMask,
        (columnMass q₀Rat (cs.getD i (false, false)) : ℝ)) *
        (stepProbFromCols h₀Rat tunedSettings sh a o cs yMask : ℝ)
    else 0)
  have hpart_eq :
      (List.map
        (fun cs =>
          if ∀ i ∈ yMask, cs.getD i (false, false) = colOfBits η_in i then
            (∏ i ∈ Finset.range n with i ∉ yMask,
              (columnMass q₀Rat (cs.getD i (false, false)) : ℝ)) *
              (stepProbFromCols h₀Rat tunedSettings sh a o cs yMask : ℝ)
          else 0)
        (childTuples n)).sum =
      (partialHiddenMass q₀Rat h₀Rat tunedSettings sh a o yMask (colOfBits η_in) : ℝ) := by
    unfold partialHiddenMass
    rw [show sh.majority + sh.minority.toNat = n from rfl, Rat.cast_list_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun cs _ => ?_
    simp only [Function.comp_def]
    split_ifs with hcond
    · push_cast; rfl
    · simp
  rw [hpart_eq, tuned_partialHidden_eq sh hs a o yMask hy (colOfBits η_in), Rat.cast_mul] at hchild
  have hunion_prod : (Finset.range n ×ˢ (Finset.univ : Finset (Fin 2))) =
      (yMask ×ˢ (Finset.univ : Finset (Fin 2))) ∪ (restIdx ×ˢ (Finset.univ : Finset (Fin 2))) := by
    rw [← hunion_idx, Finset.union_product]
  rw [hunion_prod, sum_powerset_union hdisj_prod] at hchild
  rw [hchild]
  have hsplit : ∀ s₁ ∈ (yMask ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
      ∀ s₂ ∈ (restIdx ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
        (∀ i ∈ yMask, ((List.range n).map (colOfBits (s₁ ∪ s₂))).getD i (false, false) = colOfBits η_in i) ↔
          s₁ = η_in := by
    intro s₁ hs₁ s₂ hs₂
    simp only [Finset.mem_powerset] at hs₁ hs₂ hη_in
    have hdisj_s₂ : Disjoint s₂ (yMask ×ˢ (Finset.univ : Finset (Fin 2))) :=
      hdisj_prod.symm.mono_left hs₂
    constructor
    · intro hall
      ext ⟨k, b⟩
      constructor
      · intro hmem
        have hk := (Finset.mem_product.mp (hs₁ hmem)).1
        have hk_n : k < n := Finset.mem_range.mp (hy_sub hk)
        have hget : ((List.range n).map (colOfBits (s₁ ∪ s₂))).getD k (false, false) =
            colOfBits (s₁ ∪ s₂) k := by
          rw [getD_eq_getElem _ _ (by simp [hk_n])]
          simp
        have hcol' : colOfBits s₁ k = colOfBits η_in k := by
          rw [← colOfBits_union_disjoint hdisj_s₂ hk, ← hget]
          exact hall k hk
        have hk0 : (k, (0 : Fin 2)) ∈ s₁ ↔ (k, (0 : Fin 2)) ∈ η_in := by
          simpa [colOfBits] using congrArg Prod.fst hcol'
        have hk1 : (k, (1 : Fin 2)) ∈ s₁ ↔ (k, (1 : Fin 2)) ∈ η_in := by
          simpa [colOfBits] using congrArg Prod.snd hcol'
        fin_cases b
        · exact hk0.mp hmem
        · exact hk1.mp hmem
      · intro hmem
        have hk := (Finset.mem_product.mp (hη_in hmem)).1
        have hk_n : k < n := Finset.mem_range.mp (hy_sub hk)
        have hget : ((List.range n).map (colOfBits (s₁ ∪ s₂))).getD k (false, false) =
            colOfBits (s₁ ∪ s₂) k := by
          rw [getD_eq_getElem _ _ (by simp [hk_n])]
          simp
        have hcol' : colOfBits s₁ k = colOfBits η_in k := by
          rw [← colOfBits_union_disjoint hdisj_s₂ hk, ← hget]
          exact hall k hk
        have hk0 : (k, (0 : Fin 2)) ∈ s₁ ↔ (k, (0 : Fin 2)) ∈ η_in := by
          simpa [colOfBits] using congrArg Prod.fst hcol'
        have hk1 : (k, (1 : Fin 2)) ∈ s₁ ↔ (k, (1 : Fin 2)) ∈ η_in := by
          simpa [colOfBits] using congrArg Prod.snd hcol'
        fin_cases b
        · exact hk0.mpr hmem
        · exact hk1.mpr hmem
    · rintro rfl i hi
      have hi_n : i < n := Finset.mem_range.mp (hy_sub hi)
      rw [getD_eq_getElem _ _ (by simp [hi_n])]
      simp [colOfBits_union_disjoint hdisj_s₂ hi]
  symm
  rw [Finset.sum_eq_single_of_mem η_in hη_in]
  · refine Finset.sum_congr rfl fun s₂ hs₂ => ?_
    have hcond : ∀ i ∈ yMask, ((List.range n).map (colOfBits (η_in ∪ s₂))).getD i (false, false) =
        colOfBits η_in i := (hsplit η_in hη_in s₂ hs₂).mpr rfl
    split_ifs
    have hfilt : (Finset.range n).filter (fun i => i ∉ yMask) = restIdx := by
      ext i; simp [restIdx]
    rw [hfilt]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi_n : i < n := Finset.mem_range.mp (Finset.sdiff_subset hi)
    rw [getD_eq_getElem _ _ (by simp [hi_n])]
    simp
  · intro s₁ hs₁ hne
    rw [Finset.sum_eq_zero]
    intro s₂ hs₂
    have hneg : ¬ ∀ i ∈ yMask, ((List.range n).map (colOfBits (s₁ ∪ s₂))).getD i (false, false) =
        colOfBits η_in i := fun hcond => hne ((hsplit s₁ hs₁ s₂ hs₂).mp hcond)
    split_ifs
    rfl

private lemma pushed_map_entryParent {A : Finset Site} {e : Entry}
    (hmin_le : (freeDirs A e.pos (minorityDirs e.dir)).length ≤ 1)
    {yMask : Local.Mask} (_hy : yMask ⊆ Finset.range (slotDirs A e).length)
    (η₀ : Finset (ℕ × Fin 2)) (hη₀ : η₀ ⊆ Finset.range (slotDirs A e).length ×ˢ Finset.univ)
    (hnodup : (slotDirs A e).Nodup) :
    let L := slotDirs A e
    let sh := shapeOf A e
    let o := positive e.dir
    let majIdxs := (List.range sh.majority).filter (fun i => decide (i ∈ yMask))
    let allIdxs := majIdxs ++ if sh.minority = true ∧ sh.majority ∈ yMask then [sh.majority] else []
    (pushed e L yMask).map (entryParent (η₀.image (fun p => (slotPos e L p.1, swapBit p.2)))) =
      allIdxs.map (fun i => colParent (if i < sh.majority then o else !o) (colOfBits η₀ i)) := by
  intro L sh o majIdxs allIdxs
  set η_B := η₀.image (fun p => (slotPos e L p.1, swapBit p.2))
  have hcol : ∀ i < L.length, colAt η_B (slotPos e L i) = colOfBits η₀ i := by
    intro i hi
    have hinj := slotPos_injOn e hnodup
    have h0 : (slotPos e L i, (1 : Fin 2)) ∈ η_B ↔ (i, (0 : Fin 2)) ∈ η₀ := by
      simp only [η_B, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨k, b⟩, hkb, hpos, hbit⟩
        have hk_lt : k < L.length := Finset.mem_range.mp (Finset.mem_product.mp (hη₀ hkb)).1
        have hki : k = i := hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr hk_lt))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr hi)) hpos
        subst hki
        have hb0 : b = 0 := by (fin_cases b <;> simp [swapBit] at hbit); rfl
        subst hb0; exact hkb
      · intro h
        exact ⟨(i, 0), h, rfl, rfl⟩
    have h1 : (slotPos e L i, (0 : Fin 2)) ∈ η_B ↔ (i, (1 : Fin 2)) ∈ η₀ := by
      simp only [η_B, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨k, b⟩, hkb, hpos, hbit⟩
        have hk_lt : k < L.length := Finset.mem_range.mp (Finset.mem_product.mp (hη₀ hkb)).1
        have hki : k = i := hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr hk_lt))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr hi)) hpos
        subst hki
        have hb1 : b = 1 := by (fin_cases b <;> simp [swapBit] at hbit); rfl
        subst hb1; exact hkb
      · intro h
        exact ⟨(i, 1), h, rfl, rfl⟩
    simp [colAt, colOfBits, h0, h1]
  have hmaj_pos : ∀ {d i} (hi : i < L.length), L[i] = d →
      positive d = if i < sh.majority then o else !o := by
    intro d i hi hid
    have hi_app := hi
    change i < (freeDirs A e.pos (majorityDirs e.dir) ++ freeDirs A e.pos (minorityDirs e.dir)).length at hi_app
    rw [List.length_append] at hi_app
    by_cases him : i < (freeDirs A e.pos (majorityDirs e.dir)).length
    · have hsh : i < sh.majority := him
      simp only [hsh, ↓reduceIte]
      have hid' : (freeDirs A e.pos (majorityDirs e.dir))[i] = d := by
        have := List.getElem_append_left him (bs := freeDirs A e.pos (minorityDirs e.dir)) (h' := hi)
        change (freeDirs A e.pos (majorityDirs e.dir) ++ freeDirs A e.pos (minorityDirs e.dir))[i] = d at hid
        rwa [this] at hid
      have hd_mem : d ∈ freeDirs A e.pos (majorityDirs e.dir) :=
        hid' ▸ List.getElem_mem him
      have hd_maj : d ∈ majorityDirs e.dir := (List.mem_filter.mp hd_mem).1
      simpa [majorityDirs, o] using (List.mem_filter.mp hd_maj).2
    · have hnot : ¬ i < sh.majority := him
      have him2 : i - (freeDirs A e.pos (majorityDirs e.dir)).length <
          (freeDirs A e.pos (minorityDirs e.dir)).length := by omega
      simp only [hnot, ↓reduceIte]
      have hid' : (freeDirs A e.pos (minorityDirs e.dir))[i - (freeDirs A e.pos (majorityDirs e.dir)).length] = d := by
        have hi' : i < (freeDirs A e.pos (majorityDirs e.dir) ++ freeDirs A e.pos (minorityDirs e.dir)).length := hi
        have happ :
            (freeDirs A e.pos (majorityDirs e.dir) ++ freeDirs A e.pos (minorityDirs e.dir))[i]'hi' =
              (freeDirs A e.pos (minorityDirs e.dir))[i - (freeDirs A e.pos (majorityDirs e.dir)).length] :=
          List.getElem_append_right (Nat.le_of_not_lt him)
        exact happ.symm.trans hid
      have hd_mem : d ∈ freeDirs A e.pos (minorityDirs e.dir) :=
        hid' ▸ List.getElem_mem him2
      have hd_min : d ∈ minorityDirs e.dir := (List.mem_filter.mp hd_mem).1
      have hne := (List.mem_filter.mp hd_min).2
      simp only [bne_iff_ne, ne_eq] at hne
      cases ho : positive e.dir <;> cases hd : positive d <;> simp_all [o]
  have hlen_L : L.length = sh.majority + sh.minority.toNat := by
    unfold L sh shapeOf slotDirs
    rw [List.length_append]
    cases hml : (freeDirs A e.pos (minorityDirs e.dir)).length with
    | zero => simp
    | succ m =>
      have : m = 0 := by omega
      subst this; simp
  have hzip_eq :
      (L.zipIdx.filter (fun p => decide (p.2 ∈ yMask))).map
        (fun p => entryParent η_B { pos := e.pos + p.1, dir := p.1, parentDir := some e.dir }) =
      (L.zipIdx.filter (fun p => decide (p.2 ∈ yMask))).map
        (fun p => colParent (if p.2 < sh.majority then o else !o) (colOfBits η₀ p.2)) := by
    refine List.map_congr_left fun p hp => ?_
    have hpz := (List.mem_filter.mp hp).1
    obtain ⟨_, hi_len, hget⟩ := List.mem_zipIdx hpz
    rw [zero_add] at hi_len
    simp only [Nat.sub_zero] at hget
    have hpos_d := hmaj_pos hi_len hget.symm
    have hslot : e.pos + p.1 = slotPos e L p.2 := by
      simp [slotPos, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_len, hget]
    simp only [entryParent, hpos_d, hslot, hcol p.2 hi_len]
  have hidx_map :
      (L.zipIdx.filter (fun p => decide (p.2 ∈ yMask))).map Prod.snd = allIdxs := by
    have hsub : L.zipIdx.map Prod.snd = List.range L.length := by
      simpa using list_map_snd_zipIdx L 0
    have hflt : (L.zipIdx.filter (fun p => decide (p.2 ∈ yMask))).map Prod.snd =
        (L.zipIdx.map Prod.snd).filter (fun i => decide (i ∈ yMask)) := by
      induction L.zipIdx with
      | nil => simp
      | cons p ps ih =>
        by_cases h : p.2 ∈ yMask <;> simp [h, ih]
    rw [hflt, hsub, hlen_L]
    cases hmin : sh.minority with
    | false =>
      simp [allIdxs, majIdxs, hmin]
    | true =>
      simp only [Bool.toNat_true, List.range_succ, List.filter_append, allIdxs, majIdxs, hmin]
      by_cases hm : sh.majority ∈ yMask <;> simp [hm]
  rw [pushed, List.map_map]
  change (L.zipIdx.filter (fun p => decide (p.2 ∈ yMask))).map
      (fun p => entryParent η_B { pos := e.pos + p.1, dir := p.1, parentDir := some e.dir }) = _
  rw [hzip_eq, ← hidx_map, List.map_map]
  rfl

private lemma stepProb_layer_sum {n k : ℕ} {s : State} {sp : List Frame}
    (hinv : DFSInv n k s sp) {e : Entry} {rest : List Entry} (hst : s.stack = e :: rest)
    (hne : slotDirs s.assigned e ≠ [])
    {y : Finset Site} (_hy : y ∈ (slotSites s.assigned e).powerset)
    (a_e : Local.Parent) (G : List Local.Parent → ℝ) :
    let L := slotDirs s.assigned e
    let B := slotSites s.assigned e
    let sh := shapeOf s.assigned e
    let yMask := pull (slotPos e L) L.length y
    ∑ η_B ∈ (B ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
      prodMass (1 - (q₀Rat : ℝ)) (B ×ˢ Finset.univ) η_B *
        (stepProbFromCols h₀Rat tunedSettings sh a_e (positive e.dir)
          (L.map (fun d => colAt η_B (e.pos + d))) yMask : ℝ) *
        G ((pushed e L yMask).map (entryParent η_B)) =
      if successes sh yMask ≠ 0 ∨ minorityBit sh yMask = some true then
        frameEval { shape := sh, y := yMask, v := spineV sp, doneMaj := [] } G a_e
      else
        (recordFactor q₀Rat (retention h₀Rat sh.majority 0) sh.majority 0
          (minorityBit sh yMask) a_e tunedSettings : ℝ) * G [] := by
  intro L B sh yMask
  have hsh_pair := (slotDirs_nonempty_iff_shape hinv hst).mp hne
  have hsh : sh ∈ shapes := hsh_pair.1
  have hlen : sh.majority + sh.minority.toNat = L.length := hsh_pair.2
  have hnodup : L.Nodup := nodup_slotDirs s.assigned e
  have hinj : Set.InjOn (slotPos e L) ↑(Finset.range L.length) := slotPos_injOn e hnodup
  have himg : (Finset.range L.length).image (slotPos e L) = B := (slotSites_eq_image s.assigned e).symm
  have hyMask_sub : yMask ⊆ Finset.range L.length := pull_subset y
  have hyMask : yMask ∈ sh.masks := by
    rw [Shape.masks, hlen, Finset.mem_powerset]
    exact hyMask_sub
  set φ : ℕ × Fin 2 → LayerSite := fun p => (slotPos e L p.1, swapBit p.2)
  have hreidx :
      ∑ η_B ∈ (B ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
        prodMass (1 - (q₀Rat : ℝ)) (B ×ˢ Finset.univ) η_B *
          (stepProbFromCols h₀Rat tunedSettings sh a_e (positive e.dir)
            (L.map (fun d => colAt η_B (e.pos + d))) yMask : ℝ) *
          G ((pushed e L yMask).map (entryParent η_B)) =
      ∑ η₀ ∈ (Finset.range L.length ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
        (∏ i ∈ Finset.range L.length, (columnMass q₀Rat (colOfBits η₀ i) : ℝ)) *
          (stepProbFromCols h₀Rat tunedSettings sh a_e (positive e.dir)
            ((List.range L.length).map (colOfBits η₀)) yMask : ℝ) *
          G ((pushed e L yMask).map (entryParent (η₀.image φ))) := by
    symm
    refine Finset.sum_bij (fun η₀ _ => η₀.image φ) ?_ ?_ ?_ ?_
    · intro η₀ hη₀
      simp only [Finset.mem_powerset, Finset.image_subset_iff] at hη₀ ⊢
      intro p hp
      have hp' := Finset.mem_product.mp (hη₀ hp)
      exact Finset.mem_product.mpr ⟨slotPos_mem_slotSites s.assigned e (Finset.mem_range.mp hp'.1), Finset.mem_univ _⟩
    · intro η₁ hη₁ η₂ hη₂ heq
      simp only [Finset.mem_powerset] at hη₁ hη₂
      ext ⟨k, b⟩
      constructor
      · intro hmem
        have hk := Finset.mem_range.mp (Finset.mem_product.mp (hη₁ hmem)).1
        have him : φ (k, b) ∈ η₂.image φ := heq ▸ Finset.mem_image_of_mem φ hmem
        rcases Finset.mem_image.mp him with ⟨⟨k', b'⟩, hk'b', hφ⟩
        have hk' := Finset.mem_range.mp (Finset.mem_product.mp (hη₂ hk'b')).1
        simp only [φ, Prod.mk.injEq] at hφ
        have hkk' := hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr hk'))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr hk)) hφ.1
        have hbb' := swapBit_injective hφ.2
        subst hkk'; subst hbb'; exact hk'b'
      · intro hmem
        have hk := Finset.mem_range.mp (Finset.mem_product.mp (hη₂ hmem)).1
        have him : φ (k, b) ∈ η₁.image φ := heq.symm ▸ Finset.mem_image_of_mem φ hmem
        rcases Finset.mem_image.mp him with ⟨⟨k', b'⟩, hk'b', hφ⟩
        have hk' := Finset.mem_range.mp (Finset.mem_product.mp (hη₁ hk'b')).1
        simp only [φ, Prod.mk.injEq] at hφ
        have hkk' := hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr hk'))
          (Finset.mem_coe.mpr (Finset.mem_range.mpr hk)) hφ.1
        have hbb' := swapBit_injective hφ.2
        subst hkk'; subst hbb'; exact hk'b'
    · intro η_B hη_B
      simp only [Finset.mem_powerset] at hη_B
      refine ⟨(Finset.range L.length ×ˢ Finset.univ).filter (fun p => φ p ∈ η_B), ?_, ?_⟩
      · simp only [Finset.mem_powerset]; exact Finset.filter_subset _ _
      · ext ⟨z, b⟩
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_univ, and_true, Prod.mk.injEq, φ]
        constructor
        · rintro ⟨⟨i, j⟩, ⟨_, hmem⟩, rfl, rfl⟩
          exact hmem
        · intro hzb
          have hz_B : z ∈ B := (Finset.mem_product.mp (hη_B hzb)).1
          rw [← himg, Finset.mem_image] at hz_B
          rcases hz_B with ⟨i, hi, rfl⟩
          exact ⟨(i, swapBit b), ⟨Finset.mem_range.mp hi, by simpa [swapBit_involutive b] using hzb⟩,
            rfl, swapBit_involutive b⟩
    · intro η₀ hη₀
      simp only [Finset.mem_powerset] at hη₀
      have hcol : ∀ i ∈ Finset.range L.length, colAt (η₀.image φ) (slotPos e L i) = colOfBits η₀ i := by
        intro i hi
        have h0 : (slotPos e L i, (1 : Fin 2)) ∈ η₀.image φ ↔ (i, (0 : Fin 2)) ∈ η₀ := by
          simp only [Finset.mem_image, φ, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨k, b⟩, hkb, hpos, hbit⟩
            have hk := Finset.mem_range.mp (Finset.mem_product.mp (hη₀ hkb)).1
            have hki := hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr hk)) (Finset.mem_coe.mpr hi) hpos
            subst hki
            have hb0 : b = 0 := by (fin_cases b <;> simp [swapBit] at hbit); rfl
            subst hb0; exact hkb
          · intro h; exact ⟨(i, 0), h, rfl, rfl⟩
        have h1 : (slotPos e L i, (0 : Fin 2)) ∈ η₀.image φ ↔ (i, (1 : Fin 2)) ∈ η₀ := by
          simp only [Finset.mem_image, φ, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨k, b⟩, hkb, hpos, hbit⟩
            have hk := Finset.mem_range.mp (Finset.mem_product.mp (hη₀ hkb)).1
            have hki := hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr hk)) (Finset.mem_coe.mpr hi) hpos
            subst hki
            have hb1 : b = 1 := by (fin_cases b <;> simp [swapBit] at hbit); rfl
            subst hb1; exact hkb
          · intro h; exact ⟨(i, 1), h, rfl, rfl⟩
        simp [colAt, colOfBits, h0, h1]
      have hmass :
          prodMass (1 - (q₀Rat : ℝ)) (B ×ˢ Finset.univ) (η₀.image φ) =
            ∏ i ∈ Finset.range L.length, (columnMass q₀Rat (colOfBits η₀ i) : ℝ) := by
        rw [prodMass_layer_eq, ← himg, Finset.prod_image hinj]
        refine Finset.prod_congr rfl fun i hi => ?_
        rw [hcol i hi]
      have hlist :
          L.map (fun d => colAt (η₀.image φ) (e.pos + d)) =
            (List.range L.length).map (colOfBits η₀) := by
        refine List.ext_getElem (by simp) fun i hi _ => ?_
        simp only [List.length_map] at hi
        have hslot : e.pos + L[i] = slotPos e L i := by
          unfold slotPos
          rw [getD_eq_getElem L (0, 0) hi]
        simp only [List.getElem_map, List.getElem_range, hslot, hcol i (Finset.mem_range.mpr hi)]
      rw [hmass, hlist]
  rw [hreidx]
  set restIdx := Finset.range L.length \ yMask
  have hdisj_idx : Disjoint yMask restIdx := disjoint_sdiff_self_right
  have hunion_idx : yMask ∪ restIdx = Finset.range L.length := Finset.union_sdiff_of_subset hyMask_sub
  have hunion_prod : (Finset.range L.length ×ˢ (Finset.univ : Finset (Fin 2))) =
      (yMask ×ˢ (Finset.univ : Finset (Fin 2))) ∪ (restIdx ×ˢ (Finset.univ : Finset (Fin 2))) := by
    rw [← hunion_idx, Finset.union_product]
  rw [hunion_prod, sum_powerset_union (disjoint_product_univ hdisj_idx)]
  have hmin_le : (freeDirs s.assigned e.pos (minorityDirs e.dir)).length ≤ 1 :=
    minority_le_one hinv.inv hst
  set majIdxs := (List.range sh.majority).filter (fun i => decide (i ∈ yMask))
  set allIdxs := majIdxs ++ if sh.minority = true ∧ sh.majority ∈ yMask then [sh.majority] else []
  have hinner_sum :
      ∑ η_in ∈ (yMask ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
        ∑ η_out ∈ (restIdx ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
          (∏ i ∈ Finset.range L.length, (columnMass q₀Rat (colOfBits (η_in ∪ η_out) i) : ℝ)) *
            (stepProbFromCols h₀Rat tunedSettings sh a_e (positive e.dir)
              ((List.range L.length).map (colOfBits (η_in ∪ η_out))) yMask : ℝ) *
            G ((pushed e L yMask).map (entryParent ((η_in ∪ η_out).image φ))) =
      (recordFactor q₀Rat (retention h₀Rat sh.majority (successes sh yMask))
        sh.majority (successes sh yMask) (minorityBit sh yMask) a_e tunedSettings : ℝ) *
      ∑ η_in ∈ (yMask ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
        (∏ i ∈ yMask, (columnMass q₀Rat (colOfBits η_in i) : ℝ)) *
          (succEdgeProd h₀Rat sh a_e (positive e.dir) yMask (colOfBits η_in) : ℝ) *
          G (allIdxs.map (fun i =>
            colParent (if i < sh.majority then positive e.dir else !(positive e.dir)) (colOfBits η_in i))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun η_in hη_in => ?_
    have hη_in' := Finset.mem_powerset.mp hη_in
    have hpart := partialHidden_eq_sum_rest sh hsh a_e (positive e.dir) yMask hyMask η_in hη_in
    have hterms :
        ∑ η_out ∈ (restIdx ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
          (∏ i ∈ Finset.range L.length, (columnMass q₀Rat (colOfBits (η_in ∪ η_out) i) : ℝ)) *
            (stepProbFromCols h₀Rat tunedSettings sh a_e (positive e.dir)
              ((List.range L.length).map (colOfBits (η_in ∪ η_out))) yMask : ℝ) *
            G ((pushed e L yMask).map (entryParent ((η_in ∪ η_out).image φ))) =
        (∏ i ∈ yMask, (columnMass q₀Rat (colOfBits η_in i) : ℝ)) *
          G (allIdxs.map (fun i =>
            colParent (if i < sh.majority then positive e.dir else !(positive e.dir)) (colOfBits η_in i))) *
          ∑ η_out ∈ (restIdx ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
            (∏ i ∈ restIdx, (columnMass q₀Rat (colOfBits (η_in ∪ η_out) i) : ℝ)) *
              (stepProbFromCols h₀Rat tunedSettings sh a_e (positive e.dir)
                ((List.range L.length).map (colOfBits (η_in ∪ η_out))) yMask : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun η_out hη_out => ?_
      have hη_out' := Finset.mem_powerset.mp hη_out
      have hsub_union : η_in ∪ η_out ⊆ Finset.range L.length ×ˢ Finset.univ := by
        rw [hunion_prod]
        exact Finset.union_subset (hη_in'.trans Finset.subset_union_left)
          (hη_out'.trans Finset.subset_union_right)
      have hpush := pushed_map_entryParent hmin_le hyMask_sub (η_in ∪ η_out) hsub_union hnodup
      have hmap_in :
          allIdxs.map (fun i => colParent (if i < sh.majority then positive e.dir else !(positive e.dir))
              (colOfBits (η_in ∪ η_out) i)) =
            allIdxs.map (fun i => colParent (if i < sh.majority then positive e.dir else !(positive e.dir))
              (colOfBits η_in i)) := by
        refine List.map_congr_left fun i hi => ?_
        have hi_y : i ∈ yMask := by
          simp only [allIdxs, List.mem_append, majIdxs, List.mem_filter, decide_eq_true_eq] at hi
          rcases hi with ⟨_, hi_y⟩ | hmin
          · exact hi_y
          · split_ifs at hmin with hm
            · simp only [List.mem_singleton] at hmin; exact hmin ▸ hm.2
            · simp at hmin
        have hdisj_out : Disjoint η_out (yMask ×ˢ (Finset.univ : Finset (Fin 2))) :=
          (disjoint_product_univ hdisj_idx).symm.mono_left hη_out'
        rw [colOfBits_union_disjoint hdisj_out hi_y]
      rw [hpush, hmap_in, ← hunion_idx, Finset.prod_union hdisj_idx]
      have hprod_y :
          ∏ i ∈ yMask, (columnMass q₀Rat (colOfBits (η_in ∪ η_out) i) : ℝ) =
            ∏ i ∈ yMask, (columnMass q₀Rat (colOfBits η_in i) : ℝ) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hdisj_out : Disjoint η_out (yMask ×ˢ (Finset.univ : Finset (Fin 2))) :=
          (disjoint_product_univ hdisj_idx).symm.mono_left hη_out'
        rw [colOfBits_union_disjoint hdisj_out hi]
      rw [hprod_y]
      ring
    rw [hterms]
    simp only [sh, L, hlen] at hpart ⊢
    rw [hpart]
    ring
  rw [hinner_sum]
  have hmaj_nodup : majIdxs.Nodup := List.nodup_range.filter _
  have hyMask_decomp :
      yMask = majIdxs.toFinset ∪ if sh.minority = true ∧ sh.majority ∈ yMask then {sh.majority} else ∅ := by
    ext i
    simp only [Finset.mem_union, List.mem_toFinset, majIdxs, List.mem_filter, List.mem_range,
      decide_eq_true_eq]
    constructor
    · intro hi
      have hi_lt : i < sh.majority + sh.minority.toNat := hlen ▸ (Finset.mem_range.mp (hyMask_sub hi))
      cases hm : sh.minority with
      | false =>
        simp only [hm, Bool.toNat_false, add_zero] at hi_lt
        exact Or.inl ⟨hi_lt, hi⟩
      | true =>
        simp only [hm, Bool.toNat_true] at hi_lt
        by_cases hlt : i < sh.majority
        · exact Or.inl ⟨hlt, hi⟩
        · have heq : i = sh.majority := by omega
          subst heq
          exact Or.inr (by simp [hi])
    · rintro (⟨_, hi⟩ | hmin)
      · exact hi
      · split_ifs at hmin with hm
        · simp only [Finset.mem_singleton] at hmin
          exact hmin ▸ hm.2
        · simp at hmin
  have hmaj_len : majIdxs.length = successes sh yMask := by
    unfold successes
    have : majIdxs.toFinset = Finset.range sh.majority ∩ yMask := by
      ext i; simp [majIdxs, List.mem_toFinset, List.mem_range, Finset.mem_inter]
    rw [← this, List.toFinset_card_of_nodup hmaj_nodup]
  have hmaj_lt : ∀ i ∈ majIdxs, i < sh.majority := fun i hi =>
    List.mem_range.mp (List.mem_filter.mp hi).1
  have hmap_maj :
      ∀ η, majIdxs.map (fun i => colParent (if i < sh.majority then positive e.dir else !(positive e.dir))
          (colOfBits η i)) =
        majIdxs.map (fun i => colParent (positive e.dir) (colOfBits η i)) := by
    intro η
    refine List.map_congr_left fun i hi => ?_
    simp [hmaj_lt i hi]
  by_cases hbranch : successes sh yMask ≠ 0 ∨ minorityBit sh yMask = some true
  · simp only [hbranch, ↓reduceIte]
    have hdisj_mm : Disjoint majIdxs.toFinset
        (if sh.minority = true ∧ sh.majority ∈ yMask then ({sh.majority} : Finset ℕ) else ∅) := by
      rw [Finset.disjoint_left]
      intro i hi hmin
      split_ifs at hmin with hm
      · simp only [Finset.mem_singleton] at hmin
        have := hmaj_lt i (List.mem_toFinset.mp hi)
        omega
      · simp at hmin
    by_cases hmin : sh.minority = true ∧ sh.majority ∈ yMask
    · have hminBit : minorityBit sh yMask = some true := by
        simp [minorityBit, hmin.1, hmin.2]
      have hunion_m : yMask = majIdxs.toFinset ∪ {sh.majority} := by
        simpa [hmin] using hyMask_decomp
      have hdisj_m : Disjoint majIdxs.toFinset ({sh.majority} : Finset ℕ) := by
        simpa [hmin] using hdisj_mm
      have hunion_m_prod : yMask ×ˢ (Finset.univ : Finset (Fin 2)) =
          (majIdxs.toFinset ×ˢ (Finset.univ : Finset (Fin 2))) ∪
            (({sh.majority} : Finset ℕ) ×ˢ (Finset.univ : Finset (Fin 2))) := by
        conv_lhs => rw [hunion_m, Finset.union_product]
      rw [hunion_m_prod, sum_powerset_union (disjoint_product_univ hdisj_m)]
      have hpeel_min :
          ∑ η_maj ∈ (majIdxs.toFinset ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
            ∑ η_min ∈ (({sh.majority} : Finset ℕ) ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
              (∏ i ∈ yMask,
                (columnMass q₀Rat (colOfBits (η_maj ∪ η_min) i) : ℝ)) *
                (succEdgeProd h₀Rat sh a_e (positive e.dir) yMask (colOfBits (η_maj ∪ η_min)) : ℝ) *
                G (allIdxs.map (fun i =>
                  colParent (if i < sh.majority then positive e.dir else !(positive e.dir))
                    (colOfBits (η_maj ∪ η_min) i))) =
            ∑ η_maj ∈ (majIdxs.toFinset ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
              (∏ i ∈ majIdxs.toFinset, (columnMass q₀Rat (colOfBits η_maj i) : ℝ) *
                (majEdge (positive e.dir) (parentColumn a_e (positive e.dir)) (colOfBits η_maj i) : ℝ)) *
              minEdgeLift (retention h₀Rat sh.majority (successes sh yMask) : ℝ) a_e
                (fun m => G (majIdxs.map (fun i => colParent (positive e.dir) (colOfBits η_maj i)) ++ [m])) := by
        refine Finset.sum_congr rfl fun η_maj hη_maj => ?_
        have hη_maj' := Finset.mem_powerset.mp hη_maj
        have hdisj_maj : Disjoint η_maj (({sh.majority} : Finset ℕ) ×ˢ Finset.univ) :=
          (disjoint_product_univ hdisj_m).mono_left hη_maj'
        have hrewrite :
            ∑ η_min ∈ (({sh.majority} : Finset ℕ) ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
              (∏ i ∈ yMask,
                (columnMass q₀Rat (colOfBits (η_maj ∪ η_min) i) : ℝ)) *
                (succEdgeProd h₀Rat sh a_e (positive e.dir) yMask (colOfBits (η_maj ∪ η_min)) : ℝ) *
                G (allIdxs.map (fun i =>
                  colParent (if i < sh.majority then positive e.dir else !(positive e.dir))
                    (colOfBits (η_maj ∪ η_min) i))) =
              (∏ i ∈ majIdxs.toFinset, (columnMass q₀Rat (colOfBits η_maj i) : ℝ) *
                (majEdge (positive e.dir) (parentColumn a_e (positive e.dir)) (colOfBits η_maj i) : ℝ)) *
              ∑ η_min ∈ (({sh.majority} : Finset ℕ) ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
                (columnMass q₀Rat (colOfBits η_min sh.majority) : ℝ) *
                  (minEdge (positive e.dir) (retention h₀Rat sh.majority (successes sh yMask))
                    (parentColumn a_e (positive e.dir)) (colOfBits η_min sh.majority) : ℝ) *
                  G (majIdxs.map (fun i => colParent (positive e.dir) (colOfBits η_maj i)) ++
                    [colParent (!(positive e.dir)) (colOfBits η_min sh.majority)]) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun η_min hη_min => ?_
          have hη_min' := Finset.mem_powerset.mp hη_min
          have hdisj_min : Disjoint η_min (majIdxs.toFinset ×ˢ Finset.univ) :=
            (disjoint_product_univ hdisj_m).symm.mono_left hη_min'
          rw [succEdgeProd_eq_maj_min h₀Rat sh a_e (positive e.dir) yMask]
          simp only [hmin, and_self, ↓reduceIte]
          conv_lhs => rw [hunion_m, Finset.prod_union hdisj_m, Finset.prod_singleton]
          have hcm_min : colOfBits (η_maj ∪ η_min) sh.majority = colOfBits η_min sh.majority := by
            rw [Finset.union_comm]
            exact colOfBits_union_disjoint hdisj_maj (Finset.mem_singleton_self _)
          have hprod_cm :
              ∏ i ∈ majIdxs.toFinset, (columnMass q₀Rat (colOfBits (η_maj ∪ η_min) i) : ℝ) =
                ∏ i ∈ majIdxs.toFinset, (columnMass q₀Rat (colOfBits η_maj i) : ℝ) := by
            refine Finset.prod_congr rfl fun i hi => ?_
            rw [colOfBits_union_disjoint hdisj_min hi]
          have hprod_me :
              ∏ i ∈ majIdxs.toFinset,
                (majEdge (positive e.dir) (parentColumn a_e (positive e.dir)) (colOfBits (η_maj ∪ η_min) i) : ℝ) =
                ∏ i ∈ majIdxs.toFinset,
                  (majEdge (positive e.dir) (parentColumn a_e (positive e.dir)) (colOfBits η_maj i) : ℝ) := by
            refine Finset.prod_congr rfl fun i hi => ?_
            rw [colOfBits_union_disjoint hdisj_min hi]
          have hmap_all :
              allIdxs.map (fun i =>
                colParent (if i < sh.majority then positive e.dir else !(positive e.dir))
                  (colOfBits (η_maj ∪ η_min) i)) =
                majIdxs.map (fun i => colParent (positive e.dir) (colOfBits η_maj i)) ++
                  [colParent (!(positive e.dir)) (colOfBits η_min sh.majority)] := by
            simp only [allIdxs, hmin, and_self, ↓reduceIte, List.map_append, List.map_singleton,
              lt_self_iff_false, hcm_min]
            congr 1
            refine List.map_congr_left fun i hi => ?_
            simp only [hmaj_lt i hi, ↓reduceIte,
              colOfBits_union_disjoint hdisj_min (List.mem_toFinset.mpr hi)]
          have hflt_m :
              ((List.range sh.majority).filter (fun i => decide (i ∈ majIdxs.toFinset ∪ {sh.majority}))).toFinset =
                majIdxs.toFinset := by
            ext i
            simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
              Finset.mem_union, Finset.mem_singleton, majIdxs]
            constructor
            · rintro ⟨hi, hm⟩
              rcases hm with ⟨_, hy⟩ | rfl
              · exact ⟨hi, hy⟩
              · exact absurd hi (lt_irrefl _)
            · rintro ⟨hi, hy⟩
              exact ⟨hi, Or.inl ⟨hi, hy⟩⟩
          have hret :
              retention h₀Rat sh.majority (successes sh (majIdxs.toFinset ∪ {sh.majority})) =
                retention h₀Rat sh.majority (successes sh yMask) := by
            rw [← hunion_m]
          rw [hcm_min, hprod_cm, hflt_m, hprod_me, hmap_all, hret, Finset.prod_mul_distrib]
          ring
        have hlift_min := sum_col_eq_minEdgeLift sh.majority (positive e.dir)
          (retention h₀Rat sh.majority (successes sh yMask)) a_e
          (fun m => G (majIdxs.map (fun i => colParent (positive e.dir) (colOfBits η_maj i)) ++ [m]))
        rw [hrewrite, hlift_min]
      rw [hpeel_min]
      have hpeel_maj := sum_majIdxs_peel majIdxs hmaj_nodup (positive e.dir) a_e
        (fun ms => minEdgeLift (retention h₀Rat sh.majority (successes sh yMask) : ℝ) a_e
          (fun m => G (ms ++ [m])))
      rw [hpeel_maj]
      unfold frameEval
      simp only [List.length_nil, Nat.sub_zero, List.map_nil, List.prod_nil, mul_one,
        hminBit, ↓reduceIte, hmaj_len]
    · have hminBit : ¬ minorityBit sh yMask = some true := by
        simp only [minorityBit]
        by_cases hsm : sh.minority = true
        · simp only [hsm, ↓reduceIte, Option.some.injEq, decide_eq_true_eq]
          exact fun hm => hmin ⟨hsm, hm⟩
        · simp [hsm]
      have hunion_m : yMask = majIdxs.toFinset := by
        simpa [hmin] using hyMask_decomp
      have hrewrite :
          ∑ η_maj ∈ (yMask ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
            (∏ i ∈ yMask, (columnMass q₀Rat (colOfBits η_maj i) : ℝ)) *
              (succEdgeProd h₀Rat sh a_e (positive e.dir) yMask (colOfBits η_maj) : ℝ) *
              G (allIdxs.map (fun i =>
                colParent (if i < sh.majority then positive e.dir else !(positive e.dir))
                  (colOfBits η_maj i))) =
            ∑ η_maj ∈ (majIdxs.toFinset ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
              (∏ i ∈ majIdxs.toFinset, (columnMass q₀Rat (colOfBits η_maj i) : ℝ) *
                (majEdge (positive e.dir) (parentColumn a_e (positive e.dir)) (colOfBits η_maj i) : ℝ)) *
                G (majIdxs.map (fun i => colParent (positive e.dir) (colOfBits η_maj i))) := by
        have hbody : ∀ η_maj,
            (∏ i ∈ yMask, (columnMass q₀Rat (colOfBits η_maj i) : ℝ)) *
              (succEdgeProd h₀Rat sh a_e (positive e.dir) yMask (colOfBits η_maj) : ℝ) *
              G (allIdxs.map (fun i =>
                colParent (if i < sh.majority then positive e.dir else !(positive e.dir))
                  (colOfBits η_maj i))) =
            (∏ i ∈ majIdxs.toFinset, (columnMass q₀Rat (colOfBits η_maj i) : ℝ) *
              (majEdge (positive e.dir) (parentColumn a_e (positive e.dir)) (colOfBits η_maj i) : ℝ)) *
              G (majIdxs.map (fun i => colParent (positive e.dir) (colOfBits η_maj i))) := by
          intro η_maj
          rw [succEdgeProd_eq_maj_min h₀Rat sh a_e (positive e.dir) yMask]
          have hflt_m :
              ((List.range sh.majority).filter (fun i => decide (i ∈ yMask))).toFinset = majIdxs.toFinset := rfl
          simp only [hmin, ↓reduceIte, mul_one, allIdxs, List.append_nil, hmap_maj,
            hflt_m, ← hunion_m, Finset.prod_mul_distrib]
        have hsum_eq :
            ∑ η_maj ∈ (yMask ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
              (∏ i ∈ yMask, (columnMass q₀Rat (colOfBits η_maj i) : ℝ)) *
                (succEdgeProd h₀Rat sh a_e (positive e.dir) yMask (colOfBits η_maj) : ℝ) *
                G (allIdxs.map (fun i =>
                  colParent (if i < sh.majority then positive e.dir else !(positive e.dir))
                    (colOfBits η_maj i))) =
            ∑ η_maj ∈ (yMask ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
              (∏ i ∈ majIdxs.toFinset, (columnMass q₀Rat (colOfBits η_maj i) : ℝ) *
                (majEdge (positive e.dir) (parentColumn a_e (positive e.dir)) (colOfBits η_maj i) : ℝ)) *
                G (majIdxs.map (fun i => colParent (positive e.dir) (colOfBits η_maj i))) :=
          Finset.sum_congr rfl fun η_maj _ => hbody η_maj
        rw [hsum_eq, hunion_m]
      rw [hrewrite, sum_majIdxs_peel majIdxs hmaj_nodup (positive e.dir) a_e G]
      unfold frameEval
      simp only [List.length_nil, Nat.sub_zero, List.map_nil, List.prod_nil, mul_one,
        hminBit, ↓reduceIte, hmaj_len]
  · simp only [hbranch, ↓reduceIte]
    push Not at hbranch
    have hsuc0 : successes sh yMask = 0 := hbranch.1
    have hmaj_nil : majIdxs = [] := by
      have : majIdxs.length = 0 := hmaj_len.trans hsuc0
      exact List.length_eq_zero_iff.mp this
    have hmin : ¬ (sh.minority = true ∧ sh.majority ∈ yMask) := by
      intro hm
      exact hbranch.2 (by simp [minorityBit, hm.1, hm.2])
    have hy_empty : yMask = ∅ := by
      rw [hyMask_decomp, hmaj_nil]
      simp [hmin]
    have hsuc_empty : successes sh ∅ = 0 := by simpa [hy_empty] using hsuc0
    simp only [hy_empty, Finset.empty_product, Finset.powerset_empty, Finset.sum_singleton,
      Finset.prod_empty, one_mul, allIdxs, hmaj_nil, List.nil_append]
    have hmin_empty : ¬ (sh.minority = true ∧ sh.majority ∈ (∅ : Finset ℕ)) := by simp
    rw [succEdgeProd_eq_maj_min h₀Rat sh a_e (positive e.dir) ∅]
    have hmaj_nil' : (List.range sh.majority).filter (fun i => decide (i ∈ (∅ : Finset ℕ))) = [] := by
      simp
    simp only [hmaj_nil', List.toFinset_nil, Finset.prod_empty, hmin_empty, ↓reduceIte, mul_one,
      one_mul, List.map_nil, hsuc_empty]

end BatchIntegration

section MainTheorem

private lemma pushed_empty (e : Entry) (L : List Site) : pushed e L ∅ = [] := by
  simp [pushed]

private lemma pushed_mem_slotSites {A : Finset Site} {e : Entry} {yMask : Finset ℕ} {e' : Entry}
    (he' : e' ∈ pushed e (slotDirs A e) yMask) :
    e'.pos ∈ slotSites A e := by
  simp only [pushed, List.mem_map, List.mem_filter, decide_eq_true_eq] at he'
  rcases he' with ⟨⟨d, i⟩, ⟨hz, _⟩, rfl⟩
  obtain ⟨_, hi, hget⟩ := List.mem_zipIdx hz
  rw [zero_add] at hi
  simp only [Nat.sub_zero] at hget
  have hd : d ∈ slotDirs A e := hget ▸ List.getElem_mem hi
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨d, hd, rfl⟩)

private lemma coupledWeight_congr_layer :
    ∀ (rem : ℕ) {n k : ℕ} {s : State} {sp : List Frame},
      DFSInv n k s sp → k + rem ≤ n → ∀ (R : Finset Site), R = boxR n \ s.assigned →
      ∀ (ξ : Finset Site) {η₁ η₂ : Finset LayerSite},
      (∀ z ∈ R, colAt η₁ z = colAt η₂ z) →
      (∀ e ∈ s.stack, entryParent η₁ e = entryParent η₂ e) →
      coupledWeight (dfsBuild rem s sp) R ξ η₁ = coupledWeight (dfsBuild rem s sp) R ξ η₂
  | 0, _, _, _, _, _, _, R, _, ξ, _, _, _, _ => by
    simp only [dfsBuild.eq_1, coupledWeight.eq_1]
  | rem + 1, n, k, s, sp, hinv, hk, R, hR, ξ, η₁, η₂, hR_agree, hstk_agree => by
    cases hst : s.stack with
    | nil =>
      simp only [dfsBuild.eq_2, hst, coupledWeight.eq_1]
    | cons e rest =>
      rw [dfsBuild.eq_2]
      simp only [hst, coupledWeight.eq_2]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs with hcol0
      · rfl
      · have hk_le : k ≤ n := by omega
        have hk_lt : k < n := by omega
        have hB_sub : nodeB s ⊆ R := by
          rw [hR]; exact (nodeW_spec hinv hst hk_le).1
        have hstep_eq : nodeHStep s y η₁ = nodeHStep s y η₂ := by
          unfold nodeHStep
          simp only [hst]
          split_ifs with hsh
          · dsimp only
            have he_eq : entryParent η₁ e = entryParent η₂ e :=
              hstk_agree e (by simp [hst])
            have hlist :
                (slotDirs s.assigned e).map (fun d => colAt η₁ (e.pos + d)) =
                  (slotDirs s.assigned e).map (fun d => colAt η₂ (e.pos + d)) := by
              refine List.map_congr_left fun d hd => ?_
              have hz_B : e.pos + d ∈ nodeB s := by
                unfold nodeB
                simp only [hst, hsh.1, hsh.2, and_self, ↓reduceIte]
                exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨d, hd, rfl⟩)
              exact hR_agree _ (hB_sub hz_B)
            simp only [entryParent] at he_eq
            rw [he_eq, hlist]
          · rfl
        have hinv' := dfsInv_step hinv hst hk_lt y
        have hR' : R \ nodeB s = boxR n \ (nodeNextState s y).assigned := by
          rw [nodeNextState_assigned hinv hst y, hR, sdiff_sdiff_eq_union]
        have hR_agree' : ∀ z ∈ R \ nodeB s, colAt η₁ z = colAt η₂ z := fun z hz =>
          hR_agree z (Finset.sdiff_subset hz)
        have hstk_agree' : ∀ e' ∈ (nodeNextState s y).stack,
            entryParent η₁ e' = entryParent η₂ e' := by
          intro e' he'
          unfold nodeNextState at he'
          simp only [hst] at he'
          split_ifs at he' with hsh
          · simp only [Exploration.step, hst, List.mem_append] at he'
            rcases he' with hp | hrest
            · have hz_slot : e'.pos ∈ slotSites s.assigned e := pushed_mem_slotSites hp
              have hz_B : e'.pos ∈ nodeB s := by
                unfold nodeB
                simp only [hst, hsh.1, hsh.2, and_self, ↓reduceIte]
                exact hz_slot
              have hc := hR_agree e'.pos (hB_sub hz_B)
              simp only [entryParent, hc]
            · exact hstk_agree e' (by simp [hst, hrest])
          · simp only [Exploration.step, hst, pushed_empty, List.nil_append] at he'
            exact hstk_agree e' (by simp [hst, he'])
        have hrec := coupledWeight_congr_layer rem hinv' (by omega) (R \ nodeB s) hR' (ξ \ nodeB s)
          hR_agree' hstk_agree'
        rw [hstep_eq, hrec]

private def G (rem n : ℕ) (s : State) (sp : List Frame) (ξ : Finset Site)
    (as : List Local.Parent) : ℝ :=
  let R := boxR n \ s.assigned
  ∑ η_R ∈ (R ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
    prodMass (1 - (q₀Rat : ℝ)) (R ×ˢ Finset.univ) η_R *
      coupledWeight (dfsBuild rem s sp) R ξ (layerOfParents s.stack as ∪ η_R)

private lemma G_zero {n : ℕ} {s : State} {sp : List Frame} {ξ : Finset Site}
    (hξ : ξ ∈ (boxR n \ s.assigned).powerset) (as : List Local.Parent) :
    G 0 n s sp ξ as = prodMass (q₀Rat : ℝ) (boxR n \ s.assigned) ξ := by
  unfold G
  rw [dfsBuild.eq_1]
  have hsub : ξ ⊆ boxR n \ s.assigned := Finset.mem_powerset.mp hξ
  simp only [coupledWeight.eq_1, hsub, ↓reduceIte, ← Finset.sum_mul,
    sum_prodMass (1 - (q₀Rat : ℝ)) ((boxR n \ s.assigned) ×ˢ (Finset.univ : Finset (Fin 2))),
    one_mul]

private lemma nodeColSum_eq {n k : ℕ} {s : State} {sp : List Frame}
    {e : Entry} {rest : List Entry} (hinv : DFSInv n k s sp) (hst : s.stack = e :: rest)
    (hk : k ≤ n) {y : Finset Site} (hy : y ∈ (nodeB s).powerset) :
    (∑ ξ' ∈ (nodeB s).powerset, nodeW s sp ξ' y) =
      (if slotDirs s.assigned e ≠ [] then
        observedMass q₀Rat h₀Rat (shapeOf s.assigned e) (spineV sp)
          (pull (slotPos e (slotDirs s.assigned e)) (slotDirs s.assigned e).length y) tunedSettings
      else 1) ∧
    0 < ∑ ξ' ∈ (nodeB s).powerset, nodeW s sp ξ' y := by
  have hspec := (nodeW_spec hinv hst hk).2.2.2.2 y hy
  refine ⟨hspec, ?_⟩
  rw [hspec]
  split_ifs with hne
  · have hsh_pair := (slotDirs_nonempty_iff_shape hinv hst).mp hne
    have hB : nodeB s = slotSites s.assigned e := by
      unfold nodeB; simp [hst, hsh_pair]
    rw [hB, slotSites_eq_image] at hy
    have hyMask : pull (slotPos e (slotDirs s.assigned e)) (slotDirs s.assigned e).length y ∈
        (shapeOf s.assigned e).masks := by
      rw [Shape.masks, hsh_pair.2, Finset.mem_powerset]
      exact pull_subset y
    exact observedMass_pos hsh_pair.1 hyMask (spineV_nonneg hinv.spine_inv)
  · exact zero_lt_one

private lemma clampV_spineV_eq {n k : ℕ} {s : State} {sp : List Frame}
    {e : Entry} {rest : List Entry} (hinv : DFSInv n k s sp) (hst : s.stack = e :: rest) :
    clampV (shapeOf s.assigned e).majority (spineV sp) = spineV sp := by
  have hb := inputFloor_le_spineV hinv hst
  unfold clampV
  rw [min_eq_left hb.2, max_eq_left hb.1]

private lemma baseNodeFactor_of_no_children {sh : Shape} {yMask : Local.Mask}
    (hsuc0 : successes sh yMask = 0) (hmin : minorityBit sh yMask ≠ some true) :
    baseNodeFactor sh yMask =
      fun a =>
        (recordFactor q₀Rat (retention h₀Rat sh.majority 0) sh.majority 0
          (minorityBit sh yMask) a tunedSettings : ℝ) := by
  ext a
  unfold baseNodeFactor
  simp [hsuc0, hmin]

private lemma validNodeSub_recZero {sh : Shape} (hsh : sh ∈ shapes) {yMask : Local.Mask}
    (hy : yMask ∈ sh.masks) (hsuc0 : successes sh yMask = 0) :
    ValidNodeSub fun a =>
      (recordFactor q₀Rat (retention h₀Rat sh.majority 0) sh.majority 0
        (minorityBit sh yMask) a tunedSettings : ℝ) := by
  have h := validNodeSub_node hsh hy (ws := []) (by simp [hsuc0]) (fun _ hm => absurd hm List.not_mem_nil)
    (minW := fun _ => 1) ⟨by norm_num, rfl, by norm_num, by norm_num⟩
  simpa [hsuc0] using h

private lemma list_forall_mem_of_map_eq {α β : Type*} (l : List α) (f g : α → β)
    (h : l.map f = l.map g) : ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.cons.injEq] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact ih h.2 x hx'

private lemma next_nodeHStep_G_eq {rem n k : ℕ} {s : State} {sp : List Frame}
    {e : Entry} {rest : List Entry} (hinv : DFSInv n k s sp) (hst : s.stack = e :: rest)
    (hk_lt : k < n) (hk_rem : (k + 1) + rem ≤ n) (hne : slotDirs s.assigned e ≠ [])
    {ξ y : Finset Site} (hy : y ∈ (slotSites s.assigned e).powerset)
    {a₀ : Local.Parent} {as_rest : List Local.Parent} (has : as_rest.length = rest.length) :
    let L := slotDirs s.assigned e
    let B := slotSites s.assigned e
    let sh := shapeOf s.assigned e
    let yMask := pull (slotPos e L) L.length y
    let s' := nodeNextState s y
    let sp' := nodeNextSpine s sp y
    ∀ η_B ∈ (B ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
      ∑ η' ∈ (((boxR n \ s.assigned) \ B) ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
        prodMass (1 - (q₀Rat : ℝ)) (B ×ˢ Finset.univ) η_B *
          prodMass (1 - (q₀Rat : ℝ)) (((boxR n \ s.assigned) \ B) ×ˢ Finset.univ) η' *
          (nodeHStep s y (layerOfParents (e :: rest) (a₀ :: as_rest) ∪ (η_B ∪ η')) *
            coupledWeight (dfsBuild rem s' sp') ((boxR n \ s.assigned) \ B) (ξ \ B)
              (layerOfParents (e :: rest) (a₀ :: as_rest) ∪ (η_B ∪ η'))) =
        prodMass (1 - (q₀Rat : ℝ)) (B ×ˢ Finset.univ) η_B *
          (stepProbFromCols h₀Rat tunedSettings sh a₀ (positive e.dir)
            (L.map (fun d => colAt η_B (e.pos + d))) yMask : ℝ) *
          G rem n s' sp' (ξ \ B) ((pushed e L yMask).map (entryParent η_B) ++ as_rest) := by
  intro L B sh yMask s' sp' η_B hη_B
  have hη_B' := Finset.mem_powerset.mp hη_B
  have hsh_pair := (slotDirs_nonempty_iff_shape hinv hst).mp hne
  have hB_eq : nodeB s = B := by
    unfold nodeB B
    simp only [hst, hsh_pair.1, hsh_pair.2, and_self, ↓reduceIte]
  have hB_sub : B ⊆ boxR n \ s.assigned := hB_eq ▸ (nodeW_spec hinv hst (by omega)).1
  have hdisj_BR : Disjoint B ((boxR n \ s.assigned) \ B) := disjoint_sdiff_self_right
  have hdisj_prod := disjoint_product_univ (β := Fin 2) hdisj_BR
  have hnodup_stk : ((e :: rest).map Entry.pos).Nodup := hst ▸ hinv.stack_nodup
  have hstk_pos_sub : ((e :: rest).map Entry.pos).toFinset ⊆ s.assigned := by
    intro z hz
    simp only [List.mem_toFinset, List.mem_map] at hz
    rcases hz with ⟨x, hx, rfl⟩
    exact hinv.succ_sub (hinv.stack_spec x (hst ▸ hx)).1
  have hlp_sub : layerOfParents (e :: rest) (a₀ :: as_rest) ⊆ s.assigned ×ˢ Finset.univ :=
    (layerOfParents_subset _ _).trans (Finset.product_subset_product_left hstk_pos_sub)
  have hinv' := dfsInv_step hinv hst hk_lt y
  have hnext_asgn : boxR n \ s'.assigned = (boxR n \ s.assigned) \ B := by
    rw [show s' = nodeNextState s y from rfl, nodeNextState_assigned hinv hst y, hB_eq,
      ← sdiff_sdiff_eq_union]
  have hnext_stk : s'.stack = pushed e L yMask ++ rest := by
    unfold s' nodeNextState; simp [hst, hsh_pair, Exploration.step, L, yMask]
  have hs'_pos_sub : (s'.stack.map Entry.pos).toFinset ⊆ s'.assigned := by
    intro z hz
    simp only [List.mem_toFinset, List.mem_map] at hz
    rcases hz with ⟨x, hx, rfl⟩
    exact hinv'.succ_sub (hinv'.stack_spec x hx).1
  have hlp'_sub : ∀ bs, layerOfParents s'.stack (bs ++ as_rest) ⊆ s'.assigned ×ˢ Finset.univ :=
    fun bs => (layerOfParents_subset _ _).trans (Finset.product_subset_product_left hs'_pos_sub)
  have hstk_pars_orig : stackParents (layerOfParents (e :: rest) (a₀ :: as_rest)) (e :: rest) = a₀ :: as_rest :=
    stackParents_layerOfParents (e :: rest) hnodup_stk (a₀ :: as_rest) (by simp [has])
  unfold G
  rw [hnext_asgn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun η' hη' => ?_
  have hη'' := Finset.mem_powerset.mp hη'
  have hdisj_lp_R : Disjoint (layerOfParents (e :: rest) (a₀ :: as_rest))
      ((boxR n \ s.assigned) ×ˢ (Finset.univ : Finset (Fin 2))) :=
    (disjoint_product_univ disjoint_sdiff_self_right).mono_left hlp_sub
  have hstep_val :
      nodeHStep s y (layerOfParents (e :: rest) (a₀ :: as_rest) ∪ (η_B ∪ η')) =
        (stepProbFromCols h₀Rat tunedSettings sh a₀ (positive e.dir)
          (L.map (fun d => colAt η_B (e.pos + d))) yMask : ℝ) := by
    unfold nodeHStep
    simp only [hst, hsh_pair, true_and, hy, ↓reduceIte]
    have he_pos : e.pos ∈ s.assigned := hinv.succ_sub (hinv.stack_spec e (by simp [hst])).1
    have hdisj_e : Disjoint (η_B ∪ η') ({e.pos} ×ˢ (Finset.univ : Finset (Fin 2))) := by
      rw [Finset.disjoint_left]
      intro p hp hpe
      have hp1 : p.1 = e.pos := Finset.mem_singleton.mp (Finset.mem_product.mp hpe).1
      rcases Finset.mem_union.mp hp with hpB | hp'
      · have : e.pos ∈ B := hp1 ▸ (Finset.mem_product.mp (hη_B' hpB)).1
        exact (Finset.mem_sdiff.mp (hB_sub this)).2 he_pos
      · have : e.pos ∈ (boxR n \ s.assigned) \ B := hp1 ▸ (Finset.mem_product.mp (hη'' hp')).1
        exact (Finset.mem_sdiff.mp (Finset.sdiff_subset this)).2 he_pos
    have hcol_e : colAt (layerOfParents (e :: rest) (a₀ :: as_rest) ∪ (η_B ∪ η')) e.pos =
        colAt (layerOfParents (e :: rest) (a₀ :: as_rest)) e.pos :=
      colAt_union_disjoint hdisj_e (Finset.mem_singleton_self _)
    have ha0 : colParent (positive e.dir) (colAt (layerOfParents (e :: rest) (a₀ :: as_rest)) e.pos) = a₀ := by
      have hh := congrArg List.head? hstk_pars_orig
      simp only [stackParents, List.map_cons, List.head?_cons, Option.some.injEq, entryParent] at hh
      exact hh
    rw [hcol_e, ha0]
    congr 2
    refine List.map_congr_left fun d hd => ?_
    have hz_B : e.pos + d ∈ B := List.mem_toFinset.mpr (List.mem_map.mpr ⟨d, hd, rfl⟩)
    have hη_disj_lp : Disjoint (layerOfParents (e :: rest) (a₀ :: as_rest))
        (B ×ˢ (Finset.univ : Finset (Fin 2))) :=
      hdisj_lp_R.mono_right (Finset.product_subset_product_left hB_sub)
    have hη'_disj_B : Disjoint η' (B ×ˢ (Finset.univ : Finset (Fin 2))) :=
      hdisj_prod.symm.mono_left hη''
    rw [← Finset.union_assoc, colAt_union_disjoint hη'_disj_B hz_B,
      colAt_union_disjoint_left hη_disj_lp hz_B]
  set bs := (pushed e L yMask).map (entryParent η_B)
  have hcongr_cw :
      coupledWeight (dfsBuild rem s' sp') ((boxR n \ s.assigned) \ B) (ξ \ B)
        (layerOfParents (e :: rest) (a₀ :: as_rest) ∪ (η_B ∪ η')) =
      coupledWeight (dfsBuild rem s' sp') ((boxR n \ s.assigned) \ B) (ξ \ B)
        (layerOfParents s'.stack (bs ++ as_rest) ∪ η') := by
    refine coupledWeight_congr_layer rem hinv' hk_rem _ hnext_asgn.symm (ξ \ B) ?_ ?_
    · intro z hz
      have hlp1 : Disjoint (layerOfParents (e :: rest) (a₀ :: as_rest))
          (((boxR n \ s.assigned) \ B) ×ˢ (Finset.univ : Finset (Fin 2))) :=
        hdisj_lp_R.mono_right (Finset.product_subset_product_left Finset.sdiff_subset)
      have hηB_disj : Disjoint η_B
          (((boxR n \ s.assigned) \ B) ×ˢ (Finset.univ : Finset (Fin 2))) :=
        hdisj_prod.mono_left hη_B'
      have hlp2 : Disjoint (layerOfParents s'.stack (bs ++ as_rest))
          (((boxR n \ s.assigned) \ B) ×ˢ (Finset.univ : Finset (Fin 2))) :=
        (disjoint_product_univ disjoint_sdiff_self_right).mono (hlp'_sub bs)
          (Finset.product_subset_product_left (by rw [hnext_asgn]))
      rw [← Finset.union_assoc, colAt_union_disjoint_left
        (Finset.disjoint_union_left.mpr ⟨hlp1, hηB_disj⟩) hz, colAt_union_disjoint_left hlp2 hz]
    · have hmap_eq :
          stackParents (layerOfParents (e :: rest) (a₀ :: as_rest) ∪ (η_B ∪ η')) s'.stack =
            stackParents (layerOfParents s'.stack (bs ++ as_rest) ∪ η') s'.stack := by
        have hlen_tot : (bs ++ as_rest).length = s'.stack.length := by
          simp [bs, hnext_stk, has]
        have hrhs :
            stackParents (layerOfParents s'.stack (bs ++ as_rest) ∪ η') s'.stack = bs ++ as_rest := by
          have hdisj_η' : Disjoint η' ((s'.stack.map Entry.pos).toFinset ×ˢ Finset.univ) :=
            (disjoint_product_univ disjoint_sdiff_self_right).symm.mono
              (hη''.trans (Finset.product_subset_product_left (by rw [← hnext_asgn])))
              (Finset.product_subset_product_left hs'_pos_sub)
          calc
            stackParents (layerOfParents s'.stack (bs ++ as_rest) ∪ η') s'.stack
                = stackParents (layerOfParents s'.stack (bs ++ as_rest)) s'.stack := by
                  refine List.map_congr_left fun x hx => ?_
                  simp only [entryParent]
                  rw [colAt_union_disjoint hdisj_η' (List.mem_toFinset.mpr (List.mem_map_of_mem hx))]
            _ = bs ++ as_rest :=
                  stackParents_layerOfParents s'.stack hinv'.stack_nodup (bs ++ as_rest) hlen_tot
        have hlhs :
            stackParents (layerOfParents (e :: rest) (a₀ :: as_rest) ∪ (η_B ∪ η')) s'.stack =
              bs ++ as_rest := by
          rw [hnext_stk]
          simp only [stackParents, List.map_append]
          congr 1
          · refine List.map_congr_left fun x hx => ?_
            have hxB : x.pos ∈ B := pushed_mem_slotSites hx
            have hlp_disj : Disjoint (layerOfParents (e :: rest) (a₀ :: as_rest))
                (B ×ˢ (Finset.univ : Finset (Fin 2))) :=
              hdisj_lp_R.mono_right (Finset.product_subset_product_left hB_sub)
            have hη'_disj : Disjoint η' (B ×ˢ (Finset.univ : Finset (Fin 2))) :=
              hdisj_prod.symm.mono_left hη''
            simp only [entryParent]
            rw [← Finset.union_assoc, colAt_union_disjoint hη'_disj hxB,
              colAt_union_disjoint_left hlp_disj hxB]
          · have htail_par : stackParents (layerOfParents (e :: rest) (a₀ :: as_rest)) rest = as_rest := by
              have htail := congrArg List.tail hstk_pars_orig
              simpa [stackParents] using htail
            conv_rhs => rw [← htail_par]
            refine List.map_congr_left fun x hx => ?_
            have hx_asgn : x.pos ∈ s.assigned := hinv.succ_sub (hinv.stack_spec x (by simp [hst, hx])).1
            have hdisj_R : Disjoint (η_B ∪ η') ({x.pos} ×ˢ (Finset.univ : Finset (Fin 2))) := by
              rw [Finset.disjoint_left]
              intro p hp hpx
              have hp1 : p.1 = x.pos := Finset.mem_singleton.mp (Finset.mem_product.mp hpx).1
              rcases Finset.mem_union.mp hp with hpB | hp'
              · have : x.pos ∈ B := hp1 ▸ (Finset.mem_product.mp (hη_B' hpB)).1
                exact (Finset.mem_sdiff.mp (hB_sub this)).2 hx_asgn
              · have : x.pos ∈ (boxR n \ s.assigned) \ B := hp1 ▸ (Finset.mem_product.mp (hη'' hp')).1
                exact (Finset.mem_sdiff.mp (Finset.sdiff_subset this)).2 hx_asgn
            simp only [entryParent, colAt_union_disjoint hdisj_R (Finset.mem_singleton_self _)]
        exact hlhs.trans hrhs.symm
      exact list_forall_mem_of_map_eq s'.stack _ _ hmap_eq
  rw [hstep_val, hcongr_cw]
  ring

private lemma evalStack_G_eq :
    ∀ (rem n k : ℕ) (s : State) (sp : List Frame),
      DFSInv n k s sp → k + rem ≤ n → ∀ (ξ : Finset Site),
      ξ ∈ (boxR n \ s.assigned).powerset →
      evalStack sp (kRootOf s.stack sp) (G rem n s sp ξ) =
        sumPrior 1 (spineLift sp (fun _ => 1)) * prodMass (q₀Rat : ℝ) (boxR n \ s.assigned) ξ
  | 0, n, k, s, sp, hinv, _, ξ, hξ => by
    have hG : G 0 n s sp ξ = fun _ => prodMass (q₀Rat : ℝ) (boxR n \ s.assigned) ξ := by
      ext as; exact G_zero hξ as
    rw [hG, evalStack_const sp hinv.spine_inv]
    ring
  | rem + 1, n, k, s, sp, hinv, hk, ξ, hξ => by
    cases hst : s.stack with
    | nil =>
      have hsp_nil : sp = [] := hinv.stack_empty_sp hst
      subst hsp_nil
      have hG : G (rem + 1) n s [] ξ = fun _ => prodMass (q₀Rat : ℝ) (boxR n \ s.assigned) ξ := by
        ext as
        unfold G
        rw [dfsBuild.eq_2]
        simp only [hst, coupledWeight.eq_1, Finset.mem_powerset.mp hξ, ↓reduceIte,
          ← Finset.sum_mul, sum_prodMass, one_mul]
      rw [hG, evalStack_const [] hinv.spine_inv]
      ring
    | cons e rest =>
      have hk_le : k ≤ n := by omega
      have hk_lt : k < n := by omega
      have hB_sub : nodeB s ⊆ boxR n \ s.assigned := (nodeW_spec hinv hst hk_le).1
      have hdisj_BR : Disjoint (nodeB s) ((boxR n \ s.assigned) \ nodeB s) :=
        disjoint_sdiff_self_right
      have hunion_BR : nodeB s ∪ ((boxR n \ s.assigned) \ nodeB s) = boxR n \ s.assigned :=
        Finset.union_sdiff_of_subset hB_sub
      have hdisj_prod : Disjoint (nodeB s ×ˢ (Finset.univ : Finset (Fin 2)))
          (((boxR n \ s.assigned) \ nodeB s) ×ˢ (Finset.univ : Finset (Fin 2))) :=
        disjoint_product_univ hdisj_BR
      have hk_nil : sp = [] → 1 ≤ kRootOf s.stack sp := by
        intro hnil; simp [hnil, kRootOf, hst]
      by_cases hne : slotDirs s.assigned e ≠ []
      · have hsh_pair := (slotDirs_nonempty_iff_shape hinv hst).mp hne
        have hB_eq : nodeB s = slotSites s.assigned e := by
          unfold nodeB; simp [hst, hsh_pair]
        set L := slotDirs s.assigned e
        set B := slotSites s.assigned e
        set sh := shapeOf s.assigned e
        have hcongr :
            evalStack sp (kRootOf s.stack sp) (G (rem + 1) n s sp ξ) =
              ∑ y ∈ B.powerset,
                (nodeW s sp (ξ ∩ B) y / ∑ ξ' ∈ B.powerset, nodeW s sp ξ' y) *
                evalStack sp (kRootOf s.stack sp) (fun as =>
                  match as with
                  | [] => 0
                  | a₀ :: as_rest =>
                    ∑ η_B ∈ (B ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
                      prodMass (1 - (q₀Rat : ℝ)) (B ×ˢ Finset.univ) η_B *
                        (stepProbFromCols h₀Rat tunedSettings sh a₀ (positive e.dir)
                          (L.map (fun d => colAt η_B (e.pos + d))) (pull (slotPos e L) L.length y) : ℝ) *
                        G rem n (nodeNextState s y) (nodeNextSpine s sp y) (ξ \ B)
                          ((pushed e L (pull (slotPos e L) L.length y)).map (entryParent η_B) ++ as_rest)) := by
          have hpull :
              ∑ y ∈ B.powerset,
                (nodeW s sp (ξ ∩ B) y / ∑ ξ' ∈ B.powerset, nodeW s sp ξ' y) *
                evalStack sp (kRootOf s.stack sp) (fun as =>
                  match as with
                  | [] => 0
                  | a₀ :: as_rest =>
                    ∑ η_B ∈ (B ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
                      prodMass (1 - (q₀Rat : ℝ)) (B ×ˢ Finset.univ) η_B *
                        (stepProbFromCols h₀Rat tunedSettings sh a₀ (positive e.dir)
                          (L.map (fun d => colAt η_B (e.pos + d))) (pull (slotPos e L) L.length y) : ℝ) *
                        G rem n (nodeNextState s y) (nodeNextSpine s sp y) (ξ \ B)
                          ((pushed e L (pull (slotPos e L) L.length y)).map (entryParent η_B) ++ as_rest)) =
              evalStack sp (kRootOf s.stack sp) (fun as =>
                ∑ y ∈ B.powerset,
                  (nodeW s sp (ξ ∩ B) y / ∑ ξ' ∈ B.powerset, nodeW s sp ξ' y) *
                  match as with
                  | [] => 0
                  | a₀ :: as_rest =>
                    ∑ η_B ∈ (B ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
                      prodMass (1 - (q₀Rat : ℝ)) (B ×ˢ Finset.univ) η_B *
                        (stepProbFromCols h₀Rat tunedSettings sh a₀ (positive e.dir)
                          (L.map (fun d => colAt η_B (e.pos + d))) (pull (slotPos e L) L.length y) : ℝ) *
                        G rem n (nodeNextState s y) (nodeNextSpine s sp y) (ξ \ B)
                          ((pushed e L (pull (slotPos e L) L.length y)).map (entryParent η_B) ++ as_rest)) := by
            rw [evalStack_sum]
            refine Finset.sum_congr rfl fun y _ => ?_
            exact (evalStack_mul_left sp (kRootOf s.stack sp) _ _).symm
          rw [hpull]
          refine evalStack_congr sp hinv.spine_inv (kRootOf s.stack sp) fun as has_len => ?_
          have has_stk : as.length = (e :: rest).length := by
            rw [has_len, dfsInv_totalSlots_eq_stack_len hinv, hst]
          cases as with
          | nil => simp at has_stk
          | cons a₀ as_rest =>
            simp only [List.length_cons, Nat.succ.injEq] at has_stk
            conv_lhs => unfold G
            rw [dfsBuild.eq_2]
            simp only [hst, coupledWeight.eq_2]
            have hswap_lhs :
                ∑ η_R ∈ ((boxR n \ s.assigned) ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
                  prodMass (1 - (q₀Rat : ℝ)) ((boxR n \ s.assigned) ×ˢ Finset.univ) η_R *
                    ∑ y ∈ (nodeB s).powerset,
                      (if ∑ ξ' ∈ (nodeB s).powerset, nodeW s sp ξ' y = 0 then 0 else
                        (nodeW s sp (ξ ∩ nodeB s) y / ∑ ξ' ∈ (nodeB s).powerset, nodeW s sp ξ' y) *
                          nodeHStep s y (layerOfParents (e :: rest) (a₀ :: as_rest) ∪ η_R) *
                          coupledWeight (dfsBuild rem (nodeNextState s y) (nodeNextSpine s sp y))
                            ((boxR n \ s.assigned) \ nodeB s) (ξ \ nodeB s)
                            (layerOfParents (e :: rest) (a₀ :: as_rest) ∪ η_R)) =
                ∑ y ∈ (nodeB s).powerset,
                  ∑ η_R ∈ ((boxR n \ s.assigned) ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
                    prodMass (1 - (q₀Rat : ℝ)) ((boxR n \ s.assigned) ×ˢ Finset.univ) η_R *
                      (if ∑ ξ' ∈ (nodeB s).powerset, nodeW s sp ξ' y = 0 then 0 else
                        (nodeW s sp (ξ ∩ nodeB s) y / ∑ ξ' ∈ (nodeB s).powerset, nodeW s sp ξ' y) *
                          nodeHStep s y (layerOfParents (e :: rest) (a₀ :: as_rest) ∪ η_R) *
                          coupledWeight (dfsBuild rem (nodeNextState s y) (nodeNextSpine s sp y))
                            ((boxR n \ s.assigned) \ nodeB s) (ξ \ nodeB s)
                            (layerOfParents (e :: rest) (a₀ :: as_rest) ∪ η_R)) := by
              have hmul : ∀ η_R ∈ ((boxR n \ s.assigned) ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
                  prodMass (1 - (q₀Rat : ℝ)) ((boxR n \ s.assigned) ×ˢ Finset.univ) η_R *
                    ∑ y ∈ (nodeB s).powerset,
                      (if ∑ ξ' ∈ (nodeB s).powerset, nodeW s sp ξ' y = 0 then 0 else
                        (nodeW s sp (ξ ∩ nodeB s) y / ∑ ξ' ∈ (nodeB s).powerset, nodeW s sp ξ' y) *
                          nodeHStep s y (layerOfParents (e :: rest) (a₀ :: as_rest) ∪ η_R) *
                          coupledWeight (dfsBuild rem (nodeNextState s y) (nodeNextSpine s sp y))
                            ((boxR n \ s.assigned) \ nodeB s) (ξ \ nodeB s)
                            (layerOfParents (e :: rest) (a₀ :: as_rest) ∪ η_R)) =
                  ∑ y ∈ (nodeB s).powerset,
                    prodMass (1 - (q₀Rat : ℝ)) ((boxR n \ s.assigned) ×ˢ Finset.univ) η_R *
                      (if ∑ ξ' ∈ (nodeB s).powerset, nodeW s sp ξ' y = 0 then 0 else
                        (nodeW s sp (ξ ∩ nodeB s) y / ∑ ξ' ∈ (nodeB s).powerset, nodeW s sp ξ' y) *
                          nodeHStep s y (layerOfParents (e :: rest) (a₀ :: as_rest) ∪ η_R) *
                          coupledWeight (dfsBuild rem (nodeNextState s y) (nodeNextSpine s sp y))
                            ((boxR n \ s.assigned) \ nodeB s) (ξ \ nodeB s)
                            (layerOfParents (e :: rest) (a₀ :: as_rest) ∪ η_R)) :=
                fun _ _ => Finset.mul_sum _ _ _
              rw [Finset.sum_congr rfl hmul, Finset.sum_comm]
            rw [hswap_lhs, hB_eq]
            refine Finset.sum_congr rfl fun y hy => ?_
            have hcs := nodeColSum_eq hinv hst hk_le (hB_eq ▸ hy)
            have hcol_ne : ∑ ξ' ∈ B.powerset, nodeW s sp ξ' y ≠ 0 := ne_of_gt (hB_eq ▸ hcs.2)
            simp only [hcol_ne, ↓reduceIte]
            have hunion_prod_R : (boxR n \ s.assigned) ×ˢ (Finset.univ : Finset (Fin 2)) =
                (B ×ˢ (Finset.univ : Finset (Fin 2))) ∪
                  (((boxR n \ s.assigned) \ B) ×ˢ (Finset.univ : Finset (Fin 2))) := by
              conv_lhs => rw [← hunion_BR, hB_eq, Finset.union_product]
            rw [hunion_prod_R, sum_powerset_union (hB_eq ▸ hdisj_prod), Finset.mul_sum]
            refine Finset.sum_congr rfl fun η_B hη_B => ?_
            have hη_B' := Finset.mem_powerset.mp hη_B
            have hnext := next_nodeHStep_G_eq (rem := rem) (ξ := ξ) (a₀ := a₀)
              hinv hst hk_lt (by omega) hne hy has_stk η_B hη_B
            have hinner_pull :
                ∑ η' ∈ (((boxR n \ s.assigned) \ B) ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
                  prodMass (1 - (q₀Rat : ℝ))
                      ((B ×ˢ (Finset.univ : Finset (Fin 2))) ∪
                        (((boxR n \ s.assigned) \ B) ×ˢ (Finset.univ : Finset (Fin 2))))
                      (η_B ∪ η') *
                    ((nodeW s sp (ξ ∩ B) y / ∑ ξ' ∈ B.powerset, nodeW s sp ξ' y) *
                      nodeHStep s y (layerOfParents (e :: rest) (a₀ :: as_rest) ∪ (η_B ∪ η')) *
                      coupledWeight (dfsBuild rem (nodeNextState s y) (nodeNextSpine s sp y))
                        ((boxR n \ s.assigned) \ B) (ξ \ B)
                        (layerOfParents (e :: rest) (a₀ :: as_rest) ∪ (η_B ∪ η'))) =
                  (nodeW s sp (ξ ∩ B) y / ∑ ξ' ∈ B.powerset, nodeW s sp ξ' y) *
                    ∑ η' ∈ (((boxR n \ s.assigned) \ B) ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
                      prodMass (1 - (q₀Rat : ℝ)) (B ×ˢ Finset.univ) η_B *
                        prodMass (1 - (q₀Rat : ℝ)) (((boxR n \ s.assigned) \ B) ×ˢ Finset.univ) η' *
                        (nodeHStep s y (layerOfParents (e :: rest) (a₀ :: as_rest) ∪ (η_B ∪ η')) *
                          coupledWeight (dfsBuild rem (nodeNextState s y) (nodeNextSpine s sp y))
                            ((boxR n \ s.assigned) \ B) (ξ \ B)
                            (layerOfParents (e :: rest) (a₀ :: as_rest) ∪ (η_B ∪ η'))) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun η' hη' => ?_
              have hpm := prodMass_layer_union (hB_eq ▸ hdisj_BR) hη_B' (Finset.mem_powerset.mp hη')
              rw [Finset.union_product] at hpm
              rw [hpm]
              ring
            rw [hinner_pull]
            exact congrArg ((nodeW s sp (ξ ∩ B) y / ∑ ξ' ∈ B.powerset, nodeW s sp ξ' y) * ·) hnext
        rw [← hst]
        rw [hcongr]
        have hsum_y :
            ∑ y ∈ B.powerset,
              (nodeW s sp (ξ ∩ B) y / ∑ ξ' ∈ B.powerset, nodeW s sp ξ' y) *
              evalStack sp (kRootOf s.stack sp) (fun as =>
                match as with
                | [] => 0
                | a₀ :: as_rest =>
                  ∑ η_B ∈ (B ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
                    prodMass (1 - (q₀Rat : ℝ)) (B ×ˢ Finset.univ) η_B *
                      (stepProbFromCols h₀Rat tunedSettings sh a₀ (positive e.dir)
                        (L.map (fun d => colAt η_B (e.pos + d))) (pull (slotPos e L) L.length y) : ℝ) *
                      G rem n (nodeNextState s y) (nodeNextSpine s sp y) (ξ \ B)
                        ((pushed e L (pull (slotPos e L) L.length y)).map (entryParent η_B) ++ as_rest)) =
            ∑ y ∈ B.powerset,
              nodeW s sp (ξ ∩ B) y *
                (sumPrior 1 (spineLift sp (fun _ => 1)) *
                  prodMass (q₀Rat : ℝ) ((boxR n \ s.assigned) \ B) (ξ \ B)) := by
          refine Finset.sum_congr rfl fun y hy => ?_
          set yMask := pull (slotPos e L) L.length y
          set s' := nodeNextState s y
          set sp' := nodeNextSpine s sp y
          have hinv' := dfsInv_step hinv hst hk_lt y
          have hcs := nodeColSum_eq hinv hst hk_le (hB_eq ▸ hy)
          have hcol_ne : ∑ ξ' ∈ B.powerset, nodeW s sp ξ' y ≠ 0 := ne_of_gt (hB_eq ▸ hcs.2)
          have hξ' : ξ \ B ∈ (boxR n \ s'.assigned).powerset := by
            rw [show s' = nodeNextState s y from rfl, nodeNextState_assigned hinv hst y, hB_eq,
              ← sdiff_sdiff_eq_union, Finset.mem_powerset]
            exact Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hξ) (Finset.Subset.refl _)
          have hih := evalStack_G_eq rem n (k + 1) s' sp' hinv' (by omega) (ξ \ B) hξ'
          rw [show s' = nodeNextState s y from rfl, nodeNextState_assigned hinv hst y, hB_eq,
            ← sdiff_sdiff_eq_union] at hih
          have hstep_congr :
              evalStack sp (kRootOf s.stack sp) (fun as =>
                match as with
                | [] => 0
                | a₀ :: as_rest =>
                  ∑ η_B ∈ (B ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
                    prodMass (1 - (q₀Rat : ℝ)) (B ×ˢ Finset.univ) η_B *
                      (stepProbFromCols h₀Rat tunedSettings sh a₀ (positive e.dir)
                        (L.map (fun d => colAt η_B (e.pos + d))) yMask : ℝ) *
                      G rem n s' sp' (ξ \ B) ((pushed e L yMask).map (entryParent η_B) ++ as_rest)) =
              evalStack sp (kRootOf s.stack sp) (fun as =>
                match as with
                | [] => 0
                | a₀ :: as_rest =>
                  if successes sh yMask ≠ 0 ∨ minorityBit sh yMask = some true then
                    frameEval { shape := sh, y := yMask, v := spineV sp, doneMaj := [] }
                      (fun bs => G rem n s' sp' (ξ \ B) (bs ++ as_rest)) a₀
                  else
                    (recordFactor q₀Rat (retention h₀Rat sh.majority 0) sh.majority 0
                      (minorityBit sh yMask) a₀ tunedSettings : ℝ) *
                      G rem n s' sp' (ξ \ B) as_rest) := by
            refine evalStack_congr sp hinv.spine_inv (kRootOf s.stack sp) fun as _ => ?_
            cases as with
            | nil => rfl
            | cons a₀ as_rest =>
              exact stepProb_layer_sum hinv hst hne hy a₀ (fun bs => G rem n s' sp' (ξ \ B) (bs ++ as_rest))
          rw [hstep_congr]
          by_cases hbranch : successes sh yMask ≠ 0 ∨ minorityBit sh yMask = some true
          · set f_new : Frame := { shape := sh, y := yMask, v := spineV sp, doneMaj := [] }
            have hclamp : clampV sh.majority (spineV sp) = spineV sp := clampV_spineV_eq hinv hst
            have hsp'_eq : sp' = f_new :: sp := by
              unfold sp' nodeNextSpine
              simp only [hst, hsh_pair, and_self, ↓reduceIte, hbranch, hclamp, L, sh, yMask, f_new]
            have hf_new_inv : FrameInv f_new := by
              have hs_inv := hinv'.spine_inv
              change SpineInv sp' at hs_inv
              rw [hsp'_eq] at hs_inv
              exact hs_inv.1
            have hnext_stk : s'.stack = pushed e L yMask ++ rest := by
              unfold s' nodeNextState; simp [hst, Exploration.step, L, sh, hsh_pair, yMask]
            have hpush_len : (pushed e L yMask).length = frameSlots f_new := by
              have hmin_le : (freeDirs s.assigned e.pos (minorityDirs e.dir)).length ≤ 1 :=
                minority_le_one hinv.inv hst
              have hy_sub : yMask ⊆ Finset.range L.length := pull_subset y
              have hpm := pushed_map_entryParent hmin_le hy_sub ∅ (by simp)
                (nodup_slotDirs s.assigned e)
              have hlen_m := congrArg List.length hpm
              simp only [List.length_map, List.length_append] at hlen_m
              have hmaj_nodup : ((List.range sh.majority).filter (fun i => decide (i ∈ yMask))).Nodup :=
                List.nodup_range.filter _
              have hmaj_len : ((List.range sh.majority).filter (fun i => decide (i ∈ yMask))).length =
                  successes sh yMask := by
                unfold successes
                have : ((List.range sh.majority).filter (fun i => decide (i ∈ yMask))).toFinset =
                    Finset.range sh.majority ∩ yMask := by
                  ext i; simp [List.mem_toFinset, List.mem_range, Finset.mem_inter]
                rw [← this, List.toFinset_card_of_nodup hmaj_nodup]
              have hmin_eq :
                  (if sh.minority = true ∧ sh.majority ∈ yMask then [sh.majority] else []).length =
                    if minorityBit sh yMask = some true then 1 else 0 := by
                simp only [minorityBit]
                by_cases hm : sh.minority = true ∧ sh.majority ∈ yMask <;> simp [hm]
              unfold frameSlots
              simp only [f_new, List.length_nil, Nat.sub_zero]
              rw [← hmaj_len, ← hmin_eq]
              exact hlen_m
            have hpush_eval :
                evalStack sp (kRootOf s.stack sp) (fun as =>
                  match as with
                  | [] => 0
                  | a₀ :: as_rest =>
                    if successes sh yMask ≠ 0 ∨ minorityBit sh yMask = some true then
                      frameEval f_new (fun bs => G rem n s' sp' (ξ \ B) (bs ++ as_rest)) a₀
                    else
                      (recordFactor q₀Rat (retention h₀Rat sh.majority 0) sh.majority 0
                        (minorityBit sh yMask) a₀ tunedSettings : ℝ) *
                        G rem n s' sp' (ξ \ B) as_rest) =
                evalStack sp' (kRootOf s'.stack sp') (G rem n s' sp' (ξ \ B)) := by
              have hc :
                  evalStack sp (kRootOf s.stack sp) (fun as =>
                    match as with
                    | [] => 0
                    | a₀ :: as_rest =>
                      if successes sh yMask ≠ 0 ∨ minorityBit sh yMask = some true then
                        frameEval f_new (fun bs => G rem n s' sp' (ξ \ B) (bs ++ as_rest)) a₀
                      else
                        (recordFactor q₀Rat (retention h₀Rat sh.majority 0) sh.majority 0
                          (minorityBit sh yMask) a₀ tunedSettings : ℝ) *
                          G rem n s' sp' (ξ \ B) as_rest) =
                  evalStack sp (kRootOf s.stack sp) (fun as =>
                    match as with
                    | [] => 0
                    | a₀ :: as_rest => peelAllSlots f_new (G rem n s' sp' (ξ \ B)) a₀ as_rest) := by
                refine evalStack_congr sp hinv.spine_inv (kRootOf s.stack sp) fun as _ => ?_
                cases as with
                | nil => rfl
                | cons a₀ as_rest => simp [hbranch, peelAllSlots]
              rw [hc, evalStack_push_frame sp hinv.spine_inv (kRootOf s.stack sp) hk_nil f_new
                (G rem n s' sp' (ξ \ B)), ← hsp'_eq]
              have hk_eq := kRootOf_push hinv hst hf_new_inv hpush_len
              rw [← hnext_stk, ← hsp'_eq] at hk_eq
              rw [← hk_eq]
            have hcol_lift :
                sumPrior 1 (spineLift sp' (fun _ => 1)) =
                  sumPrior 1 (spineLift sp (fun _ => 1)) * ∑ ξ' ∈ B.powerset, nodeW s sp ξ' y := by
              have hf1 : f_new.factor (fun _ => 1) = baseNodeFactor sh yMask := by
                ext a
                simp only [Frame.factor, baseNodeFactor, Frame.remMajCount, f_new, List.length_nil,
                  Nat.sub_zero, List.map_nil, List.prod_nil, mul_one]
                by_cases hpos : 0 < successes sh yMask
                · have hsucc : successes sh yMask = (successes sh yMask - 1) + 1 := by omega
                  have hpow :
                      (majEdgeLift a fun _ => 1) * (majEdgeLift a fun _ => 1) ^ (successes sh yMask - 1) =
                        (majEdgeLift a fun _ => 1) ^ successes sh yMask := by
                    rw [← pow_succ', ← hsucc]
                  simp only [hpos, ↓reduceIte]
                  by_cases hm : minorityBit sh yMask = some true
                  · simp only [hm, ↓reduceIte]
                    rw [← hpow]
                    ring
                  · simp only [hm, ↓reduceIte]
                    rw [← hpow]
                    ring
                · have hzero : successes sh yMask = 0 := by omega
                  have hm : minorityBit sh yMask = some true := by
                    rcases hbranch with hne0 | hm
                    · exact absurd hzero hne0
                    · exact hm
                  simp only [hpos, ↓reduceIte]
                  simp only [hzero, pow_zero, mul_one, hm, ↓reduceIte]
              rw [hsp'_eq, spineLift.eq_2, hf1, sumPrior_spineLift sp hinv.spine_inv,
                sumPrior_baseNodeFactor, ← hB_eq, hcs.1]
              have hne' : (slotDirs s.assigned e ≠ []) = True := eq_true hne
              simp only [hne', ↓reduceIte]
              rfl
            rw [hpush_eval, hih, hcol_lift]
            field_simp [hcol_ne]
          · set sub : Local.Parent → ℝ := fun a =>
              (recordFactor q₀Rat (retention h₀Rat sh.majority 0) sh.majority 0
                (minorityBit sh yMask) a tunedSettings : ℝ)
            have hbranch' := hbranch
            push Not at hbranch'
            have hsuc0 : successes sh yMask = 0 := hbranch'.1
            have hmin_ne : minorityBit sh yMask ≠ some true := hbranch'.2
            have hsp'_eq :
                sp' = match popDone sp sub with | Sum.inl sp1 => sp1 | Sum.inr _ => [] := by
              unfold sp' nodeNextSpine
              simp only [hst, hsh_pair, and_self, ↓reduceIte, hsuc0, ne_eq, not_true_eq_false,
                false_or, hmin_ne, sub, L, sh, yMask]
              rfl
            have hc :
                evalStack sp (kRootOf s.stack sp) (fun as =>
                  match as with
                  | [] => 0
                  | a₀ :: as_rest =>
                    if successes sh yMask ≠ 0 ∨ minorityBit sh yMask = some true then
                      frameEval { shape := sh, y := yMask, v := spineV sp, doneMaj := [] }
                        (fun bs => G rem n s' sp' (ξ \ B) (bs ++ as_rest)) a₀
                    else sub a₀ * G rem n s' sp' (ξ \ B) as_rest) =
                evalStack sp (kRootOf s.stack sp) (fun as =>
                  match as with | [] => 0 | a₀ :: as_rest => sub a₀ * G rem n s' sp' (ξ \ B) as_rest) := by
              refine evalStack_congr sp hinv.spine_inv (kRootOf s.stack sp) fun as _ => ?_
              cases as with
              | nil => rfl
              | cons a₀ as_rest => simp [hbranch]
            rw [hc, evalStack_plug_head sp hinv.spine_inv (kRootOf s.stack sp) hk_nil sub]
            have hpop_len := kRootOf_popDone hinv hst sub
            have hyMask : yMask ∈ sh.masks := by
              rw [Shape.masks, hsh_pair.2, Finset.mem_powerset]
              exact pull_subset y
            have hsub_valid : ValidNodeSub sub := validNodeSub_recZero hsh_pair.1 hyMask hsuc0
            have hpop_corr := popDone_correct sp hinv.spine_inv hsub_valid
            have hsub_base : sub = baseNodeFactor sh yMask :=
              (baseNodeFactor_of_no_children hsuc0 hmin_ne).symm
            have hlift_val :
                sumPrior 1 (spineLift sp sub) =
                  sumPrior 1 (spineLift sp (fun _ => 1)) * ∑ ξ' ∈ B.powerset, nodeW s sp ξ' y := by
              rw [hsub_base, sumPrior_spineLift sp hinv.spine_inv, sumPrior_baseNodeFactor,
                ← hB_eq, hcs.1]
              have hne' : (slotDirs s.assigned e ≠ []) = True := eq_true hne
              simp only [hne', ↓reduceIte]
              rfl
            have hpush_empty : pushed e L yMask = [] := by
              have hmin_le : (freeDirs s.assigned e.pos (minorityDirs e.dir)).length ≤ 1 :=
                minority_le_one hinv.inv hst
              have hy_sub : yMask ⊆ Finset.range L.length := pull_subset y
              have hpm := pushed_map_entryParent hmin_le hy_sub ∅ (by simp)
                (nodup_slotDirs s.assigned e)
              have hlen_m := congrArg List.length hpm
              simp only [List.length_map, List.length_append] at hlen_m
              have hmaj_nodup : ((List.range sh.majority).filter (fun i => decide (i ∈ yMask))).Nodup :=
                List.nodup_range.filter _
              have hmaj_len : ((List.range sh.majority).filter (fun i => decide (i ∈ yMask))).length = 0 := by
                rw [← hsuc0]; unfold successes
                have : ((List.range sh.majority).filter (fun i => decide (i ∈ yMask))).toFinset =
                    Finset.range sh.majority ∩ yMask := by
                  ext i; simp [List.mem_toFinset, List.mem_range, Finset.mem_inter]
                rw [← this, List.toFinset_card_of_nodup hmaj_nodup]
              have hmin_eq :
                  (if sh.minority = true ∧ sh.majority ∈ yMask then [sh.majority] else []).length = 0 := by
                have hm2 : ¬ (sh.minority = true ∧ sh.majority ∈ yMask) := fun hm =>
                  hmin_ne (by simp [minorityBit, hm.1, hm.2])
                simp [hm2]
              change (pushed e L yMask).length =
                ((List.range sh.majority).filter (fun i => decide (i ∈ yMask))).length +
                  (if sh.minority = true ∧ sh.majority ∈ yMask then [sh.majority] else []).length at hlen_m
              rw [hmaj_len, hmin_eq, add_zero] at hlen_m
              exact List.length_eq_zero_iff.mp hlen_m
            have hnext_stk : s'.stack = rest := by
              unfold s' nodeNextState
              simp only [hst, Exploration.step]
              split_ifs with hif
              · change pushed e L yMask ++ rest = rest
                rw [hpush_empty, List.nil_append]
              · exact absurd hsh_pair hif
            cases hres : popDone sp sub with
            | inl sp_pop =>
              simp only [hres] at hpop_len hsp'_eq hpop_corr ⊢
              rw [hnext_stk] at hih
              rw [← hpop_len, ← hsp'_eq, hih, hsp'_eq, hpop_corr.2, hlift_val]
              field_simp [hcol_ne]
            | inr rootSub =>
              simp only [hres] at hpop_len hsp'_eq hpop_corr ⊢
              rw [hnext_stk] at hih
              rw [← hpop_len]
              have hih' :
                  expectRoot (kRootOf rest []) (G rem n s' sp' (ξ \ B)) =
                    prodMass (↑q₀Rat) ((boxR n \ s.assigned) \ B) (ξ \ B) := by
                have h1 :
                    expectRoot (kRootOf rest []) (G rem n s' sp' (ξ \ B)) =
                      evalStack sp' (kRootOf rest sp') (G rem n s' sp' (ξ \ B)) := by
                  rw [hsp'_eq]; rfl
                rw [h1, hih, hsp'_eq, spineLift.eq_1, sumPrior_const (hv := zero_le_one), one_mul]
              rw [hih', ← hpop_corr.1, hlift_val]
              field_simp [hcol_ne]
        rw [hsum_y, ← Finset.sum_mul]
        have hw_sum := (nodeW_spec hinv hst hk_le).2.1 (ξ ∩ B)
          (Finset.mem_powerset.mpr (hB_eq ▸ Finset.inter_subset_right))
        rw [hB_eq] at hw_sum
        rw [hw_sum]
        rw [show prodMass (q₀Rat : ℝ) B (ξ ∩ B) *
            (sumPrior 1 (spineLift sp fun _ => 1) * prodMass (q₀Rat : ℝ) ((boxR n \ s.assigned) \ B) (ξ \ B)) =
            sumPrior 1 (spineLift sp fun _ => 1) *
              (prodMass (q₀Rat : ℝ) B (ξ ∩ B) * prodMass (q₀Rat : ℝ) ((boxR n \ s.assigned) \ B) (ξ \ B)) by ring]
        rw [← prodMass_split (q₀Rat : ℝ) (hB_eq ▸ hB_sub) ξ]
      · have hsh_not : ¬ (shapeOf s.assigned e ∈ shapes ∧
            (shapeOf s.assigned e).majority + (shapeOf s.assigned e).minority.toNat =
              (slotDirs s.assigned e).length) :=
          (slotDirs_nonempty_iff_shape hinv hst).not.mp hne
        have hB_empty : nodeB s = ∅ := by unfold nodeB; simp [hst, hsh_not]
        set s' := nodeNextState s ∅
        set sp' := nodeNextSpine s sp ∅
        have hinv' := dfsInv_step hinv hst hk_lt ∅
        have hnext_asgn : s'.assigned = s.assigned := by
          rw [show s' = nodeNextState s ∅ from rfl, nodeNextState_assigned hinv hst ∅,
            hB_empty, Finset.union_empty]
        have hnext_asgn_set : boxR n \ s.assigned = boxR n \ s'.assigned :=
          congrArg (boxR n \ ·) hnext_asgn.symm
        have hnext_stk : s'.stack = rest := by
          unfold s' nodeNextState; simp [hst, hsh_not, Exploration.step, pushed_empty]
        have hsp'_eq :
            sp' = match popDone sp (fun _ => 1) with | Sum.inl sp1 => sp1 | Sum.inr _ => [] := by
          unfold sp' nodeNextSpine; simp [hst, hsh_not]; rfl
        have hG_drop :
            evalStack sp (kRootOf s.stack sp) (G (rem + 1) n s sp ξ) =
              evalStack sp (kRootOf s.stack sp) (fun as =>
                match as with | [] => 0 | _ :: as_rest => (1 : ℝ) * G rem n s' sp' ξ as_rest) := by
          refine evalStack_congr sp hinv.spine_inv (kRootOf s.stack sp) fun as has_len => ?_
          have has_stk : as.length = (e :: rest).length := by
            rw [has_len, dfsInv_totalSlots_eq_stack_len hinv, hst]
          cases as with
          | nil => simp at has_stk
          | cons a₀ as_rest =>
            simp only [List.length_cons, Nat.succ.injEq] at has_stk
            unfold G
            rw [dfsBuild.eq_2]
            simp only [hst, coupledWeight.eq_2, hB_empty, Finset.powerset_empty, Finset.sum_singleton]
            have hnodeW : nodeW s sp ∅ ∅ = 1 := by
              unfold nodeW; simp [hst, hsh_not]
            have hhstep : ∀ η, nodeHStep s ∅ η = 1 := fun η => by
              unfold nodeHStep; simp [hst, hsh_not]
            simp only [Finset.inter_empty, hnodeW,
              one_ne_zero, ↓reduceIte, div_one, hhstep, mul_one, Finset.sdiff_empty, one_mul,
              hnext_asgn]
            refine Finset.sum_congr rfl fun η_R hη_R => ?_
            refine congrArg (prodMass (1 - (q₀Rat : ℝ)) ((boxR n \ s.assigned) ×ˢ Finset.univ) η_R * ·) ?_
            refine coupledWeight_congr_layer rem hinv' (by omega) (boxR n \ s.assigned)
              hnext_asgn_set ξ ?_ ?_
            · intro z hz
              have hpos_sub1 : ((e :: rest).map Entry.pos).toFinset ⊆ s.assigned := by
                intro w hw
                simp only [List.mem_toFinset, List.mem_map] at hw
                rcases hw with ⟨x, hx, rfl⟩
                exact hinv.succ_sub (hinv.stack_spec x (hst ▸ hx)).1
              have hpos_sub2 : (s'.stack.map Entry.pos).toFinset ⊆ s.assigned := by
                intro w hw
                simp only [hnext_stk, List.mem_toFinset, List.mem_map] at hw
                rcases hw with ⟨x, hx, rfl⟩
                exact hinv.succ_sub (hinv.stack_spec x (by simp [hst, hx])).1
              have hdisj1 : Disjoint (layerOfParents (e :: rest) (a₀ :: as_rest))
                  ((boxR n \ s.assigned) ×ˢ (Finset.univ : Finset (Fin 2))) :=
                (disjoint_product_univ disjoint_sdiff_self_right).mono_left
                  ((layerOfParents_subset _ _).trans (Finset.product_subset_product_left hpos_sub1))
              have hdisj2 : Disjoint (layerOfParents s'.stack as_rest)
                  ((boxR n \ s.assigned) ×ˢ (Finset.univ : Finset (Fin 2))) :=
                (disjoint_product_univ disjoint_sdiff_self_right).mono_left
                  ((layerOfParents_subset _ _).trans (Finset.product_subset_product_left hpos_sub2))
              rw [colAt_union_disjoint_left hdisj1 hz, colAt_union_disjoint_left hdisj2 hz]
            · have hnodup_stk : ((e :: rest).map Entry.pos).Nodup := hst ▸ hinv.stack_nodup
              have hpars1 := stackParents_layerOfParents (e :: rest) hnodup_stk (a₀ :: as_rest)
                (by simp [has_stk])
              have htail1 : stackParents (layerOfParents (e :: rest) (a₀ :: as_rest)) rest = as_rest := by
                have := congrArg List.tail hpars1
                simpa [stackParents] using this
              have hpars2 := stackParents_layerOfParents s'.stack hinv'.stack_nodup as_rest
                (by simp [hnext_stk, has_stk])
              have hdisj_η : Disjoint η_R (s.assigned ×ˢ (Finset.univ : Finset (Fin 2))) :=
                (disjoint_product_univ disjoint_sdiff_self_right).symm.mono_left
                  (Finset.mem_powerset.mp hη_R)
              have hmap_eq :
                  stackParents (layerOfParents (e :: rest) (a₀ :: as_rest) ∪ η_R) s'.stack =
                    stackParents (layerOfParents s'.stack as_rest ∪ η_R) s'.stack := by
                have h1 : stackParents (layerOfParents (e :: rest) (a₀ :: as_rest) ∪ η_R) s'.stack =
                    as_rest := by
                  rw [hnext_stk]
                  conv_rhs => rw [← htail1]
                  refine List.map_congr_left fun x hx => ?_
                  have hxa := hinv.succ_sub (hinv.stack_spec x (by simp [hst, hx])).1
                  simp only [entryParent, colAt_union_disjoint hdisj_η hxa]
                have h2 : stackParents (layerOfParents s'.stack as_rest ∪ η_R) s'.stack =
                    as_rest := by
                  conv_rhs => rw [← hpars2]
                  refine List.map_congr_left fun x hx => ?_
                  have hxa : x.pos ∈ s.assigned := hnext_asgn ▸
                    hinv'.succ_sub (hinv'.stack_spec x hx).1
                  simp only [entryParent, colAt_union_disjoint hdisj_η hxa]
                exact h1.trans h2.symm
              exact list_forall_mem_of_map_eq s'.stack _ _ hmap_eq
        rw [← hst]
        rw [hG_drop, evalStack_plug_head sp hinv.spine_inv (kRootOf s.stack sp) hk_nil (fun _ => 1)]
        have hpop_len := kRootOf_popDone hinv hst (fun _ => 1)
        have hpop_corr := popDone_correct sp hinv.spine_inv validNodeSub_one
        have hξ' : ξ ∈ (boxR n \ s'.assigned).powerset := hnext_asgn ▸ hξ
        have hih := evalStack_G_eq rem n (k + 1) s' sp' hinv' (by omega) ξ hξ'
        rw [hnext_asgn] at hih
        cases hres : popDone sp (fun _ => 1) with
        | inl sp_pop =>
          simp only [hres] at hpop_len hsp'_eq hpop_corr ⊢
          rw [hnext_stk] at hih
          rw [← hpop_len, ← hsp'_eq, hih, hsp'_eq, hpop_corr.2,
            sumPrior_spineLift sp hinv.spine_inv,
            sumPrior_const (hv := spineV_nonneg hinv.spine_inv), mul_one]
        | inr rootSub =>
          simp only [hres] at hpop_len hsp'_eq hpop_corr ⊢
          rw [hnext_stk] at hih
          rw [← hpop_len]
          change sumPrior 1 rootSub * evalStack [] (kRootOf rest []) (G rem n s' sp' ξ) = _
          rw [← hsp'_eq, hih, hsp'_eq, spineLift.eq_1, sumPrior_const (hv := zero_le_one),
            one_mul, hpop_corr.1]

private lemma sum_root_off {Z : Finset Site} :
    ∑ η ∈ (Z ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
      (∏ z ∈ Z, (columnMass q₀Rat (colAt η z) : ℝ)) *
        (if ∀ z ∈ Z, colAt η z = (false, false) then 1 else 0) =
      ∏ _ ∈ Z, (q₀Rat : ℝ) ^ 2 := by
  induction Z using Finset.induction_on with
  | empty => simp
  | @insert z Z hz ih =>
    have hdisj : Disjoint ({z} ×ˢ (Finset.univ : Finset (Fin 2)))
        (Z ×ˢ (Finset.univ : Finset (Fin 2))) :=
      disjoint_product_univ (Finset.disjoint_singleton_left.mpr hz)
    have hunion : (insert z Z) ×ˢ (Finset.univ : Finset (Fin 2)) =
        ({z} ×ˢ (Finset.univ : Finset (Fin 2))) ∪ (Z ×ˢ (Finset.univ : Finset (Fin 2))) := by
      rw [Finset.insert_eq z Z, Finset.union_product]
    rw [hunion, sum_powerset_union hdisj, Finset.prod_insert hz]
    have hstep :
        ∑ s₁ ∈ ({z} ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
          ∑ s₂ ∈ (Z ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
            (∏ w ∈ insert z Z, (columnMass q₀Rat (colAt (s₁ ∪ s₂) w) : ℝ)) *
              (if ∀ w ∈ insert z Z, colAt (s₁ ∪ s₂) w = (false, false) then 1 else 0) =
          (∑ s₁ ∈ ({z} ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
            if colAt s₁ z = (false, false) then (columnMass q₀Rat (colAt s₁ z) : ℝ) else 0) *
          ∑ s₂ ∈ (Z ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
            (∏ w ∈ Z, (columnMass q₀Rat (colAt s₂ w) : ℝ)) *
              (if ∀ w ∈ Z, colAt s₂ w = (false, false) then 1 else 0) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s₁ hs₁ => ?_
      have hs₁' := Finset.mem_powerset.mp hs₁
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₂ hs₂ => ?_
      have hs₂' := Finset.mem_powerset.mp hs₂
      have hdisj_s₂ : Disjoint s₂ ({z} ×ˢ (Finset.univ : Finset (Fin 2))) :=
        hdisj.symm.mono_left hs₂'
      have hdisj_s₁ : Disjoint s₁ (Z ×ˢ (Finset.univ : Finset (Fin 2))) :=
        hdisj.mono_left hs₁'
      have hcol_z : colAt (s₁ ∪ s₂) z = colAt s₁ z :=
        colAt_union_disjoint hdisj_s₂ (Finset.mem_singleton_self z)
      have hprod_Z :
          ∏ w ∈ insert z Z, (columnMass q₀Rat (colAt (s₁ ∪ s₂) w) : ℝ) =
            (columnMass q₀Rat (colAt s₁ z) : ℝ) * ∏ w ∈ Z, (columnMass q₀Rat (colAt s₂ w) : ℝ) := by
        rw [Finset.prod_insert hz, hcol_z]
        congr 1
        refine Finset.prod_congr rfl fun w hw => ?_
        rw [colAt_union_disjoint_left hdisj_s₁ hw]
      have hiff :
          (∀ w ∈ insert z Z, colAt (s₁ ∪ s₂) w = (false, false)) ↔
            colAt s₁ z = (false, false) ∧ ∀ w ∈ Z, colAt s₂ w = (false, false) := by
        simp only [Finset.mem_insert, forall_eq_or_imp, hcol_z]
        constructor
        · rintro ⟨hzf, hZf⟩
          refine ⟨hzf, fun w hw => ?_⟩
          rw [← colAt_union_disjoint_left hdisj_s₁ hw]
          exact hZf w hw
        · rintro ⟨hzf, hZf⟩
          refine ⟨hzf, fun w hw => ?_⟩
          rw [colAt_union_disjoint_left hdisj_s₁ hw]
          exact hZf w hw
      rw [hprod_Z]
      by_cases hc : colAt s₁ z = (false, false)
      · have hiff' : (∀ w ∈ insert z Z, colAt (s₁ ∪ s₂) w = (false, false)) ↔
            ∀ w ∈ Z, colAt s₂ w = (false, false) := by
          rw [hiff, hc, eq_self, true_and]
        simp only [hc, ↓reduceIte, hiff']
        ring
      · have hc' : ¬ (∀ w ∈ insert z Z, colAt (s₁ ∪ s₂) w = (false, false)) := by
          rw [hiff]; exact fun h => hc h.1
        simp only [hc, hc', ↓reduceIte, mul_zero, zero_mul]
    rw [hstep, sum_col_root_zero z, ih]

private lemma sum_root_on (stk : List Entry) (hnodup : (stk.map Entry.pos).Nodup)
    (F : List Local.Parent → ℝ) :
    ∑ η ∈ ((stk.map Entry.pos).toFinset ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
      (∏ z ∈ (stk.map Entry.pos).toFinset, (columnMass q₀Rat (colAt η z) : ℝ)) *
        (if ∀ z ∈ (stk.map Entry.pos).toFinset, colAt η z ≠ (false, false) then 1 else 0) *
        F (stk.map (entryParent η)) =
      ((1 - (q₀Rat : ℝ) ^ 2) ^ stk.length) * expectRoot stk.length F := by
  induction stk generalizing F with
  | nil =>
    simp [expectRoot]
  | cons e es ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, List.toFinset_cons] at hnodup ⊢
    have he_notin : e.pos ∉ (es.map Entry.pos).toFinset := by
      simpa [List.mem_toFinset] using hnodup.1
    have hdisj : Disjoint ({e.pos} ×ˢ (Finset.univ : Finset (Fin 2)))
        ((es.map Entry.pos).toFinset ×ˢ (Finset.univ : Finset (Fin 2))) :=
      disjoint_product_univ (Finset.disjoint_singleton_left.mpr he_notin)
    have hunion : (insert e.pos (es.map Entry.pos).toFinset) ×ˢ (Finset.univ : Finset (Fin 2)) =
        ({e.pos} ×ˢ (Finset.univ : Finset (Fin 2))) ∪
          ((es.map Entry.pos).toFinset ×ˢ (Finset.univ : Finset (Fin 2))) := by
      rw [Finset.insert_eq e.pos _, Finset.union_product]
    rw [hunion, sum_powerset_union hdisj, List.length_cons, pow_succ']
    unfold expectRoot
    have hstep :
        ∑ s₁ ∈ ({e.pos} ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
          ∑ s₂ ∈ ((es.map Entry.pos).toFinset ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
            (∏ z ∈ insert e.pos (es.map Entry.pos).toFinset, (columnMass q₀Rat (colAt (s₁ ∪ s₂) z) : ℝ)) *
              (if ∀ z ∈ insert e.pos (es.map Entry.pos).toFinset, colAt (s₁ ∪ s₂) z ≠ (false, false) then 1 else 0) *
              F (entryParent (s₁ ∪ s₂) e :: es.map (entryParent (s₁ ∪ s₂))) =
          ((1 - (q₀Rat : ℝ) ^ 2) ^ es.length) *
            ∑ s₁ ∈ ({e.pos} ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
              (if colAt s₁ e.pos ≠ (false, false) then
                (columnMass q₀Rat (colAt s₁ e.pos) : ℝ) *
                  expectRoot es.length (fun as => F (colParent (positive e.dir) (colAt s₁ e.pos) :: as))
              else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₁ hs₁ => ?_
      have hs₁' := Finset.mem_powerset.mp hs₁
      have hdisj_s₁ : Disjoint s₁ ((es.map Entry.pos).toFinset ×ˢ (Finset.univ : Finset (Fin 2))) :=
        hdisj.mono_left hs₁'
      by_cases hc : colAt s₁ e.pos = (false, false)
      · have hzero :
            ∑ s₂ ∈ ((es.map Entry.pos).toFinset ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
              (∏ z ∈ insert e.pos (es.map Entry.pos).toFinset, (columnMass q₀Rat (colAt (s₁ ∪ s₂) z) : ℝ)) *
                (if ∀ z ∈ insert e.pos (es.map Entry.pos).toFinset, colAt (s₁ ∪ s₂) z ≠ (false, false) then 1 else 0) *
                F (entryParent (s₁ ∪ s₂) e :: es.map (entryParent (s₁ ∪ s₂))) = 0 := by
          refine Finset.sum_eq_zero fun s₂ hs₂ => ?_
          have hdisj_s₂ : Disjoint s₂ ({e.pos} ×ˢ (Finset.univ : Finset (Fin 2))) :=
            hdisj.symm.mono_left (Finset.mem_powerset.mp hs₂)
          have hcol_e : colAt (s₁ ∪ s₂) e.pos = (false, false) := by
            rw [colAt_union_disjoint hdisj_s₂ (Finset.mem_singleton_self e.pos)]; exact hc
          have hnot : ¬ (∀ z ∈ insert e.pos (es.map Entry.pos).toFinset, colAt (s₁ ∪ s₂) z ≠ (false, false)) :=
            fun hall => hall e.pos (Finset.mem_insert_self _ _) hcol_e
          simp only [hnot, ↓reduceIte, mul_zero, zero_mul]
        have hc_not : ¬ colAt s₁ e.pos ≠ (false, false) := fun h => h hc
        simp only [hzero, hc_not, ↓reduceIte, mul_zero]
      · have hc' : colAt s₁ e.pos ≠ (false, false) := hc
        simp only [ne_eq, hc, not_false_eq_true, ↓reduceIte]
        have hbody :
            ∑ s₂ ∈ ((es.map Entry.pos).toFinset ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
              (∏ z ∈ insert e.pos (es.map Entry.pos).toFinset, (columnMass q₀Rat (colAt (s₁ ∪ s₂) z) : ℝ)) *
                (if ∀ z ∈ insert e.pos (es.map Entry.pos).toFinset, colAt (s₁ ∪ s₂) z ≠ (false, false) then 1 else 0) *
                F (entryParent (s₁ ∪ s₂) e :: es.map (entryParent (s₁ ∪ s₂))) =
              (columnMass q₀Rat (colAt s₁ e.pos) : ℝ) *
                ∑ s₂ ∈ ((es.map Entry.pos).toFinset ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
                  (∏ z ∈ (es.map Entry.pos).toFinset, (columnMass q₀Rat (colAt s₂ z) : ℝ)) *
                    (if ∀ z ∈ (es.map Entry.pos).toFinset, colAt s₂ z ≠ (false, false) then 1 else 0) *
                    F (colParent (positive e.dir) (colAt s₁ e.pos) :: es.map (entryParent s₂)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s₂ hs₂ => ?_
          have hdisj_s₂ : Disjoint s₂ ({e.pos} ×ˢ (Finset.univ : Finset (Fin 2))) :=
            hdisj.symm.mono_left (Finset.mem_powerset.mp hs₂)
          have hcol_e : colAt (s₁ ∪ s₂) e.pos = colAt s₁ e.pos :=
            colAt_union_disjoint hdisj_s₂ (Finset.mem_singleton_self e.pos)
          have hprod_es :
              ∏ z ∈ insert e.pos (es.map Entry.pos).toFinset, (columnMass q₀Rat (colAt (s₁ ∪ s₂) z) : ℝ) =
                (columnMass q₀Rat (colAt s₁ e.pos) : ℝ) *
                  ∏ z ∈ (es.map Entry.pos).toFinset, (columnMass q₀Rat (colAt s₂ z) : ℝ) := by
            rw [Finset.prod_insert he_notin, hcol_e]
            congr 1
            refine Finset.prod_congr rfl fun z hz => ?_
            rw [colAt_union_disjoint_left hdisj_s₁ hz]
          have hiff :
              (∀ z ∈ insert e.pos (es.map Entry.pos).toFinset, colAt (s₁ ∪ s₂) z ≠ (false, false)) ↔
                ∀ z ∈ (es.map Entry.pos).toFinset, colAt s₂ z ≠ (false, false) := by
            simp only [Finset.mem_insert, forall_eq_or_imp, hcol_e, hc', ne_eq, not_false_eq_true,
              true_and]
            constructor <;> intro h z hz
            · rw [← colAt_union_disjoint_left hdisj_s₁ hz]; exact h z hz
            · rw [colAt_union_disjoint_left hdisj_s₁ hz]; exact h z hz
          have hmap_es :
              es.map (entryParent (s₁ ∪ s₂)) = es.map (entryParent s₂) := by
            refine List.map_congr_left fun x hx => ?_
            simp only [entryParent, colAt_union_disjoint_left hdisj_s₁ (List.mem_toFinset.mpr (List.mem_map_of_mem hx))]
          simp only [entryParent, hcol_e, hmap_es, hprod_es, hiff]
          ring
        rw [hbody, ih hnodup.2 (fun as => F (colParent (positive e.dir) (colAt s₁ e.pos) :: as))]
        ring
    rw [hstep]
    have hroot_nz := sum_col_root_nonzero e.pos (positive e.dir)
      (fun a => expectRoot es.length (fun as => F (a :: as)))
    rw [hroot_nz]
    ring

private lemma rootStateFromSet_pos_toFinset {y₀ : Finset Site} (hy₀ : y₀ ∈ rootDirsSet.powerset) :
    ((rootStateFromSet y₀).stack.map Entry.pos).toFinset = y₀ := by
  have hy₀_sub : y₀ ⊆ rootDirsSet := Finset.mem_powerset.mp hy₀
  have hphi : Finset.image (fun i => (0, 0) + rootDirsList.getD i (0, 0)) (Finset.range 4) =
      rootDirsSet := by
    decide
  have himg : Finset.image (fun i => (0, 0) + rootDirsList.getD i (0, 0))
      (pull (fun i => (0, 0) + rootDirsList.getD i (0, 0)) 4 y₀) = y₀ :=
    image_pull (by rw [hphi]; exact hy₀_sub)
  ext z
  simp only [rootStateFromSet, Exploration.rootState, List.mem_toFinset, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨e, ⟨⟨d, i⟩, ⟨hz, hi⟩, rfl⟩, rfl⟩
    obtain ⟨_, hi4, hget⟩ := List.mem_zipIdx hz
    rw [zero_add] at hi4
    simp only [Nat.sub_zero] at hget
    have hslot : (0, 0) + d = (0, 0) + rootDirsList.getD i (0, 0) := by
      unfold rootDirsList
      rw [getD_eq_getElem allDirs (0, 0) hi4, hget]
    rw [hslot, ← himg]
    exact Finset.mem_image_of_mem _ hi
  · intro hz
    rw [← himg, Finset.mem_image] at hz
    rcases hz with ⟨i, hi, rfl⟩
    have hi4 : i < allDirs.length := by
      have := pull_subset (k := 4) (φ := fun j => (0, 0) + rootDirsList.getD j (0, 0)) y₀ hi
      simpa [allDirs] using Finset.mem_range.mp this
    refine ⟨{ pos := (0, 0) + allDirs[i], dir := allDirs[i], parentDir := none }, ?_, ?_⟩
    · refine ⟨(allDirs[i], i), ⟨mem_zipIdx_self allDirs hi4, hi⟩, rfl⟩
    · unfold rootDirsList
      rw [getD_eq_getElem allDirs (0, 0) hi4]

private lemma prodMass_one_sub_q₀_sq_eq (R y₀ : Finset Site) (hy₀ : y₀ ⊆ R) :
    (∏ _ ∈ R \ y₀, (q₀Rat : ℝ) ^ 2) * (1 - (q₀Rat : ℝ) ^ 2) ^ y₀.card =
      prodMass (1 - (q₀Rat : ℝ) ^ 2) R y₀ := by
  have hdisj : Disjoint y₀ (R \ y₀) := disjoint_sdiff_self_right
  have hunion : y₀ ∪ (R \ y₀) = R := Finset.union_sdiff_of_subset hy₀
  have h1 : ∏ v ∈ y₀, (if v ∈ y₀ then 1 - (q₀Rat : ℝ) ^ 2 else 1 - (1 - (q₀Rat : ℝ) ^ 2)) =
      (1 - (q₀Rat : ℝ) ^ 2) ^ y₀.card := by
    have hp : ∏ v ∈ y₀, (if v ∈ y₀ then 1 - (q₀Rat : ℝ) ^ 2 else 1 - (1 - (q₀Rat : ℝ) ^ 2)) =
        ∏ _ ∈ y₀, (1 - (q₀Rat : ℝ) ^ 2) :=
      Finset.prod_congr rfl fun v hv => by simp [hv]
    rw [hp, Finset.prod_const]
  have h2 : ∏ v ∈ R \ y₀, (if v ∈ y₀ then 1 - (q₀Rat : ℝ) ^ 2 else 1 - (1 - (q₀Rat : ℝ) ^ 2)) =
      ∏ _ ∈ R \ y₀, (q₀Rat : ℝ) ^ 2 := by
    refine Finset.prod_congr rfl fun v hv => ?_
    simp [(Finset.mem_sdiff.mp hv).2]
  unfold prodMass
  conv_rhs => rw [← hunion, Finset.prod_union hdisj]
  rw [h1, h2, mul_comm]

public theorem sum_hidden_coupledWeight (n : ℕ) {ξ : Finset Site} (hξ : ξ ∈ (boxR n).powerset) :
    ∑ η ∈ (layerBoxR n).powerset,
      prodMass (1 - (q₀Rat : ℝ)) (layerBoxR n) η *
        coupledWeight (rootCoupledTree n) (boxR n) ξ η =
      prodMass (q₀Rat : ℝ) (boxR n) ξ := by
  set R₀ := boxR n \ rootDirsSet
  have hroot_sub : rootDirsSet ⊆ boxR n := rootDirsSet_subset_boxR n
  have hdisj_root : Disjoint rootDirsSet R₀ := disjoint_sdiff_self_right
  have hunion_root : rootDirsSet ∪ R₀ = boxR n := Finset.union_sdiff_of_subset hroot_sub
  have hunion_layer : layerBoxR n =
      (rootDirsSet ×ˢ (Finset.univ : Finset (Fin 2))) ∪ (R₀ ×ˢ (Finset.univ : Finset (Fin 2))) := by
    unfold layerBoxR
    conv_lhs => rw [← hunion_root, Finset.union_product]
  have hdisj_prod : Disjoint (rootDirsSet ×ˢ (Finset.univ : Finset (Fin 2)))
      (R₀ ×ˢ (Finset.univ : Finset (Fin 2))) :=
    disjoint_product_univ hdisj_root
  rw [hunion_layer, sum_powerset_union hdisj_prod]
  have hswap :
      ∑ η_root ∈ (rootDirsSet ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
        ∑ η_rem ∈ (R₀ ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
          prodMass (1 - (q₀Rat : ℝ))
            ((rootDirsSet ×ˢ (Finset.univ : Finset (Fin 2))) ∪
              (R₀ ×ˢ (Finset.univ : Finset (Fin 2)))) (η_root ∪ η_rem) *
            coupledWeight (rootCoupledTree n) (boxR n) ξ (η_root ∪ η_rem) =
      ∑ y₀ ∈ rootDirsSet.powerset,
        (rootTable (ξ ∩ rootDirsSet) y₀ / prodMass (1 - (q₀Rat : ℝ) ^ 2) rootDirsSet y₀) *
          ∑ η_root ∈ (rootDirsSet ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
            prodMass (1 - (q₀Rat : ℝ)) (rootDirsSet ×ˢ Finset.univ) η_root *
              rootHiddenStep y₀ η_root *
              G n n (rootStateFromSet y₀) [] (ξ \ rootDirsSet)
                (stackParents η_root (rootStateFromSet y₀).stack) := by
    have h1 :
        ∑ η_root ∈ (rootDirsSet ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
          ∑ η_rem ∈ (R₀ ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
            prodMass (1 - (q₀Rat : ℝ))
              ((rootDirsSet ×ˢ (Finset.univ : Finset (Fin 2))) ∪
                (R₀ ×ˢ (Finset.univ : Finset (Fin 2)))) (η_root ∪ η_rem) *
              coupledWeight (rootCoupledTree n) (boxR n) ξ (η_root ∪ η_rem) =
        ∑ η_root ∈ (rootDirsSet ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
          ∑ η_rem ∈ (R₀ ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
            ∑ y₀ ∈ rootDirsSet.powerset,
              (rootTable (ξ ∩ rootDirsSet) y₀ / prodMass (1 - (q₀Rat : ℝ) ^ 2) rootDirsSet y₀) *
                (prodMass (1 - (q₀Rat : ℝ)) (rootDirsSet ×ˢ Finset.univ) η_root *
                  rootHiddenStep y₀ η_root) *
                (prodMass (1 - (q₀Rat : ℝ)) (R₀ ×ˢ Finset.univ) η_rem *
                  coupledWeight (dfsBuild n (rootStateFromSet y₀) []) R₀ (ξ \ rootDirsSet)
                    (η_root ∪ η_rem)) := by
      refine Finset.sum_congr rfl fun η_root hη_root => ?_
      have hη_root' := Finset.mem_powerset.mp hη_root
      refine Finset.sum_congr rfl fun η_rem hη_rem => ?_
      have hη_rem' := Finset.mem_powerset.mp hη_rem
      have hpm := prodMass_layer_union hdisj_root hη_root' hη_rem'
      rw [Finset.union_product] at hpm
      unfold rootCoupledTree
      rw [coupledWeight.eq_2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₀ hy₀ => ?_
      have hcs : ∑ ξ' ∈ rootDirsSet.powerset, rootTable ξ' y₀ =
          prodMass (1 - (q₀Rat : ℝ) ^ 2) rootDirsSet y₀ := rootTable_col_sum hy₀
      have hpm_ne : prodMass (1 - (q₀Rat : ℝ) ^ 2) rootDirsSet y₀ ≠ 0 :=
        ne_of_gt (prodMass_one_sub_q₀_sq_pos rootDirsSet y₀)
      have hdisj_rem : Disjoint η_rem (rootDirsSet ×ˢ (Finset.univ : Finset (Fin 2))) :=
        hdisj_prod.symm.mono_left hη_rem'
      have hhid : rootHiddenStep y₀ (η_root ∪ η_rem) = rootHiddenStep y₀ η_root := by
        have hset :
            {z ∈ rootDirsSet | colAt (η_root ∪ η_rem) z ≠ (false, false)} =
              {z ∈ rootDirsSet | colAt η_root z ≠ (false, false)} := by
          ext z
          simp only [Finset.mem_filter]
          constructor <;> rintro ⟨hz, hcol⟩
          · exact ⟨hz, by simpa [colAt_union_disjoint hdisj_rem hz] using hcol⟩
          · exact ⟨hz, by simpa [colAt_union_disjoint hdisj_rem hz] using hcol⟩
        unfold rootHiddenStep
        rw [hset]
      simp only [hcs, hpm_ne, ↓reduceIte, hhid, hpm]
      simp only [R₀]
      ring
    rw [h1]
    have hcomm1 :
        ∑ η_root ∈ (rootDirsSet ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
          ∑ η_rem ∈ (R₀ ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
            ∑ y₀ ∈ rootDirsSet.powerset,
              rootTable (ξ ∩ rootDirsSet) y₀ / prodMass (1 - (q₀Rat : ℝ) ^ 2) rootDirsSet y₀ *
                (prodMass (1 - (q₀Rat : ℝ)) (rootDirsSet ×ˢ Finset.univ) η_root * rootHiddenStep y₀ η_root) *
                (prodMass (1 - (q₀Rat : ℝ)) (R₀ ×ˢ Finset.univ) η_rem *
                  coupledWeight (dfsBuild n (rootStateFromSet y₀) []) R₀ (ξ \ rootDirsSet)
                    (η_root ∪ η_rem)) =
        ∑ η_root ∈ (rootDirsSet ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
          ∑ y₀ ∈ rootDirsSet.powerset,
            ∑ η_rem ∈ (R₀ ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
              rootTable (ξ ∩ rootDirsSet) y₀ / prodMass (1 - (q₀Rat : ℝ) ^ 2) rootDirsSet y₀ *
                (prodMass (1 - (q₀Rat : ℝ)) (rootDirsSet ×ˢ Finset.univ) η_root * rootHiddenStep y₀ η_root) *
                (prodMass (1 - (q₀Rat : ℝ)) (R₀ ×ˢ Finset.univ) η_rem *
                  coupledWeight (dfsBuild n (rootStateFromSet y₀) []) R₀ (ξ \ rootDirsSet)
                    (η_root ∪ η_rem)) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hcomm1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₀ hy₀ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun η_root hη_root => ?_
    have hη_root' := Finset.mem_powerset.mp hη_root
    have hinv0 := dfsInv_root n y₀
    have hR0 : R₀ = boxR n \ (rootStateFromSet y₀).assigned := by
      apply Finset.ext
      intro z
      simp only [R₀, rootStateFromSet, Exploration.rootState, Finset.mem_sdiff, Finset.mem_insert]
      have hmap : (List.map (fun x => (0, 0) + x) allDirs).toFinset = rootDirsSet := by decide
      rw [hmap]
      constructor
      · rintro ⟨hzB, hzR⟩
        refine ⟨hzB, ?_⟩
        rintro (h0 | hmem)
        · exact not_origin_mem_boxR n (h0 ▸ hzB)
        · exact hzR hmem
      · rintro ⟨hzB, hzI⟩
        exact ⟨hzB, fun hm => hzI (Or.inr hm)⟩
    have hG_match :
        ∑ η_rem ∈ (R₀ ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
          prodMass (1 - (q₀Rat : ℝ)) (R₀ ×ˢ Finset.univ) η_rem *
            coupledWeight (dfsBuild n (rootStateFromSet y₀) []) R₀ (ξ \ rootDirsSet) (η_root ∪ η_rem) =
          G n n (rootStateFromSet y₀) [] (ξ \ rootDirsSet)
            (stackParents η_root (rootStateFromSet y₀).stack) := by
      unfold G
      rw [← hR0]
      refine Finset.sum_congr rfl fun η_rem hη_rem => ?_
      have hη_rem' := Finset.mem_powerset.mp hη_rem
      refine congrArg (prodMass (1 - (q₀Rat : ℝ)) (R₀ ×ˢ Finset.univ) η_rem * ·) ?_
      refine coupledWeight_congr_layer n hinv0 (by omega) R₀ hR0 (ξ \ rootDirsSet) ?_ ?_
      · intro z hz
        have hdisj_r : Disjoint η_root (R₀ ×ˢ (Finset.univ : Finset (Fin 2))) :=
          hdisj_prod.mono_left hη_root'
        have hstk_pos_sub : ((rootStateFromSet y₀).stack.map Entry.pos).toFinset ⊆ rootDirsSet := by
          rw [rootStateFromSet_pos_toFinset hy₀]
          exact Finset.mem_powerset.mp hy₀
        have hdisj_lp : Disjoint (layerOfParents (rootStateFromSet y₀).stack
            (stackParents η_root (rootStateFromSet y₀).stack))
            (R₀ ×ˢ (Finset.univ : Finset (Fin 2))) :=
          (disjoint_product_univ hdisj_root).mono_left
            ((layerOfParents_subset _ _).trans (Finset.product_subset_product_left hstk_pos_sub))
        rw [colAt_union_disjoint_left hdisj_r hz, colAt_union_disjoint_left hdisj_lp hz]
      · have hpars := stackParents_layerOfParents (rootStateFromSet y₀).stack hinv0.stack_nodup
          (stackParents η_root (rootStateFromSet y₀).stack) (by simp [stackParents])
        have hmap_eq :
            stackParents (η_root ∪ η_rem) (rootStateFromSet y₀).stack =
              stackParents (layerOfParents (rootStateFromSet y₀).stack
                (stackParents η_root (rootStateFromSet y₀).stack) ∪ η_rem)
                (rootStateFromSet y₀).stack := by
          have hstk_pos_sub : ((rootStateFromSet y₀).stack.map Entry.pos).toFinset ⊆ rootDirsSet := by
            rw [rootStateFromSet_pos_toFinset hy₀]
            exact Finset.mem_powerset.mp hy₀
          have hdisj_ηrem : Disjoint η_rem
              (((rootStateFromSet y₀).stack.map Entry.pos).toFinset ×ˢ (Finset.univ : Finset (Fin 2))) :=
            (disjoint_product_univ hdisj_root).symm.mono hη_rem'
              (Finset.product_subset_product_left hstk_pos_sub)
          have h1 :
              stackParents (η_root ∪ η_rem) (rootStateFromSet y₀).stack =
                stackParents η_root (rootStateFromSet y₀).stack := by
            refine List.map_congr_left fun x hx => ?_
            simp only [entryParent, colAt_union_disjoint hdisj_ηrem (List.mem_toFinset.mpr (List.mem_map_of_mem hx))]
          have h2 :
              stackParents (layerOfParents (rootStateFromSet y₀).stack
                  (stackParents η_root (rootStateFromSet y₀).stack) ∪ η_rem)
                  (rootStateFromSet y₀).stack =
                stackParents η_root (rootStateFromSet y₀).stack := by
            conv_rhs => rw [← hpars]
            refine List.map_congr_left fun x hx => ?_
            simp only [entryParent, colAt_union_disjoint hdisj_ηrem (List.mem_toFinset.mpr (List.mem_map_of_mem hx))]
          exact h1.trans h2.symm
        exact list_forall_mem_of_map_eq (rootStateFromSet y₀).stack _ _ hmap_eq
    have hdist :
        ∑ η_rem ∈ (R₀ ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
          (rootTable (ξ ∩ rootDirsSet) y₀ / prodMass (1 - (q₀Rat : ℝ) ^ 2) rootDirsSet y₀) *
            (prodMass (1 - (q₀Rat : ℝ)) (rootDirsSet ×ˢ Finset.univ) η_root *
              rootHiddenStep y₀ η_root) *
            (prodMass (1 - (q₀Rat : ℝ)) (R₀ ×ˢ Finset.univ) η_rem *
              coupledWeight (dfsBuild n (rootStateFromSet y₀) []) R₀ (ξ \ rootDirsSet) (η_root ∪ η_rem)) =
        (rootTable (ξ ∩ rootDirsSet) y₀ / prodMass (1 - (q₀Rat : ℝ) ^ 2) rootDirsSet y₀) *
          (prodMass (1 - (q₀Rat : ℝ)) (rootDirsSet ×ˢ Finset.univ) η_root * rootHiddenStep y₀ η_root) *
          G n n (rootStateFromSet y₀) [] (ξ \ rootDirsSet)
            (stackParents η_root (rootStateFromSet y₀).stack) := by
      rw [← hG_match, Finset.mul_sum]
    rw [hdist]
    ring
  rw [hswap]
  have hpeel_root :
      ∑ y₀ ∈ rootDirsSet.powerset,
        (rootTable (ξ ∩ rootDirsSet) y₀ / prodMass (1 - (q₀Rat : ℝ) ^ 2) rootDirsSet y₀) *
          ∑ η_root ∈ (rootDirsSet ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
            prodMass (1 - (q₀Rat : ℝ)) (rootDirsSet ×ˢ Finset.univ) η_root *
              rootHiddenStep y₀ η_root *
              G n n (rootStateFromSet y₀) [] (ξ \ rootDirsSet)
                (stackParents η_root (rootStateFromSet y₀).stack) =
        ∑ y₀ ∈ rootDirsSet.powerset,
          rootTable (ξ ∩ rootDirsSet) y₀ * prodMass (q₀Rat : ℝ) R₀ (ξ \ rootDirsSet) := by
    refine Finset.sum_congr rfl fun y₀ hy₀ => ?_
    have hy₀_sub : y₀ ⊆ rootDirsSet := Finset.mem_powerset.mp hy₀
    have hstk_pos := rootStateFromSet_pos_toFinset hy₀
    have hinv0 := dfsInv_root n y₀
    have hdisj_off : Disjoint (rootDirsSet \ y₀) ((rootStateFromSet y₀).stack.map Entry.pos).toFinset := by
      rw [hstk_pos]; exact disjoint_sdiff_self_left
    have hunion_off : (rootDirsSet \ y₀) ∪ ((rootStateFromSet y₀).stack.map Entry.pos).toFinset =
        rootDirsSet := by
      rw [hstk_pos, Finset.sdiff_union_of_subset hy₀_sub]
    have hdisj_op : Disjoint ((rootDirsSet \ y₀) ×ˢ (Finset.univ : Finset (Fin 2)))
        (((rootStateFromSet y₀).stack.map Entry.pos).toFinset ×ˢ (Finset.univ : Finset (Fin 2))) :=
      disjoint_product_univ hdisj_off
    have hroot_sum :
        ∑ η_root ∈ (rootDirsSet ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
          prodMass (1 - (q₀Rat : ℝ)) (rootDirsSet ×ˢ Finset.univ) η_root *
            rootHiddenStep y₀ η_root *
            G n n (rootStateFromSet y₀) [] (ξ \ rootDirsSet)
              (stackParents η_root (rootStateFromSet y₀).stack) =
        prodMass (1 - (q₀Rat : ℝ) ^ 2) rootDirsSet y₀ *
          expectRoot (rootStateFromSet y₀).stack.length
            (G n n (rootStateFromSet y₀) [] (ξ \ rootDirsSet)) := by
      have hunion_root_prod : rootDirsSet ×ˢ (Finset.univ : Finset (Fin 2)) =
          ((rootDirsSet \ y₀) ×ˢ (Finset.univ : Finset (Fin 2))) ∪
            (((rootStateFromSet y₀).stack.map Entry.pos).toFinset ×ˢ (Finset.univ : Finset (Fin 2))) := by
        conv_lhs => rw [← hunion_off, Finset.union_product]
      rw [hunion_root_prod, sum_powerset_union hdisj_op]
      have hfactor :
          ∑ η_off ∈ ((rootDirsSet \ y₀) ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
            ∑ η_on ∈ (((rootStateFromSet y₀).stack.map Entry.pos).toFinset ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
              prodMass (1 - (q₀Rat : ℝ))
                (((rootDirsSet \ y₀) ×ˢ Finset.univ) ∪
                  (((rootStateFromSet y₀).stack.map Entry.pos).toFinset ×ˢ Finset.univ))
                (η_off ∪ η_on) *
                rootHiddenStep y₀ (η_off ∪ η_on) *
                G n n (rootStateFromSet y₀) [] (ξ \ rootDirsSet)
                  (stackParents (η_off ∪ η_on) (rootStateFromSet y₀).stack) =
          (∑ η_off ∈ ((rootDirsSet \ y₀) ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
            (∏ z ∈ rootDirsSet \ y₀, (columnMass q₀Rat (colAt η_off z) : ℝ)) *
              (if ∀ z ∈ rootDirsSet \ y₀, colAt η_off z = (false, false) then 1 else 0)) *
          ∑ η_on ∈ (((rootStateFromSet y₀).stack.map Entry.pos).toFinset ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
            (∏ z ∈ ((rootStateFromSet y₀).stack.map Entry.pos).toFinset, (columnMass q₀Rat (colAt η_on z) : ℝ)) *
              (if ∀ z ∈ ((rootStateFromSet y₀).stack.map Entry.pos).toFinset, colAt η_on z ≠ (false, false) then 1 else 0) *
              G n n (rootStateFromSet y₀) [] (ξ \ rootDirsSet)
                (stackParents η_on (rootStateFromSet y₀).stack) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun η_off hη_off => ?_
        have hη_off' := Finset.mem_powerset.mp hη_off
        have hdisj_off' : Disjoint η_off
            (((rootStateFromSet y₀).stack.map Entry.pos).toFinset ×ˢ (Finset.univ : Finset (Fin 2))) :=
          hdisj_op.mono_left hη_off'
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun η_on hη_on => ?_
        have hη_on' := Finset.mem_powerset.mp hη_on
        have hdisj_on' : Disjoint η_on ((rootDirsSet \ y₀) ×ˢ (Finset.univ : Finset (Fin 2))) :=
          hdisj_op.symm.mono_left hη_on'
        have hpm := prodMass_layer_union hdisj_off hη_off' hη_on'
        rw [Finset.union_product] at hpm
        rw [hpm, prodMass_layer_eq, prodMass_layer_eq]
        have hpars_on :
            stackParents (η_off ∪ η_on) (rootStateFromSet y₀).stack =
              stackParents η_on (rootStateFromSet y₀).stack := by
          refine List.map_congr_left fun x hx => ?_
          simp only [entryParent, colAt_union_disjoint_left hdisj_off' (List.mem_toFinset.mpr (List.mem_map_of_mem hx))]
        have hhid_split :
            rootHiddenStep y₀ (η_off ∪ η_on) =
              (if ∀ z ∈ rootDirsSet \ y₀, colAt η_off z = (false, false) then 1 else 0) *
                (if ∀ z ∈ ((rootStateFromSet y₀).stack.map Entry.pos).toFinset, colAt η_on z ≠ (false, false) then 1 else 0) := by
          unfold rootHiddenStep
          have hiff :
              y₀ = {z ∈ rootDirsSet | colAt (η_off ∪ η_on) z ≠ (false, false)} ↔
                (∀ z ∈ rootDirsSet \ y₀, colAt η_off z = (false, false)) ∧
                  ∀ z ∈ ((rootStateFromSet y₀).stack.map Entry.pos).toFinset, colAt η_on z ≠ (false, false) := by
            rw [eq_comm, hstk_pos]
            constructor
            · intro heq
              refine ⟨fun z hz => ?_, fun z hz => ?_⟩
              · by_contra hne
                have hm : z ∈ {z ∈ rootDirsSet | colAt (η_off ∪ η_on) z ≠ (false, false)} := by
                  simp only [Finset.mem_filter]
                  refine ⟨(Finset.mem_sdiff.mp hz).1, ?_⟩
                  rwa [colAt_union_disjoint hdisj_on' hz]
                rw [heq] at hm
                exact (Finset.mem_sdiff.mp hz).2 hm
              · have hm : z ∈ {z ∈ rootDirsSet | colAt (η_off ∪ η_on) z ≠ (false, false)} := by
                  rw [heq]; exact hz
                simp only [Finset.mem_filter] at hm
                have hdz : Disjoint η_off (y₀ ×ˢ (Finset.univ : Finset (Fin 2))) := hstk_pos ▸ hdisj_off'
                rw [colAt_union_disjoint_left hdz hz] at hm
                exact hm.2
            · rintro ⟨hoff, hon⟩
              ext z
              simp only [Finset.mem_filter]
              constructor
              · rintro ⟨hzr, hcol⟩
                by_contra hz_not
                have hzs : z ∈ rootDirsSet \ y₀ := Finset.mem_sdiff.mpr ⟨hzr, hz_not⟩
                rw [colAt_union_disjoint hdisj_on' hzs] at hcol
                exact hcol (hoff z hzs)
              · intro hz
                refine ⟨hy₀_sub hz, ?_⟩
                have hdz : Disjoint η_off (y₀ ×ˢ (Finset.univ : Finset (Fin 2))) := hstk_pos ▸ hdisj_off'
                rw [colAt_union_disjoint_left hdz hz]
                exact hon z hz
          by_cases hcond : y₀ = {z ∈ rootDirsSet | colAt (η_off ∪ η_on) z ≠ (false, false)}
          · have hr := hiff.mp hcond
            conv_lhs => rw [← hcond]
            simp only [eq_true hr.1, eq_true hr.2, ↓reduceIte, mul_one]
          · have hr : ¬ ((∀ z ∈ rootDirsSet \ y₀, colAt η_off z = (false, false)) ∧
                ∀ z ∈ ((rootStateFromSet y₀).stack.map Entry.pos).toFinset, colAt η_on z ≠ (false, false)) := by
              rw [← hiff]; exact hcond
            by_cases h1 : ∀ z ∈ rootDirsSet \ y₀, colAt η_off z = (false, false)
            · have h2 : ¬ ∀ z ∈ ((rootStateFromSet y₀).stack.map Entry.pos).toFinset, colAt η_on z ≠ (false, false) :=
                fun h => hr ⟨h1, h⟩
              simp only [eq_false hcond, eq_true h1, eq_false h2, ↓reduceIte, mul_zero]
            · simp only [eq_false hcond, eq_false h1, ↓reduceIte, zero_mul]
        rw [hpars_on, hhid_split]
        ring
      simp only [stackParents] at hfactor ⊢
      rw [hfactor, sum_root_off, sum_root_on _ hinv0.stack_nodup]
      have hcard : (rootStateFromSet y₀).stack.length = y₀.card := by
        conv_rhs => rw [← hstk_pos]
        rw [List.toFinset_card_of_nodup hinv0.stack_nodup, List.length_map]
      rw [hcard, ← mul_assoc, prodMass_one_sub_q₀_sq_eq rootDirsSet y₀ hy₀_sub, ← hcard]
    have hR0 : R₀ = boxR n \ (rootStateFromSet y₀).assigned := by
      apply Finset.ext
      intro z
      simp only [R₀, rootStateFromSet, Exploration.rootState, Finset.mem_sdiff, Finset.mem_insert]
      have hmap : (List.map (fun x => (0, 0) + x) allDirs).toFinset = rootDirsSet := by decide
      rw [hmap]
      constructor
      · rintro ⟨hzB, hzR⟩
        refine ⟨hzB, ?_⟩
        rintro (h0 | hmem)
        · exact not_origin_mem_boxR n (h0 ▸ hzB)
        · exact hzR hmem
      · rintro ⟨hzB, hzI⟩
        exact ⟨hzB, fun hm => hzI (Or.inr hm)⟩
    have hξ0 : ξ \ rootDirsSet ∈ (boxR n \ (rootStateFromSet y₀).assigned).powerset := by
      rw [← hR0, Finset.mem_powerset]
      exact Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hξ) (Finset.Subset.refl _)
    have hev := evalStack_G_eq n n 0 (rootStateFromSet y₀) [] hinv0 (by simp) (ξ \ rootDirsSet) hξ0
    simp only [evalStack, kRootOf, spineLift.eq_1, sumPrior_const (hv := zero_le_one), one_mul, ← hR0] at hev
    rw [hroot_sum, hev]
    have hpos_pm := prodMass_one_sub_q₀_sq_pos rootDirsSet y₀
    field_simp [ne_of_gt hpos_pm]
  rw [hpeel_root, ← Finset.sum_mul]
  have hrow := rootTable_row_sum (Finset.mem_powerset.mpr (Finset.inter_subset_right : ξ ∩ rootDirsSet ⊆ rootDirsSet))
  rw [hrow, ← prodMass_split (q₀Rat : ℝ) hroot_sub ξ]

end MainTheorem

end

end SquareSite.Comparison.DFS
