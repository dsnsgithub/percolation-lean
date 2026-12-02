module

public import SquareSite.Lower.QueueStep
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! ### Finite-volume BFS/queue two-layer coupling (Lemma 2)

Constructs the `k`-step coupled queue exploration `atomDist k` and public exploration `pubDist k`
starting from the two-open root `(0, 0)`, proves by induction on `k ≤ n` that:
1. Every positive-weight atom satisfies `ValidAtom n k` (including Lemma 1 and physical
   reachability in `layerAdjacent`).
2. Extending `η` independently on unrevealed layer columns gives the exact Bernoulli(`p₀`)
   product law on `layerBoxR n`.
3. Averaging over `η` gives the exact public process `pubDist k` paired with independent
   `marksDist` on the queue.
4. Extending `successes` independently on unassigned sites gives the exact Bernoulli(`q₀`)
   product law on `boxR n`.

Packages `atomDist n` into `jointWeight n ξ η` with exact marginals and a deterministic
cluster-size transfer certificate. -/

@[expose] public section

open scoped BigOperators

namespace SquareSite.Comparison.TwoType

private theorem expect_const {α : Type*} (d : Dist α) (c : ℝ) :
    expect d (fun _ ↦ c) = expect d (fun _ ↦ 1) * c := by
  simpa using expect_mul_const d (fun _ ↦ 1) c

private theorem expect_zero {α : Type*} (d : Dist α) : expect d (fun _ ↦ 0) = 0 := by
  rw [expect_const, mul_zero]

private theorem expect_swap {α β : Type*} (d1 : Dist α) (d2 : Dist β) (h : α → β → ℝ) :
    expect d1 (fun a ↦ expect d2 (fun b ↦ h a b)) =
    expect d2 (fun b ↦ expect d1 (fun a ↦ h a b)) := by
  induction d1 with
  | nil => simp only [expect_nil, expect_zero]
  | cons z zs ih1 =>
    simp only [expect_cons, ih1]
    clear ih1
    induction d2 with
    | nil => simp [expect]
    | cons u us ih2 => simp only [expect_cons, ← ih2]; ring

/-! #### Layer-marginal and comparison-marginal lemmas for `stepBatch` and `pubStepBatch` -/

private theorem expect_stepMaj_layerMarginal (n : ℕ) (typ : SlotType) (dir : Bool) (m : Mark)
    {A : Finset Site} {majs : List Site} (_hA : A ⊆ boxR n) (hnodup : majs.Nodup)
    (hlen : majs.length ≤ 2) (hbox : ∀ y ∈ majs, y ∈ boxR n) (hfresh : ∀ y ∈ majs, y ∉ A)
    {η_a η : Finset LayerSite} (hη_a : η_a ⊆ A ×ˢ Finset.univ) :
    expect (stepMaj typ dir m majs) (fun p ↦
      if η_a ∪ p.1 = η ∩ ((A ∪ majs.toFinset) ×ˢ Finset.univ) then
        History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((A ∪ majs.toFinset) ×ˢ Finset.univ))
          (η \ ((A ∪ majs.toFinset) ×ˢ Finset.univ))
      else 0) =
    if η_a = η ∩ (A ×ˢ Finset.univ) then
      History.prodMass (p₀Rat : ℝ) (layerBoxR n \ (A ×ˢ Finset.univ))
        (η \ (A ×ˢ Finset.univ))
    else 0 := by
  match majs with
  | [] =>
    simp [stepMaj]
  | [y1] =>
    have hy1_box : y1 ∈ boxR n := hbox y1 (by simp)
    have hy1_fresh : y1 ∉ A := hfresh y1 (by simp)
    have hA1 : A ∪ ([y1] : List Site).toFinset = insert y1 A := by ext z; simp
    rw [hA1]
    simp only [stepMaj, expect_bindDist, expect_mapDist]
    have hinner : ∀ p1 : Finset LayerSite × (Bool × Bool),
        expect (singleOutDist y1 dir .F (maj1Kernel typ) (colMark dir (favorableMaj m) p1.2.1 p1.2.2))
          (fun _ ↦ if η_a ∪ p1.1 = η ∩ ((insert y1 A) ×ˢ Finset.univ) then
            History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((insert y1 A) ×ˢ Finset.univ))
              (η \ ((insert y1 A) ×ˢ Finset.univ)) else 0) =
        if η_a ∪ p1.1 = η ∩ ((insert y1 A) ×ˢ Finset.univ) then
          History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((insert y1 A) ×ˢ Finset.univ))
            (η \ ((insert y1 A) ×ˢ Finset.univ)) else 0 := by
      intro p1
      have h1 := expect_singleOutDist_one y1 dir .F (maj1Kernel typ)
        (colMark dir (favorableMaj m) p1.2.1 p1.2.2) (maj1Kernel_row_sum typ _)
      have h2 := expect_mul_const (singleOutDist y1 dir .F (maj1Kernel typ)
        (colMark dir (favorableMaj m) p1.2.1 p1.2.2)) (fun _ ↦ 1)
        (if η_a ∪ p1.1 = η ∩ ((insert y1 A) ×ˢ Finset.univ) then
          History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((insert y1 A) ×ˢ Finset.univ))
            (η \ ((insert y1 A) ×ˢ Finset.univ)) else 0)
      simpa [h1] using h2
    simp_rw [hinner]
    exact expect_exposeCol_layerMarginal n hy1_box hy1_fresh hη_a
  | [y1, y2] =>
    have hy1_box : y1 ∈ boxR n := hbox y1 (by simp)
    have hy2_box : y2 ∈ boxR n := hbox y2 (by simp)
    have hy1_fresh : y1 ∉ A := hfresh y1 (by simp)
    have hy2_fresh : y2 ∉ A := hfresh y2 (by simp)
    have hy12 : y1 ≠ y2 := by simp at hnodup; exact hnodup
    have hy2_fresh1 : y2 ∉ insert y1 A := by simp [hy2_fresh, hy12.symm]
    have hA2 : A ∪ ([y1, y2] : List Site).toFinset = insert y2 (insert y1 A) := by
      ext z; simp; tauto
    rw [hA2]
    simp only [stepMaj, expect_bindDist, expect_mapDist]
    have hinner : ∀ p1 p2 : Finset LayerSite × (Bool × Bool),
        expect (pairOutDist y1 y2 dir
          (colMark dir (favorableMaj m) p1.2.1 p1.2.2)
          (colMark dir (favorableMaj m) p2.2.1 p2.2.2))
          (fun _ ↦ if η_a ∪ (p1.1 ∪ p2.1) = η ∩ ((insert y2 (insert y1 A)) ×ˢ Finset.univ) then
            History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((insert y2 (insert y1 A)) ×ˢ Finset.univ))
              (η \ ((insert y2 (insert y1 A)) ×ˢ Finset.univ)) else 0) =
        if (η_a ∪ p1.1) ∪ p2.1 = η ∩ ((insert y2 (insert y1 A)) ×ˢ Finset.univ) then
          History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((insert y2 (insert y1 A)) ×ˢ Finset.univ))
            (η \ ((insert y2 (insert y1 A)) ×ˢ Finset.univ)) else 0 := by
      intro p1 p2
      have h1 := expect_pairOutDist_one y1 y2 dir
        (colMark dir (favorableMaj m) p1.2.1 p1.2.2)
        (colMark dir (favorableMaj m) p2.2.1 p2.2.2)
      have h2 := expect_mul_const (pairOutDist y1 y2 dir
        (colMark dir (favorableMaj m) p1.2.1 p1.2.2)
        (colMark dir (favorableMaj m) p2.2.1 p2.2.2)) (fun _ ↦ 1)
        (if η_a ∪ (p1.1 ∪ p2.1) = η ∩ ((insert y2 (insert y1 A)) ×ˢ Finset.univ) then
          History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((insert y2 (insert y1 A)) ×ˢ Finset.univ))
            (η \ ((insert y2 (insert y1 A)) ×ˢ Finset.univ)) else 0)
      simpa [h1, Finset.union_assoc] using h2
    simp_rw [hinner]
    have hstep2 : ∀ x ∈ exposeCol y1, x.2 ≠ 0 →
        expect (exposeCol y2) (fun p2 ↦
          if (η_a ∪ x.1.1) ∪ p2.1 = η ∩ ((insert y2 (insert y1 A)) ×ˢ Finset.univ) then
            History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((insert y2 (insert y1 A)) ×ˢ Finset.univ))
              (η \ ((insert y2 (insert y1 A)) ×ˢ Finset.univ)) else 0) =
        if η_a ∪ x.1.1 = η ∩ ((insert y1 A) ×ˢ Finset.univ) then
          History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((insert y1 A) ×ˢ Finset.univ))
            (η \ ((insert y1 A) ×ˢ Finset.univ)) else 0 := by
      intro x hx _
      have hx_sub : x.1.1 ⊆ ({y1} : Finset Site) ×ˢ Finset.univ := by
        simp only [exposeCol, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> exact colLayerSet_sub y1 _ _
      have hsub1 : η_a ∪ x.1.1 ⊆ (insert y1 A) ×ˢ Finset.univ := by
        intro v hv
        rcases Finset.mem_union.mp hv with hv1 | hv2
        · have h1 := (Finset.mem_product.mp (hη_a hv1)).1
          exact Finset.mem_product.mpr ⟨Finset.mem_insert_of_mem h1, Finset.mem_univ _⟩
        · have h2 := Finset.mem_singleton.mp (Finset.mem_product.mp (hx_sub hv2)).1
          exact Finset.mem_product.mpr ⟨Finset.mem_insert.mpr (Or.inl h2), Finset.mem_univ _⟩
      exact expect_exposeCol_layerMarginal n hy2_box hy2_fresh1 hsub1
    trans expect (exposeCol y1) (fun p1 ↦
      if η_a ∪ p1.1 = η ∩ ((insert y1 A) ×ˢ Finset.univ) then
        History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((insert y1 A) ×ˢ Finset.univ))
          (η \ ((insert y1 A) ×ˢ Finset.univ)) else 0)
    · exact expect_congr hstep2
    · exact expect_exposeCol_layerMarginal n hy1_box hy1_fresh hη_a
  | _ :: _ :: _ :: _ => simp at hlen

private theorem expect_stepMin_layerMarginal (n : ℕ) (typ : SlotType) (dir : Bool) (m : Mark)
    {A : Finset Site} {mins : List Site}
    (hlen : mins.length ≤ 1) (hbox : ∀ y ∈ mins, y ∈ boxR n) (hfresh : ∀ y ∈ mins, y ∉ A)
    {η_a η : Finset LayerSite} (hη_a : η_a ⊆ A ×ˢ Finset.univ) :
    expect (stepMin typ dir m mins) (fun p ↦
      if η_a ∪ p.1 = η ∩ ((A ∪ mins.toFinset) ×ˢ Finset.univ) then
        History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((A ∪ mins.toFinset) ×ˢ Finset.univ))
          (η \ ((A ∪ mins.toFinset) ×ˢ Finset.univ))
      else 0) =
    if η_a = η ∩ (A ×ˢ Finset.univ) then
      History.prodMass (p₀Rat : ℝ) (layerBoxR n \ (A ×ˢ Finset.univ))
        (η \ (A ×ˢ Finset.univ))
    else 0 := by
  match mins with
  | [] => simp [stepMin]
  | [ym] =>
    have hym_box : ym ∈ boxR n := hbox ym (by simp)
    have hym_fresh : ym ∉ A := hfresh ym (by simp)
    have hAm : A ∪ ([ym] : List Site).toFinset = insert ym A := by ext z; simp
    rw [hAm]
    simp only [stepMin, expect_bindDist, expect_mapDist]
    have hinner : ∀ pm : Finset LayerSite × (Bool × Bool),
        expect (singleOutDist ym (!dir) .L (minKernel typ m.isW)
          (colMark (!dir) (favorableMin m) pm.2.1 pm.2.2))
          (fun _ ↦ if η_a ∪ pm.1 = η ∩ ((insert ym A) ×ˢ Finset.univ) then
            History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((insert ym A) ×ˢ Finset.univ))
              (η \ ((insert ym A) ×ˢ Finset.univ)) else 0) =
        if η_a ∪ pm.1 = η ∩ ((insert ym A) ×ˢ Finset.univ) then
          History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((insert ym A) ×ˢ Finset.univ))
            (η \ ((insert ym A) ×ˢ Finset.univ)) else 0 := by
      intro pm
      have h1 := expect_singleOutDist_one ym (!dir) .L (minKernel typ m.isW)
        (colMark (!dir) (favorableMin m) pm.2.1 pm.2.2) (minKernel_row_sum typ m.isW _)
      have h2 := expect_mul_const (singleOutDist ym (!dir) .L (minKernel typ m.isW)
        (colMark (!dir) (favorableMin m) pm.2.1 pm.2.2)) (fun _ ↦ 1)
        (if η_a ∪ pm.1 = η ∩ ((insert ym A) ×ˢ Finset.univ) then
          History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((insert ym A) ×ˢ Finset.univ))
            (η \ ((insert ym A) ×ˢ Finset.univ)) else 0)
      simpa [h1] using h2
    simp_rw [hinner]
    exact expect_exposeCol_layerMarginal n hym_box hym_fresh hη_a
  | _ :: _ :: _ => simp at hlen

private theorem stepMaj_η_sub (typ : SlotType) (dir : Bool) (m : Mark) {majs : List Site}
    (hlen : majs.length ≤ 2) {x} (hx : x ∈ stepMaj typ dir m majs) :
    x.1.1 ⊆ majs.toFinset ×ˢ Finset.univ := by
  match majs with
  | [] => simp [stepMaj] at hx; subst hx; simp
  | [y1] =>
    simp only [stepMaj, mem_bindDist_iff, mem_mapDist_iff] at hx
    rcases hx with ⟨p1, hp1, _, ⟨_, _, rfl⟩, rfl⟩
    simp only [exposeCol, List.mem_cons, List.not_mem_nil, or_false] at hp1
    rcases hp1 with rfl | rfl | rfl | rfl <;> simpa using colLayerSet_sub y1 _ _
  | [y1, y2] =>
    simp only [stepMaj, mem_bindDist_iff, mem_mapDist_iff] at hx
    rcases hx with ⟨p1, hp1, _, ⟨p2, hp2, _, ⟨_, _, rfl⟩, rfl⟩, rfl⟩
    have h1 : p1.1.1 ⊆ ({y1} : Finset Site) ×ˢ Finset.univ := by
      simp only [exposeCol, List.mem_cons, List.not_mem_nil, or_false] at hp1
      rcases hp1 with rfl | rfl | rfl | rfl <;> exact colLayerSet_sub y1 _ _
    have h2 : p2.1.1 ⊆ ({y2} : Finset Site) ×ˢ Finset.univ := by
      simp only [exposeCol, List.mem_cons, List.not_mem_nil, or_false] at hp2
      rcases hp2 with rfl | rfl | rfl | rfl <;> exact colLayerSet_sub y2 _ _
    intro v hv
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · have hv' := Finset.mem_singleton.mp (Finset.mem_product.mp (h1 hv1)).1
      exact Finset.mem_product.mpr ⟨by simp [hv'], Finset.mem_univ _⟩
    · have hv' := Finset.mem_singleton.mp (Finset.mem_product.mp (h2 hv2)).1
      exact Finset.mem_product.mpr ⟨by simp [hv'], Finset.mem_univ _⟩
  | _ :: _ :: _ :: _ => simp at hlen

private theorem expect_stepBatch_layerMarginal (n : ℕ) (typ : SlotType) (dir : Bool) (m : Mark)
    {A : Finset Site} {majs mins : List Site} (_hA : A ⊆ boxR n)
    (hnodup : (majs ++ mins).Nodup) (hmaj : majs.length ≤ 2) (hmin : mins.length ≤ 1)
    (hbox : ∀ y ∈ majs ++ mins, y ∈ boxR n) (hfresh : ∀ y ∈ majs ++ mins, y ∉ A)
    {η_a η : Finset LayerSite} (hη_a : η_a ⊆ A ×ˢ Finset.univ) :
    expect (stepBatch typ dir m majs mins) (fun p ↦
      if η_a ∪ p.1 = η ∩ ((A ∪ (majs ++ mins).toFinset) ×ˢ Finset.univ) then
        History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((A ∪ (majs ++ mins).toFinset) ×ˢ Finset.univ))
          (η \ ((A ∪ (majs ++ mins).toFinset) ×ˢ Finset.univ))
      else 0) =
    if η_a = η ∩ (A ×ˢ Finset.univ) then
      History.prodMass (p₀Rat : ℝ) (layerBoxR n \ (A ×ˢ Finset.univ))
        (η \ (A ×ˢ Finset.univ))
    else 0 := by
  have hU : A ∪ (majs ++ mins).toFinset = (A ∪ majs.toFinset) ∪ mins.toFinset := by
    ext z; simp
  rw [hU]
  simp only [stepBatch, expect_bindDist, expect_mapDist, ← Finset.union_assoc]
  have hnodup_maj : majs.Nodup := (List.nodup_append.mp hnodup).1
  have hdisj : ∀ y ∈ mins, y ∉ majs := fun y hy hmaj' ↦ (List.nodup_append.mp hnodup).2.2 y hmaj' y hy rfl
  have hstep2 : ∀ x ∈ stepMaj typ dir m majs, x.2 ≠ 0 →
      expect (stepMin typ dir m mins) (fun p2 ↦
        if (η_a ∪ x.1.1) ∪ p2.1 = η ∩ (((A ∪ majs.toFinset) ∪ mins.toFinset) ×ˢ Finset.univ) then
          History.prodMass (p₀Rat : ℝ) (layerBoxR n \ (((A ∪ majs.toFinset) ∪ mins.toFinset) ×ˢ Finset.univ))
            (η \ (((A ∪ majs.toFinset) ∪ mins.toFinset) ×ˢ Finset.univ))
        else 0) =
      if η_a ∪ x.1.1 = η ∩ ((A ∪ majs.toFinset) ×ˢ Finset.univ) then
        History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((A ∪ majs.toFinset) ×ˢ Finset.univ))
          (η \ ((A ∪ majs.toFinset) ×ˢ Finset.univ))
      else 0 := by
    intro x hx _
    have hx_sub : η_a ∪ x.1.1 ⊆ (A ∪ majs.toFinset) ×ˢ Finset.univ := by
      intro v hv
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · have := hη_a hv1; simp at this ⊢; exact Or.inl this
      · have := stepMaj_η_sub typ dir m hmaj hx hv2; simp at this ⊢; exact Or.inr this
    exact expect_stepMin_layerMarginal n typ dir m hmin
      (fun y hy ↦ hbox y (List.mem_append_right _ hy))
      (fun y hy ↦ by
        simp only [Finset.mem_union, List.mem_toFinset, not_or]
        exact ⟨hfresh y (List.mem_append_right _ hy), hdisj y hy⟩)
      hx_sub
  trans expect (stepMaj typ dir m majs) (fun p1 ↦
    if η_a ∪ p1.1 = η ∩ ((A ∪ majs.toFinset) ×ˢ Finset.univ) then
      History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((A ∪ majs.toFinset) ×ˢ Finset.univ))
        (η \ ((A ∪ majs.toFinset) ×ˢ Finset.univ)) else 0)
  · exact expect_congr hstep2
  · exact expect_stepMaj_layerMarginal n typ dir m _hA hnodup_maj hmaj
      (fun y hy ↦ hbox y (List.mem_append_left _ hy))
      (fun y hy ↦ hfresh y (List.mem_append_left _ hy)) hη_a

private theorem expect_pubStepMaj_compMarginal (n : ℕ) (dir : Bool)
    {A : Finset Site} {majs : List Site} (hnodup : majs.Nodup) (hlen : majs.length ≤ 2)
    (hbox : ∀ y ∈ majs, y ∈ boxR n) (hfresh : ∀ y ∈ majs, y ∉ A)
    {S ξ : Finset Site} (hS : S ⊆ A) :
    expect (pubStepMaj dir majs) (fun p ↦
      if S ∪ p.1 = ξ ∩ (A ∪ majs.toFinset) then
        History.prodMass (q₀Rat : ℝ) (boxR n \ (A ∪ majs.toFinset)) (ξ \ (A ∪ majs.toFinset))
      else 0) =
    if S = ξ ∩ A then
      History.prodMass (q₀Rat : ℝ) (boxR n \ A) (ξ \ A)
    else 0 := by
  match majs with
  | [] => simp [pubStepMaj]
  | [y1] =>
    have hA1 : A ∪ ([y1] : List Site).toFinset = insert y1 A := by ext z; simp
    rw [hA1]
    simpa [pubStepMaj, exposeBit, expect_cons, expect_nil] using
      expect_exposeBit_compMarginal n (hbox y1 (by simp)) (hfresh y1 (by simp)) hS
  | [y1, y2] =>
    have hy1_box : y1 ∈ boxR n := hbox y1 (by simp)
    have hy2_box : y2 ∈ boxR n := hbox y2 (by simp)
    have hy1_fresh : y1 ∉ A := hfresh y1 (by simp)
    have hy2_fresh : y2 ∉ A := hfresh y2 (by simp)
    have hy12 : y1 ≠ y2 := by simp at hnodup; exact hnodup
    have hy2_fresh1 : y2 ∉ insert y1 A := by simp [hy2_fresh, hy12.symm]
    have hA2 : A ∪ ([y1, y2] : List Site).toFinset = insert y2 (insert y1 A) := by
      ext z; simp; tauto
    rw [hA2]
    have htwo :
        expect (pubStepMaj dir [y1, y2]) (fun p ↦
          if S ∪ p.1 = ξ ∩ insert y2 (insert y1 A) then
            History.prodMass (q₀Rat : ℝ) (boxR n \ insert y2 (insert y1 A))
              (ξ \ insert y2 (insert y1 A))
          else 0) =
        expect (exposeBit y1) fun p1 ↦
          expect (exposeBit y2) fun p2 ↦
            if (S ∪ p1.1) ∪ p2.1 = ξ ∩ insert y2 (insert y1 A) then
              History.prodMass (q₀Rat : ℝ) (boxR n \ insert y2 (insert y1 A))
                (ξ \ insert y2 (insert y1 A))
            else 0 := by
      have hpair : {y1, y2} = ({y1} : Finset Site) ∪ {y2} := by ext z; simp
      simp only [pubStepMaj, exposeBit, expect_cons, expect_nil, add_zero, Finset.union_empty,
        Finset.empty_union, hpair, Finset.union_assoc]
      push_cast
      ring
    rw [htwo]
    have hstep2 : ∀ x ∈ exposeBit y1, x.2 ≠ 0 →
        expect (exposeBit y2) (fun p2 ↦
          if (S ∪ x.1.1) ∪ p2.1 = ξ ∩ insert y2 (insert y1 A) then
            History.prodMass (q₀Rat : ℝ) (boxR n \ insert y2 (insert y1 A))
              (ξ \ insert y2 (insert y1 A))
          else 0) =
        if S ∪ x.1.1 = ξ ∩ insert y1 A then
          History.prodMass (q₀Rat : ℝ) (boxR n \ insert y1 A) (ξ \ insert y1 A)
        else 0 := by
      intro x hx _
      have hx_sub : S ∪ x.1.1 ⊆ insert y1 A := by
        simp only [exposeBit, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Finset.union_subset (hS.trans (Finset.subset_insert _ _)) (Finset.empty_subset _)
        · exact Finset.union_subset (hS.trans (Finset.subset_insert _ _)) (by simp)
      exact expect_exposeBit_compMarginal n hy2_box hy2_fresh1 hx_sub
    trans expect (exposeBit y1) (fun p1 ↦
      if S ∪ p1.1 = ξ ∩ insert y1 A then
        History.prodMass (q₀Rat : ℝ) (boxR n \ insert y1 A) (ξ \ insert y1 A)
      else 0)
    · exact expect_congr hstep2
    · exact expect_exposeBit_compMarginal n hy1_box hy1_fresh hS
  | _ :: _ :: _ :: _ => simp at hlen

private theorem expect_pubStepMin_compMarginal (n : ℕ) (dir : Bool)
    {A : Finset Site} {mins : List Site} (hlen : mins.length ≤ 1)
    (hbox : ∀ y ∈ mins, y ∈ boxR n) (hfresh : ∀ y ∈ mins, y ∉ A)
    {S ξ : Finset Site} (hS : S ⊆ A) :
    expect (pubStepMin dir mins) (fun p ↦
      if S ∪ p.1 = ξ ∩ (A ∪ mins.toFinset) then
        History.prodMass (q₀Rat : ℝ) (boxR n \ (A ∪ mins.toFinset)) (ξ \ (A ∪ mins.toFinset))
      else 0) =
    if S = ξ ∩ A then
      History.prodMass (q₀Rat : ℝ) (boxR n \ A) (ξ \ A)
    else 0 := by
  match mins with
  | [] => simp [pubStepMin]
  | [ym] =>
    have hAm : A ∪ ([ym] : List Site).toFinset = insert ym A := by ext z; simp
    rw [hAm]
    simpa [pubStepMin, exposeBit, expect_cons, expect_nil] using
      expect_exposeBit_compMarginal n (hbox ym (by simp)) (hfresh ym (by simp)) hS
  | _ :: _ :: _ => simp at hlen

private theorem pubStepMaj_S_sub (dir : Bool) {majs : List Site} (hlen : majs.length ≤ 2)
    {x} (hx : x ∈ pubStepMaj dir majs) : x.1.1 ⊆ majs.toFinset := by
  match majs with
  | [] => simp [pubStepMaj] at hx; subst hx; simp
  | [y1] =>
    simp only [pubStepMaj, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp
  | [y1, y2] =>
    simp only [pubStepMaj, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [Finset.subset_iff]
  | _ :: _ :: _ :: _ => simp at hlen

private theorem expect_pubStepBatch_compMarginal (n : ℕ) (dir : Bool)
    {A : Finset Site} {majs mins : List Site}
    (hnodup : (majs ++ mins).Nodup) (hmaj : majs.length ≤ 2) (hmin : mins.length ≤ 1)
    (hbox : ∀ y ∈ majs ++ mins, y ∈ boxR n) (hfresh : ∀ y ∈ majs ++ mins, y ∉ A)
    {S ξ : Finset Site} (hS : S ⊆ A) :
    expect (pubStepBatch dir majs mins) (fun p ↦
      if S ∪ p.1 = ξ ∩ (A ∪ (majs ++ mins).toFinset) then
        History.prodMass (q₀Rat : ℝ) (boxR n \ (A ∪ (majs ++ mins).toFinset))
          (ξ \ (A ∪ (majs ++ mins).toFinset))
      else 0) =
    if S = ξ ∩ A then
      History.prodMass (q₀Rat : ℝ) (boxR n \ A) (ξ \ A)
    else 0 := by
  have hU : A ∪ (majs ++ mins).toFinset = (A ∪ majs.toFinset) ∪ mins.toFinset := by
    ext z; simp
  rw [hU]
  simp only [pubStepBatch, expect_bindDist, expect_mapDist, ← Finset.union_assoc]
  have hnodup_maj : majs.Nodup := (List.nodup_append.mp hnodup).1
  have hdisj : ∀ y ∈ mins, y ∉ majs := fun y hy hmaj' ↦ (List.nodup_append.mp hnodup).2.2 y hmaj' y hy rfl
  have hstep2 : ∀ x ∈ pubStepMaj dir majs, x.2 ≠ 0 →
      expect (pubStepMin dir mins) (fun p2 ↦
        if (S ∪ x.1.1) ∪ p2.1 = ξ ∩ ((A ∪ majs.toFinset) ∪ mins.toFinset) then
          History.prodMass (q₀Rat : ℝ) (boxR n \ ((A ∪ majs.toFinset) ∪ mins.toFinset))
            (ξ \ ((A ∪ majs.toFinset) ∪ mins.toFinset))
        else 0) =
      if S ∪ x.1.1 = ξ ∩ (A ∪ majs.toFinset) then
        History.prodMass (q₀Rat : ℝ) (boxR n \ (A ∪ majs.toFinset))
          (ξ \ (A ∪ majs.toFinset))
      else 0 := by
    intro x hx _
    have hx_sub : S ∪ x.1.1 ⊆ A ∪ majs.toFinset :=
      Finset.union_subset (hS.trans Finset.subset_union_left)
        ((pubStepMaj_S_sub dir hmaj hx).trans Finset.subset_union_right)
    exact expect_pubStepMin_compMarginal n dir hmin
      (fun y hy ↦ hbox y (List.mem_append_right _ hy))
      (fun y hy ↦ by
        simp only [Finset.mem_union, List.mem_toFinset, not_or]
        exact ⟨hfresh y (List.mem_append_right _ hy), hdisj y hy⟩)
      hx_sub
  trans expect (pubStepMaj dir majs) (fun p1 ↦
    if S ∪ p1.1 = ξ ∩ (A ∪ majs.toFinset) then
      History.prodMass (q₀Rat : ℝ) (boxR n \ (A ∪ majs.toFinset)) (ξ \ (A ∪ majs.toFinset))
    else 0)
  · exact expect_congr hstep2
  · exact expect_pubStepMaj_compMarginal n dir hnodup_maj hmaj
      (fun y hy ↦ hbox y (List.mem_append_left _ hy))
      (fun y hy ↦ hfresh y (List.mem_append_left _ hy)) hS

/-! #### Root expansion (step 0) -/

/-- Single root-neighbor coupled step for `(y, childDir)`. -/
def rootChildStep (y : Site) (childDir : Bool) :
    Dist (Finset LayerSite × Finset Site × List QItem × List Mark) :=
  bindDist (exposeCol y) fun p ↦
    mapDist (fun x ↦ (p.1, x))
      (singleOutDist y childDir .F rootChildKernel (colMark childDir true p.2.1 p.2.2))

/-- Single root-neighbor public step for `(y, childDir)`. -/
def rootChildPubStep (y : Site) (childDir : Bool) : Dist (Finset Site × List QItem) :=
  [ ((∅, []), (p₀Rat : ℝ)),
    (({y}, [⟨y, childDir, .F⟩]), (q₀Rat : ℝ)) ]

/-- Fold a list of `(site, dir)` root neighbors into a coupled atom distribution. -/
def foldRootAtom : List (Site × Bool) → Dist Atom
  | [] => [(⟨⟨{(0, 0)}, {(0, 0)}, {(0, 0)}, []⟩, ∅, []⟩, 1)]
  | (y, d) :: rest =>
    bindDist (foldRootAtom rest) fun a ↦
      mapDist (fun p ↦
        ⟨⟨insert y a.st.assigned, a.st.successes ∪ p.2.1, a.st.expanded,
          a.st.queue ++ p.2.2.1⟩, a.η ∪ p.1, a.marks ++ p.2.2.2⟩)
        (rootChildStep y d)

/-- Fold a list of `(site, dir)` root neighbors into a public state distribution. -/
def foldRootPub : List (Site × Bool) → Dist PubState
  | [] => [(⟨{(0, 0)}, {(0, 0)}, {(0, 0)}, []⟩, 1)]
  | (y, d) :: rest =>
    bindDist (foldRootPub rest) fun st ↦
      mapDist (fun p ↦
        ⟨insert y st.assigned, st.successes ∪ p.1, st.expanded, st.queue ++ p.2⟩)
        (rootChildPubStep y d)

/-- The four root neighbors with their incoming orientations. -/
def rootNbrs : List (Site × Bool) :=
  [((1, 0), true), ((0, 1), true), ((-1, 0), false), ((0, -1), false)]

/-- Initial coupled distribution after expanding the root `(0, 0)`. -/
def initAtomDist : Dist Atom := foldRootAtom rootNbrs

/-- Initial public distribution after expanding the root `(0, 0)`. -/
def initPubDist : Dist PubState := foldRootPub rootNbrs

private theorem distNonneg_rootChildStep (y : Site) (d : Bool) :
    DistNonneg (rootChildStep y d) :=
  distNonneg_bindDist (distNonneg_exposeCol y) fun _ ↦
    distNonneg_mapDist _ (distNonneg_singleOutDist _ _ _ _ _ (rootChildKernel_nonneg _))

private theorem distNonneg_foldRootAtom : ∀ l, DistNonneg (foldRootAtom l)
  | [] => fun x hx ↦ by simp [foldRootAtom] at hx; subst hx; exact zero_le_one
  | (y, d) :: rest =>
    distNonneg_bindDist (distNonneg_foldRootAtom rest) fun _ ↦
      distNonneg_mapDist _ (distNonneg_rootChildStep y d)

private theorem expect_rootChildStep_pushforward (y : Site) (d : Bool)
    (f : Finset Site → List QItem → List Mark → ℝ) :
    expect (rootChildStep y d) (fun p ↦ f p.2.1 p.2.2.1 p.2.2.2) =
    expect (rootChildPubStep y d) (fun p ↦ expect (marksDist p.2) (fun ms ↦ f p.1 p.2 ms)) := by
  simp only [rootChildStep, expect_bindDist, expect_exposeCol, expect_mapDist, expect_singleOutDist]
  have hpush := fun out ↦ congrArg (Rat.cast (K := ℝ)) (rootChild_pushforward d out)
  push_cast at hpush
  simp only [mul_add, Finset.sum_add_distrib]
  simp_rw [← mul_assoc, ← Finset.sum_mul, hpush]
  simp only [rootChildPubStep, targetLaw, marksDist, expect_bindDist, expect_mapDist, markDist,
    expect_cons, expect_nil, add_zero, one_mul]
  push_cast
  ring

private theorem foldRoot_pushforward (l : List (Site × Bool))
    (f : PubState → List Mark → ℝ) :
    expect (foldRootAtom l) (fun a ↦ f a.st a.marks) =
    expect (foldRootPub l) (fun st ↦ expect (marksDist st.queue) (fun ms ↦ f st ms)) := by
  induction l generalizing f with
  | nil => simp [foldRootAtom, foldRootPub, marksDist, expect]
  | cons yd rest ih =>
    rcases yd with ⟨y, d⟩
    simp only [foldRootAtom, foldRootPub, expect_bindDist, expect_mapDist]
    rw [ih (fun st ms ↦ expect (rootChildStep y d) fun p ↦
      f ⟨insert y st.assigned, st.successes ∪ p.2.1, st.expanded, st.queue ++ p.2.2.1⟩
        (ms ++ p.2.2.2))]
    congr 1; funext st
    have hinner : ∀ ms,
        expect (rootChildStep y d) (fun p ↦
          f ⟨insert y st.assigned, st.successes ∪ p.2.1, st.expanded, st.queue ++ p.2.2.1⟩
            (ms ++ p.2.2.2)) =
        expect (rootChildPubStep y d) (fun p ↦
          expect (marksDist p.2) (fun ms2 ↦
            f ⟨insert y st.assigned, st.successes ∪ p.1, st.expanded, st.queue ++ p.2⟩
              (ms ++ ms2))) := fun ms ↦
      expect_rootChildStep_pushforward y d (fun S q ms2 ↦
        f ⟨insert y st.assigned, st.successes ∪ S, st.expanded, st.queue ++ q⟩ (ms ++ ms2))
    simp_rw [hinner]
    rw [expect_swap]
    congr 1; funext p
    rw [expect_marksDist_append]

private theorem foldRoot_layerMarginal (n : ℕ) (l : List (Site × Bool))
    (hnodup : (l.map Prod.fst).Nodup)
    (hbox : ∀ p ∈ l, p.1 ∈ boxR n) (η : Finset LayerSite) :
    expect (foldRootAtom l) (fun a ↦
      if a.η = η ∩ assignedLayer a.st then
        History.prodMass (p₀Rat : ℝ) (layerBoxR n \ assignedLayer a.st)
          (η \ assignedLayer a.st)
      else 0) =
    History.prodMass (p₀Rat : ℝ) (layerBoxR n) η := by
  have hinv : ∀ l' : List (Site × Bool), (l'.map Prod.fst).Nodup → (∀ p ∈ l', p.1 ∈ boxR n) →
      (∀ x ∈ foldRootAtom l', x.1.st.assigned = insert (0, 0) (l'.map Prod.fst).toFinset ∧
        x.1.η ⊆ assignedLayer x.1.st) ∧
      expect (foldRootAtom l') (fun a ↦
        if a.η = η ∩ assignedLayer a.st then
          History.prodMass (p₀Rat : ℝ) (layerBoxR n \ assignedLayer a.st)
            (η \ assignedLayer a.st)
        else 0) =
      History.prodMass (p₀Rat : ℝ) (layerBoxR n) η := by
    intro l'
    induction l' with
    | nil =>
      intro _ _
      constructor
      · intro x hx; simp [foldRootAtom] at hx; subst hx; simp [assignedLayer, assignedNonRoot]
      · simp [foldRootAtom, assignedLayer, assignedNonRoot, expect]
    | cons yd rest ih =>
      rcases yd with ⟨y, d⟩
      intro hnd hb
      have hnd' : (rest.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
      have hy_fresh_rest : y ∉ rest.map Prod.fst := (List.nodup_cons.mp hnd).1
      have hy_box : y ∈ boxR n := hb (y, d) (List.mem_cons_self ..)
      have hy_ne0 : y ≠ (0, 0) := fun h ↦ not_origin_mem_boxR n (h ▸ hy_box)
      have hih := ih hnd' (fun p hp ↦ hb p (List.mem_cons_of_mem _ hp))
      constructor
      · intro x hx
        simp only [foldRootAtom, mem_bindDist_iff, mem_mapDist_iff] at hx
        rcases hx with ⟨a, ha, _, ⟨p, hp, rfl⟩, rfl⟩
        have ha_inv := hih.1 a ha
        constructor
        · simp [ha_inv.1, Finset.insert_comm]
        · intro v hv
          rcases Finset.mem_union.mp hv with hv1 | hv2
          · have := ha_inv.2 hv1
            simp only [assignedLayer, assignedNonRoot, Finset.mem_product, Finset.mem_sdiff,
              Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, and_true] at this ⊢
            exact ⟨Or.inr this.1, this.2⟩
          · simp only [rootChildStep, mem_bindDist_iff, mem_mapDist_iff] at hp
            rcases hp with ⟨q, hq, _, ⟨_, _, rfl⟩, rfl⟩
            have hq_sub : q.1.1 ⊆ ({y} : Finset Site) ×ˢ Finset.univ := by
              simp only [exposeCol, List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with rfl | rfl | rfl | rfl <;> exact colLayerSet_sub y _ _
            have := hq_sub hv2
            simp only [assignedLayer, assignedNonRoot, Finset.mem_product, Finset.mem_sdiff,
              Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, and_true] at this ⊢
            exact ⟨Or.inl this, this ▸ hy_ne0⟩
      · simp only [foldRootAtom, expect_bindDist, expect_mapDist]
        have hstep : ∀ x ∈ foldRootAtom rest, x.2 ≠ 0 →
            expect (rootChildStep y d) (fun p ↦
              if x.1.η ∪ p.1 = η ∩ assignedLayer ⟨insert y x.1.st.assigned, x.1.st.successes ∪ p.2.1,
                  x.1.st.expanded, x.1.st.queue ++ p.2.2.1⟩ then
                History.prodMass (p₀Rat : ℝ)
                  (layerBoxR n \ assignedLayer ⟨insert y x.1.st.assigned, x.1.st.successes ∪ p.2.1,
                    x.1.st.expanded, x.1.st.queue ++ p.2.2.1⟩)
                  (η \ assignedLayer ⟨insert y x.1.st.assigned, x.1.st.successes ∪ p.2.1,
                    x.1.st.expanded, x.1.st.queue ++ p.2.2.1⟩)
              else 0) =
            if x.1.η = η ∩ assignedLayer x.1.st then
              History.prodMass (p₀Rat : ℝ) (layerBoxR n \ assignedLayer x.1.st)
                (η \ assignedLayer x.1.st)
            else 0 := by
          intro x hx _
          have hx_inv := hih.1 x hx
          have hA_eq : assignedNonRoot ⟨insert y x.1.st.assigned, x.1.st.successes,
              x.1.st.expanded, x.1.st.queue⟩ = insert y (assignedNonRoot x.1.st) := by
            ext z; simp only [assignedNonRoot, Finset.mem_sdiff, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | h1, h2⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨h1, h2⟩
            · rintro (rfl | ⟨h1, h2⟩)
              · exact ⟨Or.inl rfl, hy_ne0⟩
              · exact ⟨Or.inr h1, h2⟩
          have hy_not_A : y ∉ assignedNonRoot x.1.st := by
            simp only [assignedNonRoot, hx_inv.1, Finset.mem_sdiff, Finset.mem_insert,
              List.mem_toFinset, Finset.mem_singleton, not_and]
            intro h1; rcases h1 with rfl | h1
            · exact absurd rfl hy_ne0
            · exact absurd h1 hy_fresh_rest
          simp only [rootChildStep, expect_bindDist, expect_mapDist]
          have h1 : ∀ p1 : Finset LayerSite × (Bool × Bool),
              expect (singleOutDist y d .F rootChildKernel (colMark d true p1.2.1 p1.2.2))
                (fun _ ↦ if x.1.η ∪ p1.1 = η ∩ ((insert y (assignedNonRoot x.1.st)) ×ˢ Finset.univ) then
                  History.prodMass (p₀Rat : ℝ)
                    (layerBoxR n \ ((insert y (assignedNonRoot x.1.st)) ×ˢ Finset.univ))
                    (η \ ((insert y (assignedNonRoot x.1.st)) ×ˢ Finset.univ)) else 0) =
              if x.1.η ∪ p1.1 = η ∩ ((insert y (assignedNonRoot x.1.st)) ×ˢ Finset.univ) then
                History.prodMass (p₀Rat : ℝ)
                  (layerBoxR n \ ((insert y (assignedNonRoot x.1.st)) ×ˢ Finset.univ))
                  (η \ ((insert y (assignedNonRoot x.1.st)) ×ˢ Finset.univ)) else 0 := by
            intro p1
            have hr := expect_singleOutDist_one y d .F rootChildKernel
              (colMark d true p1.2.1 p1.2.2) (rootChildKernel_row_sum _)
            rw [expect_const, hr, one_mul]
          have hAL : ∀ S q, assignedLayer ⟨insert y x.1.st.assigned, S, x.1.st.expanded, q⟩ =
              (insert y (assignedNonRoot x.1.st)) ×ˢ Finset.univ := fun S q ↦ by
            simp only [assignedLayer]; congr 1
          simp_rw [hAL, h1]
          exact expect_exposeCol_layerMarginal n hy_box hy_not_A hx_inv.2
        trans expect (foldRootAtom rest) (fun a ↦
          if a.η = η ∩ assignedLayer a.st then
            History.prodMass (p₀Rat : ℝ) (layerBoxR n \ assignedLayer a.st) (η \ assignedLayer a.st)
          else 0)
        · exact expect_congr hstep
        · exact hih.2
  exact (hinv l hnodup hbox).2

private theorem foldRoot_compMarginal (n : ℕ) (l : List (Site × Bool))
    (hnodup : (l.map Prod.fst).Nodup)
    (hbox : ∀ p ∈ l, p.1 ∈ boxR n) (ξ : Finset Site) :
    expect (foldRootPub l) (fun st ↦
      if st.successes \ {(0, 0)} = ξ ∩ assignedNonRoot st then
        History.prodMass (q₀Rat : ℝ) (boxR n \ assignedNonRoot st)
          (ξ \ assignedNonRoot st)
      else 0) =
    History.prodMass (q₀Rat : ℝ) (boxR n) ξ := by
  have hinv : ∀ l' : List (Site × Bool), (l'.map Prod.fst).Nodup → (∀ p ∈ l', p.1 ∈ boxR n) →
      (∀ x ∈ foldRootPub l', x.1.assigned = insert (0, 0) (l'.map Prod.fst).toFinset ∧
        x.1.successes \ {(0, 0)} ⊆ assignedNonRoot x.1) ∧
      expect (foldRootPub l') (fun st ↦
        if st.successes \ {(0, 0)} = ξ ∩ assignedNonRoot st then
          History.prodMass (q₀Rat : ℝ) (boxR n \ assignedNonRoot st)
            (ξ \ assignedNonRoot st)
        else 0) =
      History.prodMass (q₀Rat : ℝ) (boxR n) ξ := by
    intro l'
    induction l' with
    | nil =>
      intro _ _
      constructor
      · intro x hx; simp [foldRootPub] at hx; subst hx; simp [assignedNonRoot]
      · simp [foldRootPub, assignedNonRoot, expect]
    | cons yd rest ih =>
      rcases yd with ⟨y, d⟩
      intro hnd hb
      have hnd' : (rest.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
      have hy_fresh_rest : y ∉ rest.map Prod.fst := (List.nodup_cons.mp hnd).1
      have hy_box : y ∈ boxR n := hb (y, d) (List.mem_cons_self ..)
      have hy_ne0 : y ≠ (0, 0) := fun h ↦ not_origin_mem_boxR n (h ▸ hy_box)
      have hih := ih hnd' (fun p hp ↦ hb p (List.mem_cons_of_mem _ hp))
      constructor
      · intro x hx
        simp only [foldRootPub, mem_bindDist_iff, mem_mapDist_iff] at hx
        rcases hx with ⟨st, hst, _, ⟨p, hp, rfl⟩, rfl⟩
        have hst_inv := hih.1 st hst
        constructor
        · simp [hst_inv.1, Finset.insert_comm]
        · intro z hz
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton] at hz
          simp only [assignedNonRoot, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          rcases hz.1 with hz1 | hz2
          · have := hst_inv.2 (Finset.mem_sdiff.mpr ⟨hz1, Finset.notMem_singleton.mpr hz.2⟩)
            simp only [assignedNonRoot, Finset.mem_sdiff, Finset.mem_singleton] at this
            exact ⟨Or.inr this.1, this.2⟩
          · simp only [rootChildPubStep, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl
            · simp at hz2
            · simp only [Finset.mem_singleton] at hz2; subst hz2
              exact ⟨Or.inl rfl, hy_ne0⟩
      · simp only [foldRootPub, expect_bindDist, expect_mapDist]
        have hstep : ∀ x ∈ foldRootPub rest, x.2 ≠ 0 →
            expect (rootChildPubStep y d) (fun p ↦
              if (x.1.successes ∪ p.1) \ {(0, 0)} = ξ ∩ insert y (assignedNonRoot x.1) then
                History.prodMass (q₀Rat : ℝ) (boxR n \ insert y (assignedNonRoot x.1))
                  (ξ \ insert y (assignedNonRoot x.1))
              else 0) =
            if x.1.successes \ {(0, 0)} = ξ ∩ assignedNonRoot x.1 then
              History.prodMass (q₀Rat : ℝ) (boxR n \ assignedNonRoot x.1)
                (ξ \ assignedNonRoot x.1)
            else 0 := by
          intro x hx _
          have hx_inv := hih.1 x hx
          have hy_not_A : y ∉ assignedNonRoot x.1 := by
            simp only [assignedNonRoot, hx_inv.1, Finset.mem_sdiff, Finset.mem_insert,
              List.mem_toFinset, Finset.mem_singleton, not_and]
            intro h1; rcases h1 with rfl | h1
            · exact absurd rfl hy_ne0
            · exact absurd h1 hy_fresh_rest
          have hS_eq : ∀ S : Finset Site, S ⊆ {y} →
              (x.1.successes ∪ S) \ {(0, 0)} = (x.1.successes \ {(0, 0)}) ∪ S := by
            intro S hS; ext z
            simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
            constructor
            · rintro ⟨h1 | h1, h2⟩
              · exact Or.inl ⟨h1, h2⟩
              · exact Or.inr h1
            · rintro (⟨h1, h2⟩ | h1)
              · exact ⟨Or.inl h1, h2⟩
              · have := Finset.mem_singleton.mp (hS h1); subst this; exact ⟨Or.inr h1, hy_ne0⟩
          have h1 := expect_exposeBit_compMarginal n (ξ := ξ) hy_box hy_not_A hx_inv.2
          have hS1 : (x.1.successes ∪ {y}) \ {(0, 0)} = (x.1.successes \ {(0, 0)}) ∪ {y} :=
            hS_eq {y} Finset.Subset.rfl
          have hS0 : (x.1.successes ∪ ∅) \ {(0, 0)} = (x.1.successes \ {(0, 0)}) ∪ ∅ :=
            hS_eq ∅ (Finset.empty_subset _)
          simp only [rootChildPubStep, exposeBit, expect_cons, expect_nil, add_zero] at h1 ⊢
          rw [hS0, hS1]
          exact h1
        have hA_eq : ∀ x ∈ foldRootPub rest, ∀ S q,
            assignedNonRoot ⟨insert y x.1.assigned, S, x.1.expanded, q⟩ =
              insert y (assignedNonRoot x.1) := by
          intro x _ S q; ext z
          simp only [assignedNonRoot, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | h1, h2⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨h1, h2⟩
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨Or.inl rfl, hy_ne0⟩
            · exact ⟨Or.inr h1, h2⟩
        have hcongr : ∀ x ∈ foldRootPub rest, x.2 ≠ 0 →
            expect (rootChildPubStep y d) (fun p ↦
              if (x.1.successes ∪ p.1) \ {(0, 0)} =
                  ξ ∩ assignedNonRoot ⟨insert y x.1.assigned, x.1.successes ∪ p.1,
                    x.1.expanded, x.1.queue ++ p.2⟩ then
                History.prodMass (q₀Rat : ℝ)
                  (boxR n \ assignedNonRoot ⟨insert y x.1.assigned, x.1.successes ∪ p.1,
                    x.1.expanded, x.1.queue ++ p.2⟩)
                  (ξ \ assignedNonRoot ⟨insert y x.1.assigned, x.1.successes ∪ p.1,
                    x.1.expanded, x.1.queue ++ p.2⟩)
              else 0) =
            if x.1.successes \ {(0, 0)} = ξ ∩ assignedNonRoot x.1 then
              History.prodMass (q₀Rat : ℝ) (boxR n \ assignedNonRoot x.1)
                (ξ \ assignedNonRoot x.1)
            else 0 := by
          intro x hx hne
          simp_rw [hA_eq x hx]
          exact hstep x hx hne
        trans expect (foldRootPub rest) (fun st ↦
          if st.successes \ {(0, 0)} = ξ ∩ assignedNonRoot st then
            History.prodMass (q₀Rat : ℝ) (boxR n \ assignedNonRoot st) (ξ \ assignedNonRoot st)
          else 0)
        · exact expect_congr hcongr
        · exact hih.2
  exact (hinv l hnodup hbox).2

/-! #### One-step queue transition (`advanceAtom` / `advancePub`) and `k`-step iteration -/

/-- Advance a coupled atom by one queue expansion step. -/
def advanceAtom (a : Atom) : Dist Atom :=
  match a.st.queue, a.marks with
  | hd :: rest, m :: ms =>
    let majs := majSlots a.st.assigned hd.site hd.dir
    let mins := minSlots a.st.assigned hd.site hd.dir
    mapDist (fun p ↦
      ⟨⟨a.st.assigned ∪ neighbors hd.site,
        a.st.successes ∪ p.2.1,
        insert hd.site a.st.expanded,
        rest ++ p.2.2.1⟩,
       a.η ∪ p.1,
       ms ++ p.2.2.2⟩)
      (stepBatch hd.typ hd.dir m majs mins)
  | _, _ => [(a, 1)]

/-- Advance a public state by one queue expansion step. -/
def advancePub (st : PubState) : Dist PubState :=
  match st.queue with
  | hd :: rest =>
    let majs := majSlots st.assigned hd.site hd.dir
    let mins := minSlots st.assigned hd.site hd.dir
    mapDist (fun p ↦
      ⟨st.assigned ∪ neighbors hd.site,
       st.successes ∪ p.1,
       insert hd.site st.expanded,
       rest ++ p.2⟩)
      (pubStepBatch hd.dir majs mins)
  | [] => [(st, 1)]

/-- Coupled distribution after `k` queue steps (following the root expansion). -/
def atomDist : ℕ → Dist Atom
  | 0 => initAtomDist
  | k + 1 => bindDist (atomDist k) advanceAtom

/-- Public distribution after `k` queue steps (following the root expansion). -/
def pubDist : ℕ → Dist PubState
  | 0 => initPubDist
  | k + 1 => bindDist (pubDist k) advancePub

private theorem distNonneg_advanceAtom (a : Atom) : DistNonneg (advanceAtom a) := by
  unfold advanceAtom
  cases a.st.queue with
  | nil => intro x hx; simp at hx; subst hx; exact zero_le_one
  | cons hd rest =>
    cases a.marks with
    | nil => intro x hx; simp at hx; subst hx; exact zero_le_one
    | cons m ms => exact distNonneg_mapDist _ (distNonneg_stepBatch _ _ _ _ _)

theorem distNonneg_atomDist : ∀ k, DistNonneg (atomDist k)
  | 0 => distNonneg_foldRootAtom rootNbrs
  | k + 1 => distNonneg_bindDist (distNonneg_atomDist k) distNonneg_advanceAtom

private theorem distNonneg_foldRootPub : ∀ l, DistNonneg (foldRootPub l)
  | [] => fun z hz ↦ by simp [foldRootPub] at hz; subst hz; exact zero_le_one
  | (y, d) :: rest => distNonneg_bindDist (distNonneg_foldRootPub rest) fun _ ↦
      distNonneg_mapDist _ (fun z hz ↦ by
        simp only [rootChildPubStep, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact Rat.cast_nonneg.mpr (by decide +kernel : (0 : ℚ) ≤ p₀Rat)
        · exact Rat.cast_nonneg.mpr (by decide +kernel : (0 : ℚ) ≤ q₀Rat))

private theorem distNonneg_pubStepMaj (dir : Bool) (majs : List Site) :
    DistNonneg (pubStepMaj dir majs) := by
  cases majs with
  | nil => intro z hz; simp [pubStepMaj] at hz; subst hz; exact zero_le_one
  | cons y1 t1 =>
    cases t1 with
    | nil =>
      intro z hz; simp only [pubStepMaj, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact Rat.cast_nonneg.mpr (by decide +kernel : (0 : ℚ) ≤ p₀Rat)
      · exact Rat.cast_nonneg.mpr (by decide +kernel : (0 : ℚ) ≤ q₀Rat)
    | cons y2 t2 =>
      cases t2 with
      | nil =>
        intro z hz; simp only [pubStepMaj, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl
        · exact Rat.cast_nonneg.mpr (by decide +kernel : (0 : ℚ) ≤ p₀Rat ^ 2)
        · exact Rat.cast_nonneg.mpr (by decide +kernel : (0 : ℚ) ≤ p₀Rat * q₀Rat)
        · exact Rat.cast_nonneg.mpr (by decide +kernel : (0 : ℚ) ≤ p₀Rat * q₀Rat)
        · exact Rat.cast_nonneg.mpr (by decide +kernel : (0 : ℚ) ≤ (1 / 2 : ℚ) * q₀Rat ^ 2)
        · exact Rat.cast_nonneg.mpr (by decide +kernel : (0 : ℚ) ≤ (1 / 2 : ℚ) * q₀Rat ^ 2)
      | cons _ _ => intro z hz; simp [pubStepMaj] at hz; subst hz; exact zero_le_one

private theorem distNonneg_pubStepMin (dir : Bool) (mins : List Site) :
    DistNonneg (pubStepMin dir mins) := by
  cases mins with
  | nil => intro z hz; simp [pubStepMin] at hz; subst hz; exact zero_le_one
  | cons ym t1 =>
    cases t1 with
    | nil =>
      intro z hz; simp only [pubStepMin, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact Rat.cast_nonneg.mpr (by decide +kernel : (0 : ℚ) ≤ p₀Rat)
      · exact Rat.cast_nonneg.mpr (by decide +kernel : (0 : ℚ) ≤ q₀Rat)
    | cons _ _ => intro z hz; simp [pubStepMin] at hz; subst hz; exact zero_le_one

private theorem distNonneg_pubDist : ∀ k, DistNonneg (pubDist k)
  | 0 => distNonneg_foldRootPub rootNbrs
  | k + 1 => distNonneg_bindDist (distNonneg_pubDist k) fun st ↦ by
      unfold advancePub
      cases st.queue with
      | nil => intro z hz; simp at hz; subst hz; exact zero_le_one
      | cons hd rest =>
        exact distNonneg_mapDist _ (distNonneg_bindDist (distNonneg_pubStepMaj _ _)
          fun _ ↦ distNonneg_mapDist _ (distNonneg_pubStepMin _ _))

private theorem expect_pos_of_mem {α : Type*} [DecidableEq α] {d : Dist α} (hnn : DistNonneg d)
    {x : α × ℝ} (hx : x ∈ d) (hne : x.2 ≠ 0) :
    0 < expect d (fun a ↦ if a = x.1 then (1 : ℝ) else 0) := by
  have hxpos : 0 < x.2 := lt_of_le_of_ne (hnn x hx) (Ne.symm hne)
  induction d with
  | nil => simp at hx
  | cons z zs ih =>
    simp only [List.mem_cons] at hx
    simp only [expect_cons]
    have hnn_z := hnn z (List.mem_cons_self ..)
    have hnn_zs : DistNonneg zs := fun u hu ↦ hnn u (List.mem_cons_of_mem _ hu)
    rcases hx with rfl | hmem
    · simp only [↓reduceIte, mul_one]
      have hge : 0 ≤ expect zs (fun a ↦ if a = x.1 then (1 : ℝ) else 0) :=
        expect_nonneg hnn_zs (fun u _ ↦ by split_ifs <;> linarith)
      linarith
    · have hge : 0 ≤ z.2 * (if z.1 = x.1 then (1 : ℝ) else 0) :=
        mul_nonneg hnn_z (by split_ifs <;> linarith)
      have hlt := ih hnn_zs hmem
      linarith

/-! #### Structural validity preservation (`ValidAtom n k` → `ValidAtom n (k + 1)`) -/

private theorem rootNbrs_nodup : (rootNbrs.map Prod.fst).Nodup := by
  decide

private theorem rootNbrs_mem_boxR (n : ℕ) : ∀ p ∈ rootNbrs, p.1 ∈ boxR n := by
  intro p hp
  have h1 : ∀ z ∈ neighbors (0, 0), z ∈ boxR n := by
    intro z hz
    simp only [boxR, Finset.mem_sdiff, Finset.mem_singleton]
    refine ⟨ball_mono (Nat.succ_le_succ (Nat.zero_le n))
      (neighbors_subset_ball_succ (origin_mem_ball 0) hz), ?_⟩
    simp only [neighbors, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> decide
  simp only [rootNbrs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> exact h1 _ (by simp [neighbors])

private theorem validAtom_init (n : ℕ) :
    ∀ x ∈ initAtomDist, x.2 ≠ 0 → ValidAtom n 0 x.1 := by
  -- Prove a general invariant along `foldRootAtom l` for any prefix of `rootNbrs`
  have hfold : ∀ l : List (Site × Bool),
      (∀ p ∈ l, p ∈ rootNbrs) → (l.map Prod.fst).Nodup →
      ∀ x ∈ foldRootAtom l, x.2 ≠ 0 →
        x.1.st.assigned = insert (0, 0) (l.map Prod.fst).toFinset ∧
        x.1.st.expanded = {(0, 0)} ∧
        x.1.st.expanded ⊆ x.1.st.successes ∧
        x.1.st.successes ⊆ x.1.st.assigned ∧
        (x.1.st.queue.map QItem.site).Nodup ∧
        (∀ q ∈ x.1.st.queue, q.site ≠ (0, 0) ∧ q.site ∈ x.1.st.successes ∧
          q.typ = .F ∧ isParentOf (0, 0) q.site q.dir) ∧
        (∀ z ∈ x.1.st.successes, z = (0, 0) ∨ ∃ q ∈ x.1.st.queue, q.site = z) ∧
        x.1.marks.length = x.1.st.queue.length ∧
        x.1.η ⊆ assignedLayer x.1.st ∧
        (∀ (i : ℕ) (hi : i < x.1.st.queue.length) (hm : i < x.1.marks.length),
          ∀ j : Fin 2, hasLayer x.1.st.queue[i].dir x.1.marks[i].toMark0 j = true →
            openPath layerAdjacent (fun v ↦ v ∈ insertRoot x.1.η) ((0, 0), 0)
              (x.1.st.queue[i].site, j)) := by
    intro l
    induction l with
    | nil =>
      intro _ _ x hx _
      simp only [foldRootAtom, List.mem_singleton] at hx
      subst hx
      refine ⟨by simp, rfl, Finset.Subset.rfl, Finset.Subset.rfl, by simp, by simp,
        fun z hz ↦ Or.inl (Finset.mem_singleton.mp hz), rfl, by simp, by simp⟩
    | cons yd rest ih =>
      rcases yd with ⟨y, d⟩
      intro hsub hnd x hx hne
      have hyd : (y, d) ∈ rootNbrs := hsub (y, d) (List.mem_cons_self ..)
      have hy_ne0 : y ≠ (0, 0) := fun h ↦ not_origin_mem_boxR 0 (h ▸ rootNbrs_mem_boxR 0 (y, d) hyd)
      have hy_fresh : y ∉ rest.map Prod.fst := (List.nodup_cons.mp hnd).1
      simp only [foldRootAtom, mem_bindDist_iff, mem_mapDist_iff] at hx
      rcases hx with ⟨a, ha, _, ⟨p, hp, rfl⟩, rfl⟩
      have hne_a : a.2 ≠ 0 := left_ne_zero_of_mul hne
      have hne_p : p.2 ≠ 0 := right_ne_zero_of_mul hne
      have ha_inv := ih (fun z hz ↦ hsub z (List.mem_cons_of_mem _ hz))
        (List.nodup_cons.mp hnd).2 a ha hne_a
      rcases ha_inv with ⟨h_ass, h_exp, h_es, h_sa, h_qnd, h_qprop, h_su, h_mlen, h_η, h_qreach⟩
      simp only [rootChildStep, mem_bindDist_iff, mem_mapDist_iff] at hp
      rcases hp with ⟨q, hq, _, ⟨out, hout, rfl⟩, rfl⟩
      have hne_out : out.2 ≠ 0 := right_ne_zero_of_mul hne_p
      have hq_sub : q.1.1 ⊆ ({y} : Finset Site) ×ˢ Finset.univ := by
        simp only [exposeCol, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> exact colLayerSet_sub y _ _
      have hq_bits : q.1.1 = colLayerSet y q.1.2.1 q.1.2.2 := by
        simp only [exposeCol, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> rfl
      have hy_not_q : y ∉ a.1.st.queue.map QItem.site := by
        intro hm
        rw [List.mem_map] at hm
        rcases hm with ⟨qi, hqi, rfl⟩
        have h1 := h_sa (h_qprop qi hqi).2.1
        rw [h_ass] at h1
        simp only [Finset.mem_insert, List.mem_toFinset] at h1
        rcases h1 with h1 | h1
        · exact (h_qprop qi hqi).1 h1
        · exact hy_fresh h1
      have hpar : isParentOf (0, 0) y d := by
        simp only [rootNbrs, List.mem_cons, List.not_mem_nil, or_false] at hyd
        rcases hyd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [isParentOf, min1, min2]
      have hroot_cond : if d then y = (1, 0) ∨ y = (0, 1) else y = (-1, 0) ∨ y = (0, -1) := by
        simp only [rootNbrs, List.mem_cons, List.not_mem_nil, or_false] at hyd
        rcases hyd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      have hsub_occ : ∀ v, v ∈ insertRoot a.1.η → v ∈ insertRoot (a.1.η ∪ q.1.1) := by
        intro v hv
        simp only [insertRoot, Finset.mem_insert, Finset.mem_union] at hv ⊢
        tauto
      have hout_cases :
          (out.1 = (∅, [], [])) ∨
          (∃ m : Mark, out.1 = ({y}, [⟨y, d, .F⟩], [m]) ∧
            Mark0.le m.toMark0 (colMark d true q.1.2.1 q.1.2.2) = true) := by
        simp only [singleOutDist, List.mem_cons, List.not_mem_nil, or_false] at hout
        rcases hout with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · refine Or.inr ⟨.W, rfl, rootChildKernel_monotone (colMark d true q.1.2.1 q.1.2.2) .W ?_⟩
          intro h0; exact hne_out (by simp [h0])
        · refine Or.inr ⟨.S, rfl, rootChildKernel_monotone (colMark d true q.1.2.1 q.1.2.2) .S ?_⟩
          intro h0; exact hne_out (by simp [h0])
        · refine Or.inr ⟨.C, rfl, rootChildKernel_monotone (colMark d true q.1.2.1 q.1.2.2) .C ?_⟩
          intro h0; exact hne_out (by simp [h0])
      refine ⟨?_, h_exp, h_es.trans Finset.subset_union_left, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [h_ass, Finset.insert_comm]
      · rcases hout_cases with h0 | ⟨m, h0, _⟩ <;> rw [h0]
        · exact Finset.union_subset (h_sa.trans (Finset.subset_insert _ _)) (Finset.empty_subset _)
        · exact Finset.union_subset (h_sa.trans (Finset.subset_insert _ _)) (by simp)
      · rcases hout_cases with h0 | ⟨m, h0, _⟩ <;> rw [h0]
        · simpa using h_qnd
        · rw [List.map_append, List.nodup_append]
          refine ⟨h_qnd, by simp, fun z hz1 z' hz2 heq ↦ ?_⟩
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hz2
          subst hz2; subst heq; exact hy_not_q hz1
      · intro qi hqi
        rcases hout_cases with h0 | ⟨m, h0, _⟩ <;> rw [h0] at hqi ⊢
        · simp only [List.append_nil] at hqi
          have hp := h_qprop qi hqi
          exact ⟨hp.1, Finset.mem_union_left _ hp.2.1, hp.2.2⟩
        · simp only [List.mem_append, List.mem_singleton] at hqi
          rcases hqi with hqi | rfl
          · have hp := h_qprop qi hqi
            exact ⟨hp.1, Finset.mem_union_left _ hp.2.1, hp.2.2⟩
          · exact ⟨hy_ne0, Finset.mem_union_right _ (Finset.mem_singleton_self y), rfl, hpar⟩
      · intro z hz
        rcases Finset.mem_union.mp hz with hz1 | hz2
        · rcases h_su z hz1 with rfl | ⟨qi, hqi, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨qi, List.mem_append_left _ hqi, rfl⟩
        · rcases hout_cases with h0 | ⟨m, h0, _⟩ <;> rw [h0] at hz2 ⊢
          · simp at hz2
          · simp only [Finset.mem_singleton] at hz2; subst hz2
            exact Or.inr ⟨⟨z, d, .F⟩, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩
      · rcases hout_cases with h0 | ⟨m, h0, _⟩ <;> rw [h0] <;> simp [h_mlen]
      · intro v hv
        rcases Finset.mem_union.mp hv with hv1 | hv2
        · have := h_η hv1
          simp only [assignedLayer, assignedNonRoot, Finset.mem_product, Finset.mem_sdiff,
            Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, and_true] at this ⊢
          exact ⟨Or.inr this.1, this.2⟩
        · have := hq_sub hv2
          simp only [assignedLayer, assignedNonRoot, Finset.mem_product, Finset.mem_sdiff,
            Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, and_true] at this ⊢
          exact ⟨Or.inl this, this ▸ hy_ne0⟩
      · intro i hi hm j hj
        by_cases hlt : i < a.1.st.queue.length
        · have hgetq : (a.1.st.queue ++ out.1.2.1)[i] = a.1.st.queue[i] :=
            List.getElem_append_left hlt
          have hgetm : (a.1.marks ++ out.1.2.2)[i] = a.1.marks[i]'(by omega) :=
            List.getElem_append_left (by omega)
          dsimp only at hi hm hj ⊢
          rw [hgetq, hgetm] at hj
          rw [hgetq]
          exact openPath_mono hsub_occ (h_qreach i hlt (by omega) j hj)
        · rcases hout_cases with h0 | ⟨m, h0, hle⟩
          · simp [h0] at hi; omega
          · simp only [h0, List.length_append, List.length_singleton] at hi
            have hi_eq : i = a.1.st.queue.length := by omega
            have hgetq : (a.1.st.queue ++ out.1.2.1)[i] = ⟨y, d, .F⟩ := by
              simp [h0, hi_eq]
            have hgetm : (a.1.marks ++ out.1.2.2)[i] = m := by
              simp [h0, hi_eq, h_mlen]
            dsimp only at hj ⊢
            rw [hgetq, hgetm] at hj
            rw [hgetq]
            refine colMark_reachable_root hroot_cond
              (Finset.mem_insert_self _ _)
              (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
              (fun hb0 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_union_right _ (hq_bits ▸ (mem_colLayerSet_zero y _ _).mpr hb0))))
              (fun hb1 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_union_right _ (hq_bits ▸ (mem_colLayerSet_one y _ _).mpr hb1))))
              (hasLayer_mono hle hj)
  intro x hx hne
  have h := hfold rootNbrs (fun _ hp ↦ hp) rootNbrs_nodup x hx hne
  rcases h with ⟨h_ass, h_exp, h_es, h_sa, h_qnd, h_qprop, h_su, h_mlen, h_η, h_qreach⟩
  have hnbr0 : neighbors (0, 0) ⊆ x.1.st.assigned := by
    rw [h_ass]
    intro z hz
    simp only [neighbors, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp [rootNbrs]
  have hass_ball : x.1.st.assigned ⊆ ball 1 := by
    rw [h_ass]
    intro z hz
    simp only [Finset.mem_insert, rootNbrs, List.map_cons, List.map_nil, List.toFinset_cons,
      List.toFinset_nil, Finset.notMem_empty, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact origin_mem_ball 1
    · exact neighbors_subset_ball_succ (origin_mem_ball 0) (by simp [neighbors])
    · exact neighbors_subset_ball_succ (origin_mem_ball 0) (by simp [neighbors])
    · exact neighbors_subset_ball_succ (origin_mem_ball 0) (by simp [neighbors])
    · exact neighbors_subset_ball_succ (origin_mem_ball 0) (by simp [neighbors])
  refine ⟨⟨Nat.zero_le n, h_exp ▸ Finset.mem_singleton_self _, h_es, h_sa, hass_ball,
    fun z hz ↦ (by rw [h_exp] at hz; exact Finset.mem_singleton.mp hz : z = (0, 0)) ▸ hnbr0,
    h_qnd,
    fun q hq hmem ↦ (h_qprop q hq).1 (Finset.mem_singleton.mp (h_exp ▸ hmem)),
    fun q hq ↦ (h_qprop q hq).2.1,
    fun z hz ↦ by rcases h_su z hz with rfl | h; exact Or.inl (h_exp ▸ Finset.mem_singleton_self _); exact Or.inr h,
    fun q hq ↦ ⟨(0, 0), h_exp ▸ Finset.mem_singleton_self _, (h_qprop q hq).2.2.2⟩,
    fun i hi hL ↦ absurd ((h_qprop _ (List.getElem_mem hi)).2.2.1 ▸ hL) (by decide),
    Or.inr (by rw [h_exp]; simp)⟩,
    h_mlen, h_η,
    fun z hz ↦ by
      have hz0 : z = (0, 0) := Finset.mem_singleton.mp (h_exp ▸ hz)
      subst hz0
      exact ⟨0, ⟨Finset.mem_insert_self _ _, .refl⟩⟩,
    h_qreach⟩

private theorem majSlots_minSlots_props {n k : ℕ} {st : PubState} (hv : ValidPub n k st)
    {hd : QItem} {rest : List QItem} (hq : st.queue = hd :: rest) (hk : k < n) :
    let majs := majSlots st.assigned hd.site hd.dir
    let mins := minSlots st.assigned hd.site hd.dir
    majs.length ≤ 2 ∧
    (hd.typ = .L → majs.length ≤ 1) ∧
    mins.length ≤ 1 ∧
    (majs ++ mins).Nodup ∧
    (∀ y ∈ majs ++ mins, y ∈ boxR n ∧ y ∉ assignedNonRoot st) ∧
    st.assigned ∪ neighbors hd.site = st.assigned ∪ (majs ++ mins).toFinset ∧
    assignedNonRoot ⟨st.assigned ∪ neighbors hd.site, st.successes, st.expanded, rest⟩ =
      assignedNonRoot st ∪ (majs ++ mins).toFinset := by
  intro majs mins
  have hhd_mem : hd ∈ st.queue := hq ▸ List.mem_cons_self ..
  obtain ⟨p, hp_exp, hp_par⟩ := hv.queue_parent hd hhd_mem
  have hp_ass : p ∈ st.assigned := hv.succ_sub_ass (hv.expanded_sub_succ hp_exp)
  have hmin_le : mins.length ≤ 1 := by
    rcases hp_par with rfl | rfl
    · exact minSlots_length_le_one_of_mem (Or.inl hp_ass)
    · exact minSlots_length_le_one_of_mem (Or.inr hp_ass)
  have hmaj_L : hd.typ = .L → majs.length ≤ 1 :=
    head_majSlots_le_one (hq ▸ hv.queue_slot)
  have hnodup : (majs ++ mins).Nodup := by
    have h4 := orderedNeighbors_nodup hd.site hd.dir
    have hfilt : (orderedNeighbors hd.site hd.dir).filter (fun y ↦ decide (y ∉ st.assigned)) =
        majs ++ mins := by
      change ([maj1 hd.site hd.dir, maj2 hd.site hd.dir] ++ [min1 hd.site hd.dir, min2 hd.site hd.dir]).filter
        (fun y ↦ decide (y ∉ st.assigned)) = _
      rw [List.filter_append]; rfl
    rw [← hfilt]
    exact h4.filter _
  have hmem_iff : ∀ y, y ∈ majs ++ mins ↔ y ∈ neighbors hd.site ∧ y ∉ st.assigned := by
    intro y
    have hfilt : (orderedNeighbors hd.site hd.dir).filter (fun y ↦ decide (y ∉ st.assigned)) =
        majs ++ mins := by
      change ([maj1 hd.site hd.dir, maj2 hd.site hd.dir] ++ [min1 hd.site hd.dir, min2 hd.site hd.dir]).filter
        (fun y ↦ decide (y ∉ st.assigned)) = _
      rw [List.filter_append]; rfl
    rw [← hfilt, List.mem_filter, mem_orderedNeighbors_iff, decide_eq_true_eq]
  have hhd_ball : hd.site ∈ ball (k + 1) :=
    hv.ass_sub_ball (hv.succ_sub_ass (hv.queue_sub_succ hd hhd_mem))
  have hbox_fresh : ∀ y ∈ majs ++ mins, y ∈ boxR n ∧ y ∉ assignedNonRoot st := by
    intro y hy
    obtain ⟨hnbr, hna⟩ := (hmem_iff y).mp hy
    have hy_ne0 : y ≠ (0, 0) := fun h ↦ hna (h ▸ hv.succ_sub_ass (hv.expanded_sub_succ hv.origin_expanded))
    refine ⟨?_, ?_⟩
    · simp only [boxR, Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨ball_mono (by omega) (neighbors_subset_ball_succ hhd_ball hnbr), hy_ne0⟩
    · simp [assignedNonRoot, hna]
  have hunion : st.assigned ∪ neighbors hd.site = st.assigned ∪ (majs ++ mins).toFinset := by
    ext z
    simp only [Finset.mem_union, List.mem_toFinset, hmem_iff]
    tauto
  have hnonroot :
      assignedNonRoot ⟨st.assigned ∪ neighbors hd.site, st.successes, st.expanded, rest⟩ =
        assignedNonRoot st ∪ (majs ++ mins).toFinset := by
    ext z
    simp only [assignedNonRoot, Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset, hmem_iff,
      Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | h2, hne0⟩
      · exact Or.inl ⟨h1, hne0⟩
      · by_cases ha : z ∈ st.assigned
        · exact Or.inl ⟨ha, hne0⟩
        · exact Or.inr ⟨h2, ha⟩
    · rintro (⟨h1, hne0⟩ | ⟨h2, hna⟩)
      · exact ⟨Or.inl h1, hne0⟩
      · exact ⟨Or.inr h2, fun h ↦ hna (h ▸ hv.succ_sub_ass (hv.expanded_sub_succ hv.origin_expanded))⟩
  exact ⟨majSlots_length_le_two _ _ _, hmaj_L, hmin_le, hnodup, hbox_fresh, hunion, hnonroot⟩

private theorem validAtom_advance {n k : ℕ} {a : Atom} (hk : k < n) (hv : ValidAtom n k a) :
    ∀ x ∈ advanceAtom a, x.2 ≠ 0 → ValidAtom n (k + 1) x.1 := by
  intro x hx hne
  unfold advanceAtom at hx
  cases hq : a.st.queue with
  | nil =>
    simp only [hq, List.mem_singleton] at hx
    subst hx
    refine ⟨⟨by omega, hv.pub.origin_expanded, hv.pub.expanded_sub_succ, hv.pub.succ_sub_ass,
      hv.pub.ass_sub_ball.trans (ball_mono (by omega)), hv.pub.expanded_nbrs, hv.pub.queue_nodup,
      hv.pub.queue_disj_expanded, hv.pub.queue_sub_succ, hv.pub.succ_eq_union,
      hv.pub.queue_parent, hv.pub.queue_slot, Or.inl hq⟩,
      hv.marks_len, hv.η_sub, hv.expanded_reach, hv.queue_reach⟩
  | cons hd rest =>
    cases hm : a.marks with
    | nil =>
      have := hv.marks_len
      simp [hq, hm] at this
    | cons m ms =>
      simp only [hq, hm, mem_mapDist_iff] at hx
      rcases hx with ⟨p, hp, rfl⟩
      have hprops := majSlots_minSlots_props hv.pub hq hk
      rcases hprops with ⟨hmaj_le, hmaj_L, hmin_le, hnodup, hbox_fresh, hunion, hnonroot⟩
      set majs := majSlots a.st.assigned hd.site hd.dir
      set mins := minSlots a.st.assigned hd.site hd.dir
      have hhd_mem : hd ∈ a.st.queue := hq ▸ List.mem_cons_self ..
      have hhd_not_exp : hd.site ∉ a.st.expanded := hv.pub.queue_disj_expanded hd hhd_mem
      have hhd_ball : hd.site ∈ ball (k + 1) :=
        hv.pub.ass_sub_ball (hv.pub.succ_sub_ass (hv.pub.queue_sub_succ hd hhd_mem))
      have hhd_reach : ∀ i : Fin 2, hasLayer hd.dir m.toMark0 i = true →
          openPath layerAdjacent (fun v ↦ v ∈ insertRoot a.η) ((0, 0), 0) (hd.site, i) := by
        intro i hi
        have h0 := hv.queue_reach 0 (by simp [hq]) (by simp [hm]) i
        simp only [hq, hm, List.getElem_cons_zero] at h0
        exact h0 hi
      -- Unpack `stepBatch` into `stepMaj` and `stepMin`
      simp only [stepBatch, mem_bindDist_iff, mem_mapDist_iff] at hp
      rcases hp with ⟨p1, hp1, _, ⟨p2, hp2, rfl⟩, rfl⟩
      have hne1 : p1.2 ≠ 0 := left_ne_zero_of_mul hne
      have hne2 : p2.2 ≠ 0 := right_ne_zero_of_mul hne
      have hsub_occ : ∀ v, v ∈ insertRoot a.η → v ∈ insertRoot (a.η ∪ (p1.1.1 ∪ p2.1.1)) := by
        intro v hv'
        simp only [insertRoot, Finset.mem_insert, Finset.mem_union] at hv' ⊢
        tauto
      -- Extract structural & reachability properties of `p1` (majority) and `p2` (minority)
      have hp1_prop :
          p1.1.1 ⊆ majs.toFinset ×ˢ Finset.univ ∧
          p1.1.2.1 ⊆ majs.toFinset ∧
          (p1.1.2.2.1.map QItem.site).Nodup ∧
          (∀ q ∈ p1.1.2.2.1, q.site ∈ p1.1.2.1 ∧ q.dir = hd.dir ∧ isParentOf hd.site q.site q.dir) ∧
          (∀ z ∈ p1.1.2.1, ∃ q ∈ p1.1.2.2.1, q.site = z) ∧
          p1.1.2.2.2.length = p1.1.2.2.1.length ∧
          (∀ (i : ℕ) (hi : i < p1.1.2.2.1.length), p1.1.2.2.1[i].typ = .L →
            ∃ (j : ℕ) (hj : j < i),
              maj1 p1.1.2.2.1[i].site p1.1.2.2.1[i].dir ∈ neighbors p1.1.2.2.1[j].site ∨
              maj2 p1.1.2.2.1[i].site p1.1.2.2.1[i].dir ∈ neighbors p1.1.2.2.1[j].site) ∧
          (∀ (i : ℕ) (hi : i < p1.1.2.2.1.length) (hm1 : i < p1.1.2.2.2.length),
            ∀ j : Fin 2, hasLayer p1.1.2.2.1[i].dir p1.1.2.2.2[i].toMark0 j = true →
              openPath layerAdjacent (fun v ↦ v ∈ insertRoot (a.η ∪ (p1.1.1 ∪ p2.1.1))) ((0, 0), 0)
                (p1.1.2.2.1[i].site, j)) := by
        have hmajs_mem : ∀ y ∈ majs, y = maj1 hd.site hd.dir ∨ y = maj2 hd.site hd.dir := by
          intro y hy
          simp only [majs, majSlots, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hy
          exact hy.1
        have hmajs_par : ∀ y ∈ majs, isParentOf hd.site y hd.dir := fun y hy ↦ by
          rcases hmajs_mem y hy with rfl | rfl
          · exact isParentOf_maj1 hd.site hd.dir
          · exact isParentOf_maj2 hd.site hd.dir
        match hmajs_eq : majs with
        | [] =>
          simp only [stepMaj, List.mem_singleton] at hp1
          subst hp1
          refine ⟨by simp, by simp, by simp, by simp, by simp, rfl, by simp, by simp⟩
        | [y1] =>
          simp only [stepMaj, mem_bindDist_iff, mem_mapDist_iff] at hp1
          rcases hp1 with ⟨q1, hq1, _, ⟨out1, hout1, rfl⟩, rfl⟩
          have hne_out1 : out1.2 ≠ 0 := right_ne_zero_of_mul hne1
          have hq1_bits : q1.1.1 = colLayerSet y1 q1.1.2.1 q1.1.2.2 := by
            simp only [exposeCol, List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with rfl | rfl | rfl | rfl <;> rfl
          have hy1_mem : y1 ∈ ([y1] : List Site) := List.mem_cons_self ..
          simp only [singleOutDist, List.mem_cons, List.not_mem_nil, or_false] at hout1
          rcases hout1 with rfl | rfl | rfl | rfl
          · refine ⟨by simpa [hq1_bits] using colLayerSet_sub y1 _ _,
              by simp, by simp, by simp, by simp, rfl, by simp, by simp⟩
          · have hle : Mark0.le Mark.W.toMark0 (colMark hd.dir (favorableMaj m) q1.1.2.1 q1.1.2.2) = true :=
              maj1Kernel_monotone hd.typ (colMark hd.dir (favorableMaj m) q1.1.2.1 q1.1.2.2) .W (fun h0 ↦ hne_out1 (by simp [h0]))
            refine ⟨by simpa [hq1_bits] using colLayerSet_sub y1 _ _,
              by simp, by simp,
              by simp [hmajs_par y1 hy1_mem],
              fun z hz ↦ ⟨⟨y1, hd.dir, .F⟩, by simp, (Finset.mem_singleton.mp hz).symm⟩,
              rfl, fun i hi hL ↦ by simp at hi; subst hi; simp at hL,
              fun i hi _ j hj ↦ by
                simp at hi; subst hi
                refine colMark_reachable_maj (hmajs_mem y1 hy1_mem)
                  (fun l hl ↦ openPath_mono hsub_occ (hhd_reach l hl))
                  (fun hb0 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_union_right _ (Finset.mem_union_left _
                      (hq1_bits ▸ (mem_colLayerSet_zero y1 _ _).mpr hb0)))))
                  (fun hb1 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_union_right _ (Finset.mem_union_left _
                      (hq1_bits ▸ (mem_colLayerSet_one y1 _ _).mpr hb1)))))
                  (hasLayer_mono hle hj)⟩
          · have hle : Mark0.le Mark.S.toMark0 (colMark hd.dir (favorableMaj m) q1.1.2.1 q1.1.2.2) = true :=
              maj1Kernel_monotone hd.typ (colMark hd.dir (favorableMaj m) q1.1.2.1 q1.1.2.2) .S (fun h0 ↦ hne_out1 (by simp [h0]))
            refine ⟨by simpa [hq1_bits] using colLayerSet_sub y1 _ _,
              by simp, by simp,
              by simp [hmajs_par y1 hy1_mem],
              fun z hz ↦ ⟨⟨y1, hd.dir, .F⟩, by simp, (Finset.mem_singleton.mp hz).symm⟩,
              rfl, fun i hi hL ↦ by simp at hi; subst hi; simp at hL,
              fun i hi _ j hj ↦ by
                simp at hi; subst hi
                refine colMark_reachable_maj (hmajs_mem y1 hy1_mem)
                  (fun l hl ↦ openPath_mono hsub_occ (hhd_reach l hl))
                  (fun hb0 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_union_right _ (Finset.mem_union_left _
                      (hq1_bits ▸ (mem_colLayerSet_zero y1 _ _).mpr hb0)))))
                  (fun hb1 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_union_right _ (Finset.mem_union_left _
                      (hq1_bits ▸ (mem_colLayerSet_one y1 _ _).mpr hb1)))))
                  (hasLayer_mono hle hj)⟩
          · have hle : Mark0.le Mark.C.toMark0 (colMark hd.dir (favorableMaj m) q1.1.2.1 q1.1.2.2) = true :=
              maj1Kernel_monotone hd.typ (colMark hd.dir (favorableMaj m) q1.1.2.1 q1.1.2.2) .C (fun h0 ↦ hne_out1 (by simp [h0]))
            refine ⟨by simpa [hq1_bits] using colLayerSet_sub y1 _ _,
              by simp, by simp,
              by simp [hmajs_par y1 hy1_mem],
              fun z hz ↦ ⟨⟨y1, hd.dir, .F⟩, by simp, (Finset.mem_singleton.mp hz).symm⟩,
              rfl, fun i hi hL ↦ by simp at hi; subst hi; simp at hL,
              fun i hi _ j hj ↦ by
                simp at hi; subst hi
                refine colMark_reachable_maj (hmajs_mem y1 hy1_mem)
                  (fun l hl ↦ openPath_mono hsub_occ (hhd_reach l hl))
                  (fun hb0 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_union_right _ (Finset.mem_union_left _
                      (hq1_bits ▸ (mem_colLayerSet_zero y1 _ _).mpr hb0)))))
                  (fun hb1 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_union_right _ (Finset.mem_union_left _
                      (hq1_bits ▸ (mem_colLayerSet_one y1 _ _).mpr hb1)))))
                  (hasLayer_mono hle hj)⟩
        | [y1, y2] =>
          have hmajs_eq_pair : y1 = maj1 hd.site hd.dir ∧ y2 = maj2 hd.site hd.dir := by
            have hfilt : [maj1 hd.site hd.dir, maj2 hd.site hd.dir].filter
                (fun y ↦ decide (y ∉ a.st.assigned)) = [y1, y2] := hmajs_eq
            by_cases h1 : maj1 hd.site hd.dir ∈ a.st.assigned <;>
              by_cases h2 : maj2 hd.site hd.dir ∈ a.st.assigned <;>
              simp [h1, h2] at hfilt
            exact ⟨hfilt.1.symm, hfilt.2.symm⟩
          rcases hmajs_eq_pair with ⟨rfl, rfl⟩
          have hy12 : maj1 hd.site hd.dir ≠ maj2 hd.site hd.dir := by
            have := (List.nodup_append.mp hnodup).1
            simp at this; exact this
          simp only [stepMaj, mem_bindDist_iff, mem_mapDist_iff] at hp1
          rcases hp1 with ⟨q1, hq1, _, ⟨q2, hq2, _, ⟨out, hout, rfl⟩, rfl⟩, rfl⟩
          have hne_out : out.2 ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hne1)
          have hq1_bits : q1.1.1 = colLayerSet (maj1 hd.site hd.dir) q1.1.2.1 q1.1.2.2 := by
            simp only [exposeCol, List.mem_cons, List.not_mem_nil, or_false] at hq1
            rcases hq1 with rfl | rfl | rfl | rfl <;> rfl
          have hq2_bits : q2.1.1 = colLayerSet (maj2 hd.site hd.dir) q2.1.2.1 q2.1.2.2 := by
            simp only [exposeCol, List.mem_cons, List.not_mem_nil, or_false] at hq2
            rcases hq2 with rfl | rfl | rfl | rfl <;> rfl
          simp only [pairOutDist, List.mem_flatMap, List.mem_map] at hout
          rcases hout with ⟨o1, _, o2, _, ord, _, rfl⟩
          have hle := pairKernel_monotone (colMark hd.dir (favorableMaj m) q1.1.2.1 q1.1.2.2) (colMark hd.dir (favorableMaj m) q2.1.2.1 q2.1.2.2) o1 o2 ord (fun h0 ↦ hne_out (by simp [h0]))
          have hη_sub12 : q1.1.1 ∪ q2.1.1 ⊆ ({maj1 hd.site hd.dir, maj2 hd.site hd.dir} : Finset Site) ×ˢ Finset.univ := by
            intro v hv
            rcases Finset.mem_union.mp hv with hv1 | hv2
            · have hv' := Finset.mem_singleton.mp (Finset.mem_product.mp ((hq1_bits ▸ colLayerSet_sub (maj1 hd.site hd.dir) _ _) hv1)).1
              exact Finset.mem_product.mpr ⟨by simp [hv'], Finset.mem_univ _⟩
            · have hv' := Finset.mem_singleton.mp (Finset.mem_product.mp ((hq2_bits ▸ colLayerSet_sub (maj2 hd.site hd.dir) _ _) hv2)).1
              exact Finset.mem_product.mpr ⟨by simp [hv'], Finset.mem_univ _⟩
          have hreach1 : ∀ (m1 : Mark), Mark0.le m1.toMark0 (colMark hd.dir (favorableMaj m) q1.1.2.1 q1.1.2.2) = true →
              ∀ j : Fin 2, hasLayer hd.dir m1.toMark0 j = true →
                openPath layerAdjacent (fun v ↦ v ∈ insertRoot (a.η ∪ (q1.1.1 ∪ q2.1.1 ∪ p2.1.1))) ((0, 0), 0)
                  (maj1 hd.site hd.dir, j) := fun m1 hle1 j hj ↦
            colMark_reachable_maj (Or.inl rfl)
              (fun l hl ↦ openPath_mono hsub_occ (hhd_reach l hl))
              (fun hb0 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
                  (hq1_bits ▸ (mem_colLayerSet_zero _ _ _).mpr hb0))))))
              (fun hb1 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
                  (hq1_bits ▸ (mem_colLayerSet_one _ _ _).mpr hb1))))))
              (hasLayer_mono hle1 hj)
          have hreach2 : ∀ (m2 : Mark), Mark0.le m2.toMark0 (colMark hd.dir (favorableMaj m) q2.1.2.1 q2.1.2.2) = true →
              ∀ j : Fin 2, hasLayer hd.dir m2.toMark0 j = true →
                openPath layerAdjacent (fun v ↦ v ∈ insertRoot (a.η ∪ (q1.1.1 ∪ q2.1.1 ∪ p2.1.1))) ((0, 0), 0)
                  (maj2 hd.site hd.dir, j) := fun m2 hle2 j hj ↦
            colMark_reachable_maj (Or.inr rfl)
              (fun l hl ↦ openPath_mono hsub_occ (hhd_reach l hl))
              (fun hb0 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
                  (hq2_bits ▸ (mem_colLayerSet_zero _ _ _).mpr hb0))))))
              (fun hb1 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
                  (hq2_bits ▸ (mem_colLayerSet_one _ _ _).mpr hb1))))))
              (hasLayer_mono hle2 hj)
          have hshared := lemma1_shared_majority hd.site hd.dir
          have htoFin : ([maj1 hd.site hd.dir, maj2 hd.site hd.dir] : List Site).toFinset =
              {maj1 hd.site hd.dir, maj2 hd.site hd.dir} := by simp
          rw [htoFin]
          cases ho1 : o1.toOption with
          | none =>
            cases ho2 : o2.toOption with
            | none =>
              simp only [pairOutEntry, ho1, ho2]
              exact ⟨hη_sub12, by simp, by simp, by simp, by simp, rfl, by simp, by simp⟩
            | some m2 =>
              have hm2 : m2.toMark0 = o2 := by cases o2 <;> simp [Mark0.toOption] at ho2 <;> subst ho2 <;> rfl
              simp only [pairOutEntry, ho1, ho2]
              refine ⟨hη_sub12, by simp [Finset.subset_iff], by simp,
                by simp [isParentOf_maj2],
                fun z hz ↦ ⟨⟨maj2 hd.site hd.dir, hd.dir, .F⟩, by simp, (Finset.mem_singleton.mp hz).symm⟩,
                rfl, fun i hi hL ↦ by simp at hi; subst hi; simp at hL,
                fun i hi _ j hj ↦ by
                  simp at hi; subst hi; exact hreach2 m2 (hm2 ▸ hle.2) j hj⟩
          | some m1 =>
            have hm1 : m1.toMark0 = o1 := by cases o1 <;> simp [Mark0.toOption] at ho1 <;> subst ho1 <;> rfl
            cases ho2 : o2.toOption with
            | none =>
              simp only [pairOutEntry, ho1, ho2]
              refine ⟨hη_sub12, by simp [Finset.subset_iff], by simp,
                by simp [isParentOf_maj1],
                fun z hz ↦ ⟨⟨maj1 hd.site hd.dir, hd.dir, .F⟩, by simp, (Finset.mem_singleton.mp hz).symm⟩,
                rfl, fun i hi hL ↦ by simp at hi; subst hi; simp at hL,
                fun i hi _ j hj ↦ by
                  simp at hi; subst hi; exact hreach1 m1 (hm1 ▸ hle.1) j hj⟩
            | some m2 =>
              have hm2 : m2.toMark0 = o2 := by cases o2 <;> simp [Mark0.toOption] at ho2 <;> subst ho2 <;> rfl
              cases ord
              · simp only [pairOutEntry, ho1, ho2, Bool.false_eq_true, ↓reduceIte]
                refine ⟨hη_sub12, Finset.Subset.rfl, by simp [hy12.symm],
                  fun q hq' ↦ by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
                    rcases hq' with rfl | rfl
                    · exact ⟨by simp, rfl, isParentOf_maj2 hd.site hd.dir⟩
                    · exact ⟨by simp, rfl, isParentOf_maj1 hd.site hd.dir⟩,
                  fun z hz ↦ by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl
                    · exact ⟨⟨maj1 hd.site hd.dir, hd.dir, .L⟩, by simp, rfl⟩
                    · exact ⟨⟨maj2 hd.site hd.dir, hd.dir, .F⟩, by simp, rfl⟩,
                  rfl,
                  fun i hi hL ↦ by
                    match i with
                    | 0 => simp at hL
                    | 1 => exact ⟨0, Nat.zero_lt_one, Or.inr hshared.1⟩
                    | i + 2 => simp at hi,
                  fun i hi _ j hj ↦ by
                    match i with
                    | 0 => exact hreach2 m2 (hm2 ▸ hle.2) j hj
                    | 1 => exact hreach1 m1 (hm1 ▸ hle.1) j hj
                    | i + 2 => simp at hi⟩
              · simp only [pairOutEntry, ho1, ho2, ↓reduceIte]
                refine ⟨hη_sub12, Finset.Subset.rfl, by simp [hy12],
                  fun q hq' ↦ by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
                    rcases hq' with rfl | rfl
                    · exact ⟨by simp, rfl, isParentOf_maj1 hd.site hd.dir⟩
                    · exact ⟨by simp, rfl, isParentOf_maj2 hd.site hd.dir⟩,
                  fun z hz ↦ by
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                    rcases hz with rfl | rfl
                    · exact ⟨⟨maj1 hd.site hd.dir, hd.dir, .F⟩, by simp, rfl⟩
                    · exact ⟨⟨maj2 hd.site hd.dir, hd.dir, .L⟩, by simp, rfl⟩,
                  rfl,
                  fun i hi hL ↦ by
                    match i with
                    | 0 => simp at hL
                    | 1 => exact ⟨0, Nat.zero_lt_one, Or.inl hshared.2⟩
                    | i + 2 => simp at hi,
                  fun i hi _ j hj ↦ by
                    match i with
                    | 0 => exact hreach1 m1 (hm1 ▸ hle.1) j hj
                    | 1 => exact hreach2 m2 (hm2 ▸ hle.2) j hj
                    | i + 2 => simp at hi⟩
        | _ :: _ :: _ :: _ => simp at hmaj_le
      -- Now extract structural & reachability properties of `p2` (minority)
      have hp2_prop :
          p2.1.1 ⊆ mins.toFinset ×ˢ Finset.univ ∧
          p2.1.2.1 ⊆ mins.toFinset ∧
          (p2.1.2.2.1.map QItem.site).Nodup ∧
          (∀ q ∈ p2.1.2.2.1, q.site ∈ p2.1.2.1 ∧ q.dir = !hd.dir ∧ isParentOf hd.site q.site q.dir ∧
            (maj1 q.site q.dir ∈ a.st.assigned ∨ maj2 q.site q.dir ∈ a.st.assigned)) ∧
          (∀ z ∈ p2.1.2.1, ∃ q ∈ p2.1.2.2.1, q.site = z) ∧
          p2.1.2.2.2.length = p2.1.2.2.1.length ∧
          (∀ (i : ℕ) (hi : i < p2.1.2.2.1.length) (hm2 : i < p2.1.2.2.2.length),
            ∀ j : Fin 2, hasLayer p2.1.2.2.1[i].dir p2.1.2.2.2[i].toMark0 j = true →
              openPath layerAdjacent (fun v ↦ v ∈ insertRoot (a.η ∪ (p1.1.1 ∪ p2.1.1))) ((0, 0), 0)
                (p2.1.2.2.1[i].site, j)) := by
        obtain ⟨par, hpar_exp, hpar_par⟩ := hv.pub.queue_parent hd hhd_mem
        have hpar_nbr : neighbors par ⊆ a.st.assigned := hv.pub.expanded_nbrs par hpar_exp
        have hpar_ass : par ∈ a.st.assigned := hv.pub.succ_sub_ass (hv.pub.expanded_sub_succ hpar_exp)
        match hmins_eq : mins with
        | [] =>
          simp only [stepMin, List.mem_singleton] at hp2
          subst hp2
          refine ⟨by simp, by simp, by simp, by simp, by simp, rfl, by simp⟩
        | [ym] =>
          have hym_filt : ym ∈ minSlots a.st.assigned hd.site hd.dir := by change ym ∈ mins; rw [hmins_eq]; exact List.mem_cons_self ..
          simp only [minSlots, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
            decide_eq_true_eq] at hym_filt
          have hym_par : isParentOf hd.site ym (!hd.dir) := by
            rcases hym_filt.1 with rfl | rfl
            · exact isParentOf_min1 hd.site hd.dir
            · exact isParentOf_min2 hd.site hd.dir
          have hym_slot : maj1 ym (!hd.dir) ∈ a.st.assigned ∨ maj2 ym (!hd.dir) ∈ a.st.assigned :=
            lemma1_minority hpar_nbr hpar_par hym_filt.1 hym_filt.2 hpar_ass
          simp only [stepMin, mem_bindDist_iff, mem_mapDist_iff] at hp2
          rcases hp2 with ⟨qm, hqm, _, ⟨outm, houtm, rfl⟩, rfl⟩
          have hne_outm : outm.2 ≠ 0 := right_ne_zero_of_mul hne2
          have hqm_bits : qm.1.1 = colLayerSet ym qm.1.2.1 qm.1.2.2 := by
            simp only [exposeCol, List.mem_cons, List.not_mem_nil, or_false] at hqm
            rcases hqm with rfl | rfl | rfl | rfl <;> rfl
          simp only [singleOutDist, List.mem_cons, List.not_mem_nil, or_false] at houtm
          rcases houtm with rfl | rfl | rfl | rfl
          · refine ⟨by simpa [hmins_eq, hqm_bits] using colLayerSet_sub ym _ _,
              by simp, by simp, by simp, by simp, rfl, by simp⟩
          · have hle := minKernel_monotone hd.typ m.isW (colMark (!hd.dir) (favorableMin m) qm.1.2.1 qm.1.2.2) .W (fun h0 ↦ hne_outm (by simp [h0]))
            refine ⟨by simpa [hmins_eq, hqm_bits] using colLayerSet_sub ym _ _,
              by simp, by simp,
              by simp [hym_par, hym_slot],
              fun z hz ↦ ⟨⟨ym, !hd.dir, .L⟩, by simp, (Finset.mem_singleton.mp hz).symm⟩,
              rfl, fun i hi _ j hj ↦ by
                simp at hi; subst hi
                refine colMark_reachable_min hym_filt.1
                  (fun l hl ↦ openPath_mono hsub_occ (hhd_reach l hl))
                  (fun hb0 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_union_right _ (Finset.mem_union_right _
                      (hqm_bits ▸ (mem_colLayerSet_zero ym _ _).mpr hb0)))))
                  (fun hb1 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_union_right _ (Finset.mem_union_right _
                      (hqm_bits ▸ (mem_colLayerSet_one ym _ _).mpr hb1)))))
                  (hasLayer_mono hle hj)⟩
          · have hle := minKernel_monotone hd.typ m.isW (colMark (!hd.dir) (favorableMin m) qm.1.2.1 qm.1.2.2) .S (fun h0 ↦ hne_outm (by simp [h0]))
            refine ⟨by simpa [hmins_eq, hqm_bits] using colLayerSet_sub ym _ _,
              by simp, by simp,
              by simp [hym_par, hym_slot],
              fun z hz ↦ ⟨⟨ym, !hd.dir, .L⟩, by simp, (Finset.mem_singleton.mp hz).symm⟩,
              rfl, fun i hi _ j hj ↦ by
                simp at hi; subst hi
                refine colMark_reachable_min hym_filt.1
                  (fun l hl ↦ openPath_mono hsub_occ (hhd_reach l hl))
                  (fun hb0 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_union_right _ (Finset.mem_union_right _
                      (hqm_bits ▸ (mem_colLayerSet_zero ym _ _).mpr hb0)))))
                  (fun hb1 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_union_right _ (Finset.mem_union_right _
                      (hqm_bits ▸ (mem_colLayerSet_one ym _ _).mpr hb1)))))
                  (hasLayer_mono hle hj)⟩
          · have hle := minKernel_monotone hd.typ m.isW (colMark (!hd.dir) (favorableMin m) qm.1.2.1 qm.1.2.2) .C (fun h0 ↦ hne_outm (by simp [h0]))
            refine ⟨by simpa [hmins_eq, hqm_bits] using colLayerSet_sub ym _ _,
              by simp, by simp,
              by simp [hym_par, hym_slot],
              fun z hz ↦ ⟨⟨ym, !hd.dir, .L⟩, by simp, (Finset.mem_singleton.mp hz).symm⟩,
              rfl, fun i hi _ j hj ↦ by
                simp at hi; subst hi
                refine colMark_reachable_min hym_filt.1
                  (fun l hl ↦ openPath_mono hsub_occ (hhd_reach l hl))
                  (fun hb0 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_union_right _ (Finset.mem_union_right _
                      (hqm_bits ▸ (mem_colLayerSet_zero ym _ _).mpr hb0)))))
                  (fun hb1 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_union_right _ (Finset.mem_union_right _
                      (hqm_bits ▸ (mem_colLayerSet_one ym _ _).mpr hb1)))))
                  (hasLayer_mono hle hj)⟩
        | _ :: _ :: _ => simp at hmin_le
      -- Now assemble `ValidAtom n (k + 1)` from `hp1_prop` and `hp2_prop`!
      rcases hp1_prop with ⟨h1_η, h1_S, h1_nd, h1_q, h1_su, h1_ml, h1_slot, h1_reach⟩
      rcases hp2_prop with ⟨h2_η, h2_S, h2_nd, h2_q, h2_su, h2_ml, h2_reach⟩
      have hfresh_ass : ∀ y ∈ majs ++ mins, y ∉ a.st.assigned := by
        intro y hy
        have hne0 : y ≠ (0, 0) := fun h ↦ not_origin_mem_boxR n (h ▸ (hbox_fresh y hy).1)
        intro ha; exact (hbox_fresh y hy).2 (Finset.mem_sdiff.mpr ⟨ha, Finset.notMem_singleton.mpr hne0⟩)
      have hnew_fresh : ∀ q ∈ p1.1.2.2.1 ++ p2.1.2.2.1, q.site ∉ a.st.assigned := by
        intro q hq'
        rcases List.mem_append.mp hq' with hq1 | hq2
        · exact hfresh_ass q.site (List.mem_append_left _ (List.mem_toFinset.mp (h1_S (h1_q q hq1).1)))
        · exact hfresh_ass q.site (List.mem_append_right _ (List.mem_toFinset.mp (h2_S (h2_q q hq2).1)))
      have hrest_ass : ∀ q ∈ rest, q.site ∈ a.st.assigned := fun q hq' ↦
        hv.pub.succ_sub_ass (hv.pub.queue_sub_succ q (hq ▸ List.mem_cons_of_mem _ hq'))
      have hrest_nd : (rest.map QItem.site).Nodup := by
        have := hv.pub.queue_nodup; rw [hq, List.map_cons, List.nodup_cons] at this; exact this.2
      have hhd_not_rest : hd.site ∉ rest.map QItem.site := by
        have := hv.pub.queue_nodup; rw [hq, List.map_cons, List.nodup_cons] at this; exact this.1
      have hdisj_12 : ∀ z ∈ p1.1.2.2.1.map QItem.site, ∀ z' ∈ p2.1.2.2.1.map QItem.site, z ≠ z' := by
        intro z hz1 z' hz2 heq
        rw [List.mem_map] at hz1 hz2
        rcases hz1 with ⟨q1, hq1, rfl⟩; rcases hz2 with ⟨q2, hq2, rfl⟩
        have hm1 : q1.site ∈ majs := List.mem_toFinset.mp (h1_S (h1_q q1 hq1).1)
        have hm2 : q2.site ∈ mins := List.mem_toFinset.mp (h2_S (h2_q q2 hq2).1)
        exact (List.nodup_append.mp hnodup).2.2 q1.site hm1 q2.site hm2 heq
      have hnew_nd : ((p1.1.2.2.1 ++ p2.1.2.2.1).map QItem.site).Nodup := by
        rw [List.map_append, List.nodup_append]
        exact ⟨h1_nd, h2_nd, hdisj_12⟩
      have hq_nd : ((rest ++ (p1.1.2.2.1 ++ p2.1.2.2.1)).map QItem.site).Nodup := by
        rw [List.map_append, List.nodup_append]
        refine ⟨hrest_nd, hnew_nd, fun z hz1 z' hz2 heq ↦ ?_⟩
        rw [List.mem_map] at hz1 hz2
        rcases hz1 with ⟨q1, hq1, rfl⟩; rcases hz2 with ⟨q2, hq2, rfl⟩
        exact hnew_fresh q2 hq2 (heq ▸ hrest_ass q1 hq1)
      have hexp_card : (insert hd.site a.st.expanded).card = k + 2 := by
        rw [Finset.card_insert_of_notMem hhd_not_exp]
        rcases hv.pub.expanded_card_or_empty with hemp | hc
        · rw [hq] at hemp; simp at hemp
        · omega
      have hmlen_rest : ms.length = rest.length := by
        have := hv.marks_len; simp [hq, hm] at this; exact this
      refine ⟨⟨by omega,
        Finset.mem_insert_of_mem hv.pub.origin_expanded,
        Finset.insert_subset (Finset.mem_union_left _ (hv.pub.queue_sub_succ hd hhd_mem))
          (hv.pub.expanded_sub_succ.trans Finset.subset_union_left),
        Finset.union_subset (hv.pub.succ_sub_ass.trans Finset.subset_union_left)
          (by
            rw [hunion]
            refine Finset.union_subset
              (h1_S.trans (Finset.Subset.trans (fun z hz ↦ by simp at hz ⊢; exact Or.inl hz) Finset.subset_union_right))
              (h2_S.trans (Finset.Subset.trans (fun z hz ↦ by simp at hz ⊢; exact Or.inr hz) Finset.subset_union_right))),
        Finset.union_subset (hv.pub.ass_sub_ball.trans (ball_mono (by omega)))
          (neighbors_subset_ball_succ hhd_ball),
        fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact Finset.subset_union_right
          · exact (hv.pub.expanded_nbrs z hz').trans Finset.subset_union_left,
        hq_nd,
        fun q hq' hmem ↦ by
          rcases Finset.mem_insert.mp hmem with heq | hexp'
          · rcases List.mem_append.mp hq' with hr | hn
            · exact hhd_not_rest (List.mem_map.mpr ⟨q, hr, heq⟩)
            · exact hnew_fresh q hn (heq ▸ hv.pub.succ_sub_ass (hv.pub.queue_sub_succ hd hhd_mem))
          · rcases List.mem_append.mp hq' with hr | hn
            · exact hv.pub.queue_disj_expanded q (hq ▸ List.mem_cons_of_mem _ hr) hexp'
            · exact hnew_fresh q hn (hv.pub.succ_sub_ass (hv.pub.expanded_sub_succ hexp')),
        fun q hq' ↦ by
          rcases List.mem_append.mp hq' with hr | hn
          · exact Finset.mem_union_left _ (hv.pub.queue_sub_succ q (hq ▸ List.mem_cons_of_mem _ hr))
          · rcases List.mem_append.mp hn with h1 | h2
            · exact Finset.mem_union_right _ (Finset.mem_union_left _ (h1_q q h1).1)
            · exact Finset.mem_union_right _ (Finset.mem_union_right _ (h2_q q h2).1),
        fun z hz ↦ by
          rcases Finset.mem_union.mp hz with hz1 | hz2
          · rcases hv.pub.succ_eq_union z hz1 with hexp' | ⟨q, hq', rfl⟩
            · exact Or.inl (Finset.mem_insert_of_mem hexp')
            · rw [hq] at hq'
              rcases List.mem_cons.mp hq' with rfl | hr
              · exact Or.inl (Finset.mem_insert_self _ _)
              · exact Or.inr ⟨q, List.mem_append_left _ hr, rfl⟩
          · rcases Finset.mem_union.mp hz2 with h1 | h2
            · obtain ⟨q, hq', rfl⟩ := h1_su z h1
              exact Or.inr ⟨q, List.mem_append_right _ (List.mem_append_left _ hq'), rfl⟩
            · obtain ⟨q, hq', rfl⟩ := h2_su z h2
              exact Or.inr ⟨q, List.mem_append_right _ (List.mem_append_right _ hq'), rfl⟩,
        fun q hq' ↦ by
          rcases List.mem_append.mp hq' with hr | hn
          · obtain ⟨p', hp', hpar'⟩ := hv.pub.queue_parent q (hq ▸ List.mem_cons_of_mem _ hr)
            exact ⟨p', Finset.mem_insert_of_mem hp', hpar'⟩
          · rcases List.mem_append.mp hn with h1 | h2
            · exact ⟨hd.site, Finset.mem_insert_self _ _, (h1_q q h1).2.2⟩
            · exact ⟨hd.site, Finset.mem_insert_self _ _, (h2_q q h2).2.2.1⟩,
        queueSlotInv_step (hq ▸ hv.pub.queue_slot) (fun i hi hL ↦ by
          by_cases hlt : i < p1.1.2.2.1.length
          · have hget : (p1.1.2.2.1 ++ p2.1.2.2.1)[i] = p1.1.2.2.1[i] := List.getElem_append_left hlt
            rw [hget] at hL ⊢
            obtain ⟨j, hj, hnbr⟩ := h1_slot i hlt hL
            refine Or.inr ⟨j, hj, ?_⟩
            have hgetj : (p1.1.2.2.1 ++ p2.1.2.2.1)[j]'(by simp; omega) = p1.1.2.2.1[j] :=
              List.getElem_append_left (by omega)
            simpa [hgetj] using hnbr
          · have hge : p1.1.2.2.1.length ≤ i := Nat.le_of_not_lt hlt
            have hi' : i - p1.1.2.2.1.length < p2.1.2.2.1.length := by simp at hi; omega
            have hget : (p1.1.2.2.1 ++ p2.1.2.2.1)[i] = p2.1.2.2.1[i - p1.1.2.2.1.length] :=
              List.getElem_append_right hge
            rw [hget]
            have hq2 := h2_q _ (List.getElem_mem hi')
            exact Or.inl (hq2.2.2.2.imp (Finset.mem_union_left _) (Finset.mem_union_left _))),
        Or.inr hexp_card⟩,
        by simp [hmlen_rest, h1_ml, h2_ml],
        by
          have hAL : assignedLayer ⟨a.st.assigned ∪ neighbors hd.site, a.st.successes ∪ (p1.1.2.1 ∪ p2.1.2.1),
              insert hd.site a.st.expanded, rest ++ (p1.1.2.2.1 ++ p2.1.2.2.1)⟩ =
              (assignedNonRoot a.st ∪ (majs ++ mins).toFinset) ×ˢ Finset.univ := by
            simp only [assignedLayer]; congr 1
          rw [hAL]
          intro v hv'
          rcases Finset.mem_union.mp hv' with hv1 | hv2
          · have := hv.η_sub hv1; simp [assignedLayer] at this ⊢; exact Or.inl this
          · rcases Finset.mem_union.mp hv2 with h1 | h2
            · have := h1_η h1; simp at this ⊢; exact Or.inr (Or.inl this)
            · have := h2_η h2; simp at this ⊢; exact Or.inr (Or.inr this),
        fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · obtain ⟨j, hj⟩ := exists_hasLayer hd.dir m
            exact ⟨j, openPath_mono hsub_occ (hhd_reach j hj)⟩
          · obtain ⟨j, hj⟩ := hv.expanded_reach z hz'
            exact ⟨j, openPath_mono hsub_occ hj⟩,
        fun i hi hm' j hj ↦ by
          dsimp only at hi hm' hj ⊢
          by_cases hlt : i < rest.length
          · have hgetq : (rest ++ (p1.1.2.2.1 ++ p2.1.2.2.1))[i] = rest[i] := List.getElem_append_left hlt
            have hgetm : (ms ++ (p1.1.2.2.2 ++ p2.1.2.2.2))[i] = ms[i]'(by omega) :=
              List.getElem_append_left (by omega)
            rw [hgetq, hgetm] at hj
            rw [hgetq]
            have hprev := hv.queue_reach (i + 1) (by simp [hq]; omega) (by simp [hm]; omega) j
            simp only [hq, hm, List.getElem_cons_succ] at hprev
            exact openPath_mono hsub_occ (hprev hj)
          · have hge : rest.length ≤ i := Nat.le_of_not_lt hlt
            set idx := i - rest.length
            have hidx_q : idx < (p1.1.2.2.1 ++ p2.1.2.2.1).length := by
              simp only [List.length_append] at hi ⊢; omega
            have hidx_m : idx < (p1.1.2.2.2 ++ p2.1.2.2.2).length := by
              simp only [List.length_append, hmlen_rest] at hm' ⊢; omega
            have hgetq : (rest ++ (p1.1.2.2.1 ++ p2.1.2.2.1))[i] = (p1.1.2.2.1 ++ p2.1.2.2.1)[idx] :=
              List.getElem_append_right hge
            have hgetm : (ms ++ (p1.1.2.2.2 ++ p2.1.2.2.2))[i] = (p1.1.2.2.2 ++ p2.1.2.2.2)[idx] := by
              have h1 := List.getElem_append_right (as := ms) (bs := p1.1.2.2.2 ++ p2.1.2.2.2) (i := i)
                (by omega) (h₂ := hm')
              simpa [idx, hmlen_rest] using h1
            rw [hgetq, hgetm] at hj
            rw [hgetq]
            by_cases hlt1 : idx < p1.1.2.2.1.length
            · have hq1 : (p1.1.2.2.1 ++ p2.1.2.2.1)[idx] = p1.1.2.2.1[idx] :=
                List.getElem_append_left hlt1
              have hm1 : (p1.1.2.2.2 ++ p2.1.2.2.2)[idx] = p1.1.2.2.2[idx]'(by omega) :=
                List.getElem_append_left (by omega)
              rw [hq1, hm1] at hj
              rw [hq1]
              exact h1_reach idx hlt1 (by omega) j hj
            · have hge1 : p1.1.2.2.1.length ≤ idx := Nat.le_of_not_lt hlt1
              have hq2 : (p1.1.2.2.1 ++ p2.1.2.2.1)[idx] = p2.1.2.2.1[idx - p1.1.2.2.1.length]'(by simp at hidx_q; omega) :=
                List.getElem_append_right hge1
              have hm2 : (p1.1.2.2.2 ++ p2.1.2.2.2)[idx] =
                  p2.1.2.2.2[idx - p1.1.2.2.1.length]'(by simp [h1_ml] at hidx_m; omega) := by
                have h2 := List.getElem_append_right (as := p1.1.2.2.2) (bs := p2.1.2.2.2) (i := idx)
                  (by omega) (h₂ := hidx_m)
                simpa [h1_ml] using h2
              rw [hq2, hm2] at hj
              rw [hq2]
              exact h2_reach (idx - p1.1.2.2.1.length) (by simp at hidx_q; omega) (by simp [h1_ml] at hidx_m; omega) j hj⟩

theorem validAtom_atomDist (n : ℕ) : ∀ k ≤ n, ∀ x ∈ atomDist k, x.2 ≠ 0 → ValidAtom n k x.1 := by
  intro k
  induction k with
  | zero => intro _ x hx hne; exact validAtom_init n x hx hne
  | succ k ih =>
    intro hk x hx hne
    simp only [atomDist, mem_bindDist_iff] at hx
    rcases hx with ⟨a, ha, y, hy, rfl⟩
    exact validAtom_advance (by omega) (ih (by omega) a ha (left_ne_zero_of_mul hne)) y hy (right_ne_zero_of_mul hne)

/-! #### Inductive proof of the 3 distributional invariants -/

/-- Layer marginal invariant for `atomDist k` (`k ≤ n`). -/
theorem atomDist_layerMarginal (n : ℕ) : ∀ k ≤ n, ∀ η : Finset LayerSite,
    expect (atomDist k) (fun a ↦
      if a.η = η ∩ assignedLayer a.st then
        History.prodMass (p₀Rat : ℝ) (layerBoxR n \ assignedLayer a.st)
          (η \ assignedLayer a.st)
      else 0) =
    History.prodMass (p₀Rat : ℝ) (layerBoxR n) η := by
  intro k
  induction k with
  | zero =>
    intro _ η
    exact foldRoot_layerMarginal n rootNbrs rootNbrs_nodup (rootNbrs_mem_boxR n) η
  | succ k ih =>
    intro hk η
    simp only [atomDist, expect_bindDist]
    have hstep : ∀ x ∈ atomDist k, x.2 ≠ 0 →
        expect (advanceAtom x.1) (fun a' ↦
          if a'.η = η ∩ assignedLayer a'.st then
            History.prodMass (p₀Rat : ℝ) (layerBoxR n \ assignedLayer a'.st)
              (η \ assignedLayer a'.st)
          else 0) =
        if x.1.η = η ∩ assignedLayer x.1.st then
          History.prodMass (p₀Rat : ℝ) (layerBoxR n \ assignedLayer x.1.st)
            (η \ assignedLayer x.1.st)
        else 0 := by
      intro x hx hne
      have hv := validAtom_atomDist n k (by omega) x hx hne
      unfold advanceAtom
      cases hq : x.1.st.queue with
      | nil => simp [expect]
      | cons hd rest =>
        cases hm : x.1.marks with
        | nil => have := hv.marks_len; simp [hq, hm] at this
        | cons m ms =>
          have hprops := majSlots_minSlots_props hv.pub hq (by omega)
          rcases hprops with ⟨hmaj_le, _, hmin_le, hnodup, hbox_fresh, _, hnonroot⟩
          simp only [expect_mapDist]
          have hAL : ∀ S q,
              assignedLayer ⟨x.1.st.assigned ∪ neighbors hd.site, S, insert hd.site x.1.st.expanded, q⟩ =
                (assignedNonRoot x.1.st ∪ (majSlots x.1.st.assigned hd.site hd.dir ++
                  minSlots x.1.st.assigned hd.site hd.dir).toFinset) ×ˢ Finset.univ := fun S q ↦ by
            simp only [assignedLayer]; congr 1
          simp_rw [hAL]
          exact expect_stepBatch_layerMarginal n hd.typ hd.dir m
            (assignedNonRoot_sub_boxR hv.pub) hnodup hmaj_le hmin_le
            (fun y hy ↦ (hbox_fresh y hy).1) (fun y hy ↦ (hbox_fresh y hy).2) hv.η_sub
    trans expect (atomDist k) (fun a ↦
      if a.η = η ∩ assignedLayer a.st then
        History.prodMass (p₀Rat : ℝ) (layerBoxR n \ assignedLayer a.st) (η \ assignedLayer a.st)
      else 0)
    · exact expect_congr hstep
    · exact ih (by omega) η

/-- ValidPub holds on `pubDist k` (derived directly from `atomDist` via coupling-to-public,
or proved simultaneously). Here we prove `atomDist_eq_pubDist_marks` and `ValidPub` on `pubDist`
together by induction on `k ≤ n`. -/
theorem atomDist_pushforward_and_validPub (n : ℕ) : ∀ k ≤ n,
    (∀ x ∈ pubDist k, x.2 ≠ 0 → ValidPub n k x.1) ∧
    (∀ f : PubState → List Mark → ℝ,
      expect (atomDist k) (fun a ↦ f a.st a.marks) =
      expect (pubDist k) (fun st ↦ expect (marksDist st.queue) (fun ms ↦ f st ms))) := by
  intro k
  induction k with
  | zero =>
    intro _
    have hpush : ∀ f : PubState → List Mark → ℝ,
        expect (atomDist 0) (fun a ↦ f a.st a.marks) =
        expect (pubDist 0) (fun st ↦ expect (marksDist st.queue) (fun ms ↦ f st ms)) :=
      fun f ↦ foldRoot_pushforward rootNbrs f
    refine ⟨?_, hpush⟩
    intro x hx hne
    by_contra hnot
    have h0 : expect (atomDist 0) (fun a ↦ if a.st = x.1 then (1 : ℝ) else 0) = 0 := by
      have hc : ∀ a ∈ atomDist 0, a.2 ≠ 0 → (if a.1.st = x.1 then (1 : ℝ) else 0) = 0 := by
        intro a ha hane
        have hv := validAtom_init n a ha hane
        simp only [ite_eq_right_iff, one_ne_zero, imp_false]
        intro heq; exact hnot (heq ▸ hv.pub)
      rw [expect_congr (g := fun _ ↦ 0) hc, expect_zero]
    have hpos := expect_pos_of_mem (distNonneg_pubDist 0) hx hne
    have heq := hpush (fun st _ ↦ if st = x.1 then (1 : ℝ) else 0)
    have hconst : ∀ st : PubState,
        expect (marksDist st.queue) (fun _ ↦ if st = x.1 then (1 : ℝ) else 0) =
        if st = x.1 then (1 : ℝ) else 0 := fun st ↦ by
      rw [expect_const, expect_marksDist_one, one_mul]
    simp_rw [hconst] at heq
    linarith
  | succ k ih =>
    intro hk
    obtain ⟨hpub_k, hpush_k⟩ := ih (by omega)
    have hpush_succ : ∀ f : PubState → List Mark → ℝ,
        expect (atomDist (k + 1)) (fun a ↦ f a.st a.marks) =
        expect (pubDist (k + 1)) (fun st ↦ expect (marksDist st.queue) (fun ms ↦ f st ms)) := by
      intro f
      simp only [atomDist, pubDist, expect_bindDist]
      let g : PubState → List Mark → ℝ := fun st ms ↦
        expect (advanceAtom ⟨st, ∅, ms⟩) (fun a' ↦ f a'.st a'.marks)
      have hdep : ∀ a : Atom,
          expect (advanceAtom a) (fun a' ↦ f a'.st a'.marks) = g a.st a.marks := by
        intro a
        unfold g advanceAtom
        cases a.st.queue with
        | nil => simp [expect]
        | cons hd rest =>
          cases hm : a.marks with
          | nil => simp [expect, hm]
          | cons m ms => simp only [expect_mapDist]
      simp_rw [hdep]
      rw [hpush_k g]
      refine expect_congr fun x hx hne ↦ ?_
      have hv := hpub_k x hx hne
      unfold advancePub
      cases hq : x.1.queue with
      | nil =>
        simp only [g, advanceAtom, hq, expect_cons, expect_nil, add_zero, one_mul, marksDist]
      | cons hd rest =>
        have hprops := majSlots_minSlots_props hv hq (by omega)
        rcases hprops with ⟨hmaj_le, hmaj_L, hmin_le, _, _, _, _⟩
        rw [expect_marksDist_cons]
        simp only [g, advanceAtom, hq, expect_mapDist]
        rw [expect_swap]
        have hinner : ∀ ms : List Mark,
            expect (markDist hd.typ) (fun m ↦
              expect (stepBatch hd.typ hd.dir m
                (majSlots x.1.assigned hd.site hd.dir) (minSlots x.1.assigned hd.site hd.dir))
                (fun p ↦ f ⟨x.1.assigned ∪ neighbors hd.site, x.1.successes ∪ p.2.1,
                  insert hd.site x.1.expanded, rest ++ p.2.2.1⟩ (ms ++ p.2.2.2))) =
            expect (pubStepBatch hd.dir
              (majSlots x.1.assigned hd.site hd.dir) (minSlots x.1.assigned hd.site hd.dir))
              (fun p ↦ expect (marksDist p.2) fun ms2 ↦
                f ⟨x.1.assigned ∪ neighbors hd.site, x.1.successes ∪ p.1,
                  insert hd.site x.1.expanded, rest ++ p.2⟩ (ms ++ ms2)) := fun ms ↦
          expect_stepBatch_pushforward hmaj_le hmaj_L hmin_le (fun S nq nm ↦
            f ⟨x.1.assigned ∪ neighbors hd.site, x.1.successes ∪ S,
              insert hd.site x.1.expanded, rest ++ nq⟩ (ms ++ nm))
        simp_rw [hinner]
        rw [expect_swap]
        congr 1; funext p
        rw [expect_marksDist_append]
    refine ⟨?_, hpush_succ⟩
    intro x hx hne
    by_contra hnot
    have h0 : expect (atomDist (k + 1)) (fun a ↦ if a.st = x.1 then (1 : ℝ) else 0) = 0 := by
      have hc : ∀ a ∈ atomDist (k + 1), a.2 ≠ 0 → (if a.1.st = x.1 then (1 : ℝ) else 0) = 0 := by
        intro a ha hane
        have hv := validAtom_atomDist n (k + 1) hk a ha hane
        simp only [ite_eq_right_iff, one_ne_zero, imp_false]
        intro heq; exact hnot (heq ▸ hv.pub)
      rw [expect_congr (g := fun _ ↦ 0) hc, expect_zero]
    have hpos := expect_pos_of_mem (distNonneg_pubDist (k + 1)) hx hne
    have heq := hpush_succ (fun st _ ↦ if st = x.1 then (1 : ℝ) else 0)
    have hconst : ∀ st : PubState,
        expect (marksDist st.queue) (fun _ ↦ if st = x.1 then (1 : ℝ) else 0) =
        if st = x.1 then (1 : ℝ) else 0 := fun st ↦ by
      rw [expect_const, expect_marksDist_one, one_mul]
    simp_rw [hconst] at heq
    linarith

/-- Comparison marginal invariant for `pubDist k` (`k ≤ n`). -/
theorem pubDist_compMarginal (n : ℕ) : ∀ k ≤ n, ∀ ξ : Finset Site,
    expect (pubDist k) (fun st ↦
      if st.successes \ {(0, 0)} = ξ ∩ assignedNonRoot st then
        History.prodMass (q₀Rat : ℝ) (boxR n \ assignedNonRoot st)
          (ξ \ assignedNonRoot st)
      else 0) =
    History.prodMass (q₀Rat : ℝ) (boxR n) ξ := by
  intro k
  induction k with
  | zero =>
    intro _ ξ
    exact foldRoot_compMarginal n rootNbrs rootNbrs_nodup (rootNbrs_mem_boxR n) ξ
  | succ k ih =>
    intro hk ξ
    simp only [pubDist, expect_bindDist]
    have hstep : ∀ x ∈ pubDist k, x.2 ≠ 0 →
        expect (advancePub x.1) (fun st' ↦
          if st'.successes \ {(0, 0)} = ξ ∩ assignedNonRoot st' then
            History.prodMass (q₀Rat : ℝ) (boxR n \ assignedNonRoot st')
              (ξ \ assignedNonRoot st')
          else 0) =
        if x.1.successes \ {(0, 0)} = ξ ∩ assignedNonRoot x.1 then
          History.prodMass (q₀Rat : ℝ) (boxR n \ assignedNonRoot x.1)
            (ξ \ assignedNonRoot x.1)
        else 0 := by
      intro x hx hne
      have hv := (atomDist_pushforward_and_validPub n k (by omega)).1 x hx hne
      unfold advancePub
      cases hq : x.1.queue with
      | nil => simp [expect]
      | cons hd rest =>
        have hprops := majSlots_minSlots_props hv hq (by omega)
        rcases hprops with ⟨hmaj_le, _, hmin_le, hnodup, hbox_fresh, _, hnonroot⟩
        simp only [expect_mapDist]
        have hA_eq : ∀ S q,
            assignedNonRoot ⟨x.1.assigned ∪ neighbors hd.site, S, insert hd.site x.1.expanded, q⟩ =
              assignedNonRoot x.1 ∪ (majSlots x.1.assigned hd.site hd.dir ++
                minSlots x.1.assigned hd.site hd.dir).toFinset := fun S q ↦ by
          simpa [assignedNonRoot] using hnonroot
        simp_rw [hA_eq]
        have hS_sub : x.1.successes \ {(0, 0)} ⊆ assignedNonRoot x.1 :=
          Finset.sdiff_subset_sdiff hv.succ_sub_ass Finset.Subset.rfl
        have hcongr_p : ∀ p ∈ pubStepBatch hd.dir (majSlots x.1.assigned hd.site hd.dir)
            (minSlots x.1.assigned hd.site hd.dir), p.2 ≠ 0 →
            (x.1.successes ∪ p.1.1) \ {(0, 0)} = (x.1.successes \ {(0, 0)}) ∪ p.1.1 := by
          intro p hp _
          simp only [pubStepBatch, mem_bindDist_iff, mem_mapDist_iff] at hp
          rcases hp with ⟨p1, hp1, _, ⟨p2, hp2, rfl⟩, rfl⟩
          have hp1_sub : p1.1.1 ⊆ (majSlots x.1.assigned hd.site hd.dir).toFinset :=
            pubStepMaj_S_sub hd.dir hmaj_le hp1
          have hp2_sub : p2.1.1 ⊆ (minSlots x.1.assigned hd.site hd.dir).toFinset := by
            match hms : minSlots x.1.assigned hd.site hd.dir with
            | [] => simp [hms, pubStepMin] at hp2; subst hp2; simp
            | [ym] => simp [hms, pubStepMin] at hp2; rcases hp2 with rfl | rfl <;> simp
            | _ :: _ :: _ => rw [hms] at hmin_le; simp at hmin_le
          ext z
          simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro ⟨h1 | (h1 | h1), hne0⟩
            · exact Or.inl ⟨h1, hne0⟩
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr h1)
          · rintro (⟨h1, hne0⟩ | (h1 | h1))
            · exact ⟨Or.inl h1, hne0⟩
            · have hz_box := (hbox_fresh z (List.mem_append_left _ (List.mem_toFinset.mp (hp1_sub h1)))).1
              exact ⟨Or.inr (Or.inl h1), fun h ↦ not_origin_mem_boxR n (h ▸ hz_box)⟩
            · have hz_box := (hbox_fresh z (List.mem_append_right _ (List.mem_toFinset.mp (hp2_sub h1)))).1
              exact ⟨Or.inr (Or.inr h1), fun h ↦ not_origin_mem_boxR n (h ▸ hz_box)⟩
        trans expect (pubStepBatch hd.dir (majSlots x.1.assigned hd.site hd.dir)
            (minSlots x.1.assigned hd.site hd.dir)) (fun p ↦
          if (x.1.successes \ {(0, 0)}) ∪ p.1 =
              ξ ∩ (assignedNonRoot x.1 ∪ (majSlots x.1.assigned hd.site hd.dir ++
                minSlots x.1.assigned hd.site hd.dir).toFinset) then
            History.prodMass (q₀Rat : ℝ)
              (boxR n \ (assignedNonRoot x.1 ∪ (majSlots x.1.assigned hd.site hd.dir ++
                minSlots x.1.assigned hd.site hd.dir).toFinset))
              (ξ \ (assignedNonRoot x.1 ∪ (majSlots x.1.assigned hd.site hd.dir ++
                minSlots x.1.assigned hd.site hd.dir).toFinset))
          else 0)
        · exact expect_congr fun p hp hne' ↦ by rw [hcongr_p p hp hne']
        · exact expect_pubStepBatch_compMarginal n hd.dir hnodup hmaj_le hmin_le
            (fun y hy ↦ (hbox_fresh y hy).1) (fun y hy ↦ (hbox_fresh y hy).2) hS_sub
    trans expect (pubDist k) (fun st ↦
      if st.successes \ {(0, 0)} = ξ ∩ assignedNonRoot st then
        History.prodMass (q₀Rat : ℝ) (boxR n \ assignedNonRoot st) (ξ \ assignedNonRoot st)
      else 0)
    · exact expect_congr hstep
    · exact ih (by omega) ξ

/-- Comparison marginal invariant for `atomDist k` (`k ≤ n`). -/
theorem atomDist_compMarginal (n : ℕ) (k : ℕ) (hk : k ≤ n) (ξ : Finset Site) :
    expect (atomDist k) (fun a ↦
      if a.st.successes \ {(0, 0)} = ξ ∩ assignedNonRoot a.st then
        History.prodMass (q₀Rat : ℝ) (boxR n \ assignedNonRoot a.st)
          (ξ \ assignedNonRoot a.st)
      else 0) =
    History.prodMass (q₀Rat : ℝ) (boxR n) ξ := by
  have hpush := (atomDist_pushforward_and_validPub n k hk).2
    (fun st _ ↦ if st.successes \ {(0, 0)} = ξ ∩ assignedNonRoot st then
      History.prodMass (q₀Rat : ℝ) (boxR n \ assignedNonRoot st)
        (ξ \ assignedNonRoot st)
    else 0)
  rw [hpush]
  have hconst : ∀ st : PubState,
      expect (marksDist st.queue) (fun _ ↦
        if st.successes \ {(0, 0)} = ξ ∩ assignedNonRoot st then
          History.prodMass (q₀Rat : ℝ) (boxR n \ assignedNonRoot st)
            (ξ \ assignedNonRoot st)
        else 0) =
      if st.successes \ {(0, 0)} = ξ ∩ assignedNonRoot st then
        History.prodMass (q₀Rat : ℝ) (boxR n \ assignedNonRoot st)
          (ξ \ assignedNonRoot st)
      else 0 := fun st ↦ by
    rw [expect_const, expect_marksDist_one, one_mul]
  simp_rw [hconst]
  exact pubDist_compMarginal n k hk ξ

/-! #### Finite-volume joint coupling weight `jointWeight n ξ η` and its 4 properties -/

/-- Joint probability mass of comparison configuration `ξ ⊆ boxR n` and two-layer
configuration `η ⊆ layerBoxR n` produced by the `n`-step BFS/queue coupling. -/
def jointWeight (n : ℕ) (ξ : Finset Site) (η : Finset LayerSite) : ℝ :=
  expect (atomDist n) fun a ↦
    (if a.st.successes \ {(0, 0)} = ξ ∩ assignedNonRoot a.st then
      History.prodMass (q₀Rat : ℝ) (boxR n \ assignedNonRoot a.st) (ξ \ assignedNonRoot a.st)
    else 0) *
    (if a.η = η ∩ assignedLayer a.st then
      History.prodMass (p₀Rat : ℝ) (layerBoxR n \ assignedLayer a.st) (η \ assignedLayer a.st)
    else 0)

theorem jointWeight_nonneg (n : ℕ) (ξ : Finset Site) (η : Finset LayerSite) :
    0 ≤ jointWeight n ξ η := by
  refine expect_nonneg (distNonneg_atomDist n) fun x _ ↦ mul_nonneg ?_ ?_
  · split_ifs
    · exact History.prodMass_nonneg (by norm_num [q₀Rat]) (by norm_num [q₀Rat]) _ _
    · exact le_rfl
  · split_ifs
    · exact History.prodMass_nonneg (by norm_num [p₀Rat, q₀Rat]) (by norm_num [p₀Rat, q₀Rat]) _ _
    · exact le_rfl

private theorem sum_powerset_extend {V : Type*} [DecidableEq V] (r : ℝ)
    {R A S : Finset V} (hA : A ⊆ R) (hS : S ⊆ A) :
    (∑ Z ∈ R.powerset, if S = Z ∩ A then History.prodMass r (R \ A) (Z \ A) else 0) = 1 := by
  have hbij :
      (∑ Z ∈ R.powerset, if S = Z ∩ A then History.prodMass r (R \ A) (Z \ A) else 0) =
      ∑ W ∈ (R \ A).powerset, History.prodMass r (R \ A) W := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (fun Z ↦ Z \ A) (fun W ↦ S ∪ W) ?_ ?_ ?_ ?_ ?_
    · intro Z hZ
      simp only [Finset.mem_filter, Finset.mem_powerset] at hZ ⊢
      exact Finset.sdiff_subset_sdiff hZ.1 Finset.Subset.rfl
    · intro W hW
      simp only [Finset.mem_filter, Finset.mem_powerset] at hW ⊢
      refine ⟨Finset.union_subset (hS.trans hA) (hW.trans Finset.sdiff_subset), ?_⟩
      ext v
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · intro hv; exact ⟨Or.inl hv, hS hv⟩
      · rintro ⟨hv | hv, hvA⟩
        · exact hv
        · exact absurd hvA (Finset.mem_sdiff.mp (hW hv)).2
    · intro Z hZ
      simp only [Finset.mem_filter, Finset.mem_powerset] at hZ
      rw [hZ.2, Finset.union_comm, Finset.sdiff_union_inter]
    · intro W hW
      simp only [Finset.mem_powerset] at hW
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hv | hv, hvA⟩
        · exact absurd (hS hv) hvA
        · exact hv
      · intro hv; exact ⟨Or.inr hv, (Finset.mem_sdiff.mp (hW hv)).2⟩
    · intro Z _; rfl
  rw [hbij, History.sum_prodMass]

theorem sum_layer_jointWeight (n : ℕ) (ξ : Finset Site) :
    ∑ η ∈ (layerBoxR n).powerset, jointWeight n ξ η =
      History.prodMass (q₀Rat : ℝ) (boxR n) ξ := by
  unfold jointWeight
  rw [expect_sum]
  have hcongr : ∀ x ∈ atomDist n, x.2 ≠ 0 →
      (∑ η ∈ (layerBoxR n).powerset,
        (if x.1.st.successes \ {(0, 0)} = ξ ∩ assignedNonRoot x.1.st then
          History.prodMass (q₀Rat : ℝ) (boxR n \ assignedNonRoot x.1.st) (ξ \ assignedNonRoot x.1.st)
        else 0) *
        (if x.1.η = η ∩ assignedLayer x.1.st then
          History.prodMass (p₀Rat : ℝ) (layerBoxR n \ assignedLayer x.1.st) (η \ assignedLayer x.1.st)
        else 0)) =
      if x.1.st.successes \ {(0, 0)} = ξ ∩ assignedNonRoot x.1.st then
        History.prodMass (q₀Rat : ℝ) (boxR n \ assignedNonRoot x.1.st) (ξ \ assignedNonRoot x.1.st)
      else 0 := by
    intro x hx hne
    have hv := validAtom_atomDist n n le_rfl x hx hne
    rw [← Finset.mul_sum, sum_powerset_extend (p₀Rat : ℝ) (assignedLayer_sub_layerBoxR hv.pub) hv.η_sub, mul_one]
  trans expect (atomDist n) (fun a ↦
    if a.st.successes \ {(0, 0)} = ξ ∩ assignedNonRoot a.st then
      History.prodMass (q₀Rat : ℝ) (boxR n \ assignedNonRoot a.st) (ξ \ assignedNonRoot a.st)
    else 0)
  · exact expect_congr hcongr
  · exact atomDist_compMarginal n n le_rfl ξ

theorem sum_comp_jointWeight (n : ℕ) (η : Finset LayerSite) :
    ∑ ξ ∈ (boxR n).powerset, jointWeight n ξ η =
      History.prodMass (p₀Rat : ℝ) (layerBoxR n) η := by
  unfold jointWeight
  rw [expect_sum]
  have hcongr : ∀ x ∈ atomDist n, x.2 ≠ 0 →
      (∑ ξ ∈ (boxR n).powerset,
        (if x.1.st.successes \ {(0, 0)} = ξ ∩ assignedNonRoot x.1.st then
          History.prodMass (q₀Rat : ℝ) (boxR n \ assignedNonRoot x.1.st) (ξ \ assignedNonRoot x.1.st)
        else 0) *
        (if x.1.η = η ∩ assignedLayer x.1.st then
          History.prodMass (p₀Rat : ℝ) (layerBoxR n \ assignedLayer x.1.st) (η \ assignedLayer x.1.st)
        else 0)) =
      if x.1.η = η ∩ assignedLayer x.1.st then
        History.prodMass (p₀Rat : ℝ) (layerBoxR n \ assignedLayer x.1.st) (η \ assignedLayer x.1.st)
      else 0 := by
    intro x hx hne
    have hv := validAtom_atomDist n n le_rfl x hx hne
    have hS_sub : x.1.st.successes \ {(0, 0)} ⊆ assignedNonRoot x.1.st :=
      Finset.sdiff_subset_sdiff hv.pub.succ_sub_ass Finset.Subset.rfl
    rw [← Finset.sum_mul, sum_powerset_extend (q₀Rat : ℝ) (assignedNonRoot_sub_boxR hv.pub) hS_sub, one_mul]
  trans expect (atomDist n) (fun a ↦
    if a.η = η ∩ assignedLayer a.st then
      History.prodMass (p₀Rat : ℝ) (layerBoxR n \ assignedLayer a.st) (η \ assignedLayer a.st)
    else 0)
  · exact expect_congr hcongr
  · exact atomDist_layerMarginal n n le_rfl η

/-- Deterministic cluster-size transfer certificate: if `jointWeight n ξ η ≠ 0` and the
comparison cluster of `(0, 0)` has more than `n` sites, then the two-layer cluster of
`((0, 0), 0)` in `insertRoot η` has more than `n` sites. -/
theorem jointWeight_certificate (n : ℕ) {ξ : Finset Site} {η : Finset LayerSite}
    (hw : jointWeight n ξ η ≠ 0)
    (occ : Site → Bool) (hocc : ∀ z ∈ boxR n, occ z = true ↔ z ∈ ξ)
    (locc : LayerSite → Prop)
    (hlocc : ∀ z ∈ insert (0, 0) (boxR n), ∀ j : Fin 2, locc (z, j) ↔ (z, j) ∈ insertRoot η)
    (hclust : ∃ s : Finset Site, n < s.card ∧ ∀ z ∈ s, BReach occ z) :
    ∃ s : Finset LayerSite, n < s.card ∧ ∀ v ∈ s, openPath layerAdjacent locc ((0, 0), 0) v := by
  obtain ⟨x, hx, hne, hterm⟩ := exists_of_expect_ne_zero hw
  have hv := validAtom_atomDist n n le_rfl x hx hne
  have hξ_match : x.1.st.successes \ {(0, 0)} = ξ ∩ assignedNonRoot x.1.st := by
    by_contra h
    exact left_ne_zero_of_mul hterm (by simp [h])
  have hη_match : x.1.η = η ∩ assignedLayer x.1.st := by
    by_contra h
    exact right_ne_zero_of_mul hterm (by simp [h])
  have hsub_locc : ∀ v, v ∈ insertRoot x.1.η → locc v := by
    intro ⟨z, j⟩ hv'
    have hz_in : z ∈ insert (0, 0) (boxR n) := by
      simp only [insertRoot, Finset.mem_insert] at hv'
      rcases hv' with heq | heq | hv''
      · have : z = (0, 0) := congrArg Prod.fst heq; subst this; exact Finset.mem_insert_self _ _
      · have : z = (0, 0) := congrArg Prod.fst heq; subst this; exact Finset.mem_insert_self _ _
      · have h1 := assignedLayer_sub_layerBoxR hv.pub (hv.η_sub hv'')
        simp only [layerBoxR, Finset.mem_product, Finset.mem_univ, and_true] at h1
        exact Finset.mem_insert_of_mem h1
    rw [hlocc z hz_in j]
    simp only [insertRoot, Finset.mem_insert] at hv' ⊢
    rcases hv' with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rw [hη_match] at h
      exact Or.inr (Or.inr (Finset.mem_inter.mp h).1)
  -- Helper: from `n < x.1.st.expanded.card`, produce `> n` reachable `LayerSite`s!
  have h_of_card : n < x.1.st.expanded.card →
      ∃ s : Finset LayerSite, n < s.card ∧ ∀ v ∈ s, openPath layerAdjacent locc ((0, 0), 0) v := by
    intro hcard
    classical
    let pick : Site → LayerSite := fun z ↦
      if h : z ∈ x.1.st.expanded then (z, Classical.choose (hv.expanded_reach z h)) else ((0, 0), 0)
    refine ⟨x.1.st.expanded.image pick, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn]
      · exact hcard
      · intro a ha b hb hab
        have h1 : (pick a).1 = (pick b).1 := congrArg Prod.fst hab
        have ha' := Finset.mem_coe.mp ha; have hb' := Finset.mem_coe.mp hb; simp only [pick, ha', hb', ↓reduceDIte] at h1; exact h1
    · intro v hv'
      rcases Finset.mem_image.mp hv' with ⟨z, hz, rfl⟩
      simp only [pick, hz, ↓reduceDIte]
      exact openPath_mono hsub_locc (Classical.choose_spec (hv.expanded_reach z hz))
  rcases hv.pub.expanded_card_or_empty with hemp | hcard
  · -- Queue is empty: every site in `BReach occ` lies in `x.1.st.expanded`!
    have hsucc_eq_exp : x.1.st.successes = x.1.st.expanded := by
      ext z
      constructor
      · intro hz
        rcases hv.pub.succ_eq_union z hz with h | ⟨q, hq, _⟩
        · exact h
        · rw [hemp] at hq; simp at hq
      · exact fun hz ↦ hv.pub.expanded_sub_succ hz
    have hreach_sub : ∀ z, BReach occ z → z ∈ x.1.st.expanded := by
      intro z hz
      induction hz with
      | origin _ => exact hv.pub.origin_expanded
      | @step u v _ hedge hvo ih =>
        have hv_ass : v ∈ x.1.st.assigned := hv.pub.expanded_nbrs u ih hedge
        by_cases hv0 : v = (0, 0)
        · exact hv0 ▸ hv.pub.origin_expanded
        · have hv_nr : v ∈ assignedNonRoot x.1.st :=
            Finset.mem_sdiff.mpr ⟨hv_ass, Finset.notMem_singleton.mpr hv0⟩
          have hv_box : v ∈ boxR n := assignedNonRoot_sub_boxR hv.pub hv_nr
          have hv_ξ : v ∈ ξ := (hocc v hv_box).mp hvo
          have hv_s : v ∈ x.1.st.successes \ {(0, 0)} :=
            hξ_match ▸ Finset.mem_inter.mpr ⟨hv_ξ, hv_nr⟩
          exact hsucc_eq_exp ▸ (Finset.mem_sdiff.mp hv_s).1
    obtain ⟨s, hs_card, hs_reach⟩ := hclust
    have hs_sub : s ⊆ x.1.st.expanded := fun z hz ↦ hreach_sub z (hs_reach z hz)
    exact h_of_card (lt_of_lt_of_le hs_card (Finset.card_le_card hs_sub))
  · exact h_of_card (by omega)

end SquareSite.Comparison.TwoType
