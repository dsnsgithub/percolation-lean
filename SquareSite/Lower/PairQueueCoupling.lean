module

public import SquareSite.Lower.PairQueueStep
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! ### Finite-volume BFS/queue two-layer coupling for the 3-type `(F, L, P)` scheme

Constructs the `k`-step coupled queue exploration `atomDist k` and public exploration `pubDist k`
starting from the two-open root `(0, 0)`, proves by induction on `k ≤ n` that:
1. Every positive-weight atom satisfies `ValidAtom n k` (including `QueueSlotInv` and physical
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

namespace SquareSite.Comparison.PairType

/-- Optional fresh site relative to `assigned`. -/
def optSite (assigned : Finset Site) (y : Site) : Option Site :=
  if y ∈ assigned then none else some y

/-- Finset corresponding to an `Option Site`. -/
def optFinset : Option Site → Finset Site
  | none => ∅
  | some y => {y}

private theorem mem_optFinset_iff {opt : Option Site} {z : Site} :
    z ∈ optFinset opt ↔ opt = some z := by
  cases opt <;> simp [optFinset, eq_comm]

private theorem optFinset_optSite_sub_singleton (assigned : Finset Site) (y : Site) :
    optFinset (optSite assigned y) ⊆ {y} := by
  unfold optSite; split_ifs <;> simp [optFinset]

/-! #### Layer-marginal lemmas for single-parent and paired-parent batch steps -/

private theorem expect_stepMaj_layerMarginal (n : ℕ) (typ : SlotType) (dir : Bool) (m : Mark)
    {A : Finset Site} {majs : List Site} (hnodup : majs.Nodup)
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
  | [] => simp [stepMaj]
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
      rw [expect_const, expect_singleOutDist_one _ _ _ _ _ (maj1Kernel_row_sum typ _), one_mul]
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
        expect (fMaj2OutDist y1 y2 dir
          (colMark dir (favorableMaj m) p1.2.1 p1.2.2)
          (colMark dir (favorableMaj m) p2.2.1 p2.2.2))
          (fun _ ↦ if η_a ∪ (p1.1 ∪ p2.1) = η ∩ ((insert y2 (insert y1 A)) ×ˢ Finset.univ) then
            History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((insert y2 (insert y1 A)) ×ˢ Finset.univ))
              (η \ ((insert y2 (insert y1 A)) ×ˢ Finset.univ)) else 0) =
        if (η_a ∪ p1.1) ∪ p2.1 = η ∩ ((insert y2 (insert y1 A)) ×ˢ Finset.univ) then
          History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((insert y2 (insert y1 A)) ×ˢ Finset.univ))
            (η \ ((insert y2 (insert y1 A)) ×ˢ Finset.univ)) else 0 := by
      intro p1 p2
      rw [expect_const, expect_fMaj2OutDist_one, one_mul, Finset.union_assoc]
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

private theorem expect_stepMin_layerMarginal (n : ℕ) (dir : Bool) (m : Mark)
    {A : Finset Site} {mins : List Site}
    (hlen : mins.length ≤ 1) (hbox : ∀ y ∈ mins, y ∈ boxR n) (hfresh : ∀ y ∈ mins, y ∉ A)
    {η_a η : Finset LayerSite} (hη_a : η_a ⊆ A ×ˢ Finset.univ) :
    expect (stepMin dir m mins) (fun p ↦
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
        expect (singleOutDist ym (!dir) .L (minKernel m.isW)
          (colMark (!dir) (favorableMin m) pm.2.1 pm.2.2))
          (fun _ ↦ if η_a ∪ pm.1 = η ∩ ((insert ym A) ×ˢ Finset.univ) then
            History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((insert ym A) ×ˢ Finset.univ))
              (η \ ((insert ym A) ×ˢ Finset.univ)) else 0) =
        if η_a ∪ pm.1 = η ∩ ((insert ym A) ×ˢ Finset.univ) then
          History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((insert ym A) ×ˢ Finset.univ))
            (η \ ((insert ym A) ×ˢ Finset.univ)) else 0 := by
      intro pm
      rw [expect_const, expect_singleOutDist_one _ _ _ _ _ (minKernel_row_sum m.isW _), one_mul]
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
    {A : Finset Site} {majs mins : List Site}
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
  have hU : A ∪ (majs ++ mins).toFinset = (A ∪ majs.toFinset) ∪ mins.toFinset := by ext z; simp
  rw [hU]
  simp only [stepBatch, expect_bindDist, expect_mapDist, ← Finset.union_assoc]
  have hnodup_maj : majs.Nodup := (List.nodup_append.mp hnodup).1
  have hdisj : ∀ y ∈ mins, y ∉ majs := fun y hy hmaj' ↦
    (List.nodup_append.mp hnodup).2.2 y hmaj' y hy rfl
  have hstep2 : ∀ x ∈ stepMaj typ dir m majs, x.2 ≠ 0 →
      expect (stepMin dir m mins) (fun p2 ↦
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
    exact expect_stepMin_layerMarginal n dir m hmin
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
  · exact expect_stepMaj_layerMarginal n typ dir m hnodup_maj hmaj
      (fun y hy ↦ hbox y (List.mem_append_left _ hy))
      (fun y hy ↦ hfresh y (List.mem_append_left _ hy)) hη_a

private theorem expect_stepPairRemMaj_layerMarginal (n : ℕ) (dir fav₁ fav₂ : Bool) (typ : SlotType)
    (K1 : Mark0 → Mark0 → ℚ) (K2 : Mark0 → Mark0 → Mark0 → Mark0 → ℚ)
    (hK1 : ∀ r, ∑ o : Mark0, K1 r o = 1) (hK2 : ∀ r₁ r₂, ∑ o₁ : Mark0, ∑ o₂ : Mark0, K2 r₁ r₂ o₁ o₂ = 1)
    {A : Finset Site} {optV₁ optV₂ : Option Site}
    (hdisj : Disjoint (optFinset optV₁) (optFinset optV₂))
    (hbox : ∀ y ∈ optFinset optV₁ ∪ optFinset optV₂, y ∈ boxR n)
    (hfresh : ∀ y ∈ optFinset optV₁ ∪ optFinset optV₂, y ∉ A)
    {η_a η : Finset LayerSite} (hη_a : η_a ⊆ A ×ˢ Finset.univ) :
    expect (stepPairRemMaj dir fav₁ fav₂ typ K1 K2 optV₁ optV₂) (fun p ↦
      if η_a ∪ p.1 = η ∩ ((A ∪ (optFinset optV₁ ∪ optFinset optV₂)) ×ˢ Finset.univ) then
        History.prodMass (p₀Rat : ℝ)
          (layerBoxR n \ ((A ∪ (optFinset optV₁ ∪ optFinset optV₂)) ×ˢ Finset.univ))
          (η \ ((A ∪ (optFinset optV₁ ∪ optFinset optV₂)) ×ˢ Finset.univ))
      else 0) =
    if η_a = η ∩ (A ×ˢ Finset.univ) then
      History.prodMass (p₀Rat : ℝ) (layerBoxR n \ (A ×ˢ Finset.univ)) (η \ (A ×ˢ Finset.univ))
    else 0 := by
  cases optV₁ <;> cases optV₂
  · simp [stepPairRemMaj, optFinset]
  · rename_i v₂
    have hA1 : A ∪ (optFinset none ∪ optFinset (some v₂)) = insert v₂ A := by
      ext z; simp [optFinset]
    rw [hA1]
    simp only [stepPairRemMaj, expect_bindDist, expect_mapDist]
    have hinner : ∀ p2 : Finset LayerSite × (Bool × Bool),
        expect (singleOutDist v₂ dir typ K1 (colMark dir fav₂ p2.2.1 p2.2.2))
          (fun _ ↦ if η_a ∪ p2.1 = η ∩ ((insert v₂ A) ×ˢ Finset.univ) then
            History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((insert v₂ A) ×ˢ Finset.univ))
              (η \ ((insert v₂ A) ×ˢ Finset.univ)) else 0) =
        if η_a ∪ p2.1 = η ∩ ((insert v₂ A) ×ˢ Finset.univ) then
          History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((insert v₂ A) ×ˢ Finset.univ))
            (η \ ((insert v₂ A) ×ˢ Finset.univ)) else 0 := fun p2 ↦ by
      rw [expect_const, expect_singleOutDist_one _ _ _ _ _ (hK1 _), one_mul]
    simp_rw [hinner]
    exact expect_exposeCol_layerMarginal n
      (hbox v₂ (by simp [optFinset])) (hfresh v₂ (by simp [optFinset])) hη_a
  · rename_i v₁
    have hA1 : A ∪ (optFinset (some v₁) ∪ optFinset none) = insert v₁ A := by
      ext z; simp [optFinset]
    rw [hA1]
    simp only [stepPairRemMaj, expect_bindDist, expect_mapDist]
    have hinner : ∀ p1 : Finset LayerSite × (Bool × Bool),
        expect (singleOutDist v₁ dir typ K1 (colMark dir fav₁ p1.2.1 p1.2.2))
          (fun _ ↦ if η_a ∪ p1.1 = η ∩ ((insert v₁ A) ×ˢ Finset.univ) then
            History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((insert v₁ A) ×ˢ Finset.univ))
              (η \ ((insert v₁ A) ×ˢ Finset.univ)) else 0) =
        if η_a ∪ p1.1 = η ∩ ((insert v₁ A) ×ˢ Finset.univ) then
          History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((insert v₁ A) ×ˢ Finset.univ))
            (η \ ((insert v₁ A) ×ˢ Finset.univ)) else 0 := fun p1 ↦ by
      rw [expect_const, expect_singleOutDist_one _ _ _ _ _ (hK1 _), one_mul]
    simp_rw [hinner]
    exact expect_exposeCol_layerMarginal n
      (hbox v₁ (by simp [optFinset])) (hfresh v₁ (by simp [optFinset])) hη_a
  · rename_i v₁ v₂
    have hv12 : v₁ ≠ v₂ := by
      intro heq; subst heq
      exact Finset.disjoint_left.mp hdisj (by simp [optFinset] : v₁ ∈ optFinset (some v₁)) (by simp [optFinset])
    have hv1_box : v₁ ∈ boxR n := hbox v₁ (by simp [optFinset])
    have hv2_box : v₂ ∈ boxR n := hbox v₂ (by simp [optFinset])
    have hv1_fresh : v₁ ∉ A := hfresh v₁ (by simp [optFinset])
    have hv2_fresh : v₂ ∉ A := hfresh v₂ (by simp [optFinset])
    have hv2_fresh1 : v₂ ∉ insert v₁ A := by simp [hv2_fresh, hv12.symm]
    have hA2 : A ∪ (optFinset (some v₁) ∪ optFinset (some v₂)) = insert v₂ (insert v₁ A) := by
      ext z; simp [optFinset]; tauto
    rw [hA2]
    simp only [stepPairRemMaj, expect_bindDist, expect_mapDist]
    have hinner : ∀ p1 p2 : Finset LayerSite × (Bool × Bool),
        expect (prodPairOutDist v₁ v₂ dir typ K2
          (colMark dir fav₁ p1.2.1 p1.2.2) (colMark dir fav₂ p2.2.1 p2.2.2))
          (fun _ ↦ if η_a ∪ (p1.1 ∪ p2.1) = η ∩ ((insert v₂ (insert v₁ A)) ×ˢ Finset.univ) then
            History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((insert v₂ (insert v₁ A)) ×ˢ Finset.univ))
              (η \ ((insert v₂ (insert v₁ A)) ×ˢ Finset.univ)) else 0) =
        if (η_a ∪ p1.1) ∪ p2.1 = η ∩ ((insert v₂ (insert v₁ A)) ×ˢ Finset.univ) then
          History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((insert v₂ (insert v₁ A)) ×ˢ Finset.univ))
            (η \ ((insert v₂ (insert v₁ A)) ×ˢ Finset.univ)) else 0 := fun p1 p2 ↦ by
      rw [expect_const, expect_prodPairOutDist_one _ _ _ _ _ _ _ (hK2 _ _), one_mul, Finset.union_assoc]
    simp_rw [hinner]
    have hstep2 : ∀ x ∈ exposeCol v₁, x.2 ≠ 0 →
        expect (exposeCol v₂) (fun p2 ↦
          if (η_a ∪ x.1.1) ∪ p2.1 = η ∩ ((insert v₂ (insert v₁ A)) ×ˢ Finset.univ) then
            History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((insert v₂ (insert v₁ A)) ×ˢ Finset.univ))
              (η \ ((insert v₂ (insert v₁ A)) ×ˢ Finset.univ)) else 0) =
        if η_a ∪ x.1.1 = η ∩ ((insert v₁ A) ×ˢ Finset.univ) then
          History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((insert v₁ A) ×ˢ Finset.univ))
            (η \ ((insert v₁ A) ×ˢ Finset.univ)) else 0 := by
      intro x hx _
      have hx_sub : x.1.1 ⊆ ({v₁} : Finset Site) ×ˢ Finset.univ := by
        simp only [exposeCol, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> exact colLayerSet_sub v₁ _ _
      have hsub1 : η_a ∪ x.1.1 ⊆ (insert v₁ A) ×ˢ Finset.univ := by
        intro v hv
        rcases Finset.mem_union.mp hv with hv1 | hv2
        · have h1 := (Finset.mem_product.mp (hη_a hv1)).1
          exact Finset.mem_product.mpr ⟨Finset.mem_insert_of_mem h1, Finset.mem_univ _⟩
        · have h2 := Finset.mem_singleton.mp (Finset.mem_product.mp (hx_sub hv2)).1
          exact Finset.mem_product.mpr ⟨Finset.mem_insert.mpr (Or.inl h2), Finset.mem_univ _⟩
      exact expect_exposeCol_layerMarginal n hv2_box hv2_fresh1 hsub1
    trans expect (exposeCol v₁) (fun p1 ↦
      if η_a ∪ p1.1 = η ∩ ((insert v₁ A) ×ˢ Finset.univ) then
        History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((insert v₁ A) ×ˢ Finset.univ))
          (η \ ((insert v₁ A) ×ˢ Finset.univ)) else 0)
    · exact expect_congr hstep2
    · exact expect_exposeCol_layerMarginal n hv1_box hv1_fresh hη_a

private theorem stepPairRemMaj_η_sub (dir fav₁ fav₂ : Bool) (typ : SlotType)
    (K1 : Mark0 → Mark0 → ℚ) (K2 : Mark0 → Mark0 → Mark0 → Mark0 → ℚ)
    (optV₁ optV₂ : Option Site) {x}
    (hx : x ∈ stepPairRemMaj dir fav₁ fav₂ typ K1 K2 optV₁ optV₂) :
    x.1.1 ⊆ (optFinset optV₁ ∪ optFinset optV₂) ×ˢ Finset.univ := by
  cases optV₁ <;> cases optV₂
  · simp [stepPairRemMaj] at hx; subst hx; simp
  · rename_i v₂
    simp only [stepPairRemMaj, mem_bindDist_iff, mem_mapDist_iff] at hx
    rcases hx with ⟨p2, hp2, _, ⟨_, _, rfl⟩, rfl⟩
    simp only [exposeCol, List.mem_cons, List.not_mem_nil, or_false] at hp2
    rcases hp2 with rfl | rfl | rfl | rfl <;> simpa [optFinset] using colLayerSet_sub v₂ _ _
  · rename_i v₁
    simp only [stepPairRemMaj, mem_bindDist_iff, mem_mapDist_iff] at hx
    rcases hx with ⟨p1, hp1, _, ⟨_, _, rfl⟩, rfl⟩
    simp only [exposeCol, List.mem_cons, List.not_mem_nil, or_false] at hp1
    rcases hp1 with rfl | rfl | rfl | rfl <;> simpa [optFinset] using colLayerSet_sub v₁ _ _
  · rename_i v₁ v₂
    simp only [stepPairRemMaj, mem_bindDist_iff, mem_mapDist_iff] at hx
    rcases hx with ⟨p1, hp1, _, ⟨p2, hp2, _, ⟨_, _, rfl⟩, rfl⟩, rfl⟩
    have h1 : p1.1.1 ⊆ ({v₁} : Finset Site) ×ˢ Finset.univ := by
      simp only [exposeCol, List.mem_cons, List.not_mem_nil, or_false] at hp1
      rcases hp1 with rfl | rfl | rfl | rfl <;> exact colLayerSet_sub v₁ _ _
    have h2 : p2.1.1 ⊆ ({v₂} : Finset Site) ×ˢ Finset.univ := by
      simp only [exposeCol, List.mem_cons, List.not_mem_nil, or_false] at hp2
      rcases hp2 with rfl | rfl | rfl | rfl <;> exact colLayerSet_sub v₂ _ _
    intro v hv
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · have hv' := Finset.mem_singleton.mp (Finset.mem_product.mp (h1 hv1)).1
      exact Finset.mem_product.mpr ⟨by simp [optFinset, hv'], Finset.mem_univ _⟩
    · have hv' := Finset.mem_singleton.mp (Finset.mem_product.mp (h2 hv2)).1
      exact Finset.mem_product.mpr ⟨by simp [optFinset, hv'], Finset.mem_univ _⟩

private theorem stepPairMaj_η_sub (dir b₁ b₂ : Bool) (optU optV₁ optV₂ : Option Site) {x}
    (hx : x ∈ stepPairMaj dir b₁ b₂ optU optV₁ optV₂) :
    x.1.1 ⊆ (optFinset optU ∪ (optFinset optV₁ ∪ optFinset optV₂)) ×ˢ Finset.univ := by
  cases optU with
  | none =>
    simpa [optFinset] using stepPairRemMaj_η_sub dir (!b₁) (!b₂) .F pUncondMaj1Kernel pUncondMaj2Kernel optV₁ optV₂ hx
  | some u =>
    simp only [stepPairMaj, mem_bindDist_iff, mem_mapDist_iff] at hx
    rcases hx with ⟨pu, hpu, _, ⟨s1, _, _, ⟨p2, hp2, rfl⟩, rfl⟩, rfl⟩
    have hu : pu.1.1 ⊆ ({u} : Finset Site) ×ˢ Finset.univ := by
      simp only [exposeCol, List.mem_cons, List.not_mem_nil, or_false] at hpu
      rcases hpu with rfl | rfl | rfl | rfl <;> exact colLayerSet_sub u _ _
    have hp2' := stepPairRemMaj_η_sub _ _ _ _ _ _ _ _ hp2
    intro v hv
    rcases Finset.mem_union.mp hv with h1 | h2
    · have := hu h1
      simp only [Finset.mem_product, Finset.mem_union, Finset.mem_singleton, Finset.mem_univ,
        and_true, optFinset] at this ⊢
      exact Or.inl this
    · have := hp2' h2
      simp only [Finset.mem_product, Finset.mem_union, Finset.mem_singleton, Finset.mem_univ,
        and_true, optFinset] at this ⊢
      exact Or.inr this

private theorem stepPairMinOpt_η_sub (dir : Bool) (m : Mark) (optW : Option Site) {x}
    (hx : x ∈ stepPairMinOpt dir m optW) :
    x.1.1 ⊆ optFinset optW ×ˢ Finset.univ := by
  cases optW with
  | none => simp [stepPairMinOpt] at hx; subst hx; simp
  | some w =>
    simp only [stepPairMinOpt, mem_bindDist_iff, mem_mapDist_iff] at hx
    rcases hx with ⟨pw, hpw, _, ⟨_, _, rfl⟩, rfl⟩
    simp only [exposeCol, List.mem_cons, List.not_mem_nil, or_false] at hpw
    rcases hpw with rfl | rfl | rfl | rfl <;> simpa [optFinset] using colLayerSet_sub w _ _

private theorem expect_stepPairMaj_layerMarginal (n : ℕ) (dir b₁ b₂ : Bool)
    {A : Finset Site} {optU optV₁ optV₂ : Option Site}
    (hdisj_u : Disjoint (optFinset optU) (optFinset optV₁ ∪ optFinset optV₂))
    (hdisj_v : Disjoint (optFinset optV₁) (optFinset optV₂))
    (hbox : ∀ y ∈ optFinset optU ∪ (optFinset optV₁ ∪ optFinset optV₂), y ∈ boxR n)
    (hfresh : ∀ y ∈ optFinset optU ∪ (optFinset optV₁ ∪ optFinset optV₂), y ∉ A)
    {η_a η : Finset LayerSite} (hη_a : η_a ⊆ A ×ˢ Finset.univ) :
    expect (stepPairMaj dir b₁ b₂ optU optV₁ optV₂) (fun p ↦
      if η_a ∪ p.1 = η ∩ ((A ∪ (optFinset optU ∪ (optFinset optV₁ ∪ optFinset optV₂))) ×ˢ Finset.univ) then
        History.prodMass (p₀Rat : ℝ)
          (layerBoxR n \ ((A ∪ (optFinset optU ∪ (optFinset optV₁ ∪ optFinset optV₂))) ×ˢ Finset.univ))
          (η \ ((A ∪ (optFinset optU ∪ (optFinset optV₁ ∪ optFinset optV₂))) ×ˢ Finset.univ))
      else 0) =
    if η_a = η ∩ (A ×ˢ Finset.univ) then
      History.prodMass (p₀Rat : ℝ) (layerBoxR n \ (A ×ˢ Finset.univ)) (η \ (A ×ˢ Finset.univ))
    else 0 := by
  cases optU with
  | none =>
    simp only [optFinset, Finset.empty_union] at hbox hfresh ⊢
    exact expect_stepPairRemMaj_layerMarginal n dir (!b₁) (!b₂) .F
      pUncondMaj1Kernel pUncondMaj2Kernel pUncondMaj1Kernel_row_sum pUncondMaj2Kernel_row_sum
      hdisj_v hbox hfresh hη_a
  | some u =>
    have hu_box : u ∈ boxR n := hbox u (by simp [optFinset])
    have hu_fresh : u ∉ A := hfresh u (by simp [optFinset])
    have hAu : A ∪ (optFinset (some u) ∪ (optFinset optV₁ ∪ optFinset optV₂)) =
        insert u A ∪ (optFinset optV₁ ∪ optFinset optV₂) := by
      ext z; simp [optFinset]
    rw [hAu]
    simp only [stepPairMaj, expect_bindDist, expect_mapDist, ← Finset.union_assoc]
    have hstep2 : ∀ pu ∈ exposeCol u, pu.2 ≠ 0 →
        expect (stage1OutDist u dir (catOfBools b₁ b₂) (colMark dir (!b₁ || !b₂) pu.1.2.1 pu.1.2.2))
          (fun s1 ↦ expect (stepPairRemMaj dir (!b₁) (!b₂) (stage2Type s1.1)
            (pStage2Maj1Kernel s1.1) (pStage2Maj2Kernel s1.1) optV₁ optV₂) (fun p2 ↦
              if (η_a ∪ pu.1.1) ∪ p2.1 = η ∩ ((insert u A ∪ (optFinset optV₁ ∪ optFinset optV₂)) ×ˢ Finset.univ) then
                History.prodMass (p₀Rat : ℝ)
                  (layerBoxR n \ ((insert u A ∪ (optFinset optV₁ ∪ optFinset optV₂)) ×ˢ Finset.univ))
                  (η \ ((insert u A ∪ (optFinset optV₁ ∪ optFinset optV₂)) ×ˢ Finset.univ))
              else 0)) =
        if η_a ∪ pu.1.1 = η ∩ ((insert u A) ×ˢ Finset.univ) then
          History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((insert u A) ×ˢ Finset.univ))
            (η \ ((insert u A) ×ˢ Finset.univ))
        else 0 := by
      intro pu hpu _
      have hpu_sub : pu.1.1 ⊆ ({u} : Finset Site) ×ˢ Finset.univ := by
        simp only [exposeCol, List.mem_cons, List.not_mem_nil, or_false] at hpu
        rcases hpu with rfl | rfl | rfl | rfl <;> exact colLayerSet_sub u _ _
      have hsub1 : η_a ∪ pu.1.1 ⊆ (insert u A) ×ˢ Finset.univ := by
        intro v hv
        rcases Finset.mem_union.mp hv with hv1 | hv2
        · have h1 := (Finset.mem_product.mp (hη_a hv1)).1
          exact Finset.mem_product.mpr ⟨Finset.mem_insert_of_mem h1, Finset.mem_univ _⟩
        · have h2 := Finset.mem_singleton.mp (Finset.mem_product.mp (hpu_sub hv2)).1
          exact Finset.mem_product.mpr ⟨Finset.mem_insert.mpr (Or.inl h2), Finset.mem_univ _⟩
      have hrem : ∀ s1 : Mark0 × Finset Site × List QEntry × List QMark,
          expect (stepPairRemMaj dir (!b₁) (!b₂) (stage2Type s1.1)
            (pStage2Maj1Kernel s1.1) (pStage2Maj2Kernel s1.1) optV₁ optV₂) (fun p2 ↦
              if (η_a ∪ pu.1.1) ∪ p2.1 = η ∩ ((insert u A ∪ (optFinset optV₁ ∪ optFinset optV₂)) ×ˢ Finset.univ) then
                History.prodMass (p₀Rat : ℝ)
                  (layerBoxR n \ ((insert u A ∪ (optFinset optV₁ ∪ optFinset optV₂)) ×ˢ Finset.univ))
                  (η \ ((insert u A ∪ (optFinset optV₁ ∪ optFinset optV₂)) ×ˢ Finset.univ))
              else 0) =
          if η_a ∪ pu.1.1 = η ∩ ((insert u A) ×ˢ Finset.univ) then
            History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((insert u A) ×ˢ Finset.univ))
              (η \ ((insert u A) ×ˢ Finset.univ))
          else 0 := fun s1 ↦
        expect_stepPairRemMaj_layerMarginal n dir (!b₁) (!b₂) (stage2Type s1.1)
          (pStage2Maj1Kernel s1.1) (pStage2Maj2Kernel s1.1)
          (pStage2Maj1Kernel_row_sum s1.1) (pStage2Maj2Kernel_row_sum s1.1)
          hdisj_v
          (fun y hy ↦ hbox y (Finset.mem_union_right _ hy))
          (fun y hy ↦ by
            simp only [Finset.mem_insert, not_or]
            refine ⟨?_, hfresh y (Finset.mem_union_right _ hy)⟩
            intro heq; subst heq
            exact Finset.disjoint_left.mp hdisj_u (by simp [optFinset]) hy)
          hsub1
      simp_rw [hrem]
      rw [expect_const, expect_stage1OutDist_one, one_mul]
    trans expect (exposeCol u) (fun pu ↦
      if η_a ∪ pu.1 = η ∩ ((insert u A) ×ˢ Finset.univ) then
        History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((insert u A) ×ˢ Finset.univ))
          (η \ ((insert u A) ×ˢ Finset.univ))
      else 0)
    · exact expect_congr fun pu hpu hne ↦ by simpa [Finset.union_assoc] using hstep2 pu hpu hne
    · exact expect_exposeCol_layerMarginal n hu_box hu_fresh hη_a

private theorem expect_stepPairMinOpt_layerMarginal (n : ℕ) (dir : Bool) (m : Mark)
    {A : Finset Site} {optW : Option Site}
    (hbox : ∀ y ∈ optFinset optW, y ∈ boxR n) (hfresh : ∀ y ∈ optFinset optW, y ∉ A)
    {η_a η : Finset LayerSite} (hη_a : η_a ⊆ A ×ˢ Finset.univ) :
    expect (stepPairMinOpt dir m optW) (fun p ↦
      if η_a ∪ p.1 = η ∩ ((A ∪ optFinset optW) ×ˢ Finset.univ) then
        History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((A ∪ optFinset optW) ×ˢ Finset.univ))
          (η \ ((A ∪ optFinset optW) ×ˢ Finset.univ))
      else 0) =
    if η_a = η ∩ (A ×ˢ Finset.univ) then
      History.prodMass (p₀Rat : ℝ) (layerBoxR n \ (A ×ˢ Finset.univ)) (η \ (A ×ˢ Finset.univ))
    else 0 := by
  cases optW with
  | none => simp [stepPairMinOpt, optFinset]
  | some w =>
    have hAw : A ∪ optFinset (some w) = insert w A := by ext z; simp [optFinset]
    rw [hAw]
    simp only [stepPairMinOpt, expect_bindDist, expect_mapDist]
    have hinner : ∀ pw : Finset LayerSite × (Bool × Bool),
        expect (singleOutDist w (!dir) .L (minKernel m.isW)
          (colMark (!dir) (favorableMin m) pw.2.1 pw.2.2))
          (fun _ ↦ if η_a ∪ pw.1 = η ∩ ((insert w A) ×ˢ Finset.univ) then
            History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((insert w A) ×ˢ Finset.univ))
              (η \ ((insert w A) ×ˢ Finset.univ)) else 0) =
        if η_a ∪ pw.1 = η ∩ ((insert w A) ×ˢ Finset.univ) then
          History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((insert w A) ×ˢ Finset.univ))
            (η \ ((insert w A) ×ˢ Finset.univ)) else 0 := fun pw ↦ by
      rw [expect_const, expect_singleOutDist_one _ _ _ _ _ (minKernel_row_sum m.isW _), one_mul]
    simp_rw [hinner]
    exact expect_exposeCol_layerMarginal n
      (hbox w (by simp [optFinset])) (hfresh w (by simp [optFinset])) hη_a

private theorem expect_stepPairBatch_layerMarginal (n : ℕ) (dir : Bool) (m₁ m₂ : Mark)
    {A : Finset Site} {optU optV₁ optV₂ optW₁ optW₂ : Option Site}
    (hdisj_u : Disjoint (optFinset optU) (optFinset optV₁ ∪ optFinset optV₂))
    (hdisj_v : Disjoint (optFinset optV₁) (optFinset optV₂))
    (hdisj_mw1 : Disjoint (optFinset optU ∪ (optFinset optV₁ ∪ optFinset optV₂)) (optFinset optW₁))
    (hdisj_mw2 : Disjoint ((optFinset optU ∪ (optFinset optV₁ ∪ optFinset optV₂)) ∪ optFinset optW₁)
      (optFinset optW₂))
    (hbox : ∀ y ∈ (optFinset optU ∪ (optFinset optV₁ ∪ optFinset optV₂)) ∪ (optFinset optW₁ ∪ optFinset optW₂),
      y ∈ boxR n)
    (hfresh : ∀ y ∈ (optFinset optU ∪ (optFinset optV₁ ∪ optFinset optV₂)) ∪ (optFinset optW₁ ∪ optFinset optW₂),
      y ∉ A)
    {η_a η : Finset LayerSite} (hη_a : η_a ⊆ A ×ˢ Finset.univ) :
    expect (stepPairBatch dir m₁ m₂ optU optV₁ optV₂ optW₁ optW₂) (fun p ↦
      if η_a ∪ p.1 = η ∩ ((A ∪ ((optFinset optU ∪ (optFinset optV₁ ∪ optFinset optV₂)) ∪
          (optFinset optW₁ ∪ optFinset optW₂))) ×ˢ Finset.univ) then
        History.prodMass (p₀Rat : ℝ)
          (layerBoxR n \ ((A ∪ ((optFinset optU ∪ (optFinset optV₁ ∪ optFinset optV₂)) ∪
            (optFinset optW₁ ∪ optFinset optW₂))) ×ˢ Finset.univ))
          (η \ ((A ∪ ((optFinset optU ∪ (optFinset optV₁ ∪ optFinset optV₂)) ∪
            (optFinset optW₁ ∪ optFinset optW₂))) ×ˢ Finset.univ))
      else 0) =
    if η_a = η ∩ (A ×ˢ Finset.univ) then
      History.prodMass (p₀Rat : ℝ) (layerBoxR n \ (A ×ˢ Finset.univ)) (η \ (A ×ˢ Finset.univ))
    else 0 := by
  let M : Finset Site := optFinset optU ∪ (optFinset optV₁ ∪ optFinset optV₂)
  have hU : A ∪ (M ∪ (optFinset optW₁ ∪ optFinset optW₂)) =
      ((A ∪ M) ∪ optFinset optW₁) ∪ optFinset optW₂ := by ext z; simp
  change expect (stepPairBatch dir m₁ m₂ optU optV₁ optV₂ optW₁ optW₂) (fun p ↦
      if η_a ∪ p.1 = η ∩ ((A ∪ (M ∪ (optFinset optW₁ ∪ optFinset optW₂))) ×ˢ Finset.univ) then
        History.prodMass (p₀Rat : ℝ)
          (layerBoxR n \ ((A ∪ (M ∪ (optFinset optW₁ ∪ optFinset optW₂))) ×ˢ Finset.univ))
          (η \ ((A ∪ (M ∪ (optFinset optW₁ ∪ optFinset optW₂))) ×ˢ Finset.univ))
      else 0) = _
  rw [hU]
  simp only [stepPairBatch, expect_bindDist, expect_mapDist, ← Finset.union_assoc]
  have hstep1 : ∀ pM ∈ stepPairMaj dir m₁.isW m₂.isW optU optV₁ optV₂, pM.2 ≠ 0 →
      expect (stepPairMinOpt dir m₁ optW₁) (fun pW1 ↦
        expect (stepPairMinOpt dir m₂ optW₂) (fun pW2 ↦
          if ((η_a ∪ pM.1.1) ∪ pW1.1) ∪ pW2.1 =
              η ∩ ((((A ∪ M) ∪ optFinset optW₁) ∪ optFinset optW₂) ×ˢ Finset.univ) then
            History.prodMass (p₀Rat : ℝ)
              (layerBoxR n \ ((((A ∪ M) ∪ optFinset optW₁) ∪ optFinset optW₂) ×ˢ Finset.univ))
              (η \ ((((A ∪ M) ∪ optFinset optW₁) ∪ optFinset optW₂) ×ˢ Finset.univ))
          else 0)) =
      if η_a ∪ pM.1.1 = η ∩ ((A ∪ M) ×ˢ Finset.univ) then
        History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((A ∪ M) ×ˢ Finset.univ))
          (η \ ((A ∪ M) ×ˢ Finset.univ))
      else 0 := by
    intro pM hpM _
    have hpM_sub : η_a ∪ pM.1.1 ⊆ (A ∪ M) ×ˢ Finset.univ := by
      intro v hv
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · have := hη_a hv1; simp at this ⊢; exact Or.inl this
      · have := stepPairMaj_η_sub _ _ _ _ _ _ hpM hv2; simp [M] at this ⊢; exact Or.inr this
    have hstep2 : ∀ pW1 ∈ stepPairMinOpt dir m₁ optW₁, pW1.2 ≠ 0 →
        expect (stepPairMinOpt dir m₂ optW₂) (fun pW2 ↦
          if ((η_a ∪ pM.1.1) ∪ pW1.1.1) ∪ pW2.1 =
              η ∩ ((((A ∪ M) ∪ optFinset optW₁) ∪ optFinset optW₂) ×ˢ Finset.univ) then
            History.prodMass (p₀Rat : ℝ)
              (layerBoxR n \ ((((A ∪ M) ∪ optFinset optW₁) ∪ optFinset optW₂) ×ˢ Finset.univ))
              (η \ ((((A ∪ M) ∪ optFinset optW₁) ∪ optFinset optW₂) ×ˢ Finset.univ))
          else 0) =
        if (η_a ∪ pM.1.1) ∪ pW1.1.1 = η ∩ (((A ∪ M) ∪ optFinset optW₁) ×ˢ Finset.univ) then
          History.prodMass (p₀Rat : ℝ) (layerBoxR n \ (((A ∪ M) ∪ optFinset optW₁) ×ˢ Finset.univ))
            (η \ (((A ∪ M) ∪ optFinset optW₁) ×ˢ Finset.univ))
        else 0 := by
      intro pW1 hpW1 _
      have hpW1_sub : (η_a ∪ pM.1.1) ∪ pW1.1.1 ⊆ ((A ∪ M) ∪ optFinset optW₁) ×ˢ Finset.univ := by
        intro v hv
        rcases Finset.mem_union.mp hv with hv1 | hv2
        · have := hpM_sub hv1; simp at this ⊢; tauto
        · have := stepPairMinOpt_η_sub _ _ _ hpW1 hv2; simp at this ⊢; tauto
      exact expect_stepPairMinOpt_layerMarginal n dir m₂
        (fun y hy ↦ hbox y (Finset.mem_union_right _ (Finset.mem_union_right _ hy)))
        (fun y hy hmem ↦ by
          simp only [Finset.mem_union] at hmem
          rcases hmem with (hA | hM) | hW1
          · exact hfresh y (Finset.mem_union_right _ (Finset.mem_union_right _ hy)) hA
          · exact Finset.disjoint_left.mp hdisj_mw2 (Finset.mem_union_left _ hM) hy
          · exact Finset.disjoint_left.mp hdisj_mw2 (Finset.mem_union_right _ hW1) hy)
        hpW1_sub
    trans expect (stepPairMinOpt dir m₁ optW₁) (fun pW1 ↦
      if (η_a ∪ pM.1.1) ∪ pW1.1 = η ∩ (((A ∪ M) ∪ optFinset optW₁) ×ˢ Finset.univ) then
        History.prodMass (p₀Rat : ℝ) (layerBoxR n \ (((A ∪ M) ∪ optFinset optW₁) ×ˢ Finset.univ))
          (η \ (((A ∪ M) ∪ optFinset optW₁) ×ˢ Finset.univ))
      else 0)
    · exact expect_congr hstep2
    · exact expect_stepPairMinOpt_layerMarginal n dir m₁
        (fun y hy ↦ hbox y (Finset.mem_union_right _ (Finset.mem_union_left _ hy)))
        (fun y hy hmem ↦ by
          simp only [Finset.mem_union] at hmem
          rcases hmem with hA | hM
          · exact hfresh y (Finset.mem_union_right _ (Finset.mem_union_left _ hy)) hA
          · exact Finset.disjoint_left.mp hdisj_mw1 hM hy)
        hpM_sub
  trans expect (stepPairMaj dir m₁.isW m₂.isW optU optV₁ optV₂) (fun pM ↦
    if η_a ∪ pM.1 = η ∩ ((A ∪ M) ×ˢ Finset.univ) then
      History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((A ∪ M) ×ˢ Finset.univ))
        (η \ ((A ∪ M) ×ˢ Finset.univ))
    else 0)
  · exact expect_congr hstep1
  · exact expect_stepPairMaj_layerMarginal n dir m₁.isW m₂.isW hdisj_u hdisj_v
      (fun y hy ↦ hbox y (Finset.mem_union_left _ hy))
      (fun y hy ↦ hfresh y (Finset.mem_union_left _ hy)) hη_a

/-! #### Comparison-marginal lemmas for `pubStepBatch` and `pubStepPairBatch` -/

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
      push_cast; ring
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
    rcases hx with rfl | rfl | rfl | rfl <;> simp [Finset.subset_iff]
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
  have hU : A ∪ (majs ++ mins).toFinset = (A ∪ majs.toFinset) ∪ mins.toFinset := by ext z; simp
  rw [hU]
  simp only [pubStepBatch, expect_bindDist, expect_mapDist, ← Finset.union_assoc]
  have hnodup_maj : majs.Nodup := (List.nodup_append.mp hnodup).1
  have hdisj : ∀ y ∈ mins, y ∉ majs := fun y hy hmaj' ↦
    (List.nodup_append.mp hnodup).2.2 y hmaj' y hy rfl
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

private theorem pubOptSite_S_sub (dir : Bool) (typ : SlotType) (opt : Option Site) {x}
    (hx : x ∈ pubOptSite dir typ opt) : x.1.1 ⊆ optFinset opt := by
  cases opt with
  | none => simp [pubOptSite] at hx; subst hx; simp
  | some y =>
    simp only [pubOptSite, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp [optFinset]

private theorem expect_pubOptSite_compMarginal (n : ℕ) (dir : Bool) (typ : SlotType)
    {A : Finset Site} {opt : Option Site}
    (hbox : ∀ y ∈ optFinset opt, y ∈ boxR n) (hfresh : ∀ y ∈ optFinset opt, y ∉ A)
    {S ξ : Finset Site} (hS : S ⊆ A) :
    expect (pubOptSite dir typ opt) (fun p ↦
      if S ∪ p.1 = ξ ∩ (A ∪ optFinset opt) then
        History.prodMass (q₀Rat : ℝ) (boxR n \ (A ∪ optFinset opt)) (ξ \ (A ∪ optFinset opt))
      else 0) =
    if S = ξ ∩ A then
      History.prodMass (q₀Rat : ℝ) (boxR n \ A) (ξ \ A)
    else 0 := by
  cases opt with
  | none => simp [pubOptSite, optFinset]
  | some y =>
    have hAy : A ∪ optFinset (some y) = insert y A := by ext z; simp [optFinset]
    rw [hAy]
    simpa [pubOptSite, exposeBit, expect_cons, expect_nil] using
      expect_exposeBit_compMarginal n (hbox y (by simp [optFinset]))
        (hfresh y (by simp [optFinset])) hS

private theorem pubStepPairMaj_S_sub (dir : Bool) (optU optV₁ optV₂ : Option Site) {x}
    (hx : x ∈ pubStepPairMaj dir optU optV₁ optV₂) :
    x.1.1 ⊆ optFinset optU ∪ (optFinset optV₁ ∪ optFinset optV₂) := by
  cases optU with
  | none =>
    simp only [pubStepPairMaj, mem_bindDist_iff, mem_mapDist_iff] at hx
    rcases hx with ⟨p1, hp1, _, ⟨p2, hp2, rfl⟩, rfl⟩
    simp only [optFinset, Finset.empty_union]
    exact Finset.union_subset ((pubOptSite_S_sub _ _ _ hp1).trans Finset.subset_union_left)
      ((pubOptSite_S_sub _ _ _ hp2).trans Finset.subset_union_right)
  | some u =>
    simp only [pubStepPairMaj, mem_bindDist_iff, mem_mapDist_iff] at hx
    rcases hx with ⟨pu, hpu, _, ⟨p1, hp1, _, ⟨p2, hp2, rfl⟩, rfl⟩, rfl⟩
    have hpu_sub : pu.1.2.1 ⊆ optFinset (some u) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpu
      rcases hpu with rfl | rfl <;> simp [optFinset]
    exact Finset.union_subset (hpu_sub.trans Finset.subset_union_left)
      ((Finset.union_subset ((pubOptSite_S_sub _ _ _ hp1).trans Finset.subset_union_left)
        ((pubOptSite_S_sub _ _ _ hp2).trans Finset.subset_union_right)).trans Finset.subset_union_right)

private theorem expect_pubStepPairMaj_compMarginal (n : ℕ) (dir : Bool)
    {A : Finset Site} {optU optV₁ optV₂ : Option Site}
    (hdisj_u : Disjoint (optFinset optU) (optFinset optV₁ ∪ optFinset optV₂))
    (hdisj_v : Disjoint (optFinset optV₁) (optFinset optV₂))
    (hbox : ∀ y ∈ optFinset optU ∪ (optFinset optV₁ ∪ optFinset optV₂), y ∈ boxR n)
    (hfresh : ∀ y ∈ optFinset optU ∪ (optFinset optV₁ ∪ optFinset optV₂), y ∉ A)
    {S ξ : Finset Site} (hS : S ⊆ A) :
    expect (pubStepPairMaj dir optU optV₁ optV₂) (fun p ↦
      if S ∪ p.1 = ξ ∩ (A ∪ (optFinset optU ∪ (optFinset optV₁ ∪ optFinset optV₂))) then
        History.prodMass (q₀Rat : ℝ)
          (boxR n \ (A ∪ (optFinset optU ∪ (optFinset optV₁ ∪ optFinset optV₂))))
          (ξ \ (A ∪ (optFinset optU ∪ (optFinset optV₁ ∪ optFinset optV₂))))
      else 0) =
    if S = ξ ∩ A then
      History.prodMass (q₀Rat : ℝ) (boxR n \ A) (ξ \ A)
    else 0 := by
  have hpair2 : ∀ (typ : SlotType) (A' S' : Finset Site),
      S' ⊆ A' →
      (∀ y ∈ optFinset optV₁ ∪ optFinset optV₂, y ∉ A') →
      expect (pubOptSite dir typ optV₁) (fun p1 ↦
        expect (pubOptSite dir typ optV₂) (fun p2 ↦
          if (S' ∪ p1.1) ∪ p2.1 = ξ ∩ ((A' ∪ optFinset optV₁) ∪ optFinset optV₂) then
            History.prodMass (q₀Rat : ℝ) (boxR n \ ((A' ∪ optFinset optV₁) ∪ optFinset optV₂))
              (ξ \ ((A' ∪ optFinset optV₁) ∪ optFinset optV₂))
          else 0)) =
      if S' = ξ ∩ A' then
        History.prodMass (q₀Rat : ℝ) (boxR n \ A') (ξ \ A')
      else 0 := by
    intro typ A' S' hS' hfr'
    have hstep2 : ∀ p1 ∈ pubOptSite dir typ optV₁, p1.2 ≠ 0 →
        expect (pubOptSite dir typ optV₂) (fun p2 ↦
          if (S' ∪ p1.1.1) ∪ p2.1 = ξ ∩ ((A' ∪ optFinset optV₁) ∪ optFinset optV₂) then
            History.prodMass (q₀Rat : ℝ) (boxR n \ ((A' ∪ optFinset optV₁) ∪ optFinset optV₂))
              (ξ \ ((A' ∪ optFinset optV₁) ∪ optFinset optV₂))
          else 0) =
        if S' ∪ p1.1.1 = ξ ∩ (A' ∪ optFinset optV₁) then
          History.prodMass (q₀Rat : ℝ) (boxR n \ (A' ∪ optFinset optV₁)) (ξ \ (A' ∪ optFinset optV₁))
        else 0 := by
      intro p1 hp1 _
      exact expect_pubOptSite_compMarginal n dir typ
        (fun y hy ↦ hbox y (Finset.mem_union_right _ (Finset.mem_union_right _ hy)))
        (fun y hy hmem ↦ by
          rcases Finset.mem_union.mp hmem with hA' | hV1
          · exact hfr' y (Finset.mem_union_right _ hy) hA'
          · exact Finset.disjoint_left.mp hdisj_v hV1 hy)
        (Finset.union_subset (hS'.trans Finset.subset_union_left)
          ((pubOptSite_S_sub _ _ _ hp1).trans Finset.subset_union_right))
    trans expect (pubOptSite dir typ optV₁) (fun p1 ↦
      if S' ∪ p1.1 = ξ ∩ (A' ∪ optFinset optV₁) then
        History.prodMass (q₀Rat : ℝ) (boxR n \ (A' ∪ optFinset optV₁)) (ξ \ (A' ∪ optFinset optV₁))
      else 0)
    · exact expect_congr hstep2
    · exact expect_pubOptSite_compMarginal n dir typ
        (fun y hy ↦ hbox y (Finset.mem_union_right _ (Finset.mem_union_left _ hy)))
        (fun y hy ↦ hfr' y (Finset.mem_union_left _ hy)) hS'
  cases optU with
  | none =>
    have hU : A ∪ (optFinset none ∪ (optFinset optV₁ ∪ optFinset optV₂)) =
        (A ∪ optFinset optV₁) ∪ optFinset optV₂ := by ext z; simp [optFinset]
    rw [hU]
    simp only [pubStepPairMaj, expect_bindDist, expect_mapDist, ← Finset.union_assoc]
    exact hpair2 .F A S hS (fun y hy ↦ hfresh y (Finset.mem_union_right _ hy))
  | some u =>
    have hU : A ∪ (optFinset (some u) ∪ (optFinset optV₁ ∪ optFinset optV₂)) =
        (insert u A ∪ optFinset optV₁) ∪ optFinset optV₂ := by ext z; simp [optFinset]
    rw [hU]
    simp only [pubStepPairMaj, expect_bindDist, expect_mapDist, ← Finset.union_assoc]
    have hfr_u : ∀ y ∈ optFinset optV₁ ∪ optFinset optV₂, y ∉ insert u A := by
      intro y hy hmem
      rcases Finset.mem_insert.mp hmem with rfl | hA
      · exact Finset.disjoint_left.mp hdisj_u (by simp [optFinset]) hy
      · exact hfresh y (Finset.mem_union_right _ hy) hA
    simp only [expect_cons, expect_nil, add_zero, Bool.false_eq_true, ↓reduceIte]
    rw [hpair2 .F (insert u A) (S ∪ ∅)
          (Finset.union_subset (hS.trans (Finset.subset_insert _ _)) (Finset.empty_subset _)) hfr_u,
        hpair2 .L (insert u A) (S ∪ {u})
          (Finset.union_subset (hS.trans (Finset.subset_insert _ _)) (by simp)) hfr_u]
    simpa [exposeBit, expect_cons, expect_nil, add_zero] using
      expect_exposeBit_compMarginal n (ξ := ξ) (hbox u (by simp [optFinset]))
        (hfresh u (by simp [optFinset])) hS

private theorem expect_pubStepPairBatch_compMarginal (n : ℕ) (dir : Bool)
    {A : Finset Site} {optU optV₁ optV₂ optW₁ optW₂ : Option Site}
    (hdisj_u : Disjoint (optFinset optU) (optFinset optV₁ ∪ optFinset optV₂))
    (hdisj_v : Disjoint (optFinset optV₁) (optFinset optV₂))
    (hdisj_mw1 : Disjoint (optFinset optU ∪ (optFinset optV₁ ∪ optFinset optV₂)) (optFinset optW₁))
    (hdisj_mw2 : Disjoint ((optFinset optU ∪ (optFinset optV₁ ∪ optFinset optV₂)) ∪ optFinset optW₁)
      (optFinset optW₂))
    (hbox : ∀ y ∈ (optFinset optU ∪ (optFinset optV₁ ∪ optFinset optV₂)) ∪ (optFinset optW₁ ∪ optFinset optW₂),
      y ∈ boxR n)
    (hfresh : ∀ y ∈ (optFinset optU ∪ (optFinset optV₁ ∪ optFinset optV₂)) ∪ (optFinset optW₁ ∪ optFinset optW₂),
      y ∉ A)
    {S ξ : Finset Site} (hS : S ⊆ A) :
    expect (pubStepPairBatch dir optU optV₁ optV₂ optW₁ optW₂) (fun p ↦
      if S ∪ p.1 = ξ ∩ (A ∪ ((optFinset optU ∪ (optFinset optV₁ ∪ optFinset optV₂)) ∪
          (optFinset optW₁ ∪ optFinset optW₂))) then
        History.prodMass (q₀Rat : ℝ)
          (boxR n \ (A ∪ ((optFinset optU ∪ (optFinset optV₁ ∪ optFinset optV₂)) ∪
            (optFinset optW₁ ∪ optFinset optW₂))))
          (ξ \ (A ∪ ((optFinset optU ∪ (optFinset optV₁ ∪ optFinset optV₂)) ∪
            (optFinset optW₁ ∪ optFinset optW₂))))
      else 0) =
    if S = ξ ∩ A then
      History.prodMass (q₀Rat : ℝ) (boxR n \ A) (ξ \ A)
    else 0 := by
  let M : Finset Site := optFinset optU ∪ (optFinset optV₁ ∪ optFinset optV₂)
  have hU : A ∪ (M ∪ (optFinset optW₁ ∪ optFinset optW₂)) =
      ((A ∪ M) ∪ optFinset optW₁) ∪ optFinset optW₂ := by ext z; simp
  change expect (pubStepPairBatch dir optU optV₁ optV₂ optW₁ optW₂) (fun p ↦
      if S ∪ p.1 = ξ ∩ (A ∪ (M ∪ (optFinset optW₁ ∪ optFinset optW₂))) then
        History.prodMass (q₀Rat : ℝ) (boxR n \ (A ∪ (M ∪ (optFinset optW₁ ∪ optFinset optW₂))))
          (ξ \ (A ∪ (M ∪ (optFinset optW₁ ∪ optFinset optW₂))))
      else 0) = _
  rw [hU]
  simp only [pubStepPairBatch, expect_bindDist, expect_mapDist, ← Finset.union_assoc]
  have hstep1 : ∀ pM ∈ pubStepPairMaj dir optU optV₁ optV₂, pM.2 ≠ 0 →
      expect (pubOptSite (!dir) .L optW₁) (fun pW1 ↦
        expect (pubOptSite (!dir) .L optW₂) (fun pW2 ↦
          if ((S ∪ pM.1.1) ∪ pW1.1) ∪ pW2.1 =
              ξ ∩ (((A ∪ M) ∪ optFinset optW₁) ∪ optFinset optW₂) then
            History.prodMass (q₀Rat : ℝ) (boxR n \ (((A ∪ M) ∪ optFinset optW₁) ∪ optFinset optW₂))
              (ξ \ (((A ∪ M) ∪ optFinset optW₁) ∪ optFinset optW₂))
          else 0)) =
      if S ∪ pM.1.1 = ξ ∩ (A ∪ M) then
        History.prodMass (q₀Rat : ℝ) (boxR n \ (A ∪ M)) (ξ \ (A ∪ M))
      else 0 := by
    intro pM hpM _
    have hpM_sub : S ∪ pM.1.1 ⊆ A ∪ M :=
      Finset.union_subset (hS.trans Finset.subset_union_left)
        ((pubStepPairMaj_S_sub _ _ _ _ hpM).trans Finset.subset_union_right)
    have hstep2 : ∀ pW1 ∈ pubOptSite (!dir) .L optW₁, pW1.2 ≠ 0 →
        expect (pubOptSite (!dir) .L optW₂) (fun pW2 ↦
          if ((S ∪ pM.1.1) ∪ pW1.1.1) ∪ pW2.1 =
              ξ ∩ (((A ∪ M) ∪ optFinset optW₁) ∪ optFinset optW₂) then
            History.prodMass (q₀Rat : ℝ) (boxR n \ (((A ∪ M) ∪ optFinset optW₁) ∪ optFinset optW₂))
              (ξ \ (((A ∪ M) ∪ optFinset optW₁) ∪ optFinset optW₂))
          else 0) =
        if (S ∪ pM.1.1) ∪ pW1.1.1 = ξ ∩ ((A ∪ M) ∪ optFinset optW₁) then
          History.prodMass (q₀Rat : ℝ) (boxR n \ ((A ∪ M) ∪ optFinset optW₁))
            (ξ \ ((A ∪ M) ∪ optFinset optW₁))
        else 0 := by
      intro pW1 hpW1 _
      exact expect_pubOptSite_compMarginal n (!dir) .L
        (fun y hy ↦ hbox y (Finset.mem_union_right _ (Finset.mem_union_right _ hy)))
        (fun y hy hmem ↦ by
          simp only [Finset.mem_union] at hmem
          rcases hmem with (hA | hM) | hW1
          · exact hfresh y (Finset.mem_union_right _ (Finset.mem_union_right _ hy)) hA
          · exact Finset.disjoint_left.mp hdisj_mw2 (Finset.mem_union_left _ hM) hy
          · exact Finset.disjoint_left.mp hdisj_mw2 (Finset.mem_union_right _ hW1) hy)
        (Finset.union_subset (hpM_sub.trans Finset.subset_union_left)
          ((pubOptSite_S_sub _ _ _ hpW1).trans Finset.subset_union_right))
    trans expect (pubOptSite (!dir) .L optW₁) (fun pW1 ↦
      if (S ∪ pM.1.1) ∪ pW1.1 = ξ ∩ ((A ∪ M) ∪ optFinset optW₁) then
        History.prodMass (q₀Rat : ℝ) (boxR n \ ((A ∪ M) ∪ optFinset optW₁))
          (ξ \ ((A ∪ M) ∪ optFinset optW₁))
      else 0)
    · exact expect_congr hstep2
    · exact expect_pubOptSite_compMarginal n (!dir) .L
        (fun y hy ↦ hbox y (Finset.mem_union_right _ (Finset.mem_union_left _ hy)))
        (fun y hy hmem ↦ by
          rcases Finset.mem_union.mp hmem with hA | hM
          · exact hfresh y (Finset.mem_union_right _ (Finset.mem_union_left _ hy)) hA
          · exact Finset.disjoint_left.mp hdisj_mw1 hM hy)
        hpM_sub
  trans expect (pubStepPairMaj dir optU optV₁ optV₂) (fun pM ↦
    if S ∪ pM.1 = ξ ∩ (A ∪ M) then
      History.prodMass (q₀Rat : ℝ) (boxR n \ (A ∪ M)) (ξ \ (A ∪ M))
    else 0)
  · exact expect_congr hstep1
  · exact expect_pubStepPairMaj_compMarginal n dir hdisj_u hdisj_v
      (fun y hy ↦ hbox y (Finset.mem_union_left _ hy))
      (fun y hy ↦ hfresh y (Finset.mem_union_left _ hy)) hS

/-! #### Root expansion (step 0) -/

def rootChildStep (y : Site) (childDir : Bool) :
    Dist (Finset LayerSite × Finset Site × List QEntry × List QMark) :=
  bindDist (exposeCol y) fun p ↦
    mapDist (fun x ↦ (p.1, x))
      (singleOutDist y childDir .F rootChildKernel (colMark childDir true p.2.1 p.2.2))

def rootChildPubStep (y : Site) (childDir : Bool) : Dist (Finset Site × List QEntry) :=
  [ ((∅, []), (p₀Rat : ℝ)),
    (({y}, [.single y childDir .F]), (q₀Rat : ℝ)) ]

def foldRootAtom : List (Site × Bool) → Dist Atom
  | [] => [(⟨⟨{(0, 0)}, {(0, 0)}, {(0, 0)}, []⟩, ∅, []⟩, 1)]
  | (y, d) :: rest =>
    bindDist (foldRootAtom rest) fun a ↦
      mapDist (fun p ↦
        ⟨⟨insert y a.st.assigned, a.st.successes ∪ p.2.1, a.st.expanded,
          a.st.queue ++ p.2.2.1⟩, a.η ∪ p.1, a.marks ++ p.2.2.2⟩)
        (rootChildStep y d)

def foldRootPub : List (Site × Bool) → Dist PubState
  | [] => [(⟨{(0, 0)}, {(0, 0)}, {(0, 0)}, []⟩, 1)]
  | (y, d) :: rest =>
    bindDist (foldRootPub rest) fun st ↦
      mapDist (fun p ↦
        ⟨insert y st.assigned, st.successes ∪ p.1, st.expanded, st.queue ++ p.2⟩)
        (rootChildPubStep y d)

def rootNbrs : List (Site × Bool) :=
  [((1, 0), true), ((0, 1), true), ((-1, 0), false), ((0, -1), false)]

def initAtomDist : Dist Atom := foldRootAtom rootNbrs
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
    (f : Finset Site → List QEntry → List QMark → ℝ) :
    expect (rootChildStep y d) (fun p ↦ f p.2.1 p.2.2.1 p.2.2.2) =
    expect (rootChildPubStep y d) (fun p ↦ expect (marksDist p.2) (fun ms ↦ f p.1 p.2 ms)) := by
  simp only [rootChildStep, expect_bindDist, expect_exposeCol, expect_mapDist, expect_singleOutDist]
  have hpush := fun out ↦ congrArg (Rat.cast (K := ℝ)) (rootChild_pushforward d out)
  push_cast at hpush
  simp only [mul_add, Finset.sum_add_distrib]
  simp_rw [← mul_assoc, ← Finset.sum_mul, hpush]
  simp only [rootChildPubStep, targetLaw, marksDist, entryMarkDist, expect_bindDist, expect_mapDist,
    markDist, expect_cons, expect_nil, add_zero, one_mul]
  push_cast; ring

private theorem foldRoot_pushforward (l : List (Site × Bool))
    (f : PubState → List QMark → ℝ) :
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
                  (η \ ((insert y (assignedNonRoot x.1.st)) ×ˢ Finset.univ)) else 0 := fun p1 ↦ by
            rw [expect_const, expect_singleOutDist_one _ _ _ _ _ (rootChildKernel_row_sum _), one_mul]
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
          rw [hS0, hS1]; exact h1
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

/-- Advance a coupled atom by one queue expansion step (either `.single` or `.pair`). -/
def advanceAtom (a : Atom) : Dist Atom :=
  match a.st.queue, a.marks with
  | .single s dir typ :: rest, .single m :: ms =>
    let majs := majSlots a.st.assigned s dir
    let mins := minSlots a.st.assigned s dir
    mapDist (fun p ↦
      ⟨⟨a.st.assigned ∪ neighbors s,
        a.st.successes ∪ p.2.1,
        insert s a.st.expanded,
        rest ++ p.2.2.1⟩,
       a.η ∪ p.1,
       ms ++ p.2.2.2⟩)
      (stepBatch typ dir m majs mins)
  | .pair s₁ s₂ dir :: rest, .pair m₁ m₂ :: ms =>
    let optU  := optSite a.st.assigned (maj2 s₁ dir)
    let optV₁ := optSite a.st.assigned (maj1 s₁ dir)
    let optV₂ := optSite a.st.assigned (maj2 s₂ dir)
    let optW₁ := optSite a.st.assigned (min2 s₁ dir)
    let optW₂ := optSite a.st.assigned (min1 s₂ dir)
    mapDist (fun p ↦
      ⟨⟨a.st.assigned ∪ (neighbors s₁ ∪ neighbors s₂),
        a.st.successes ∪ p.2.1,
        insert s₁ (insert s₂ a.st.expanded),
        rest ++ p.2.2.1⟩,
       a.η ∪ p.1,
       ms ++ p.2.2.2⟩)
      (stepPairBatch dir m₁ m₂ optU optV₁ optV₂ optW₁ optW₂)
  | _, _ => [(a, 1)]

/-- Advance a public state by one queue expansion step. -/
def advancePub (st : PubState) : Dist PubState :=
  match st.queue with
  | .single s dir _ :: rest =>
    let majs := majSlots st.assigned s dir
    let mins := minSlots st.assigned s dir
    mapDist (fun p ↦
      ⟨st.assigned ∪ neighbors s,
       st.successes ∪ p.1,
       insert s st.expanded,
       rest ++ p.2⟩)
      (pubStepBatch dir majs mins)
  | .pair s₁ s₂ dir :: rest =>
    let optU  := optSite st.assigned (maj2 s₁ dir)
    let optV₁ := optSite st.assigned (maj1 s₁ dir)
    let optV₂ := optSite st.assigned (maj2 s₂ dir)
    let optW₁ := optSite st.assigned (min2 s₁ dir)
    let optW₂ := optSite st.assigned (min1 s₂ dir)
    mapDist (fun p ↦
      ⟨st.assigned ∪ (neighbors s₁ ∪ neighbors s₂),
       st.successes ∪ p.1,
       insert s₁ (insert s₂ st.expanded),
       rest ++ p.2⟩)
      (pubStepPairBatch dir optU optV₁ optV₂ optW₁ optW₂)
  | [] => [(st, 1)]

def atomDist : ℕ → Dist Atom
  | 0 => initAtomDist
  | k + 1 => bindDist (atomDist k) advanceAtom

def pubDist : ℕ → Dist PubState
  | 0 => initPubDist
  | k + 1 => bindDist (pubDist k) advancePub

private theorem distNonneg_advanceAtom (a : Atom) : DistNonneg (advanceAtom a) := by
  unfold advanceAtom
  cases a.st.queue with
  | nil => intro x hx; simp at hx; subst hx; exact zero_le_one
  | cons hd rest =>
    cases hd with
    | single s dir typ =>
      cases a.marks with
      | nil => intro x hx; simp at hx; subst hx; exact zero_le_one
      | cons m ms =>
        cases m with
        | single m => exact distNonneg_mapDist _ (distNonneg_stepBatch _ _ _ _ _)
        | pair _ _ => intro x hx; simp at hx; subst hx; exact zero_le_one
    | pair s₁ s₂ dir =>
      cases a.marks with
      | nil => intro x hx; simp at hx; subst hx; exact zero_le_one
      | cons m ms =>
        cases m with
        | single _ => intro x hx; simp at hx; subst hx; exact zero_le_one
        | pair m₁ m₂ => exact distNonneg_mapDist _ (distNonneg_stepPairBatch _ _ _ _ _ _ _ _)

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

private theorem distNonneg_pubOptSite (dir : Bool) (typ : SlotType) (opt : Option Site) :
    DistNonneg (pubOptSite dir typ opt) := by
  cases opt with
  | none => intro z hz; simp [pubOptSite] at hz; subst hz; exact zero_le_one
  | some y =>
    intro z hz; simp only [pubOptSite, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact Rat.cast_nonneg.mpr (by decide +kernel : (0 : ℚ) ≤ p₀Rat)
    · exact Rat.cast_nonneg.mpr (by decide +kernel : (0 : ℚ) ≤ q₀Rat)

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
        rcases hz with rfl | rfl | rfl | rfl
        · exact Rat.cast_nonneg.mpr (by decide +kernel : (0 : ℚ) ≤ p₀Rat ^ 2)
        · exact Rat.cast_nonneg.mpr (by decide +kernel : (0 : ℚ) ≤ p₀Rat * q₀Rat)
        · exact Rat.cast_nonneg.mpr (by decide +kernel : (0 : ℚ) ≤ p₀Rat * q₀Rat)
        · exact Rat.cast_nonneg.mpr (by decide +kernel : (0 : ℚ) ≤ q₀Rat ^ 2)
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

private theorem distNonneg_pubStepPairMaj (dir : Bool) (optU optV₁ optV₂ : Option Site) :
    DistNonneg (pubStepPairMaj dir optU optV₁ optV₂) := by
  cases optU with
  | none =>
    unfold pubStepPairMaj
    exact distNonneg_bindDist (distNonneg_pubOptSite _ _ _) fun _ ↦
      distNonneg_mapDist _ (distNonneg_pubOptSite _ _ _)
  | some u =>
    unfold pubStepPairMaj
    refine distNonneg_bindDist ?_ fun pu ↦
      distNonneg_bindDist (distNonneg_pubOptSite _ _ _) fun _ ↦
        distNonneg_mapDist _ (distNonneg_pubOptSite _ _ _)
    intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact Rat.cast_nonneg.mpr (by decide +kernel : (0 : ℚ) ≤ p₀Rat)
    · exact Rat.cast_nonneg.mpr (by decide +kernel : (0 : ℚ) ≤ q₀Rat)

private theorem distNonneg_pubDist : ∀ k, DistNonneg (pubDist k)
  | 0 => distNonneg_foldRootPub rootNbrs
  | k + 1 => distNonneg_bindDist (distNonneg_pubDist k) fun st ↦ by
      unfold advancePub
      cases st.queue with
      | nil => intro z hz; simp at hz; subst hz; exact zero_le_one
      | cons hd rest =>
        cases hd
        · exact distNonneg_mapDist _ (distNonneg_bindDist (distNonneg_pubStepMaj _ _)
            fun _ ↦ distNonneg_mapDist _ (distNonneg_pubStepMin _ _))
        · exact distNonneg_mapDist _ (distNonneg_bindDist (distNonneg_pubStepPairMaj _ _ _ _)
            fun _ ↦ distNonneg_bindDist (distNonneg_pubOptSite _ _ _)
              fun _ ↦ distNonneg_mapDist _ (distNonneg_pubOptSite _ _ _))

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

private theorem rootNbrs_nodup : (rootNbrs.map Prod.fst).Nodup := by decide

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

private theorem queueSites_append (q₁ q₂ : List QEntry) :
    queueSites (q₁ ++ q₂) = queueSites q₁ ++ queueSites q₂ := by
  simp [queueSites, List.flatMap_append]

private theorem mem_queueSites_iff {z : Site} {q : List QEntry} :
    z ∈ queueSites q ↔ ∃ e ∈ q, z ∈ e.sites := by
  simp [queueSites, List.mem_flatMap]

private theorem validAtom_init (n : ℕ) :
    ∀ x ∈ initAtomDist, x.2 ≠ 0 → ValidAtom n 0 x.1 := by
  have hfold : ∀ l : List (Site × Bool),
      (∀ p ∈ l, p ∈ rootNbrs) → (l.map Prod.fst).Nodup →
      ∀ x ∈ foldRootAtom l, x.2 ≠ 0 →
        x.1.st.assigned = insert (0, 0) (l.map Prod.fst).toFinset ∧
        x.1.st.expanded = {(0, 0)} ∧
        x.1.st.expanded ⊆ x.1.st.successes ∧
        x.1.st.successes ⊆ x.1.st.assigned ∧
        (queueSites x.1.st.queue).Nodup ∧
        (∀ e ∈ x.1.st.queue, ∃ s d, e = .single s d .F ∧ s ≠ (0, 0) ∧
          s ∈ x.1.st.successes ∧ isParentOf (0, 0) s d) ∧
        (∀ z ∈ x.1.st.successes, z = (0, 0) ∨ z ∈ queueSites x.1.st.queue) ∧
        x.1.marks.length = x.1.st.queue.length ∧
        x.1.η ⊆ assignedLayer x.1.st ∧
        (∀ (i : ℕ) (hi : i < x.1.st.queue.length) (hm : i < x.1.marks.length),
          EntryReach x.1.η x.1.st.queue[i] x.1.marks[i]) := by
    intro l
    induction l with
    | nil =>
      intro _ _ x hx _
      simp only [foldRootAtom, List.mem_singleton] at hx
      subst hx
      refine ⟨by simp, rfl, Finset.Subset.rfl, Finset.Subset.rfl, by simp [queueSites], by simp,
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
      have hy_not_q : y ∉ queueSites a.1.st.queue := by
        intro hm
        rw [mem_queueSites_iff] at hm
        rcases hm with ⟨e, he, hye⟩
        obtain ⟨s, d', rfl, hs0, hs_succ, _⟩ := h_qprop e he
        simp only [QEntry.sites, List.mem_singleton] at hye; subst hye
        have h1 := h_sa hs_succ
        rw [h_ass] at h1
        simp only [Finset.mem_insert, List.mem_toFinset] at h1
        rcases h1 with h1 | h1
        · exact hs0 h1
        · exact hy_fresh h1
      have hpar : isParentOf (0, 0) y d := by
        simp only [rootNbrs, List.mem_cons, List.not_mem_nil, or_false] at hyd
        rcases hyd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [isParentOf, min1, min2]
      have hroot_cond : if d then y = (1, 0) ∨ y = (0, 1) else y = (-1, 0) ∨ y = (0, -1) := by
        simp only [rootNbrs, List.mem_cons, List.not_mem_nil, or_false] at hyd
        rcases hyd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      have hsub_occ : ∀ v, v ∈ insertRoot a.1.η → v ∈ insertRoot (a.1.η ∪ q.1.1) := by
        intro v hv; simp only [insertRoot, Finset.mem_insert, Finset.mem_union] at hv ⊢; tauto
      have hout_cases :
          (out.1 = (∅, [], [])) ∨
          (∃ m : Mark, out.1 = ({y}, [.single y d .F], [.single m]) ∧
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
        · simpa [queueSites] using h_qnd
        · rw [queueSites_append, List.nodup_append]
          refine ⟨h_qnd, by simp [queueSites, QEntry.sites], fun z hz1 z' hz2 heq ↦ ?_⟩
          simp only [queueSites, QEntry.sites, List.flatMap_cons, List.flatMap_nil,
            List.append_nil, List.mem_singleton] at hz2
          subst hz2; subst heq; exact hy_not_q hz1
      · intro e he
        rcases hout_cases with h0 | ⟨m, h0, _⟩ <;> rw [h0] at he ⊢
        · simp only [List.append_nil] at he
          obtain ⟨s, d', rfl, h1, h2, h3⟩ := h_qprop e he
          exact ⟨s, d', rfl, h1, Finset.mem_union_left _ h2, h3⟩
        · simp only [List.mem_append, List.mem_singleton] at he
          rcases he with he | rfl
          · obtain ⟨s, d', rfl, h1, h2, h3⟩ := h_qprop e he
            exact ⟨s, d', rfl, h1, Finset.mem_union_left _ h2, h3⟩
          · exact ⟨y, d, rfl, hy_ne0, Finset.mem_union_right _ (Finset.mem_singleton_self y), hpar⟩
      · intro z hz
        rcases Finset.mem_union.mp hz with hz1 | hz2
        · rcases h_su z hz1 with rfl | hq'
          · exact Or.inl rfl
          · exact Or.inr (by rw [queueSites_append]; exact List.mem_append_left _ hq')
        · rcases hout_cases with h0 | ⟨m, h0, _⟩ <;> rw [h0] at hz2 ⊢
          · simp at hz2
          · simp only [Finset.mem_singleton] at hz2; subst hz2
            exact Or.inr (by rw [queueSites_append]; exact List.mem_append_right _ (by simp [queueSites, QEntry.sites]))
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
      · intro i hi hm
        by_cases hlt : i < a.1.st.queue.length
        · have hgetq : (a.1.st.queue ++ out.1.2.1)[i] = a.1.st.queue[i] := List.getElem_append_left hlt
          have hgetm : (a.1.marks ++ out.1.2.2)[i] = a.1.marks[i]'(by omega) := List.getElem_append_left (by omega)
          dsimp only at hi hm ⊢
          rw [hgetq, hgetm]
          exact entryReach_mono hsub_occ (h_qreach i hlt (by omega))
        · rcases hout_cases with h0 | ⟨m, h0, hle⟩
          · simp [h0] at hi; omega
          · simp only [h0, List.length_append, List.length_singleton] at hi
            have hi_eq : i = a.1.st.queue.length := by omega
            have hgetq : (a.1.st.queue ++ out.1.2.1)[i] = .single y d .F := by simp [h0, hi_eq]
            have hgetm : (a.1.marks ++ out.1.2.2)[i] = .single m := by simp [h0, hi_eq, h_mlen]
            dsimp only at ⊢
            rw [hgetq, hgetm]
            intro j hj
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
    rw [h_ass]; intro z hz
    simp only [neighbors, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp [rootNbrs]
  have hass_ball : x.1.st.assigned ⊆ ball 1 := by
    rw [h_ass]; intro z hz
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
    fun z hz hmem ↦ by
      rw [mem_queueSites_iff] at hz
      rcases hz with ⟨e, he, hze⟩
      obtain ⟨s, d, rfl, hs0, _, _⟩ := h_qprop e he
      simp only [QEntry.sites, List.mem_singleton] at hze; subst hze
      exact hs0 (Finset.mem_singleton.mp (h_exp ▸ hmem)),
    fun z hz ↦ by
      rw [mem_queueSites_iff] at hz
      rcases hz with ⟨e, he, hze⟩
      obtain ⟨s, d, rfl, _, hs_succ, _⟩ := h_qprop e he
      simp only [QEntry.sites, List.mem_singleton] at hze; subst hze; exact hs_succ,
    fun z hz ↦ by
      rcases h_su z hz with rfl | h
      · exact Or.inl (h_exp ▸ Finset.mem_singleton_self _)
      · exact Or.inr h,
    fun e he ↦ by
      obtain ⟨s, d, rfl, _, _, hpar⟩ := h_qprop e he
      exact ⟨(0, 0), h_exp ▸ Finset.mem_singleton_self _, hpar⟩,
    (fun i hi s d hL ↦ by
      obtain ⟨s', d', heq, _, _, _⟩ := h_qprop _ (List.getElem_mem hi)
      rw [heq] at hL; exact nomatch hL),
    Or.inr (by rw [h_exp]; simp)⟩,
    h_mlen, h_η,
    fun z hz ↦ by
      have hz0 : z = (0, 0) := Finset.mem_singleton.mp (h_exp ▸ hz)
      subst hz0; exact ⟨0, ⟨Finset.mem_insert_self _ _, .refl⟩⟩,
    h_qreach⟩

private theorem single_slots_props {n k : ℕ} {st : PubState} (hv : ValidPub n k st)
    {s : Site} {dir : Bool} {typ : SlotType} {rest : List QEntry}
    (hq : st.queue = .single s dir typ :: rest) (hk : k < n) :
    let majs := majSlots st.assigned s dir
    let mins := minSlots st.assigned s dir
    majs.length ≤ 2 ∧
    (typ = .L → majs.length ≤ 1) ∧
    mins.length ≤ 1 ∧
    (majs ++ mins).Nodup ∧
    (∀ y ∈ majs ++ mins, y ∈ boxR n ∧ y ∉ assignedNonRoot st) ∧
    st.assigned ∪ neighbors s = st.assigned ∪ (majs ++ mins).toFinset ∧
    assignedNonRoot ⟨st.assigned ∪ neighbors s, st.successes, st.expanded, rest⟩ =
      assignedNonRoot st ∪ (majs ++ mins).toFinset := by
  intro majs mins
  have hhd_mem : QEntry.single s dir typ ∈ st.queue := hq ▸ List.mem_cons_self ..
  obtain ⟨p, hp_exp, hp_par⟩ := hv.queue_parent _ hhd_mem
  have hp_ass : p ∈ st.assigned := hv.succ_sub_ass (hv.expanded_sub_succ hp_exp)
  have hmin_le : mins.length ≤ 1 := by
    rcases hp_par with rfl | rfl
    · exact minSlots_length_le_one_of_mem (Or.inl hp_ass)
    · exact minSlots_length_le_one_of_mem (Or.inr hp_ass)
  have hmaj_L : typ = .L → majs.length ≤ 1 := fun hL ↦ by
    subst hL; exact head_majSlots_le_one (hq ▸ hv.queue_slot)
  have hnodup : (majs ++ mins).Nodup := by
    have h4 := orderedNeighbors_nodup s dir
    have hfilt : (orderedNeighbors s dir).filter (fun y ↦ decide (y ∉ st.assigned)) =
        majs ++ mins := by
      change ([maj1 s dir, maj2 s dir] ++ [min1 s dir, min2 s dir]).filter
        (fun y ↦ decide (y ∉ st.assigned)) = _
      rw [List.filter_append]; rfl
    rw [← hfilt]; exact h4.filter _
  have hmem_iff : ∀ y, y ∈ majs ++ mins ↔ y ∈ neighbors s ∧ y ∉ st.assigned := by
    intro y
    have hfilt : (orderedNeighbors s dir).filter (fun y ↦ decide (y ∉ st.assigned)) =
        majs ++ mins := by
      change ([maj1 s dir, maj2 s dir] ++ [min1 s dir, min2 s dir]).filter
        (fun y ↦ decide (y ∉ st.assigned)) = _
      rw [List.filter_append]; rfl
    rw [← hfilt, List.mem_filter, mem_orderedNeighbors_iff, decide_eq_true_eq]
  have hs_in_q : s ∈ queueSites st.queue := by
    rw [hq, queueSites]; simp [QEntry.sites]
  have hhd_ball : s ∈ ball (k + 1) := hv.ass_sub_ball (hv.succ_sub_ass (hv.queue_sub_succ s hs_in_q))
  have hbox_fresh : ∀ y ∈ majs ++ mins, y ∈ boxR n ∧ y ∉ assignedNonRoot st := by
    intro y hy
    obtain ⟨hnbr, hna⟩ := (hmem_iff y).mp hy
    have hy_ne0 : y ≠ (0, 0) := fun h ↦ hna (h ▸ hv.succ_sub_ass (hv.expanded_sub_succ hv.origin_expanded))
    refine ⟨?_, by simp [assignedNonRoot, hna]⟩
    simp only [boxR, Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨ball_mono (by omega) (neighbors_subset_ball_succ hhd_ball hnbr), hy_ne0⟩
  have hunion : st.assigned ∪ neighbors s = st.assigned ∪ (majs ++ mins).toFinset := by
    ext z; simp only [Finset.mem_union, List.mem_toFinset, hmem_iff]; tauto
  have hnonroot :
      assignedNonRoot ⟨st.assigned ∪ neighbors s, st.successes, st.expanded, rest⟩ =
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

private theorem pair_slots_props {n k : ℕ} {st : PubState} (hv : ValidPub n k st)
    {s₁ s₂ : Site} {dir : Bool} {rest : List QEntry}
    (hq : st.queue = .pair s₁ s₂ dir :: rest) (hk : k < n) :
    let u  := maj2 s₁ dir
    let v₁ := maj1 s₁ dir
    let v₂ := maj2 s₂ dir
    let w₁ := min2 s₁ dir
    let w₂ := min1 s₂ dir
    let optU  := optSite st.assigned u
    let optV₁ := optSite st.assigned v₁
    let optV₂ := optSite st.assigned v₂
    let optW₁ := optSite st.assigned w₁
    let optW₂ := optSite st.assigned w₂
    let F := (optFinset optU ∪ (optFinset optV₁ ∪ optFinset optV₂)) ∪
             (optFinset optW₁ ∪ optFinset optW₂)
    Disjoint (optFinset optU) (optFinset optV₁ ∪ optFinset optV₂) ∧
    Disjoint (optFinset optV₁) (optFinset optV₂) ∧
    Disjoint (optFinset optU ∪ (optFinset optV₁ ∪ optFinset optV₂)) (optFinset optW₁) ∧
    Disjoint ((optFinset optU ∪ (optFinset optV₁ ∪ optFinset optV₂)) ∪ optFinset optW₁) (optFinset optW₂) ∧
    (∀ y ∈ F, y ∈ boxR n ∧ y ∉ assignedNonRoot st ∧ y ∉ st.assigned) ∧
    st.assigned ∪ (neighbors s₁ ∪ neighbors s₂) = st.assigned ∪ F ∧
    assignedNonRoot ⟨st.assigned ∪ (neighbors s₁ ∪ neighbors s₂), st.successes, st.expanded, rest⟩ =
      assignedNonRoot st ∪ F := by
  intro u v₁ v₂ w₁ w₂ optU optV₁ optV₂ optW₁ optW₂ F
  have hhd_mem : QEntry.pair s₁ s₂ dir ∈ st.queue := hq ▸ List.mem_cons_self ..
  obtain ⟨p, hp_exp, hs₁, hs₂⟩ := hv.queue_parent _ hhd_mem
  have hp_ass : p ∈ st.assigned := hv.succ_sub_ass (hv.expanded_sub_succ hp_exp)
  have hgeom := pair_geom p dir
  rw [← hs₁, ← hs₂] at hgeom
  rcases hgeom with ⟨hu_eq, hmin1_s1, hmin2_s2, _, _, _, _, hnd5⟩
  have hne : v₁ ≠ u ∧ v₁ ≠ v₂ ∧ v₁ ≠ w₁ ∧ v₁ ≠ w₂ ∧ u ≠ v₂ ∧ u ≠ w₁ ∧ u ≠ w₂ ∧
      v₂ ≠ w₁ ∧ v₂ ≠ w₂ ∧ w₁ ≠ w₂ := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hnd5
    rcases hnd5 with ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9⟩, h10⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  have hsub_u := optFinset_optSite_sub_singleton st.assigned u
  have hsub_v1 := optFinset_optSite_sub_singleton st.assigned v₁
  have hsub_v2 := optFinset_optSite_sub_singleton st.assigned v₂
  have hsub_w1 := optFinset_optSite_sub_singleton st.assigned w₁
  have hsub_w2 := optFinset_optSite_sub_singleton st.assigned w₂
  have hdisj_u : Disjoint (optFinset optU) (optFinset optV₁ ∪ optFinset optV₂) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    have hzu : z = u := Finset.mem_singleton.mp (hsub_u hz1)
    rcases Finset.mem_union.mp hz2 with h | h
    · exact hne.1 ((Finset.mem_singleton.mp (hsub_v1 h)).symm.trans hzu)
    · exact hne.2.2.2.2.1 (hzu.symm.trans (Finset.mem_singleton.mp (hsub_v2 h)))
  have hdisj_v : Disjoint (optFinset optV₁) (optFinset optV₂) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    exact hne.2.1 ((Finset.mem_singleton.mp (hsub_v1 hz1)).symm.trans (Finset.mem_singleton.mp (hsub_v2 hz2)))
  have hdisj_mw1 : Disjoint (optFinset optU ∪ (optFinset optV₁ ∪ optFinset optV₂)) (optFinset optW₁) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    have hzw : z = w₁ := Finset.mem_singleton.mp (hsub_w1 hz2)
    rcases Finset.mem_union.mp hz1 with h | h
    · exact hne.2.2.2.2.2.1 ((Finset.mem_singleton.mp (hsub_u h)).symm.trans hzw)
    · rcases Finset.mem_union.mp h with h | h
      · exact hne.2.2.1 ((Finset.mem_singleton.mp (hsub_v1 h)).symm.trans hzw)
      · exact hne.2.2.2.2.2.2.2.1 ((Finset.mem_singleton.mp (hsub_v2 h)).symm.trans hzw)
  have hdisj_mw2 : Disjoint ((optFinset optU ∪ (optFinset optV₁ ∪ optFinset optV₂)) ∪ optFinset optW₁)
      (optFinset optW₂) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    have hzw : z = w₂ := Finset.mem_singleton.mp (hsub_w2 hz2)
    rcases Finset.mem_union.mp hz1 with h | h
    · rcases Finset.mem_union.mp h with h | h
      · exact hne.2.2.2.2.2.2.1 ((Finset.mem_singleton.mp (hsub_u h)).symm.trans hzw)
      · rcases Finset.mem_union.mp h with h | h
        · exact hne.2.2.2.1 ((Finset.mem_singleton.mp (hsub_v1 h)).symm.trans hzw)
        · exact hne.2.2.2.2.2.2.2.2.1 ((Finset.mem_singleton.mp (hsub_v2 h)).symm.trans hzw)
    · exact hne.2.2.2.2.2.2.2.2.2 ((Finset.mem_singleton.mp (hsub_w1 h)).symm.trans hzw)
  have hopt_iff : ∀ (x z : Site), z ∈ optFinset (optSite st.assigned x) ↔ z = x ∧ x ∉ st.assigned := by
    intro x z; unfold optSite; split_ifs with h <;> simp [optFinset, h]
  have hs1_ball : s₁ ∈ ball (k + 1) := hv.ass_sub_ball (hv.succ_sub_ass
    (hv.queue_sub_succ s₁ (by rw [hq, queueSites]; simp [QEntry.sites])))
  have hs2_ball : s₂ ∈ ball (k + 1) := hv.ass_sub_ball (hv.succ_sub_ass
    (hv.queue_sub_succ s₂ (by rw [hq, queueSites]; simp [QEntry.sites])))
  have hmem_F_iff : ∀ y, y ∈ F ↔ y ∈ neighbors s₁ ∪ neighbors s₂ ∧ y ∉ st.assigned := by
    intro y
    have hn1 : ∀ z, z ∈ neighbors s₁ ↔ z = v₁ ∨ z = u ∨ z = p ∨ z = w₁ := by
      intro z; rw [← mem_orderedNeighbors_iff s₁ dir]
      simp [orderedNeighbors, v₁, u, w₁, hmin1_s1]
    have hn2 : ∀ z, z ∈ neighbors s₂ ↔ z = u ∨ z = v₂ ∨ z = w₂ ∨ z = p := by
      intro z; rw [← mem_orderedNeighbors_iff s₂ dir]
      simp [orderedNeighbors, u, v₂, w₂, hu_eq, hmin2_s2]
    simp only [F, optU, optV₁, optV₂, optW₁, optW₂, Finset.mem_union, hopt_iff, hn1, hn2]
    constructor
    · rintro (((⟨rfl, h⟩ | (⟨rfl, h⟩ | ⟨rfl, h⟩)) | (⟨rfl, h⟩ | ⟨rfl, h⟩))) <;>
        exact ⟨by tauto, h⟩
    · rintro ⟨(rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl), hna⟩
      · exact Or.inl (Or.inr (Or.inl ⟨rfl, hna⟩))
      · exact Or.inl (Or.inl ⟨rfl, hna⟩)
      · exact absurd hp_ass hna
      · exact Or.inr (Or.inl ⟨rfl, hna⟩)
      · exact Or.inl (Or.inl ⟨rfl, hna⟩)
      · exact Or.inl (Or.inr (Or.inr ⟨rfl, hna⟩))
      · exact Or.inr (Or.inr ⟨rfl, hna⟩)
      · exact absurd hp_ass hna
  have hbox_fresh : ∀ y ∈ F, y ∈ boxR n ∧ y ∉ assignedNonRoot st ∧ y ∉ st.assigned := by
    intro y hy
    obtain ⟨hnbr, hna⟩ := (hmem_F_iff y).mp hy
    have hy_ne0 : y ≠ (0, 0) := fun h ↦ hna (h ▸ hv.succ_sub_ass (hv.expanded_sub_succ hv.origin_expanded))
    have hy_ball : y ∈ ball (k + 2) := by
      rcases Finset.mem_union.mp hnbr with h1 | h2
      · exact neighbors_subset_ball_succ hs1_ball h1
      · exact neighbors_subset_ball_succ hs2_ball h2
    refine ⟨?_, by simp [assignedNonRoot, hna], hna⟩
    simp only [boxR, Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨ball_mono (by omega) hy_ball, hy_ne0⟩
  have hunion : st.assigned ∪ (neighbors s₁ ∪ neighbors s₂) = st.assigned ∪ F := by
    ext z; simp only [Finset.mem_union, hmem_F_iff]; tauto
  have hnonroot :
      assignedNonRoot ⟨st.assigned ∪ (neighbors s₁ ∪ neighbors s₂), st.successes, st.expanded, rest⟩ =
        assignedNonRoot st ∪ F := by
    ext z
    simp only [assignedNonRoot, Finset.mem_sdiff, Finset.mem_union, hmem_F_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨h1 | h2, hne0⟩
      · exact Or.inl ⟨h1, hne0⟩
      · by_cases ha : z ∈ st.assigned
        · exact Or.inl ⟨ha, hne0⟩
        · exact Or.inr ⟨h2, ha⟩
    · rintro (⟨h1, hne0⟩ | ⟨h2, hna⟩)
      · exact ⟨Or.inl h1, hne0⟩
      · exact ⟨Or.inr h2, fun h ↦ hna (h ▸ hv.succ_sub_ass (hv.expanded_sub_succ hv.origin_expanded))⟩
  exact ⟨hdisj_u, hdisj_v, hdisj_mw1, hdisj_mw2, hbox_fresh, hunion, hnonroot⟩

private theorem validAtom_advance {n k : ℕ} {a : Atom} (hk : k < n) (hv : ValidAtom n k a) :
    ∀ x ∈ advanceAtom a, x.2 ≠ 0 → ValidAtom n (k + 1) x.1 := by
  intro x hx hne
  unfold advanceAtom at hx
  cases hq : a.st.queue with
  | nil =>
    simp only [hq, List.mem_singleton] at hx; subst hx
    exact ⟨⟨by omega, hv.pub.origin_expanded, hv.pub.expanded_sub_succ, hv.pub.succ_sub_ass,
      hv.pub.ass_sub_ball.trans (ball_mono (by omega)), hv.pub.expanded_nbrs, hv.pub.queue_nodup,
      hv.pub.queue_disj_expanded, hv.pub.queue_sub_succ, hv.pub.succ_eq_union,
      hv.pub.queue_parent, hv.pub.queue_slot, Or.inl hq⟩,
      hv.marks_len, hv.η_sub, hv.expanded_reach, hv.queue_reach⟩
  | cons hd rest =>
    cases hm : a.marks with
    | nil => have := hv.marks_len; simp [hq, hm] at this
    | cons mhd ms =>
      have h0_reach : EntryReach a.η hd mhd := by
        have h0 := hv.queue_reach 0 (by simp [hq]) (by simp [hm])
        simpa [hq, hm] using h0
      have hmlen_rest : ms.length = rest.length := by
        have := hv.marks_len; simp [hq, hm] at this; exact this
      cases hd with
      | single s dir typ =>
        cases mhd with
        | pair _ _ => exact False.elim h0_reach
        | single m =>
          simp only [hq, hm, mem_mapDist_iff] at hx
          rcases hx with ⟨p, hp, rfl⟩
          have hprops := single_slots_props hv.pub hq hk
          rcases hprops with ⟨hmaj_le, hmaj_L, hmin_le, hnodup, hbox_fresh, hunion, hnonroot⟩
          set majs := majSlots a.st.assigned s dir
          set mins := minSlots a.st.assigned s dir
          have hs_in_q : s ∈ queueSites a.st.queue := by rw [hq, queueSites]; simp [QEntry.sites]
          have hs_not_exp : s ∉ a.st.expanded := hv.pub.queue_disj_expanded s hs_in_q
          have hs_ball : s ∈ ball (k + 1) :=
            hv.pub.ass_sub_ball (hv.pub.succ_sub_ass (hv.pub.queue_sub_succ s hs_in_q))
          simp only [stepBatch, mem_bindDist_iff, mem_mapDist_iff] at hp
          rcases hp with ⟨p1, hp1, _, ⟨p2, hp2, rfl⟩, rfl⟩
          have hne1 : p1.2 ≠ 0 := left_ne_zero_of_mul hne
          have hne2 : p2.2 ≠ 0 := right_ne_zero_of_mul hne
          have hsub_occ : ∀ v, v ∈ insertRoot a.η → v ∈ insertRoot (a.η ∪ (p1.1.1 ∪ p2.1.1)) := by
            intro v hv'; simp only [insertRoot, Finset.mem_insert, Finset.mem_union] at hv' ⊢; tauto
          -- Extract structural & reachability properties of `p1` (majority)
          have hp1_prop :
              p1.1.1 ⊆ majs.toFinset ×ˢ Finset.univ ∧
              p1.1.2.1 ⊆ majs.toFinset ∧
              (queueSites p1.1.2.2.1).Nodup ∧
              (∀ z ∈ queueSites p1.1.2.2.1, z ∈ p1.1.2.1) ∧
              (∀ z ∈ p1.1.2.1, z ∈ queueSites p1.1.2.2.1) ∧
              (∀ e ∈ p1.1.2.2.1, EntryParentInv (insert s a.st.expanded) e) ∧
              (∀ (i : ℕ) (hi : i < p1.1.2.2.1.length) (s' : Site) (d' : Bool),
                p1.1.2.2.1[i] ≠ .single s' d' .L) ∧
              p1.1.2.2.2.length = p1.1.2.2.1.length ∧
              (∀ (i : ℕ) (hi : i < p1.1.2.2.1.length) (hm1 : i < p1.1.2.2.2.length),
                EntryReach (a.η ∪ (p1.1.1 ∪ p2.1.1)) p1.1.2.2.1[i] p1.1.2.2.2[i]) := by
            have hmajs_mem : ∀ y ∈ majs, y = maj1 s dir ∨ y = maj2 s dir := by
              intro y hy
              simp only [majs, majSlots, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at hy
              exact hy.1
            have hmajs_par : ∀ y ∈ majs, isParentOf s y dir := fun y hy ↦ by
              rcases hmajs_mem y hy with rfl | rfl
              · exact isParentOf_maj1 s dir
              · exact isParentOf_maj2 s dir
            match hmajs_eq : majs with
            | [] =>
              simp only [stepMaj, List.mem_singleton] at hp1; subst hp1
              exact ⟨by simp, by simp, by simp [queueSites], by simp [queueSites], by simp,
                by simp, by simp, rfl, by simp⟩
            | [y1] =>
              simp only [stepMaj, mem_bindDist_iff, mem_mapDist_iff] at hp1
              rcases hp1 with ⟨q1, hq1, _, ⟨out1, hout1, rfl⟩, rfl⟩
              have hne_out1 : out1.2 ≠ 0 := right_ne_zero_of_mul hne1
              have hq1_bits : q1.1.1 = colLayerSet y1 q1.1.2.1 q1.1.2.2 := by
                simp only [exposeCol, List.mem_cons, List.not_mem_nil, or_false] at hq1
                rcases hq1 with rfl | rfl | rfl | rfl <;> rfl
              have hy1_mem : y1 ∈ ([y1] : List Site) := List.mem_cons_self ..
              have hout1_cases : out1.1 = (∅, [], []) ∨
                  ∃ m₁ : Mark, out1.1 = ({y1}, [.single y1 dir .F], [.single m₁]) ∧
                    Mark0.le m₁.toMark0 (colMark dir (favorableMaj m) q1.1.2.1 q1.1.2.2) = true := by
                simp only [singleOutDist, List.mem_cons, List.not_mem_nil, or_false] at hout1
                rcases hout1 with rfl | rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr ⟨.W, rfl, maj1Kernel_monotone typ _ .W (fun h0 ↦ hne_out1 (by simp [h0]))⟩
                · exact Or.inr ⟨.S, rfl, maj1Kernel_monotone typ _ .S (fun h0 ↦ hne_out1 (by simp [h0]))⟩
                · exact Or.inr ⟨.C, rfl, maj1Kernel_monotone typ _ .C (fun h0 ↦ hne_out1 (by simp [h0]))⟩
              rcases hout1_cases with h0 | ⟨m₁, h0, hle⟩
              · rw [h0]
                exact ⟨by simpa [hq1_bits] using colLayerSet_sub y1 _ _, by simp, by simp [queueSites],
                  by simp [queueSites], by simp, by simp, by simp, rfl, by simp⟩
              · rw [h0]
                refine ⟨by simpa [hq1_bits] using colLayerSet_sub y1 _ _, by simp,
                  by simp [queueSites, QEntry.sites], by simp [queueSites, QEntry.sites],
                  by simp [queueSites, QEntry.sites],
                  fun e he ↦ by
                    simp only [List.mem_singleton] at he; subst he
                    exact ⟨s, Finset.mem_insert_self _ _, hmajs_par y1 hy1_mem⟩,
                  fun i hi s' d' hL ↦ by simp at hi; subst hi; simp at hL,
                  rfl, fun i hi _ ↦ by
                    simp at hi; subst hi; intro j hj
                    refine colMark_reachable_maj (hmajs_mem y1 hy1_mem)
                      (fun l hl ↦ openPath_mono hsub_occ (h0_reach l hl))
                      (fun hb0 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                        (Finset.mem_union_right _ (Finset.mem_union_left _
                          (hq1_bits ▸ (mem_colLayerSet_zero y1 _ _).mpr hb0)))))
                      (fun hb1 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                        (Finset.mem_union_right _ (Finset.mem_union_left _
                          (hq1_bits ▸ (mem_colLayerSet_one y1 _ _).mpr hb1)))))
                      (hasLayer_mono hle hj)⟩
            | [y1, y2] =>
              have hmajs_eq_pair : y1 = maj1 s dir ∧ y2 = maj2 s dir := by
                have hfilt : [maj1 s dir, maj2 s dir].filter
                    (fun y ↦ decide (y ∉ a.st.assigned)) = [y1, y2] := hmajs_eq
                by_cases h1 : maj1 s dir ∈ a.st.assigned <;>
                  by_cases h2 : maj2 s dir ∈ a.st.assigned <;> simp [h1, h2] at hfilt
                exact ⟨hfilt.1.symm, hfilt.2.symm⟩
              rcases hmajs_eq_pair with ⟨rfl, rfl⟩
              have hy12 : maj1 s dir ≠ maj2 s dir := by
                have := (List.nodup_append.mp hnodup).1; simp at this; exact this
              simp only [stepMaj, mem_bindDist_iff, mem_mapDist_iff] at hp1
              rcases hp1 with ⟨q1, hq1, _, ⟨q2, hq2, _, ⟨out, hout, rfl⟩, rfl⟩, rfl⟩
              have hne_out : out.2 ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hne1)
              have hq1_bits : q1.1.1 = colLayerSet (maj1 s dir) q1.1.2.1 q1.1.2.2 := by
                simp only [exposeCol, List.mem_cons, List.not_mem_nil, or_false] at hq1
                rcases hq1 with rfl | rfl | rfl | rfl <;> rfl
              have hq2_bits : q2.1.1 = colLayerSet (maj2 s dir) q2.1.2.1 q2.1.2.2 := by
                simp only [exposeCol, List.mem_cons, List.not_mem_nil, or_false] at hq2
                rcases hq2 with rfl | rfl | rfl | rfl <;> rfl
              simp only [fMaj2OutDist, List.mem_flatMap, List.mem_map] at hout
              rcases hout with ⟨o1, _, o2, _, rfl⟩
              have hle := fMaj2Kernel_monotone (colMark dir (favorableMaj m) q1.1.2.1 q1.1.2.2)
                (colMark dir (favorableMaj m) q2.1.2.1 q2.1.2.2) o1 o2 (fun h0 ↦ hne_out (by simp [h0]))
              have hη_sub12 : q1.1.1 ∪ q2.1.1 ⊆ ({maj1 s dir, maj2 s dir} : Finset Site) ×ˢ Finset.univ := by
                intro v hv
                rcases Finset.mem_union.mp hv with hv1 | hv2
                · have hv' := Finset.mem_singleton.mp (Finset.mem_product.mp ((hq1_bits ▸ colLayerSet_sub (maj1 s dir) _ _) hv1)).1
                  exact Finset.mem_product.mpr ⟨by simp [hv'], Finset.mem_univ _⟩
                · have hv' := Finset.mem_singleton.mp (Finset.mem_product.mp ((hq2_bits ▸ colLayerSet_sub (maj2 s dir) _ _) hv2)).1
                  exact Finset.mem_product.mpr ⟨by simp [hv'], Finset.mem_univ _⟩
              have hreach1 : ∀ (m1 : Mark), Mark0.le m1.toMark0 (colMark dir (favorableMaj m) q1.1.2.1 q1.1.2.2) = true →
                  ∀ j : Fin 2, hasLayer dir m1.toMark0 j = true →
                    openPath layerAdjacent (fun v ↦ v ∈ insertRoot (a.η ∪ (q1.1.1 ∪ q2.1.1 ∪ p2.1.1))) ((0, 0), 0)
                      (maj1 s dir, j) := fun m1 hle1 j hj ↦
                colMark_reachable_maj (Or.inl rfl)
                  (fun l hl ↦ openPath_mono hsub_occ (h0_reach l hl))
                  (fun hb0 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
                      (hq1_bits ▸ (mem_colLayerSet_zero _ _ _).mpr hb0))))))
                  (fun hb1 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
                      (hq1_bits ▸ (mem_colLayerSet_one _ _ _).mpr hb1))))))
                  (hasLayer_mono hle1 hj)
              have hreach2 : ∀ (m2 : Mark), Mark0.le m2.toMark0 (colMark dir (favorableMaj m) q2.1.2.1 q2.1.2.2) = true →
                  ∀ j : Fin 2, hasLayer dir m2.toMark0 j = true →
                    openPath layerAdjacent (fun v ↦ v ∈ insertRoot (a.η ∪ (q1.1.1 ∪ q2.1.1 ∪ p2.1.1))) ((0, 0), 0)
                      (maj2 s dir, j) := fun m2 hle2 j hj ↦
                colMark_reachable_maj (Or.inr rfl)
                  (fun l hl ↦ openPath_mono hsub_occ (h0_reach l hl))
                  (fun hb0 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
                      (hq2_bits ▸ (mem_colLayerSet_zero _ _ _).mpr hb0))))))
                  (fun hb1 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
                      (hq2_bits ▸ (mem_colLayerSet_one _ _ _).mpr hb1))))))
                  (hasLayer_mono hle2 hj)
              have htoFin : ([maj1 s dir, maj2 s dir] : List Site).toFinset = {maj1 s dir, maj2 s dir} := by simp
              rw [htoFin]
              cases ho1 : o1.toOption with
              | none =>
                cases ho2 : o2.toOption with
                | none =>
                  simp only [fMaj2OutEntry, ho1, ho2]
                  exact ⟨hη_sub12, by simp, by simp [queueSites], by simp [queueSites], by simp,
                    by simp, by simp, rfl, by simp⟩
                | some m2 =>
                  have hm2 : m2.toMark0 = o2 := by cases o2 <;> simp [Mark0.toOption] at ho2 <;> subst ho2 <;> rfl
                  simp only [fMaj2OutEntry, ho1, ho2]
                  refine ⟨hη_sub12, by simp [Finset.subset_iff], by simp [queueSites, QEntry.sites],
                    by simp [queueSites, QEntry.sites], by simp [queueSites, QEntry.sites],
                    fun e he ↦ by simp at he; subst he; exact ⟨s, Finset.mem_insert_self _ _, isParentOf_maj2 s dir⟩,
                    fun i hi s' d' hL ↦ by simp at hi; subst hi; simp at hL, rfl,
                    fun i hi _ ↦ by simp at hi; subst hi; exact hreach2 m2 (hm2 ▸ hle.2)⟩
              | some m1 =>
                have hm1 : m1.toMark0 = o1 := by cases o1 <;> simp [Mark0.toOption] at ho1 <;> subst ho1 <;> rfl
                cases ho2 : o2.toOption with
                | none =>
                  simp only [fMaj2OutEntry, ho1, ho2]
                  refine ⟨hη_sub12, by simp [Finset.subset_iff], by simp [queueSites, QEntry.sites],
                    by simp [queueSites, QEntry.sites], by simp [queueSites, QEntry.sites],
                    fun e he ↦ by simp at he; subst he; exact ⟨s, Finset.mem_insert_self _ _, isParentOf_maj1 s dir⟩,
                    fun i hi s' d' hL ↦ by simp at hi; subst hi; simp at hL, rfl,
                    fun i hi _ ↦ by simp at hi; subst hi; exact hreach1 m1 (hm1 ▸ hle.1)⟩
                | some m2 =>
                  have hm2 : m2.toMark0 = o2 := by cases o2 <;> simp [Mark0.toOption] at ho2 <;> subst ho2 <;> rfl
                  simp only [fMaj2OutEntry, ho1, ho2]
                  refine ⟨hη_sub12, Finset.Subset.rfl, by simp [queueSites, QEntry.sites, hy12],
                    by simp [queueSites, QEntry.sites], by simp [queueSites, QEntry.sites],
                    fun e he ↦ by simp at he; subst he; exact ⟨s, Finset.mem_insert_self _ _, rfl, rfl⟩,
                    fun i hi s' d' hL ↦ by simp at hi; subst hi; simp at hL, rfl,
                    fun i hi _ ↦ by
                      simp at hi; subst hi
                      exact ⟨hreach1 m1 (hm1 ▸ hle.1), hreach2 m2 (hm2 ▸ hle.2)⟩⟩
            | _ :: _ :: _ :: _ => simp at hmaj_le
          -- Extract structural & reachability properties of `p2` (minority)
          have hp2_prop :
              p2.1.1 ⊆ mins.toFinset ×ˢ Finset.univ ∧
              p2.1.2.1 ⊆ mins.toFinset ∧
              (queueSites p2.1.2.2.1).Nodup ∧
              (∀ z ∈ queueSites p2.1.2.2.1, z ∈ p2.1.2.1) ∧
              (∀ z ∈ p2.1.2.1, z ∈ queueSites p2.1.2.2.1) ∧
              (∀ e ∈ p2.1.2.2.1, EntryParentInv (insert s a.st.expanded) e ∧
                ∀ s' d', e = .single s' d' .L → maj1 s' d' ∈ a.st.assigned ∨ maj2 s' d' ∈ a.st.assigned) ∧
              p2.1.2.2.2.length = p2.1.2.2.1.length ∧
              (∀ (i : ℕ) (hi : i < p2.1.2.2.1.length) (hm2 : i < p2.1.2.2.2.length),
                EntryReach (a.η ∪ (p1.1.1 ∪ p2.1.1)) p2.1.2.2.1[i] p2.1.2.2.2[i]) := by
            obtain ⟨par, hpar_exp, hpar_par⟩ := hv.pub.queue_parent _ (hq ▸ List.mem_cons_self ..)
            have hpar_nbr : neighbors par ⊆ a.st.assigned := hv.pub.expanded_nbrs par hpar_exp
            have hpar_ass : par ∈ a.st.assigned := hv.pub.succ_sub_ass (hv.pub.expanded_sub_succ hpar_exp)
            match hmins_eq : mins with
            | [] =>
              simp only [stepMin, List.mem_singleton] at hp2; subst hp2
              exact ⟨by simp, by simp, by simp [queueSites], by simp [queueSites], by simp,
                by simp, rfl, by simp⟩
            | [ym] =>
              have hym_filt : ym ∈ minSlots a.st.assigned s dir := by
                change ym ∈ mins; rw [hmins_eq]; exact List.mem_cons_self ..
              simp only [minSlots, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
                decide_eq_true_eq] at hym_filt
              have hym_par : isParentOf s ym (!dir) := by
                rcases hym_filt.1 with rfl | rfl
                · exact isParentOf_min1 s dir
                · exact isParentOf_min2 s dir
              have hym_slot : maj1 ym (!dir) ∈ a.st.assigned ∨ maj2 ym (!dir) ∈ a.st.assigned :=
                lemma1_minority hpar_nbr hpar_par hym_filt.1 hym_filt.2 hpar_ass
              simp only [stepMin, mem_bindDist_iff, mem_mapDist_iff] at hp2
              rcases hp2 with ⟨qm, hqm, _, ⟨outm, houtm, rfl⟩, rfl⟩
              have hne_outm : outm.2 ≠ 0 := right_ne_zero_of_mul hne2
              have hqm_bits : qm.1.1 = colLayerSet ym qm.1.2.1 qm.1.2.2 := by
                simp only [exposeCol, List.mem_cons, List.not_mem_nil, or_false] at hqm
                rcases hqm with rfl | rfl | rfl | rfl <;> rfl
              have houtm_cases : outm.1 = (∅, [], []) ∨
                  ∃ mm : Mark, outm.1 = ({ym}, [.single ym (!dir) .L], [.single mm]) ∧
                    Mark0.le mm.toMark0 (colMark (!dir) (favorableMin m) qm.1.2.1 qm.1.2.2) = true := by
                simp only [singleOutDist, List.mem_cons, List.not_mem_nil, or_false] at houtm
                rcases houtm with rfl | rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr ⟨.W, rfl, minKernel_monotone m.isW _ .W (fun h0 ↦ hne_outm (by simp [h0]))⟩
                · exact Or.inr ⟨.S, rfl, minKernel_monotone m.isW _ .S (fun h0 ↦ hne_outm (by simp [h0]))⟩
                · exact Or.inr ⟨.C, rfl, minKernel_monotone m.isW _ .C (fun h0 ↦ hne_outm (by simp [h0]))⟩
              rcases houtm_cases with h0 | ⟨mm, h0, hle⟩
              · rw [h0]
                exact ⟨by simpa [hmins_eq, hqm_bits] using colLayerSet_sub ym _ _, by simp,
                  by simp [queueSites], by simp [queueSites], by simp, by simp, rfl, by simp⟩
              · rw [h0]
                refine ⟨by simpa [hmins_eq, hqm_bits] using colLayerSet_sub ym _ _, by simp,
                  by simp [queueSites, QEntry.sites], by simp [queueSites, QEntry.sites],
                  by simp [queueSites, QEntry.sites],
                  fun e he ↦ by
                    simp only [List.mem_singleton] at he; subst he
                    exact ⟨⟨s, Finset.mem_insert_self _ _, hym_par⟩,
                      fun s' d' heq ↦ by cases heq; exact hym_slot⟩,
                  rfl, fun i hi _ ↦ by
                    simp at hi; subst hi; intro j hj
                    refine colMark_reachable_min hym_filt.1
                      (fun l hl ↦ openPath_mono hsub_occ (h0_reach l hl))
                      (fun hb0 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                        (Finset.mem_union_right _ (Finset.mem_union_right _
                          (hqm_bits ▸ (mem_colLayerSet_zero ym _ _).mpr hb0)))))
                      (fun hb1 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                        (Finset.mem_union_right _ (Finset.mem_union_right _
                          (hqm_bits ▸ (mem_colLayerSet_one ym _ _).mpr hb1)))))
                      (hasLayer_mono hle hj)⟩
            | _ :: _ :: _ => simp at hmin_le
          -- Assemble `ValidAtom n (k + 1)` for `.single` head!
          rcases hp1_prop with ⟨h1_η, h1_S, h1_nd, h1_qs, h1_sq, h1_par, h1_noL, h1_ml, h1_reach⟩
          rcases hp2_prop with ⟨h2_η, h2_S, h2_nd, h2_qs, h2_sq, h2_par, h2_ml, h2_reach⟩
          have hfresh_ass : ∀ y ∈ majs ++ mins, y ∉ a.st.assigned := fun y hy ha ↦
            (hbox_fresh y hy).2 (Finset.mem_sdiff.mpr ⟨ha, Finset.notMem_singleton.mpr
              (fun h ↦ not_origin_mem_boxR n (h ▸ (hbox_fresh y hy).1))⟩)
          have hnew_fresh : ∀ z ∈ queueSites (p1.1.2.2.1 ++ p2.1.2.2.1), z ∉ a.st.assigned := by
            intro z hz; rw [queueSites_append] at hz
            rcases List.mem_append.mp hz with hz1 | hz2
            · exact hfresh_ass z (List.mem_append_left _ (List.mem_toFinset.mp (h1_S (h1_qs z hz1))))
            · exact hfresh_ass z (List.mem_append_right _ (List.mem_toFinset.mp (h2_S (h2_qs z hz2))))
          have hrest_ass : ∀ z ∈ queueSites rest, z ∈ a.st.assigned := fun z hz ↦
            hv.pub.succ_sub_ass (hv.pub.queue_sub_succ z (by rw [hq, queueSites]; exact List.mem_append_right _ hz))
          have hrest_nd : (queueSites rest).Nodup := by
            have := hv.pub.queue_nodup; rw [hq, queueSites] at this
            simp only [List.flatMap_cons, QEntry.sites, List.cons_append, List.nil_append,
              List.nodup_cons] at this
            exact this.2
          have hs_not_rest : s ∉ queueSites rest := by
            have := hv.pub.queue_nodup; rw [hq, queueSites] at this
            simp only [List.flatMap_cons, QEntry.sites, List.cons_append, List.nil_append,
              List.nodup_cons] at this
            exact this.1
          have hnew_nd : (queueSites (p1.1.2.2.1 ++ p2.1.2.2.1)).Nodup := by
            rw [queueSites_append, List.nodup_append]
            refine ⟨h1_nd, h2_nd, fun z hz1 z' hz2 heq ↦ ?_⟩
            exact (List.nodup_append.mp hnodup).2.2 z (List.mem_toFinset.mp (h1_S (h1_qs z hz1)))
              z' (List.mem_toFinset.mp (h2_S (h2_qs z' hz2))) heq
          have hq_nd : (queueSites (rest ++ (p1.1.2.2.1 ++ p2.1.2.2.1))).Nodup := by
            rw [queueSites_append, List.nodup_append]
            exact ⟨hrest_nd, hnew_nd, fun z hz1 z' hz2 heq ↦ hnew_fresh z' hz2 (heq ▸ hrest_ass z hz1)⟩
          have hexp_card : k + 2 ≤ (insert s a.st.expanded).card := by
            rw [Finset.card_insert_of_notMem hs_not_exp]
            rcases hv.pub.expanded_card_or_empty with hemp | hc
            · rw [hq] at hemp; simp at hemp
            · omega
          refine ⟨⟨by omega,
            Finset.mem_insert_of_mem hv.pub.origin_expanded,
            Finset.insert_subset (Finset.mem_union_left _ (hv.pub.queue_sub_succ s hs_in_q))
              (hv.pub.expanded_sub_succ.trans Finset.subset_union_left),
            Finset.union_subset (hv.pub.succ_sub_ass.trans Finset.subset_union_left)
              (by
                rw [hunion]
                refine Finset.union_subset
                  (h1_S.trans (Finset.Subset.trans (fun z hz ↦ by simp at hz ⊢; exact Or.inl hz) Finset.subset_union_right))
                  (h2_S.trans (Finset.Subset.trans (fun z hz ↦ by simp at hz ⊢; exact Or.inr hz) Finset.subset_union_right))),
            Finset.union_subset (hv.pub.ass_sub_ball.trans (ball_mono (by omega)))
              (neighbors_subset_ball_succ hs_ball),
            fun z hz ↦ by
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact Finset.subset_union_right
              · exact (hv.pub.expanded_nbrs z hz').trans Finset.subset_union_left,
            hq_nd,
            fun z hz hmem ↦ by
              rw [queueSites_append] at hz
              rcases Finset.mem_insert.mp hmem with rfl | hexp'
              · rcases List.mem_append.mp hz with hr | hn
                · exact hs_not_rest hr
                · exact hnew_fresh z hn (hv.pub.succ_sub_ass (hv.pub.queue_sub_succ z hs_in_q))
              · rcases List.mem_append.mp hz with hr | hn
                · exact hv.pub.queue_disj_expanded z (by rw [hq, queueSites]; exact List.mem_append_right _ hr) hexp'
                · exact hnew_fresh z hn (hv.pub.succ_sub_ass (hv.pub.expanded_sub_succ hexp')),
            fun z hz ↦ by
              rw [queueSites_append] at hz
              rcases List.mem_append.mp hz with hr | hn
              · exact Finset.mem_union_left _ (hv.pub.queue_sub_succ z (by rw [hq, queueSites]; exact List.mem_append_right _ hr))
              · rw [queueSites_append] at hn
                rcases List.mem_append.mp hn with h1 | h2
                · exact Finset.mem_union_right _ (Finset.mem_union_left _ (h1_qs z h1))
                · exact Finset.mem_union_right _ (Finset.mem_union_right _ (h2_qs z h2)),
            fun z hz ↦ by
              rcases Finset.mem_union.mp hz with hz1 | hz2
              · rcases hv.pub.succ_eq_union z hz1 with hexp' | hq'
                · exact Or.inl (Finset.mem_insert_of_mem hexp')
                · rw [hq, queueSites] at hq'
                  simp only [List.flatMap_cons, QEntry.sites, List.cons_append, List.nil_append,
                    List.mem_cons] at hq'
                  rcases hq' with rfl | hr
                  · exact Or.inl (Finset.mem_insert_self _ _)
                  · exact Or.inr (by rw [queueSites_append]; exact List.mem_append_left _ hr)
              · rcases Finset.mem_union.mp hz2 with h1 | h2
                · exact Or.inr (by rw [queueSites_append, queueSites_append]; exact List.mem_append_right _ (List.mem_append_left _ (h1_sq z h1)))
                · exact Or.inr (by rw [queueSites_append, queueSites_append]; exact List.mem_append_right _ (List.mem_append_right _ (h2_sq z h2))),
            fun e he ↦ by
              rcases List.mem_append.mp he with hr | hn
              · have hp' := hv.pub.queue_parent e (hq ▸ List.mem_cons_of_mem _ hr)
                cases e with
                | single _ _ _ => obtain ⟨p', hp', hpar'⟩ := hp'; exact ⟨p', Finset.mem_insert_of_mem hp', hpar'⟩
                | pair _ _ _ => obtain ⟨p', hp', h1, h2⟩ := hp'; exact ⟨p', Finset.mem_insert_of_mem hp', h1, h2⟩
              · rcases List.mem_append.mp hn with h1 | h2
                · exact h1_par e h1
                · exact (h2_par e h2).1,
            queueSlotInv_step (hq ▸ hv.pub.queue_slot) (fun i hi s' d' hL ↦ by
              by_cases hlt : i < p1.1.2.2.1.length
              · have hget : (p1.1.2.2.1 ++ p2.1.2.2.1)[i] = p1.1.2.2.1[i] := List.getElem_append_left hlt
                rw [hget] at hL; exact absurd hL (h1_noL i hlt s' d')
              · have hge : p1.1.2.2.1.length ≤ i := Nat.le_of_not_lt hlt
                have hi' : i - p1.1.2.2.1.length < p2.1.2.2.1.length := by simp at hi; omega
                have hget : (p1.1.2.2.1 ++ p2.1.2.2.1)[i] = p2.1.2.2.1[i - p1.1.2.2.1.length] :=
                  List.getElem_append_right hge
                rw [hget] at hL
                exact Or.inl (((h2_par _ (List.getElem_mem hi')).2 s' d' hL).imp
                  (Finset.mem_union_left _) (Finset.mem_union_left _))),
            Or.inr hexp_card⟩,
            by simp [hmlen_rest, h1_ml, h2_ml],
            by
              have hAL : assignedLayer ⟨a.st.assigned ∪ neighbors s, a.st.successes ∪ (p1.1.2.1 ∪ p2.1.2.1),
                  insert s a.st.expanded, rest ++ (p1.1.2.2.1 ++ p2.1.2.2.1)⟩ =
                  (assignedNonRoot a.st ∪ (majs ++ mins).toFinset) ×ˢ Finset.univ := by
                simp only [assignedLayer]; congr 1
              rw [hAL]; intro v hv'
              rcases Finset.mem_union.mp hv' with hv1 | hv2
              · have := hv.η_sub hv1; simp [assignedLayer] at this ⊢; exact Or.inl this
              · rcases Finset.mem_union.mp hv2 with h1 | h2
                · have := h1_η h1; simp at this ⊢; exact Or.inr (Or.inl this)
                · have := h2_η h2; simp at this ⊢; exact Or.inr (Or.inr this),
            fun z hz ↦ by
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · obtain ⟨j, hj⟩ := exists_hasLayer dir m
                exact ⟨j, openPath_mono hsub_occ (h0_reach j hj)⟩
              · obtain ⟨j, hj⟩ := hv.expanded_reach z hz'
                exact ⟨j, openPath_mono hsub_occ hj⟩,
            fun i hi hm' ↦ by
              dsimp only at hi hm' ⊢
              by_cases hlt : i < rest.length
              · have hgetq : (rest ++ (p1.1.2.2.1 ++ p2.1.2.2.1))[i] = rest[i] := List.getElem_append_left hlt
                have hgetm : (ms ++ (p1.1.2.2.2 ++ p2.1.2.2.2))[i] = ms[i]'(by omega) := List.getElem_append_left (by omega)
                rw [hgetq, hgetm]
                have hprev := hv.queue_reach (i + 1) (by simp [hq]; omega) (by simp [hm]; omega)
                simp only [hq, hm, List.getElem_cons_succ] at hprev
                exact entryReach_mono hsub_occ hprev
              · have hge : rest.length ≤ i := Nat.le_of_not_lt hlt
                set idx := i - rest.length
                have hidx_q : idx < (p1.1.2.2.1 ++ p2.1.2.2.1).length := by simp at hi ⊢; omega
                have hidx_m : idx < (p1.1.2.2.2 ++ p2.1.2.2.2).length := by simp [hmlen_rest] at hm' ⊢; omega
                have hgetq : (rest ++ (p1.1.2.2.1 ++ p2.1.2.2.1))[i] = (p1.1.2.2.1 ++ p2.1.2.2.1)[idx] :=
                  List.getElem_append_right hge
                have hgetm : (ms ++ (p1.1.2.2.2 ++ p2.1.2.2.2))[i] = (p1.1.2.2.2 ++ p2.1.2.2.2)[idx] := by
                  have h1 := List.getElem_append_right (as := ms) (bs := p1.1.2.2.2 ++ p2.1.2.2.2) (i := i) (by omega) (h₂ := hm')
                  simpa [idx, hmlen_rest] using h1
                rw [hgetq, hgetm]
                by_cases hlt1 : idx < p1.1.2.2.1.length
                · rw [List.getElem_append_left hlt1, List.getElem_append_left (by omega)]
                  exact h1_reach idx hlt1 (by omega)
                · have hge1 : p1.1.2.2.1.length ≤ idx := Nat.le_of_not_lt hlt1
                  rw [List.getElem_append_right hge1]
                  have hgetm2 : (p1.1.2.2.2 ++ p2.1.2.2.2)[idx] =
                      p2.1.2.2.2[idx - p1.1.2.2.1.length]'(by simp [h1_ml] at hidx_m; omega) := by
                    have h2 := List.getElem_append_right (as := p1.1.2.2.2) (bs := p2.1.2.2.2) (i := idx) (by omega) (h₂ := hidx_m)
                    simpa [h1_ml] using h2
                  rw [hgetm2]
                  exact h2_reach (idx - p1.1.2.2.1.length) (by simp at hidx_q; omega) (by simp [h1_ml] at hidx_m; omega)⟩
      | pair s₁ s₂ dir =>
        cases mhd with
        | single _ => exact False.elim h0_reach
        | pair m₁ m₂ =>
          simp only [hq, hm, mem_mapDist_iff] at hx
          rcases hx with ⟨p, hp, rfl⟩
          have hprops := pair_slots_props hv.pub hq hk
          rcases hprops with ⟨hdisj_u, hdisj_v, hdisj_mw1, hdisj_mw2, hbox_fresh, hunion, hnonroot⟩
          obtain ⟨par, hpar_exp, hs₁_eq, hs₂_eq⟩ := hv.pub.queue_parent _ (hq ▸ List.mem_cons_self ..)
          have hpar_nbr : neighbors par ⊆ a.st.assigned := hv.pub.expanded_nbrs par hpar_exp
          have hgeom := pair_geom par dir
          rw [← hs₁_eq, ← hs₂_eq] at hgeom
          rcases hgeom with ⟨hu_eq, _, _, hv1_nbr_u, hv2_nbr_u, hw1_nbr_p, hw2_nbr_p, _⟩
          set u := maj2 s₁ dir
          set v₁ := maj1 s₁ dir
          set v₂ := maj2 s₂ dir
          set w₁ := min2 s₁ dir
          set w₂ := min1 s₂ dir
          set optU := optSite a.st.assigned u
          set optV₁ := optSite a.st.assigned v₁
          set optV₂ := optSite a.st.assigned v₂
          set optW₁ := optSite a.st.assigned w₁
          set optW₂ := optSite a.st.assigned w₂
          have hs1_in_q : s₁ ∈ queueSites a.st.queue := by rw [hq, queueSites]; simp [QEntry.sites]
          have hs2_in_q : s₂ ∈ queueSites a.st.queue := by rw [hq, queueSites]; simp [QEntry.sites]
          have hs1_not_exp : s₁ ∉ a.st.expanded := hv.pub.queue_disj_expanded s₁ hs1_in_q
          have hs2_not_exp : s₂ ∉ a.st.expanded := hv.pub.queue_disj_expanded s₂ hs2_in_q
          have hs12_ne : s₁ ≠ s₂ := by
            have := hv.pub.queue_nodup; rw [hq, queueSites] at this
            simp only [List.flatMap_cons, QEntry.sites, List.cons_append, List.nil_append,
              List.nodup_cons, List.mem_cons, not_or] at this
            exact this.1.1
          have hs1_ball : s₁ ∈ ball (k + 1) :=
            hv.pub.ass_sub_ball (hv.pub.succ_sub_ass (hv.pub.queue_sub_succ s₁ hs1_in_q))
          have hs2_ball : s₂ ∈ ball (k + 1) :=
            hv.pub.ass_sub_ball (hv.pub.succ_sub_ass (hv.pub.queue_sub_succ s₂ hs2_in_q))
          simp only [stepPairBatch, mem_bindDist_iff, mem_mapDist_iff] at hp
          rcases hp with ⟨pM, hpM, _, ⟨pW1, hpW1, _, ⟨pW2, hpW2, rfl⟩, rfl⟩, rfl⟩
          have hneM : pM.2 ≠ 0 := left_ne_zero_of_mul hne
          have hneW1 : pW1.2 ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hne)
          have hneW2 : pW2.2 ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hne)
          let η_new : Finset LayerSite := a.η ∪ (pM.1.1 ∪ (pW1.1.1 ∪ pW2.1.1))
          have hsub_occ : ∀ v, v ∈ insertRoot a.η → v ∈ insertRoot η_new := by
            intro v hv'; simp only [η_new, insertRoot, Finset.mem_insert, Finset.mem_union] at hv' ⊢; tauto
          -- Helper for `stepPairRemMaj` outputs (used for both `optU = none` and `optU = some u`)
          have hrem_prop : ∀ (typ : SlotType) (K1 : Mark0 → Mark0 → ℚ) (K2 : Mark0 → Mark0 → Mark0 → Mark0 → ℚ)
              (hK1_mono : ∀ r out, K1 r out ≠ 0 → Mark0.le out r = true)
              (hK2_mono : ∀ r₁ r₂ o₁ o₂, K2 r₁ r₂ o₁ o₂ ≠ 0 → Mark0.le o₁ r₁ = true ∧ Mark0.le o₂ r₂ = true)
              (pR : (Finset LayerSite × Finset Site × List QEntry × List QMark) × ℝ)
              (hpR : pR ∈ stepPairRemMaj dir (!m₁.isW) (!m₂.isW) typ K1 K2 optV₁ optV₂)
              (hneR : pR.2 ≠ 0) (hηR_in : pR.1.1 ⊆ η_new),
              pR.1.2.1 ⊆ optFinset optV₁ ∪ optFinset optV₂ ∧
              (queueSites pR.1.2.2.1).Nodup ∧
              (∀ z ∈ queueSites pR.1.2.2.1, z ∈ pR.1.2.1) ∧
              (∀ z ∈ pR.1.2.1, z ∈ queueSites pR.1.2.2.1) ∧
              (∀ e ∈ pR.1.2.2.1, EntryParentInv (insert s₁ (insert s₂ a.st.expanded)) e ∧
                (∀ s' d', e = .single s' d' .L → typ = .L ∧ (maj1 s' d' ∈ neighbors u ∨ maj2 s' d' ∈ neighbors u))) ∧
              pR.1.2.2.2.length = pR.1.2.2.1.length ∧
              (∀ (i : ℕ) (hi : i < pR.1.2.2.1.length) (hmR : i < pR.1.2.2.2.length),
                EntryReach η_new pR.1.2.2.1[i] pR.1.2.2.2[i]) := by
            intro typ K1 K2 hK1_mono hK2_mono pR hpR hneR hηR_in
            have hfav1 : (!m₁.isW) = favorableMaj m₁ := by cases m₁ <;> rfl
            have hfav2 : (!m₂.isW) = favorableMaj m₂ := by cases m₂ <;> rfl
            have hv1_eq : ∀ y, optV₁ = some y → y = v₁ := fun y hy ↦ by
              have := optFinset_optSite_sub_singleton a.st.assigned v₁ (mem_optFinset_iff.mpr hy)
              exact Finset.mem_singleton.mp this
            have hv2_eq : ∀ y, optV₂ = some y → y = v₂ := fun y hy ↦ by
              have := optFinset_optSite_sub_singleton a.st.assigned v₂ (mem_optFinset_iff.mpr hy)
              exact Finset.mem_singleton.mp this
            cases hV1 : optV₁ <;> cases hV2 : optV₂
            · simp only [stepPairRemMaj, hV1, hV2, List.mem_singleton] at hpR; subst hpR
              exact ⟨by simp, by simp [queueSites], by simp [queueSites], by simp, by simp, rfl, by simp⟩
            · rename_i y2
              have hy2 : y2 = v₂ := hv2_eq y2 hV2; subst hy2
              simp only [stepPairRemMaj, hV1, hV2, mem_bindDist_iff, mem_mapDist_iff] at hpR
              rcases hpR with ⟨q2, hq2, _, ⟨out2, hout2, rfl⟩, rfl⟩
              have hne_o2 : out2.2 ≠ 0 := right_ne_zero_of_mul hneR
              have hq2_bits : q2.1.1 = colLayerSet v₂ q2.1.2.1 q2.1.2.2 := by
                simp only [exposeCol, List.mem_cons, List.not_mem_nil, or_false] at hq2
                rcases hq2 with rfl | rfl | rfl | rfl <;> rfl
              have hcases : out2.1 = (∅, [], []) ∨
                  ∃ m' : Mark, out2.1 = ({v₂}, [.single v₂ dir typ], [.single m']) ∧
                    Mark0.le m'.toMark0 (colMark dir (favorableMaj m₂) q2.1.2.1 q2.1.2.2) = true := by
                simp only [singleOutDist, List.mem_cons, List.not_mem_nil, or_false] at hout2
                rcases hout2 with rfl | rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr ⟨.W, rfl, by rw [← hfav2]; exact hK1_mono _ .W (fun h0 ↦ hne_o2 (by simp only [Rat.cast_eq_zero]; exact h0))⟩
                · exact Or.inr ⟨.S, rfl, by rw [← hfav2]; exact hK1_mono _ .S (fun h0 ↦ hne_o2 (by simp only [Rat.cast_eq_zero]; exact h0))⟩
                · exact Or.inr ⟨.C, rfl, by rw [← hfav2]; exact hK1_mono _ .C (fun h0 ↦ hne_o2 (by simp only [Rat.cast_eq_zero]; exact h0))⟩
              rcases hcases with h0 | ⟨m', h0, hle⟩
              · rw [h0]
                exact ⟨by simp, by simp [queueSites], by simp [queueSites], by simp, by simp, rfl, by simp⟩
              · rw [h0]
                refine ⟨by simp [optFinset], by simp [queueSites, QEntry.sites],
                  by simp [queueSites, QEntry.sites], by simp [queueSites, QEntry.sites],
                  fun e he ↦ by
                    simp only [List.mem_singleton] at he; subst he
                    exact ⟨⟨s₂, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), isParentOf_maj2 s₂ dir⟩,
                      fun s' d' heq ↦ by cases heq; exact ⟨rfl, Or.inl hv2_nbr_u⟩⟩,
                  rfl, fun i hi _ ↦ by
                    simp at hi; subst hi; intro j hj
                    refine colMark_reachable_maj (Or.inr rfl)
                      (fun l hl ↦ openPath_mono hsub_occ (h0_reach.2 l hl))
                      (fun hb0 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                        (hηR_in (hq2_bits ▸ (mem_colLayerSet_zero v₂ _ _).mpr hb0))))
                      (fun hb1 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                        (hηR_in (hq2_bits ▸ (mem_colLayerSet_one v₂ _ _).mpr hb1))))
                      (hasLayer_mono hle hj)⟩
            · rename_i y1
              have hy1 : y1 = v₁ := hv1_eq y1 hV1; subst hy1
              simp only [stepPairRemMaj, hV1, hV2, mem_bindDist_iff, mem_mapDist_iff] at hpR
              rcases hpR with ⟨q1, hq1, _, ⟨out1, hout1, rfl⟩, rfl⟩
              have hne_o1 : out1.2 ≠ 0 := right_ne_zero_of_mul hneR
              have hq1_bits : q1.1.1 = colLayerSet v₁ q1.1.2.1 q1.1.2.2 := by
                simp only [exposeCol, List.mem_cons, List.not_mem_nil, or_false] at hq1
                rcases hq1 with rfl | rfl | rfl | rfl <;> rfl
              have hcases : out1.1 = (∅, [], []) ∨
                  ∃ m' : Mark, out1.1 = ({v₁}, [.single v₁ dir typ], [.single m']) ∧
                    Mark0.le m'.toMark0 (colMark dir (favorableMaj m₁) q1.1.2.1 q1.1.2.2) = true := by
                simp only [singleOutDist, List.mem_cons, List.not_mem_nil, or_false] at hout1
                rcases hout1 with rfl | rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr ⟨.W, rfl, by rw [← hfav1]; exact hK1_mono _ .W (fun h0 ↦ hne_o1 (by simp only [Rat.cast_eq_zero]; exact h0))⟩
                · exact Or.inr ⟨.S, rfl, by rw [← hfav1]; exact hK1_mono _ .S (fun h0 ↦ hne_o1 (by simp only [Rat.cast_eq_zero]; exact h0))⟩
                · exact Or.inr ⟨.C, rfl, by rw [← hfav1]; exact hK1_mono _ .C (fun h0 ↦ hne_o1 (by simp only [Rat.cast_eq_zero]; exact h0))⟩
              rcases hcases with h0 | ⟨m', h0, hle⟩
              · rw [h0]
                exact ⟨by simp, by simp [queueSites], by simp [queueSites], by simp, by simp, rfl, by simp⟩
              · rw [h0]
                refine ⟨by simp [optFinset], by simp [queueSites, QEntry.sites],
                  by simp [queueSites, QEntry.sites], by simp [queueSites, QEntry.sites],
                  fun e he ↦ by
                    simp only [List.mem_singleton] at he; subst he
                    exact ⟨⟨s₁, Finset.mem_insert_self _ _, isParentOf_maj1 s₁ dir⟩,
                      fun s' d' heq ↦ by cases heq; exact ⟨rfl, Or.inr hv1_nbr_u⟩⟩,
                  rfl, fun i hi _ ↦ by
                    simp at hi; subst hi; intro j hj
                    refine colMark_reachable_maj (Or.inl rfl)
                      (fun l hl ↦ openPath_mono hsub_occ (h0_reach.1 l hl))
                      (fun hb0 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                        (hηR_in (hq1_bits ▸ (mem_colLayerSet_zero v₁ _ _).mpr hb0))))
                      (fun hb1 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                        (hηR_in (hq1_bits ▸ (mem_colLayerSet_one v₁ _ _).mpr hb1))))
                      (hasLayer_mono hle hj)⟩
            · rename_i y1 y2
              have hy1 : y1 = v₁ := hv1_eq y1 hV1; subst hy1
              have hy2 : y2 = v₂ := hv2_eq y2 hV2; subst hy2
              have hv12 : v₁ ≠ v₂ := by
                intro heq
                exact Finset.disjoint_left.mp hdisj_v (hV1 ▸ by simp [optFinset] : v₁ ∈ optFinset optV₁)
                  (heq ▸ hV2 ▸ by simp [optFinset])
              simp only [stepPairRemMaj, hV1, hV2, mem_bindDist_iff, mem_mapDist_iff] at hpR
              rcases hpR with ⟨q1, hq1, _, ⟨q2, hq2, _, ⟨out, hout, rfl⟩, rfl⟩, rfl⟩
              have hne_out : out.2 ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hneR)
              have hq1_bits : q1.1.1 = colLayerSet v₁ q1.1.2.1 q1.1.2.2 := by
                simp only [exposeCol, List.mem_cons, List.not_mem_nil, or_false] at hq1
                rcases hq1 with rfl | rfl | rfl | rfl <;> rfl
              have hq2_bits : q2.1.1 = colLayerSet v₂ q2.1.2.1 q2.1.2.2 := by
                simp only [exposeCol, List.mem_cons, List.not_mem_nil, or_false] at hq2
                rcases hq2 with rfl | rfl | rfl | rfl <;> rfl
              simp only [prodPairOutDist, List.mem_flatMap, List.mem_map] at hout
              rcases hout with ⟨o1, _, o2, _, rfl⟩
              have hle := hK2_mono _ _ o1 o2 (fun h0 ↦ hne_out (by simp only [Rat.cast_eq_zero]; exact h0))
              have hreach1 : ∀ (m' : Mark), Mark0.le m'.toMark0 (colMark dir (!m₁.isW) q1.1.2.1 q1.1.2.2) = true →
                  EntryReach η_new (.single v₁ dir typ) (.single m') := fun m' hle1 j hj ↦
                colMark_reachable_maj (Or.inl rfl)
                  (fun l hl ↦ openPath_mono hsub_occ (h0_reach.1 l hl))
                  (fun hb0 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (hηR_in (Finset.mem_union_left _ (hq1_bits ▸ (mem_colLayerSet_zero v₁ _ _).mpr hb0)))))
                  (fun hb1 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (hηR_in (Finset.mem_union_left _ (hq1_bits ▸ (mem_colLayerSet_one v₁ _ _).mpr hb1)))))
                  (hasLayer_mono (by rw [← hfav1]; exact hle1) hj)
              have hreach2 : ∀ (m' : Mark), Mark0.le m'.toMark0 (colMark dir (!m₂.isW) q2.1.2.1 q2.1.2.2) = true →
                  EntryReach η_new (.single v₂ dir typ) (.single m') := fun m' hle2 j hj ↦
                colMark_reachable_maj (Or.inr rfl)
                  (fun l hl ↦ openPath_mono hsub_occ (h0_reach.2 l hl))
                  (fun hb0 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (hηR_in (Finset.mem_union_right _ (hq2_bits ▸ (mem_colLayerSet_zero v₂ _ _).mpr hb0)))))
                  (fun hb1 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                    (hηR_in (Finset.mem_union_right _ (hq2_bits ▸ (mem_colLayerSet_one v₂ _ _).mpr hb1)))))
                  (hasLayer_mono (by rw [← hfav2]; exact hle2) hj)
              cases ho1 : o1.toOption with
              | none =>
                cases ho2 : o2.toOption with
                | none =>
                  simp only [prodPairOutEntry, ho1, ho2]
                  exact ⟨by simp, by simp [queueSites], by simp [queueSites], by simp, by simp, rfl, by simp⟩
                | some m2' =>
                  have hm2 : m2'.toMark0 = o2 := by cases o2 <;> simp [Mark0.toOption] at ho2 <;> subst ho2 <;> rfl
                  simp only [prodPairOutEntry, ho1, ho2]
                  refine ⟨by simp [optFinset], by simp [queueSites, QEntry.sites],
                    by simp [queueSites, QEntry.sites], by simp [queueSites, QEntry.sites],
                    fun e he ↦ by
                      simp at he; subst he
                      exact ⟨⟨s₂, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), isParentOf_maj2 s₂ dir⟩,
                        fun s' d' heq ↦ by cases heq; exact ⟨rfl, Or.inl hv2_nbr_u⟩⟩,
                    rfl, fun i hi _ ↦ by simp at hi; subst hi; exact hreach2 m2' (hm2 ▸ hle.2)⟩
              | some m1' =>
                have hm1 : m1'.toMark0 = o1 := by cases o1 <;> simp [Mark0.toOption] at ho1 <;> subst ho1 <;> rfl
                cases ho2 : o2.toOption with
                | none =>
                  simp only [prodPairOutEntry, ho1, ho2]
                  refine ⟨by simp [optFinset], by simp [queueSites, QEntry.sites],
                    by simp [queueSites, QEntry.sites], by simp [queueSites, QEntry.sites],
                    fun e he ↦ by
                      simp at he; subst he
                      exact ⟨⟨s₁, Finset.mem_insert_self _ _, isParentOf_maj1 s₁ dir⟩,
                        fun s' d' heq ↦ by cases heq; exact ⟨rfl, Or.inr hv1_nbr_u⟩⟩,
                    rfl, fun i hi _ ↦ by simp at hi; subst hi; exact hreach1 m1' (hm1 ▸ hle.1)⟩
                | some m2' =>
                  have hm2 : m2'.toMark0 = o2 := by cases o2 <;> simp [Mark0.toOption] at ho2 <;> subst ho2 <;> rfl
                  simp only [prodPairOutEntry, ho1, ho2]
                  refine ⟨by simp [optFinset], by simp [queueSites, QEntry.sites, hv12],
                    by simp [queueSites, QEntry.sites], by simp [queueSites, QEntry.sites],
                    fun e he ↦ by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
                      rcases he with rfl | rfl
                      · exact ⟨⟨s₁, Finset.mem_insert_self _ _, isParentOf_maj1 s₁ dir⟩,
                          fun s' d' heq ↦ by cases heq; exact ⟨rfl, Or.inr hv1_nbr_u⟩⟩
                      · exact ⟨⟨s₂, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), isParentOf_maj2 s₂ dir⟩,
                          fun s' d' heq ↦ by cases heq; exact ⟨rfl, Or.inl hv2_nbr_u⟩⟩,
                    rfl, fun i hi _ ↦ by
                      match i with
                      | 0 => exact hreach1 m1' (hm1 ▸ hle.1)
                      | 1 => exact hreach2 m2' (hm2 ▸ hle.2)
                      | i + 2 => simp at hi⟩
          -- Extract structural & reachability properties of `pM` (majority)
          let M : Finset Site := optFinset optU ∪ (optFinset optV₁ ∪ optFinset optV₂)
          have hpM_prop :
              pM.1.1 ⊆ M ×ˢ Finset.univ ∧
              pM.1.2.1 ⊆ M ∧
              (queueSites pM.1.2.2.1).Nodup ∧
              (∀ z ∈ queueSites pM.1.2.2.1, z ∈ pM.1.2.1) ∧
              (∀ z ∈ pM.1.2.1, z ∈ queueSites pM.1.2.2.1) ∧
              (∀ e ∈ pM.1.2.2.1, EntryParentInv (insert s₁ (insert s₂ a.st.expanded)) e) ∧
              (∀ (i : ℕ) (hi : i < pM.1.2.2.1.length) (s' : Site) (d' : Bool),
                pM.1.2.2.1[i] = .single s' d' .L →
                ∃ (j : ℕ) (hj : j < i),
                  maj1 s' d' ∈ entryNeighbors pM.1.2.2.1[j] ∨
                  maj2 s' d' ∈ entryNeighbors pM.1.2.2.1[j]) ∧
              pM.1.2.2.2.length = pM.1.2.2.1.length ∧
              (∀ (i : ℕ) (hi : i < pM.1.2.2.1.length) (hmM : i < pM.1.2.2.2.length),
                EntryReach η_new pM.1.2.2.1[i] pM.1.2.2.2[i]) := by
            have hηM_sub := stepPairMaj_η_sub _ _ _ _ _ _ hpM
            cases hU : optU with
            | none =>
              simp only [stepPairMaj, hU] at hpM
              have hR := hrem_prop .F pUncondMaj1Kernel pUncondMaj2Kernel
                pUncondMaj1Kernel_monotone pUncondMaj2Kernel_monotone pM hpM hneM
                (fun v hv ↦ Finset.mem_union_right _ (Finset.mem_union_left _ hv))
              rcases hR with ⟨hS, hnd, hqs, hsq, hpar, hml, hreach⟩
              exact ⟨hηM_sub, hS.trans Finset.subset_union_right, hnd, hqs, hsq,
                fun e he ↦ (hpar e he).1,
                (fun i hi s' d' hL ↦ nomatch ((hpar _ (List.getElem_mem hi)).2 s' d' hL).1),
                hml, hreach⟩
            | some yu =>
              have hyu : yu = u := Finset.mem_singleton.mp
                (optFinset_optSite_sub_singleton a.st.assigned u (mem_optFinset_iff.mpr hU))
              subst hyu
              simp only [stepPairMaj, hU, mem_bindDist_iff, mem_mapDist_iff] at hpM
              rcases hpM with ⟨pu, hpu, _, ⟨s1, hs1, _, ⟨pR, hpR, rfl⟩, rfl⟩, rfl⟩
              have hne_s1 : s1.2 ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hneM)
              have hne_pR : pR.2 ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hneM)
              have hpu_bits : pu.1.1 = colLayerSet u pu.1.2.1 pu.1.2.2 := by
                simp only [exposeCol, List.mem_cons, List.not_mem_nil, or_false] at hpu
                rcases hpu with rfl | rfl | rfl | rfl <;> rfl
              have hR := hrem_prop (stage2Type s1.1.1) (pStage2Maj1Kernel s1.1.1) (pStage2Maj2Kernel s1.1.1)
                (pStage2Maj1Kernel_monotone s1.1.1) (pStage2Maj2Kernel_monotone s1.1.1) pR hpR hne_pR
                (fun v hv ↦ Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ hv)))
              rcases hR with ⟨hR_S, hR_nd, hR_qs, hR_sq, hR_par, hR_ml, hR_reach⟩
              have hs1_cases :
                  (s1.1 = (.zero, ∅, [], [])) ∨
                  (∃ mu : Mark, s1.1 = (mu.toMark0, {u}, [.single u dir .F], [.single mu]) ∧
                    Mark0.le mu.toMark0 (colMark dir (!m₁.isW || !m₂.isW) pu.1.2.1 pu.1.2.2) = true) := by
                simp only [stage1OutDist, List.mem_cons, List.not_mem_nil, or_false] at hs1
                rcases hs1 with rfl | rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr ⟨.W, rfl, stage1Kernel_monotone _ _ .W (fun h0 ↦ hne_s1 (by simp only [Rat.cast_eq_zero]; exact h0))⟩
                · exact Or.inr ⟨.S, rfl, stage1Kernel_monotone _ _ .S (fun h0 ↦ hne_s1 (by simp only [Rat.cast_eq_zero]; exact h0))⟩
                · exact Or.inr ⟨.C, rfl, stage1Kernel_monotone _ _ .C (fun h0 ↦ hne_s1 (by simp only [Rat.cast_eq_zero]; exact h0))⟩
              rcases hs1_cases with h0 | ⟨mu, h0, hle_u⟩
              · rw [h0] at hR_par ⊢
                simp only [Finset.empty_union, List.nil_append, stage2Type] at hR_par ⊢
                exact ⟨hηM_sub, hR_S.trans Finset.subset_union_right, hR_nd, hR_qs, hR_sq,
                  fun e he ↦ (hR_par e he).1,
                  (fun i hi s' d' hL ↦ nomatch ((hR_par _ (List.getElem_mem hi)).2 s' d' hL).1),
                  hR_ml, hR_reach⟩
              · rw [h0] at hR_par ⊢
                have hu_not_R : u ∉ queueSites pR.1.2.2.1 := fun hmem ↦
                  Finset.disjoint_left.mp hdisj_u (hU ▸ by simp [optFinset]) (hR_S (hR_qs u hmem))
                have hreach_u : EntryReach η_new (.single u dir .F) (.single mu) := by
                  intro j hj
                  have hfav_or : (!m₁.isW || !m₂.isW) = favorableShared m₁ m₂ := by
                    cases m₁ <;> cases m₂ <;> rfl
                  refine colMark_reachable_shared rfl hu_eq
                    (fun l hl ↦ openPath_mono hsub_occ (h0_reach.1 l hl))
                    (fun l hl ↦ openPath_mono hsub_occ (h0_reach.2 l hl))
                    (fun hb0 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                      (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
                        (hpu_bits ▸ (mem_colLayerSet_zero u _ _).mpr hb0))))))
                    (fun hb1 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                      (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
                        (hpu_bits ▸ (mem_colLayerSet_one u _ _).mpr hb1))))))
                    (hasLayer_mono (by rw [← hfav_or]; exact hle_u) hj)
                refine ⟨hηM_sub,
                  Finset.union_subset ((hU ▸ by simp [optFinset] : ({u} : Finset Site) ⊆ optFinset optU).trans Finset.subset_union_left)
                    (hR_S.trans Finset.subset_union_right),
                  by
                    rw [queueSites_append, List.nodup_append]
                    refine ⟨by simp [queueSites, QEntry.sites], hR_nd, fun z hz1 z' hz2 heq ↦ ?_⟩
                    simp only [queueSites, QEntry.sites, List.flatMap_cons, List.flatMap_nil,
                      List.append_nil, List.mem_singleton] at hz1
                    subst hz1; subst heq; exact hu_not_R hz2,
                  fun z hz ↦ by
                    rw [queueSites_append] at hz
                    rcases List.mem_append.mp hz with h1 | h2
                    · simp only [queueSites, QEntry.sites, List.flatMap_cons, List.flatMap_nil,
                        List.append_nil, List.mem_singleton] at h1
                      subst h1; exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
                    · exact Finset.mem_union_right _ (hR_qs z h2),
                  fun z hz ↦ by
                    rw [queueSites_append]
                    rcases Finset.mem_union.mp hz with h1 | h2
                    · simp only [Finset.mem_singleton] at h1; subst h1
                      exact List.mem_append_left _ (by simp [queueSites, QEntry.sites])
                    · exact List.mem_append_right _ (hR_sq z h2),
                  fun e he ↦ by
                    simp only [List.cons_append, List.nil_append, List.mem_cons] at he
                    rcases he with rfl | h2
                    · exact ⟨s₁, Finset.mem_insert_self _ _, isParentOf_maj2 s₁ dir⟩
                    · exact (hR_par e h2).1,
                  fun i hi s' d' hL ↦ by
                    match i with
                    | 0 => simp at hL
                    | i' + 1 =>
                      simp only [List.cons_append, List.nil_append, List.getElem_cons_succ] at hL
                      have hi' : i' < pR.1.2.2.1.length := by simp at hi; omega
                      have hnbr := ((hR_par _ (List.getElem_mem hi')).2 s' d' (hL ▸ rfl)).2
                      exact ⟨0, Nat.zero_lt_succ _, by simpa [entryNeighbors] using hnbr⟩,
                  by simp [hR_ml],
                  fun i hi hmM ↦ by
                    match i with
                    | 0 => simpa using hreach_u
                    | i' + 1 =>
                      simp only [List.cons_append, List.nil_append, List.getElem_cons_succ]
                      exact hR_reach i' (by simp at hi; omega) (by simp at hmM; omega)⟩
          -- Helper for optional minority child (`pW1` and `pW2`)
          have hmin_prop : ∀ (w_site : Site) (s_par : Site) (m_par : Mark) (optW : Option Site)
              (hoptW_sub : optFinset optW ⊆ {w_site})
              (hw_min : w_site = min1 s_par dir ∨ w_site = min2 s_par dir)
              (hs_par_exp : s_par ∈ insert s₁ (insert s₂ a.st.expanded))
              (hs_par_reach : ∀ l : Fin 2, hasLayer dir m_par.toMark0 l = true →
                openPath layerAdjacent (fun v ↦ v ∈ insertRoot η_new) ((0, 0), 0) (s_par, l))
              (hw_slot : maj1 w_site (!dir) ∈ a.st.assigned ∨ maj2 w_site (!dir) ∈ a.st.assigned)
              (pW : (Finset LayerSite × Finset Site × List QEntry × List QMark) × ℝ)
              (hpW : pW ∈ stepPairMinOpt dir m_par optW) (hneW : pW.2 ≠ 0)
              (hηW_in : pW.1.1 ⊆ η_new),
              pW.1.1 ⊆ optFinset optW ×ˢ Finset.univ ∧
              pW.1.2.1 ⊆ optFinset optW ∧
              (queueSites pW.1.2.2.1).Nodup ∧
              (∀ z ∈ queueSites pW.1.2.2.1, z ∈ pW.1.2.1) ∧
              (∀ z ∈ pW.1.2.1, z ∈ queueSites pW.1.2.2.1) ∧
              (∀ e ∈ pW.1.2.2.1, EntryParentInv (insert s₁ (insert s₂ a.st.expanded)) e ∧
                ∀ s' d', e = .single s' d' .L → maj1 s' d' ∈ a.st.assigned ∨ maj2 s' d' ∈ a.st.assigned) ∧
              pW.1.2.2.2.length = pW.1.2.2.1.length ∧
              (∀ (i : ℕ) (hi : i < pW.1.2.2.1.length) (hmW : i < pW.1.2.2.2.length),
                EntryReach η_new pW.1.2.2.1[i] pW.1.2.2.2[i]) := by
            intro w_site s_par m_par optW hoptW_sub hw_min hs_par_exp hs_par_reach hw_slot pW hpW hneW hηW_in
            have hη_sub := stepPairMinOpt_η_sub _ _ _ hpW
            cases hW : optW with
            | none =>
              simp only [stepPairMinOpt, hW, List.mem_singleton] at hpW; subst hpW
              exact ⟨by simp, by simp, by simp [queueSites], by simp [queueSites], by simp,
                by simp, rfl, by simp⟩
            | some yw =>
              have hyw : yw = w_site := Finset.mem_singleton.mp (hoptW_sub (hW ▸ by simp [optFinset]))
              subst yw
              simp only [stepPairMinOpt, hW, mem_bindDist_iff, mem_mapDist_iff] at hpW
              rcases hpW with ⟨qw, hqw, _, ⟨outw, houtw, rfl⟩, rfl⟩
              have hne_ow : outw.2 ≠ 0 := right_ne_zero_of_mul hneW
              have hqw_bits : qw.1.1 = colLayerSet w_site qw.1.2.1 qw.1.2.2 := by
                simp only [exposeCol, List.mem_cons, List.not_mem_nil, or_false] at hqw
                rcases hqw with rfl | rfl | rfl | rfl <;> rfl
              have hw_par : isParentOf s_par w_site (!dir) := by
                rcases hw_min with rfl | rfl
                · exact isParentOf_min1 s_par dir
                · exact isParentOf_min2 s_par dir
              have hcases : outw.1 = (∅, [], []) ∨
                  ∃ mw : Mark, outw.1 = ({w_site}, [.single w_site (!dir) .L], [.single mw]) ∧
                    Mark0.le mw.toMark0 (colMark (!dir) (favorableMin m_par) qw.1.2.1 qw.1.2.2) = true := by
                simp only [singleOutDist, List.mem_cons, List.not_mem_nil, or_false] at houtw
                rcases houtw with rfl | rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr ⟨.W, rfl, minKernel_monotone m_par.isW _ .W (fun h0 ↦ hne_ow (by simp [h0]))⟩
                · exact Or.inr ⟨.S, rfl, minKernel_monotone m_par.isW _ .S (fun h0 ↦ hne_ow (by simp [h0]))⟩
                · exact Or.inr ⟨.C, rfl, minKernel_monotone m_par.isW _ .C (fun h0 ↦ hne_ow (by simp [h0]))⟩
              rcases hcases with h0 | ⟨mw, h0, hle⟩
              · rw [h0]
                exact ⟨by simpa [hW, h0] using hη_sub, by simp, by simp [queueSites], by simp [queueSites], by simp,
                  by simp, rfl, by simp⟩
              · rw [h0]
                refine ⟨by simpa [hW, h0] using hη_sub, by simp [optFinset], by simp [queueSites, QEntry.sites],
                  by simp [queueSites, QEntry.sites], by simp [queueSites, QEntry.sites],
                  fun e he ↦ by
                    simp only [List.mem_singleton] at he; subst he
                    exact ⟨⟨s_par, hs_par_exp, hw_par⟩, fun s' d' heq ↦ by cases heq; exact hw_slot⟩,
                  rfl, fun i hi _ ↦ by
                    simp at hi; subst hi; intro j hj
                    refine colMark_reachable_min hw_min hs_par_reach
                      (fun hb0 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                        (hηW_in (hqw_bits ▸ (mem_colLayerSet_zero w_site _ _).mpr hb0))))
                      (fun hb1 ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                        (hηW_in (hqw_bits ▸ (mem_colLayerSet_one w_site _ _).mpr hb1))))
                      (hasLayer_mono hle hj)⟩
          have hpW1_prop := hmin_prop w₁ s₁ m₁ optW₁ (optFinset_optSite_sub_singleton _ _)
            (Or.inr rfl) (Finset.mem_insert_self _ _)
            (fun l hl ↦ openPath_mono hsub_occ (h0_reach.1 l hl))
            (Or.inl (hpar_nbr hw1_nbr_p)) pW1 hpW1 hneW1
            (fun v hv ↦ Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ hv)))
          have hpW2_prop := hmin_prop w₂ s₂ m₂ optW₂ (optFinset_optSite_sub_singleton _ _)
            (Or.inl rfl) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            (fun l hl ↦ openPath_mono hsub_occ (h0_reach.2 l hl))
            (Or.inr (hpar_nbr hw2_nbr_p)) pW2 hpW2 hneW2
            (fun v hv ↦ Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ hv)))
          -- Assemble `ValidAtom n (k + 1)` for `.pair` head!
          rcases hpM_prop with ⟨hM_η, hM_S, hM_nd, hM_qs, hM_sq, hM_par, hM_slot, hM_ml, hM_reach⟩
          rcases hpW1_prop with ⟨hW1_η, hW1_S, hW1_nd, hW1_qs, hW1_sq, hW1_par, hW1_ml, hW1_reach⟩
          rcases hpW2_prop with ⟨hW2_η, hW2_S, hW2_nd, hW2_qs, hW2_sq, hW2_par, hW2_ml, hW2_reach⟩
          let F : Finset Site := M ∪ (optFinset optW₁ ∪ optFinset optW₂)
          have hS_sub_F : pM.1.2.1 ∪ (pW1.1.2.1 ∪ pW2.1.2.1) ⊆ F :=
            Finset.union_subset (hM_S.trans Finset.subset_union_left)
              ((Finset.union_subset (hW1_S.trans Finset.subset_union_left)
                (hW2_S.trans Finset.subset_union_right)).trans Finset.subset_union_right)
          have hnew_qs : ∀ z ∈ queueSites (pM.1.2.2.1 ++ (pW1.1.2.2.1 ++ pW2.1.2.2.1)),
              z ∈ pM.1.2.1 ∪ (pW1.1.2.1 ∪ pW2.1.2.1) := by
            intro z hz; rw [queueSites_append, queueSites_append] at hz
            rcases List.mem_append.mp hz with h1 | h2
            · exact Finset.mem_union_left _ (hM_qs z h1)
            · rcases List.mem_append.mp h2 with h2a | h2b
              · exact Finset.mem_union_right _ (Finset.mem_union_left _ (hW1_qs z h2a))
              · exact Finset.mem_union_right _ (Finset.mem_union_right _ (hW2_qs z h2b))
          have hnew_sq : ∀ z ∈ pM.1.2.1 ∪ (pW1.1.2.1 ∪ pW2.1.2.1),
              z ∈ queueSites (pM.1.2.2.1 ++ (pW1.1.2.2.1 ++ pW2.1.2.2.1)) := by
            intro z hz; rw [queueSites_append, queueSites_append]
            rcases Finset.mem_union.mp hz with h1 | h2
            · exact List.mem_append_left _ (hM_sq z h1)
            · rcases Finset.mem_union.mp h2 with h2a | h2b
              · exact List.mem_append_right _ (List.mem_append_left _ (hW1_sq z h2a))
              · exact List.mem_append_right _ (List.mem_append_right _ (hW2_sq z h2b))
          have hnew_fresh : ∀ z ∈ queueSites (pM.1.2.2.1 ++ (pW1.1.2.2.1 ++ pW2.1.2.2.1)), z ∉ a.st.assigned :=
            fun z hz ↦ (hbox_fresh z (hS_sub_F (hnew_qs z hz))).2.2
          have hrest_ass : ∀ z ∈ queueSites rest, z ∈ a.st.assigned := fun z hz ↦
            hv.pub.succ_sub_ass (hv.pub.queue_sub_succ z (by rw [hq, queueSites]; exact List.mem_append_right _ hz))
          have hq_hd_nd : s₁ ∉ queueSites rest ∧ s₂ ∉ queueSites rest ∧ (queueSites rest).Nodup := by
            have := hv.pub.queue_nodup; rw [hq, queueSites] at this
            simp only [List.flatMap_cons, QEntry.sites, List.cons_append, List.nil_append,
              List.nodup_cons, List.mem_cons, not_or] at this
            exact ⟨this.1.2, this.2.1, this.2.2⟩
          have hW12_nd : (queueSites (pW1.1.2.2.1 ++ pW2.1.2.2.1)).Nodup := by
            rw [queueSites_append, List.nodup_append]
            refine ⟨hW1_nd, hW2_nd, fun z hz1 z' hz2 heq ↦ ?_⟩
            subst heq
            exact Finset.disjoint_left.mp hdisj_mw2 (Finset.mem_union_right _ (hW1_S (hW1_qs z hz1)))
              (hW2_S (hW2_qs z hz2))
          have hnew_nd : (queueSites (pM.1.2.2.1 ++ (pW1.1.2.2.1 ++ pW2.1.2.2.1))).Nodup := by
            rw [queueSites_append, List.nodup_append]
            refine ⟨hM_nd, hW12_nd, fun z hz1 z' hz2 heq ↦ ?_⟩
            subst heq; rw [queueSites_append] at hz2
            rcases List.mem_append.mp hz2 with h1 | h2
            · exact Finset.disjoint_left.mp hdisj_mw1 (hM_S (hM_qs z hz1)) (hW1_S (hW1_qs z h1))
            · exact Finset.disjoint_left.mp hdisj_mw2 (Finset.mem_union_left _ (hM_S (hM_qs z hz1)))
                (hW2_S (hW2_qs z h2))
          have hq_nd : (queueSites (rest ++ (pM.1.2.2.1 ++ (pW1.1.2.2.1 ++ pW2.1.2.2.1)))).Nodup := by
            rw [queueSites_append, List.nodup_append]
            exact ⟨hq_hd_nd.2.2, hnew_nd, fun z hz1 z' hz2 heq ↦ hnew_fresh z' hz2 (heq ▸ hrest_ass z hz1)⟩
          have hexp_card : k + 2 ≤ (insert s₁ (insert s₂ a.st.expanded)).card := by
            have hs1_not_ins : s₁ ∉ insert s₂ a.st.expanded := by simp [hs12_ne, hs1_not_exp]
            rw [Finset.card_insert_of_notMem hs1_not_ins, Finset.card_insert_of_notMem hs2_not_exp]
            rcases hv.pub.expanded_card_or_empty with hemp | hc
            · rw [hq] at hemp; simp at hemp
            · omega
          refine ⟨⟨by omega,
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv.pub.origin_expanded),
            Finset.insert_subset (Finset.mem_union_left _ (hv.pub.queue_sub_succ s₁ hs1_in_q))
              (Finset.insert_subset (Finset.mem_union_left _ (hv.pub.queue_sub_succ s₂ hs2_in_q))
                (hv.pub.expanded_sub_succ.trans Finset.subset_union_left)),
            Finset.union_subset (hv.pub.succ_sub_ass.trans Finset.subset_union_left)
              (by rw [hunion]; exact hS_sub_F.trans Finset.subset_union_right),
            Finset.union_subset (hv.pub.ass_sub_ball.trans (ball_mono (by omega)))
              (Finset.union_subset (neighbors_subset_ball_succ hs1_ball)
                (neighbors_subset_ball_succ hs2_ball)),
            fun z hz ↦ by
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact Finset.subset_union_left.trans Finset.subset_union_right
              · rcases Finset.mem_insert.mp hz' with rfl | hz''
                · exact Finset.subset_union_right.trans Finset.subset_union_right
                · exact (hv.pub.expanded_nbrs z hz'').trans Finset.subset_union_left,
            hq_nd,
            fun z hz hmem ↦ by
              rw [queueSites_append] at hz
              rcases Finset.mem_insert.mp hmem with rfl | hmem'
              · rcases List.mem_append.mp hz with hr | hn
                · exact hq_hd_nd.1 hr
                · exact hnew_fresh z hn (hv.pub.succ_sub_ass (hv.pub.queue_sub_succ z hs1_in_q))
              · rcases Finset.mem_insert.mp hmem' with rfl | hexp'
                · rcases List.mem_append.mp hz with hr | hn
                  · exact hq_hd_nd.2.1 hr
                  · exact hnew_fresh z hn (hv.pub.succ_sub_ass (hv.pub.queue_sub_succ z hs2_in_q))
                · rcases List.mem_append.mp hz with hr | hn
                  · exact hv.pub.queue_disj_expanded z (by rw [hq, queueSites]; exact List.mem_append_right _ hr) hexp'
                  · exact hnew_fresh z hn (hv.pub.succ_sub_ass (hv.pub.expanded_sub_succ hexp')),
            fun z hz ↦ by
              rw [queueSites_append] at hz
              rcases List.mem_append.mp hz with hr | hn
              · exact Finset.mem_union_left _ (hv.pub.queue_sub_succ z (by rw [hq, queueSites]; exact List.mem_append_right _ hr))
              · exact Finset.mem_union_right _ (hnew_qs z hn),
            fun z hz ↦ by
              rcases Finset.mem_union.mp hz with hz1 | hz2
              · rcases hv.pub.succ_eq_union z hz1 with hexp' | hq'
                · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hexp'))
                · rw [hq, queueSites] at hq'
                  simp only [List.flatMap_cons, QEntry.sites, List.cons_append, List.nil_append,
                    List.mem_cons] at hq'
                  rcases hq' with rfl | rfl | hr
                  · exact Or.inl (Finset.mem_insert_self _ _)
                  · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
                  · exact Or.inr (by rw [queueSites_append]; exact List.mem_append_left _ hr)
              · exact Or.inr (by rw [queueSites_append]; exact List.mem_append_right _ (hnew_sq z hz2)),
            fun e he ↦ by
              rcases List.mem_append.mp he with hr | hn
              · have hp' := hv.pub.queue_parent e (hq ▸ List.mem_cons_of_mem _ hr)
                cases e with
                | single _ _ _ => obtain ⟨p', hp', hpar'⟩ := hp'; exact ⟨p', Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp'), hpar'⟩
                | pair _ _ _ => obtain ⟨p', hp', h1, h2⟩ := hp'; exact ⟨p', Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp'), h1, h2⟩
              · rcases List.mem_append.mp hn with h1 | h2
                · exact hM_par e h1
                · rcases List.mem_append.mp h2 with h2a | h2b
                  · exact (hW1_par e h2a).1
                  · exact (hW2_par e h2b).1,
            queueSlotInv_step (hq ▸ hv.pub.queue_slot) (fun i hi s' d' hL ↦ by
              by_cases hlt1 : i < pM.1.2.2.1.length
              · have hget : (pM.1.2.2.1 ++ (pW1.1.2.2.1 ++ pW2.1.2.2.1))[i] = pM.1.2.2.1[i] :=
                  List.getElem_append_left hlt1
                rw [hget] at hL
                obtain ⟨j, hj, hnbr⟩ := hM_slot i hlt1 s' d' hL
                refine Or.inr ⟨j, hj, ?_⟩
                have hgetj : (pM.1.2.2.1 ++ (pW1.1.2.2.1 ++ pW2.1.2.2.1))[j]'(by simp; omega) = pM.1.2.2.1[j] :=
                  List.getElem_append_left (by omega)
                simpa [hgetj] using hnbr
              · have hge1 : pM.1.2.2.1.length ≤ i := Nat.le_of_not_lt hlt1
                set idx := i - pM.1.2.2.1.length
                have hidx : idx < (pW1.1.2.2.1 ++ pW2.1.2.2.1).length := by simp at hi ⊢; omega
                have hget : (pM.1.2.2.1 ++ (pW1.1.2.2.1 ++ pW2.1.2.2.1))[i] =
                    (pW1.1.2.2.1 ++ pW2.1.2.2.1)[idx] := List.getElem_append_right hge1
                rw [hget] at hL
                by_cases hlt2 : idx < pW1.1.2.2.1.length
                · rw [List.getElem_append_left hlt2] at hL
                  exact Or.inl (((hW1_par _ (List.getElem_mem hlt2)).2 s' d' hL).imp
                    (Finset.mem_union_left _) (Finset.mem_union_left _))
                · have hge2 : pW1.1.2.2.1.length ≤ idx := Nat.le_of_not_lt hlt2
                  have hidx2 : idx - pW1.1.2.2.1.length < pW2.1.2.2.1.length := by simp at hidx; omega
                  rw [List.getElem_append_right hge2] at hL
                  exact Or.inl (((hW2_par _ (List.getElem_mem hidx2)).2 s' d' hL).imp
                    (Finset.mem_union_left _) (Finset.mem_union_left _))),
            Or.inr hexp_card⟩,
            by simp [hmlen_rest, hM_ml, hW1_ml, hW2_ml],
            by
              have hAL : assignedLayer ⟨a.st.assigned ∪ (neighbors s₁ ∪ neighbors s₂),
                  a.st.successes ∪ (pM.1.2.1 ∪ (pW1.1.2.1 ∪ pW2.1.2.1)),
                  insert s₁ (insert s₂ a.st.expanded),
                  rest ++ (pM.1.2.2.1 ++ (pW1.1.2.2.1 ++ pW2.1.2.2.1))⟩ =
                  (assignedNonRoot a.st ∪ F) ×ˢ Finset.univ := by
                simp only [assignedLayer]; congr 1
              rw [hAL]; intro v hv'
              rcases Finset.mem_union.mp hv' with hv1 | hv2
              · have := hv.η_sub hv1; simp [assignedLayer] at this ⊢; exact Or.inl this
              · rcases Finset.mem_union.mp hv2 with h1 | h2
                · have := hM_η h1; simp [F] at this ⊢; exact Or.inr (Or.inl this)
                · rcases Finset.mem_union.mp h2 with h2a | h2b
                  · have := hW1_η h2a; simp [F] at this ⊢; exact Or.inr (Or.inr (Or.inl this))
                  · have := hW2_η h2b; simp [F] at this ⊢; exact Or.inr (Or.inr (Or.inr this)),
            fun z hz ↦ by
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · obtain ⟨j, hj⟩ := exists_hasLayer dir m₁
                exact ⟨j, openPath_mono hsub_occ (h0_reach.1 j hj)⟩
              · rcases Finset.mem_insert.mp hz' with rfl | hz''
                · obtain ⟨j, hj⟩ := exists_hasLayer dir m₂
                  exact ⟨j, openPath_mono hsub_occ (h0_reach.2 j hj)⟩
                · obtain ⟨j, hj⟩ := hv.expanded_reach z hz''
                  exact ⟨j, openPath_mono hsub_occ hj⟩,
            fun i hi hm' ↦ by
              dsimp only at hi hm' ⊢
              by_cases hlt : i < rest.length
              · rw [List.getElem_append_left hlt, List.getElem_append_left (by omega)]
                have hprev := hv.queue_reach (i + 1) (by simp [hq]; omega) (by simp [hm]; omega)
                simp only [hq, hm, List.getElem_cons_succ] at hprev
                exact entryReach_mono hsub_occ hprev
              · have hge : rest.length ≤ i := Nat.le_of_not_lt hlt
                set idx := i - rest.length
                have hidx_q : idx < (pM.1.2.2.1 ++ (pW1.1.2.2.1 ++ pW2.1.2.2.1)).length := by simp at hi ⊢; omega
                have hidx_m : idx < (pM.1.2.2.2 ++ (pW1.1.2.2.2 ++ pW2.1.2.2.2)).length := by simp [hmlen_rest] at hm' ⊢; omega
                rw [List.getElem_append_right hge]
                have hgetm : (ms ++ (pM.1.2.2.2 ++ (pW1.1.2.2.2 ++ pW2.1.2.2.2)))[i] =
                    (pM.1.2.2.2 ++ (pW1.1.2.2.2 ++ pW2.1.2.2.2))[idx] := by
                  have h1 := List.getElem_append_right (as := ms)
                    (bs := pM.1.2.2.2 ++ (pW1.1.2.2.2 ++ pW2.1.2.2.2)) (i := i) (by omega) (h₂ := hm')
                  simpa [idx, hmlen_rest] using h1
                rw [hgetm]
                by_cases hlt1 : idx < pM.1.2.2.1.length
                · rw [List.getElem_append_left hlt1, List.getElem_append_left (by omega)]
                  exact hM_reach idx hlt1 (by omega)
                · have hge1 : pM.1.2.2.1.length ≤ idx := Nat.le_of_not_lt hlt1
                  set idx1 := idx - pM.1.2.2.1.length
                  rw [List.getElem_append_right hge1]
                  have hgetm1 : (pM.1.2.2.2 ++ (pW1.1.2.2.2 ++ pW2.1.2.2.2))[idx] =
                      (pW1.1.2.2.2 ++ pW2.1.2.2.2)[idx1]'(by simp [hM_ml] at hidx_m ⊢; omega) := by
                    have h1 := List.getElem_append_right (as := pM.1.2.2.2)
                      (bs := pW1.1.2.2.2 ++ pW2.1.2.2.2) (i := idx) (by omega) (h₂ := hidx_m)
                    simpa [idx1, hM_ml] using h1
                  rw [hgetm1]
                  by_cases hlt2 : idx1 < pW1.1.2.2.1.length
                  · rw [List.getElem_append_left hlt2, List.getElem_append_left (by omega)]
                    exact hW1_reach idx1 hlt2 (by omega)
                  · have hge2 : pW1.1.2.2.1.length ≤ idx1 := Nat.le_of_not_lt hlt2
                    rw [List.getElem_append_right hge2]
                    have hgetm2 : (pW1.1.2.2.2 ++ pW2.1.2.2.2)[idx1]'(by simp [hM_ml] at hidx_m ⊢; omega) =
                        pW2.1.2.2.2[idx1 - pW1.1.2.2.1.length]'(by simp [hM_ml, hW1_ml] at hidx_m ⊢; omega) := by
                      have h2 := List.getElem_append_right (as := pW1.1.2.2.2)
                        (bs := pW2.1.2.2.2) (i := idx1) (by omega) (h₂ := by simp [hM_ml] at hidx_m ⊢; omega)
                      simpa [hW1_ml] using h2
                    rw [hgetm2]
                    exact hW2_reach (idx1 - pW1.1.2.2.1.length) (by simp at hidx_q ⊢; omega)
                      (by simp [hM_ml, hW1_ml] at hidx_m ⊢; omega)⟩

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
        | cons mhd ms =>
          have h0_reach : EntryReach x.1.η hd mhd := by
            have h0 := hv.queue_reach 0 (by simp [hq]) (by simp [hm]); simpa [hq, hm] using h0
          cases hd with
          | single s dir typ =>
            cases mhd with
            | pair _ _ => exact False.elim h0_reach
            | single m =>
              have hprops := single_slots_props hv.pub hq (by omega)
              rcases hprops with ⟨hmaj_le, _, hmin_le, hnodup, hbox_fresh, _, hnonroot⟩
              simp only [expect_mapDist]
              have hAL : ∀ S q,
                  assignedLayer ⟨x.1.st.assigned ∪ neighbors s, S, insert s x.1.st.expanded, q⟩ =
                    (assignedNonRoot x.1.st ∪ (majSlots x.1.st.assigned s dir ++
                      minSlots x.1.st.assigned s dir).toFinset) ×ˢ Finset.univ := fun S q ↦ by
                simp only [assignedLayer]; congr 1
              simp_rw [hAL]
              exact expect_stepBatch_layerMarginal n typ dir m hnodup hmaj_le hmin_le
                (fun y hy ↦ (hbox_fresh y hy).1) (fun y hy ↦ (hbox_fresh y hy).2) hv.η_sub
          | pair s₁ s₂ dir =>
            cases mhd with
            | single _ => exact False.elim h0_reach
            | pair m₁ m₂ =>
              have hprops := pair_slots_props hv.pub hq (by omega)
              rcases hprops with ⟨hdisj_u, hdisj_v, hdisj_mw1, hdisj_mw2, hbox_fresh, _, hnonroot⟩
              simp only [expect_mapDist]
              have hAL : ∀ S q,
                  assignedLayer ⟨x.1.st.assigned ∪ (neighbors s₁ ∪ neighbors s₂), S,
                    insert s₁ (insert s₂ x.1.st.expanded), q⟩ =
                    (assignedNonRoot x.1.st ∪
                      ((optFinset (optSite x.1.st.assigned (maj2 s₁ dir)) ∪
                        (optFinset (optSite x.1.st.assigned (maj1 s₁ dir)) ∪
                         optFinset (optSite x.1.st.assigned (maj2 s₂ dir)))) ∪
                       (optFinset (optSite x.1.st.assigned (min2 s₁ dir)) ∪
                        optFinset (optSite x.1.st.assigned (min1 s₂ dir))))) ×ˢ Finset.univ := fun S q ↦ by
                simp only [assignedLayer]; congr 1
              simp_rw [hAL]
              exact expect_stepPairBatch_layerMarginal n dir m₁ m₂ hdisj_u hdisj_v hdisj_mw1 hdisj_mw2
                (fun y hy ↦ (hbox_fresh y hy).1) (fun y hy ↦ (hbox_fresh y hy).2.1) hv.η_sub
    trans expect (atomDist k) (fun a ↦
      if a.η = η ∩ assignedLayer a.st then
        History.prodMass (p₀Rat : ℝ) (layerBoxR n \ assignedLayer a.st) (η \ assignedLayer a.st)
      else 0)
    · exact expect_congr hstep
    · exact ih (by omega) η

theorem atomDist_pushforward_and_validPub (n : ℕ) : ∀ k ≤ n,
    (∀ x ∈ pubDist k, x.2 ≠ 0 → ValidPub n k x.1) ∧
    (∀ f : PubState → List QMark → ℝ,
      expect (atomDist k) (fun a ↦ f a.st a.marks) =
      expect (pubDist k) (fun st ↦ expect (marksDist st.queue) (fun ms ↦ f st ms))) := by
  intro k
  induction k with
  | zero =>
    intro _
    have hpush : ∀ f : PubState → List QMark → ℝ,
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
    have hpush_succ : ∀ f : PubState → List QMark → ℝ,
        expect (atomDist (k + 1)) (fun a ↦ f a.st a.marks) =
        expect (pubDist (k + 1)) (fun st ↦ expect (marksDist st.queue) (fun ms ↦ f st ms)) := by
      intro f
      simp only [atomDist, pubDist, expect_bindDist]
      let g : PubState → List QMark → ℝ := fun st ms ↦
        expect (advanceAtom ⟨st, ∅, ms⟩) (fun a' ↦ f a'.st a'.marks)
      have hdep : ∀ a : Atom,
          expect (advanceAtom a) (fun a' ↦ f a'.st a'.marks) = g a.st a.marks := by
        intro a
        unfold g advanceAtom
        cases a.st.queue with
        | nil => simp [expect]
        | cons hd rest =>
          cases hd with
          | single s dir typ =>
            cases hm : a.marks with
            | nil => simp [hm, expect]
            | cons m ms =>
              cases m with
              | single m => simp only [expect_mapDist]
              | pair _ _ => simp [hm, expect]
          | pair s₁ s₂ dir =>
            cases hm : a.marks with
            | nil => simp [hm, expect]
            | cons m ms =>
              cases m with
              | single _ => simp [hm, expect]
              | pair _ _ => simp only [expect_mapDist]
      simp_rw [hdep]
      rw [hpush_k g]
      refine expect_congr fun x hx hne ↦ ?_
      have hv := hpub_k x hx hne
      unfold advancePub
      cases hq : x.1.queue with
      | nil =>
        simp only [g, advanceAtom, hq, expect_cons, expect_nil, add_zero, one_mul, marksDist]
      | cons hd rest =>
        cases hd with
        | single s dir typ =>
          have hprops := single_slots_props hv hq (by omega)
          rcases hprops with ⟨hmaj_le, hmaj_L, hmin_le, _, _, _, _⟩
          rw [expect_marksDist_cons]
          simp only [entryMarkDist, expect_mapDist, g, advanceAtom, hq]
          rw [expect_swap]
          have hinner : ∀ ms : List QMark,
              expect (markDist typ) (fun m ↦
                expect (stepBatch typ dir m
                  (majSlots x.1.assigned s dir) (minSlots x.1.assigned s dir))
                  (fun p ↦ f ⟨x.1.assigned ∪ neighbors s, x.1.successes ∪ p.2.1,
                    insert s x.1.expanded, rest ++ p.2.2.1⟩ (ms ++ p.2.2.2))) =
              expect (pubStepBatch dir
                (majSlots x.1.assigned s dir) (minSlots x.1.assigned s dir))
                (fun p ↦ expect (marksDist p.2) fun ms2 ↦
                  f ⟨x.1.assigned ∪ neighbors s, x.1.successes ∪ p.1,
                    insert s x.1.expanded, rest ++ p.2⟩ (ms ++ ms2)) := fun ms ↦
            expect_stepBatch_pushforward hmaj_le hmaj_L hmin_le (fun S nq nm ↦
              f ⟨x.1.assigned ∪ neighbors s, x.1.successes ∪ S,
                insert s x.1.expanded, rest ++ nq⟩ (ms ++ nm))
          simp_rw [hinner]
          rw [expect_swap]
          congr 1; funext p
          rw [expect_marksDist_append]
        | pair s₁ s₂ dir =>
          rw [expect_marksDist_cons]
          simp only [entryMarkDist, expect_mapDist, g, advanceAtom, hq]
          rw [expect_swap]
          have hinner : ∀ ms : List QMark,
              expect pairMarkDist (fun m ↦
                expect (stepPairBatch dir m.1 m.2
                  (optSite x.1.assigned (maj2 s₁ dir))
                  (optSite x.1.assigned (maj1 s₁ dir))
                  (optSite x.1.assigned (maj2 s₂ dir))
                  (optSite x.1.assigned (min2 s₁ dir))
                  (optSite x.1.assigned (min1 s₂ dir)))
                  (fun p ↦ f ⟨x.1.assigned ∪ (neighbors s₁ ∪ neighbors s₂), x.1.successes ∪ p.2.1,
                    insert s₁ (insert s₂ x.1.expanded), rest ++ p.2.2.1⟩ (ms ++ p.2.2.2))) =
              expect (pubStepPairBatch dir
                (optSite x.1.assigned (maj2 s₁ dir))
                (optSite x.1.assigned (maj1 s₁ dir))
                (optSite x.1.assigned (maj2 s₂ dir))
                (optSite x.1.assigned (min2 s₁ dir))
                (optSite x.1.assigned (min1 s₂ dir)))
                (fun p ↦ expect (marksDist p.2) fun ms2 ↦
                  f ⟨x.1.assigned ∪ (neighbors s₁ ∪ neighbors s₂), x.1.successes ∪ p.1,
                    insert s₁ (insert s₂ x.1.expanded), rest ++ p.2⟩ (ms ++ ms2)) := fun ms ↦
            expect_stepPairBatch_pushforward dir _ _ _ _ _ (fun S nq nm ↦
              f ⟨x.1.assigned ∪ (neighbors s₁ ∪ neighbors s₂), x.1.successes ∪ S,
                insert s₁ (insert s₂ x.1.expanded), rest ++ nq⟩ (ms ++ nm))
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
      have hS_sub : x.1.successes \ {(0, 0)} ⊆ assignedNonRoot x.1 :=
        Finset.sdiff_subset_sdiff hv.succ_sub_ass Finset.Subset.rfl
      unfold advancePub
      cases hq : x.1.queue with
      | nil => simp [expect]
      | cons hd rest =>
        cases hd with
        | single s dir typ =>
          have hprops := single_slots_props hv hq (by omega)
          rcases hprops with ⟨hmaj_le, _, hmin_le, hnodup, hbox_fresh, _, hnonroot⟩
          simp only [expect_mapDist]
          have hA_eq : ∀ S q,
              assignedNonRoot ⟨x.1.assigned ∪ neighbors s, S, insert s x.1.expanded, q⟩ =
                assignedNonRoot x.1 ∪ (majSlots x.1.assigned s dir ++
                  minSlots x.1.assigned s dir).toFinset := fun S q ↦ by
            simpa [assignedNonRoot] using hnonroot
          simp_rw [hA_eq]
          have hcongr_p : ∀ p ∈ pubStepBatch dir (majSlots x.1.assigned s dir)
              (minSlots x.1.assigned s dir), p.2 ≠ 0 →
              (x.1.successes ∪ p.1.1) \ {(0, 0)} = (x.1.successes \ {(0, 0)}) ∪ p.1.1 := by
            intro p hp _
            simp only [pubStepBatch, mem_bindDist_iff, mem_mapDist_iff] at hp
            rcases hp with ⟨p1, hp1, _, ⟨p2, hp2, rfl⟩, rfl⟩
            have hp1_sub : p1.1.1 ⊆ (majSlots x.1.assigned s dir).toFinset :=
              pubStepMaj_S_sub dir hmaj_le hp1
            have hp2_sub : p2.1.1 ⊆ (minSlots x.1.assigned s dir).toFinset := by
              match hms : minSlots x.1.assigned s dir with
              | [] => simp [hms, pubStepMin] at hp2; subst hp2; simp
              | [ym] => simp [hms, pubStepMin] at hp2; rcases hp2 with rfl | rfl <;> simp
              | _ :: _ :: _ => rw [hms] at hmin_le; simp at hmin_le
            ext z; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
            constructor
            · rintro ⟨h1 | (h1 | h1), hne0⟩
              · exact Or.inl ⟨h1, hne0⟩
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr h1)
            · rintro (⟨h1, hne0⟩ | (h1 | h1))
              · exact ⟨Or.inl h1, hne0⟩
              · exact ⟨Or.inr (Or.inl h1), fun h ↦ not_origin_mem_boxR n
                  (h ▸ (hbox_fresh z (List.mem_append_left _ (List.mem_toFinset.mp (hp1_sub h1)))).1)⟩
              · exact ⟨Or.inr (Or.inr h1), fun h ↦ not_origin_mem_boxR n
                  (h ▸ (hbox_fresh z (List.mem_append_right _ (List.mem_toFinset.mp (hp2_sub h1)))).1)⟩
          trans expect (pubStepBatch dir (majSlots x.1.assigned s dir)
              (minSlots x.1.assigned s dir)) (fun p ↦
            if (x.1.successes \ {(0, 0)}) ∪ p.1 =
                ξ ∩ (assignedNonRoot x.1 ∪ (majSlots x.1.assigned s dir ++
                  minSlots x.1.assigned s dir).toFinset) then
              History.prodMass (q₀Rat : ℝ)
                (boxR n \ (assignedNonRoot x.1 ∪ (majSlots x.1.assigned s dir ++
                  minSlots x.1.assigned s dir).toFinset))
                (ξ \ (assignedNonRoot x.1 ∪ (majSlots x.1.assigned s dir ++
                  minSlots x.1.assigned s dir).toFinset))
            else 0)
          · exact expect_congr fun p hp hne' ↦ by rw [hcongr_p p hp hne']
          · exact expect_pubStepBatch_compMarginal n dir hnodup hmaj_le hmin_le
              (fun y hy ↦ (hbox_fresh y hy).1) (fun y hy ↦ (hbox_fresh y hy).2) hS_sub
        | pair s₁ s₂ dir =>
          have hprops := pair_slots_props hv hq (by omega)
          rcases hprops with ⟨hdisj_u, hdisj_v, hdisj_mw1, hdisj_mw2, hbox_fresh, _, hnonroot⟩
          let optU  := optSite x.1.assigned (maj2 s₁ dir)
          let optV₁ := optSite x.1.assigned (maj1 s₁ dir)
          let optV₂ := optSite x.1.assigned (maj2 s₂ dir)
          let optW₁ := optSite x.1.assigned (min2 s₁ dir)
          let optW₂ := optSite x.1.assigned (min1 s₂ dir)
          let F : Finset Site := (optFinset optU ∪ (optFinset optV₁ ∪ optFinset optV₂)) ∪
            (optFinset optW₁ ∪ optFinset optW₂)
          simp only [expect_mapDist]
          have hA_eq : ∀ S q,
              assignedNonRoot ⟨x.1.assigned ∪ (neighbors s₁ ∪ neighbors s₂), S,
                insert s₁ (insert s₂ x.1.expanded), q⟩ = assignedNonRoot x.1 ∪ F := fun S q ↦ by
            simpa [assignedNonRoot, F, optU, optV₁, optV₂, optW₁, optW₂] using hnonroot
          simp_rw [hA_eq]
          have hcongr_p : ∀ p ∈ pubStepPairBatch dir optU optV₁ optV₂ optW₁ optW₂, p.2 ≠ 0 →
              (x.1.successes ∪ p.1.1) \ {(0, 0)} = (x.1.successes \ {(0, 0)}) ∪ p.1.1 := by
            intro p hp _
            simp only [pubStepPairBatch, mem_bindDist_iff, mem_mapDist_iff] at hp
            rcases hp with ⟨pM, hpM, _, ⟨pW1, hpW1, _, ⟨pW2, hpW2, rfl⟩, rfl⟩, rfl⟩
            have hsubF : pM.1.1 ∪ (pW1.1.1 ∪ pW2.1.1) ⊆ F :=
              Finset.union_subset ((pubStepPairMaj_S_sub _ _ _ _ hpM).trans Finset.subset_union_left)
                ((Finset.union_subset ((pubOptSite_S_sub _ _ _ hpW1).trans Finset.subset_union_left)
                  ((pubOptSite_S_sub _ _ _ hpW2).trans Finset.subset_union_right)).trans Finset.subset_union_right)
            ext z; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
            constructor
            · rintro ⟨h1 | h2, hne0⟩
              · exact Or.inl ⟨h1, hne0⟩
              · exact Or.inr h2
            · rintro (⟨h1, hne0⟩ | h2)
              · exact ⟨Or.inl h1, hne0⟩
              · exact ⟨Or.inr h2, fun h ↦ not_origin_mem_boxR n (h ▸ (hbox_fresh z (hsubF (by simpa [Finset.mem_union] using h2))).1)⟩
          trans expect (pubStepPairBatch dir optU optV₁ optV₂ optW₁ optW₂) (fun p ↦
            if (x.1.successes \ {(0, 0)}) ∪ p.1 = ξ ∩ (assignedNonRoot x.1 ∪ F) then
              History.prodMass (q₀Rat : ℝ) (boxR n \ (assignedNonRoot x.1 ∪ F))
                (ξ \ (assignedNonRoot x.1 ∪ F))
            else 0)
          · exact expect_congr fun p hp hne' ↦ by rw [hcongr_p p hp hne']
          · exact expect_pubStepPairBatch_compMarginal n dir hdisj_u hdisj_v hdisj_mw1 hdisj_mw2
              (fun y hy ↦ (hbox_fresh y hy).1) (fun y hy ↦ (hbox_fresh y hy).2.1) hS_sub
    trans expect (pubDist k) (fun st ↦
      if st.successes \ {(0, 0)} = ξ ∩ assignedNonRoot st then
        History.prodMass (q₀Rat : ℝ) (boxR n \ assignedNonRoot st) (ξ \ assignedNonRoot st)
      else 0)
    · exact expect_congr hstep
    · exact ih (by omega) ξ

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
      ext v; simp only [Finset.mem_inter, Finset.mem_union]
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
      ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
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
    by_contra h; exact left_ne_zero_of_mul hterm (by simp [h])
  have hη_match : x.1.η = η ∩ assignedLayer x.1.st := by
    by_contra h; exact right_ne_zero_of_mul hterm (by simp [h])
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
    · rw [hη_match] at h; exact Or.inr (Or.inr (Finset.mem_inter.mp h).1)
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
        have ha' := Finset.mem_coe.mp ha; have hb' := Finset.mem_coe.mp hb
        simp only [pick, ha', hb', ↓reduceDIte] at h1; exact h1
    · intro v hv'
      rcases Finset.mem_image.mp hv' with ⟨z, hz, rfl⟩
      simp only [pick, hz, ↓reduceDIte]
      exact openPath_mono hsub_locc (Classical.choose_spec (hv.expanded_reach z hz))
  rcases hv.pub.expanded_card_or_empty with hemp | hcard
  · have hsucc_eq_exp : x.1.st.successes = x.1.st.expanded := by
      ext z; constructor
      · intro hz
        rcases hv.pub.succ_eq_union z hz with h | hq'
        · exact h
        · rw [hemp, queueSites] at hq'; simp at hq'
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

end SquareSite.Comparison.PairType
