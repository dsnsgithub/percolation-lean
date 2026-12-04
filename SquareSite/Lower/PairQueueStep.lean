module

public import SquareSite.Lower.PairQueueState
public import SquareSite.Lower.History
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! ### Weighted-list distributions and single-step batch transitions for `(F, L, P)` exploration

Implements the finite-support expectation monad `Dist α := List (α × ℝ)`, one-column layer
exposure (`exposeCol`), one-site comparison exposure (`exposeBit`), single-parent batch steps
(`stepBatch` / `pubStepBatch`), and paired-parent two-stage batch steps
(`stepPairBatch` / `pubStepPairBatch`), together with their exact pushforward identities. -/

@[expose] public section

open scoped BigOperators

namespace SquareSite.Comparison.PairType

/-- Finite-support weighted list representing a discrete (sub-)probability distribution. -/
abbrev Dist (α : Type*) := List (α × ℝ)

def expect {α : Type*} (d : Dist α) (f : α → ℝ) : ℝ :=
  (d.map fun x ↦ x.2 * f x.1).sum

def mapDist {α β : Type*} (h : α → β) (d : Dist α) : Dist β :=
  d.map fun y ↦ (h y.1, y.2)

def bindDist {α β : Type*} (d : Dist α) (k : α → Dist β) : Dist β :=
  d.flatMap fun x ↦ (k x.1).map fun y ↦ (y.1, x.2 * y.2)

def DistNonneg {α : Type*} (d : Dist α) : Prop :=
  ∀ x ∈ d, 0 ≤ x.2

@[simp] theorem expect_nil {α : Type*} (f : α → ℝ) : expect [] f = 0 := rfl

@[simp] theorem expect_cons {α : Type*} (x : α × ℝ) (xs : Dist α) (f : α → ℝ) :
    expect (x :: xs) f = x.2 * f x.1 + expect xs f := rfl

theorem expect_append {α : Type*} (d₁ d₂ : Dist α) (f : α → ℝ) :
    expect (d₁ ++ d₂) f = expect d₁ f + expect d₂ f := by
  simp [expect, List.map_append, List.sum_append]

theorem expect_map_scale {α : Type*} (d : Dist α) (c : ℝ) (f : α → ℝ) :
    expect (d.map fun y ↦ (y.1, c * y.2)) f = c * expect d f := by
  induction d with
  | nil => simp [expect]
  | cons y ys ih =>
    simp only [List.map_cons, expect_cons, ih]; ring

theorem expect_mapDist {α β : Type*} (h : α → β) (d : Dist α) (f : β → ℝ) :
    expect (mapDist h d) f = expect d (fun a ↦ f (h a)) := by
  induction d with
  | nil => rfl
  | cons y ys ih =>
    change y.2 * f (h y.1) + expect (mapDist h ys) f = y.2 * f (h y.1) + expect ys (fun a ↦ f (h a))
    rw [ih]

theorem expect_bindDist {α β : Type*} (d : Dist α) (k : α → Dist β) (f : β → ℝ) :
    expect (bindDist d k) f = expect d (fun a ↦ expect (k a) f) := by
  induction d with
  | nil => simp [bindDist, expect]
  | cons x xs ih =>
    change expect (((k x.1).map fun y ↦ (y.1, x.2 * y.2)) ++ bindDist xs k) f =
      x.2 * expect (k x.1) f + expect xs (fun a ↦ expect (k a) f)
    rw [expect_append, expect_map_scale, ih]

theorem expect_congr {α : Type*} {d : Dist α} {f g : α → ℝ}
    (h : ∀ x ∈ d, x.2 ≠ 0 → f x.1 = g x.1) : expect d f = expect d g := by
  induction d with
  | nil => rfl
  | cons x xs ih =>
    simp only [expect_cons]
    have h1 : x.2 * f x.1 = x.2 * g x.1 := by
      by_cases hx : x.2 = 0
      · simp [hx]
      · rw [h x (List.mem_cons_self ..) hx]
    rw [h1, ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)]

theorem expect_nonneg {α : Type*} {d : Dist α} {f : α → ℝ}
    (hd : DistNonneg d) (hf : ∀ x ∈ d, 0 ≤ f x.1) : 0 ≤ expect d f := by
  induction d with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [expect_cons]
    exact add_nonneg
      (mul_nonneg (hd x (List.mem_cons_self ..)) (hf x (List.mem_cons_self ..)))
      (ih (fun y hy ↦ hd y (List.mem_cons_of_mem _ hy))
          (fun y hy ↦ hf y (List.mem_cons_of_mem _ hy)))

theorem expect_mul_const {α : Type*} (d : Dist α) (f : α → ℝ) (c : ℝ) :
    expect d (fun a ↦ f a * c) = expect d f * c := by
  induction d with
  | nil => simp [expect]
  | cons x xs ih => simp only [expect_cons, ih]; ring

theorem expect_const_mul {α : Type*} (d : Dist α) (c : ℝ) (f : α → ℝ) :
    expect d (fun a ↦ c * f a) = c * expect d f := by
  induction d with
  | nil => simp [expect]
  | cons x xs ih => simp only [expect_cons, ih]; ring

theorem expect_const {α : Type*} (d : Dist α) (c : ℝ) :
    expect d (fun _ ↦ c) = expect d (fun _ ↦ 1) * c := by
  simpa using expect_mul_const d (fun _ ↦ 1) c

theorem expect_zero {α : Type*} (d : Dist α) : expect d (fun _ ↦ 0) = 0 := by
  rw [expect_const, mul_zero]

theorem expect_swap {α β : Type*} (d1 : Dist α) (d2 : Dist β) (h : α → β → ℝ) :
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

theorem expect_sum {α ι : Type*} (d : Dist α) (s : Finset ι) (f : ι → α → ℝ) :
    ∑ i ∈ s, expect d (f i) = expect d (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    induction d with
    | nil => rfl
    | cons x xs ih => simp only [expect_cons, mul_zero, zero_add]; exact ih
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, ih]
    clear ih
    induction d with
    | nil => simp [expect]
    | cons x xs ih => simp only [expect_cons, ← ih]; ring

theorem distNonneg_bindDist {α β : Type*} {d : Dist α} {k : α → Dist β}
    (hd : DistNonneg d) (hk : ∀ a, DistNonneg (k a)) : DistNonneg (bindDist d k) := by
  intro y hy
  simp only [bindDist, List.mem_flatMap, List.mem_map] at hy
  rcases hy with ⟨x, hx, z, hz, rfl⟩
  exact mul_nonneg (hd x hx) (hk x.1 z hz)

theorem distNonneg_mapDist {α β : Type*} (h : α → β) {d : Dist α} (hd : DistNonneg d) :
    DistNonneg (mapDist h d) := by
  intro y hy
  simp only [mapDist, List.mem_map] at hy
  rcases hy with ⟨x, hx, rfl⟩
  exact hd x hx

theorem mem_mapDist_iff {α β : Type*} {h : α → β} {d : Dist α} {y : β × ℝ} :
    y ∈ mapDist h d ↔ ∃ x ∈ d, y = (h x.1, x.2) := by
  simp only [mapDist, List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩

theorem mem_bindDist_iff {α β : Type*} {d : Dist α} {k : α → Dist β} {y : β × ℝ} :
    y ∈ bindDist d k ↔ ∃ x ∈ d, ∃ z ∈ k x.1, y = (z.1, x.2 * z.2) := by
  simp only [bindDist, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨x, hx, z, hz, rfl⟩; exact ⟨x, hx, z, hz, rfl⟩
  · rintro ⟨x, hx, z, hz, rfl⟩; exact ⟨x, hx, z, hz, rfl⟩

theorem exists_of_expect_ne_zero {α : Type*} {d : Dist α} {f : α → ℝ}
    (h : expect d f ≠ 0) : ∃ x ∈ d, x.2 ≠ 0 ∧ f x.1 ≠ 0 := by
  induction d with
  | nil => exact absurd rfl h
  | cons x xs ih =>
    simp only [expect_cons] at h
    by_cases hx : x.2 * f x.1 = 0
    · rw [hx, zero_add] at h
      obtain ⟨y, hy, h1, h2⟩ := ih h
      exact ⟨y, List.mem_cons_of_mem _ hy, h1, h2⟩
    · exact ⟨x, List.mem_cons_self .., left_ne_zero_of_mul hx, right_ne_zero_of_mul hx⟩

/-! #### Type-law distributions on `QEntry` and `List QEntry` -/

def allMark : List Mark := [.W, .S, .C]
def allMark0 : List Mark0 := [.zero, .W, .S, .C]

private theorem list_sum_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a ↦ ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem list_sum_allMark (g : Mark → ℝ) :
    (allMark.map g).sum = ∑ x : Mark, g x := by
  have h : (Finset.univ : Finset Mark) = {.W, .S, .C} := rfl
  rw [h]; simp [allMark]

private theorem list_sum_allMark0 (g : Mark0 → ℝ) :
    (allMark0.map g).sum = ∑ x : Mark0, g x := by
  have h : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
  rw [h]; simp [allMark0]

/-- Single-site retained mark distribution under `typeLaw typ`. -/
def markDist (typ : SlotType) : Dist Mark :=
  [(.W, (typeLaw typ .W : ℝ)), (.S, (typeLaw typ .S : ℝ)), (.C, (typeLaw typ .C : ℝ))]

/-- Paired retained mark distribution under `pairLaw`. -/
def pairMarkDist : Dist (Mark × Mark) :=
  allMark.flatMap fun m₁ ↦ allMark.map fun m₂ ↦ ((m₁, m₂), (pairLaw m₁ m₂ : ℝ))

/-- Retained mark distribution for a single `QEntry`. -/
def entryMarkDist : QEntry → Dist QMark
  | .single _ _ typ => mapDist QMark.single (markDist typ)
  | .pair _ _ _ => mapDist (fun p ↦ QMark.pair p.1 p.2) pairMarkDist

theorem expect_markDist (typ : SlotType) (f : Mark → ℝ) :
    expect (markDist typ) f = ∑ m : Mark, (typeLaw typ m : ℝ) * f m := by
  have h : (Finset.univ : Finset Mark) = {.W, .S, .C} := rfl
  rw [h]; simp [markDist, expect]

theorem expect_markDist_one (typ : SlotType) : expect (markDist typ) (fun _ ↦ 1) = 1 := by
  rw [expect_markDist]
  simp only [mul_one, ← Rat.cast_sum, typeLaw_sum, Rat.cast_one]

theorem expect_pairMarkDist (f : Mark → Mark → ℝ) :
    expect pairMarkDist (fun p ↦ f p.1 p.2) =
      ∑ m₁ : Mark, ∑ m₂ : Mark, (pairLaw m₁ m₂ : ℝ) * f m₁ m₂ := by
  unfold pairMarkDist expect
  rw [list_sum_flatMap, list_sum_allMark]
  refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
  rw [List.map_map, list_sum_allMark]; rfl

theorem expect_pairMarkDist_one : expect pairMarkDist (fun _ ↦ 1) = 1 := by
  have h := expect_pairMarkDist (fun _ _ ↦ (1 : ℝ))
  simp only [mul_one, ← Rat.cast_sum, pairLaw_sum, Rat.cast_one] at h
  exact h

theorem expect_entryMarkDist_one (e : QEntry) : expect (entryMarkDist e) (fun _ ↦ 1) = 1 := by
  cases e
  · simp [entryMarkDist, expect_mapDist, expect_markDist_one]
  · simp [entryMarkDist, expect_mapDist, expect_pairMarkDist_one]

/-- Independent product distribution of retained marks for a queue `q : List QEntry`. -/
def marksDist : List QEntry → Dist (List QMark)
  | [] => [([], 1)]
  | hd :: rest => bindDist (entryMarkDist hd) fun m ↦
      mapDist (m :: ·) (marksDist rest)

theorem expect_marksDist_cons (hd : QEntry) (rest : List QEntry) (f : List QMark → ℝ) :
    expect (marksDist (hd :: rest)) f =
      expect (entryMarkDist hd) fun m ↦ expect (marksDist rest) fun ms ↦ f (m :: ms) := by
  simp only [marksDist, expect_bindDist, expect_mapDist]

theorem expect_marksDist_one (q : List QEntry) : expect (marksDist q) (fun _ ↦ 1) = 1 := by
  induction q with
  | nil => simp [marksDist, expect]
  | cons hd rest ih =>
    rw [expect_marksDist_cons]
    simp only [ih, expect_entryMarkDist_one]

theorem expect_marksDist_append (q₁ q₂ : List QEntry) (f : List QMark → ℝ) :
    expect (marksDist (q₁ ++ q₂)) f =
      expect (marksDist q₁) fun ms₁ ↦ expect (marksDist q₂) fun ms₂ ↦ f (ms₁ ++ ms₂) := by
  induction q₁ generalizing f with
  | nil => simp [marksDist, expect]
  | cons hd rest ih =>
    simp only [List.cons_append, expect_marksDist_cons]
    congr 1; funext m
    exact ih (fun ms ↦ f (m :: ms))

/-! #### Single-column layer exposure and single-site comparison exposure -/

def colLayerSet (y : Site) (b0 b1 : Bool) : Finset LayerSite :=
  (if b0 then {(y, 0)} else ∅) ∪ (if b1 then {(y, 1)} else ∅)

theorem colLayerSet_sub (y : Site) (b0 b1 : Bool) :
    colLayerSet y b0 b1 ⊆ ({y} : Finset Site) ×ˢ Finset.univ := by
  intro v hv
  cases b0 <;> cases b1 <;> simp [colLayerSet] at hv <;> rcases hv with rfl | rfl <;> simp

theorem mem_colLayerSet_zero (y : Site) (b0 b1 : Bool) :
    (y, (0 : Fin 2)) ∈ colLayerSet y b0 b1 ↔ b0 = true := by
  cases b0 <;> cases b1 <;> simp [colLayerSet]

theorem mem_colLayerSet_one (y : Site) (b0 b1 : Bool) :
    (y, (1 : Fin 2)) ∈ colLayerSet y b0 b1 ↔ b1 = true := by
  cases b0 <;> cases b1 <;> simp [colLayerSet]

def exposeCol (y : Site) : Dist (Finset LayerSite × (Bool × Bool)) :=
  [ ((colLayerSet y false false, (false, false)), (colProb false false : ℝ)),
    ((colLayerSet y false true, (false, true)), (colProb false true : ℝ)),
    ((colLayerSet y true false, (true, false)), (colProb true false : ℝ)),
    ((colLayerSet y true true, (true, true)), (colProb true true : ℝ)) ]

theorem distNonneg_exposeCol (y : Site) : DistNonneg (exposeCol y) := by
  intro x hx
  simp only [exposeCol, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> exact Rat.cast_nonneg.mpr (colProb_nonneg _ _)

theorem expect_exposeCol (y : Site) (g : Finset LayerSite × (Bool × Bool) → ℝ) :
    expect (exposeCol y) g =
      ∑ b0 : Bool, ∑ b1 : Bool, (colProb b0 b1 : ℝ) * g (colLayerSet y b0 b1, b0, b1) := by
  simp only [exposeCol, expect, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Fintype.sum_bool]
  ring

theorem expect_exposeCol_layerMarginal (n : ℕ) {A : Finset Site} {y : Site}
    (hy_box : y ∈ boxR n) (hy_fresh : y ∉ A)
    {η_a η : Finset LayerSite} (hη_a : η_a ⊆ A ×ˢ Finset.univ) :
    expect (exposeCol y) (fun p ↦
      if η_a ∪ p.1 = η ∩ ((insert y A) ×ˢ Finset.univ) then
        History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((insert y A) ×ˢ Finset.univ))
          (η \ ((insert y A) ×ˢ Finset.univ))
      else 0) =
    if η_a = η ∩ (A ×ˢ Finset.univ) then
      History.prodMass (p₀Rat : ℝ) (layerBoxR n \ (A ×ˢ Finset.univ))
        (η \ (A ×ˢ Finset.univ))
    else 0 := by
  let AL : Finset LayerSite := A ×ˢ Finset.univ
  let yL : Finset LayerSite := ({y} : Finset Site) ×ˢ Finset.univ
  have hInsL : (insert y A) ×ˢ (Finset.univ : Finset (Fin 2)) = yL ∪ AL := by
    ext ⟨z, j⟩
    simp only [yL, AL, Finset.mem_union, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_univ, and_true]
  have hdisj : Disjoint yL AL := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [yL, AL, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true] at hv1 hv2
    exact hy_fresh (hv1 ▸ hv2)
  have hyL_sub : yL ⊆ layerBoxR n \ AL := by
    intro v hv
    simp only [yL, AL, layerBoxR, Finset.mem_sdiff, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_univ, and_true] at hv ⊢
    exact ⟨hv ▸ hy_box, fun h ↦ hy_fresh (hv ▸ h)⟩
  have hsdiff : (layerBoxR n \ AL) \ yL = layerBoxR n \ (yL ∪ AL) := by ext v; simp; tauto
  have hη_sdiff : (η \ AL) \ yL = η \ (yL ∪ AL) := by ext v; simp; tauto
  have hη_inter : (η \ AL) ∩ yL = η ∩ yL := by
    ext v; simp only [Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, Finset.disjoint_left.mp hdisj h2⟩, h2⟩
  have hsplit :
      History.prodMass (p₀Rat : ℝ) (layerBoxR n \ AL) (η \ AL) =
        History.prodMass (p₀Rat : ℝ) yL (η ∩ yL) *
        History.prodMass (p₀Rat : ℝ) (layerBoxR n \ (yL ∪ AL)) (η \ (yL ∪ AL)) := by
    rw [History.prodMass_split (p₀Rat : ℝ) hyL_sub (η \ AL), hη_inter, hsdiff, hη_sdiff]
  have hcol_mass : ∀ b0 b1 : Bool,
      (colProb b0 b1 : ℝ) = History.prodMass (p₀Rat : ℝ) yL (colLayerSet y b0 b1) := by
    intro b0 b1
    have hyL_eq : yL = {(y, (0 : Fin 2)), (y, (1 : Fin 2))} := by
      ext ⟨z, j⟩; fin_cases j <;> simp [yL, eq_comm]
    have hne : ((y, (0 : Fin 2)) : LayerSite) ≠ (y, (1 : Fin 2)) := by
      intro h; exact Fin.zero_ne_one (congrArg Prod.snd h)
    rw [hyL_eq, History.prodMass, Finset.prod_pair hne]
    have hpq : (1 - (p₀Rat : ℝ)) = (q₀Rat : ℝ) := by simp [p₀Rat]
    simp only [colProb, mem_colLayerSet_zero, mem_colLayerSet_one, hpq]
    cases b0 <;> cases b1 <;> simp
  have hcond : ∀ b0 b1 : Bool,
      (η_a ∪ colLayerSet y b0 b1 = η ∩ (yL ∪ AL)) ↔
        (η_a = η ∩ AL ∧ colLayerSet y b0 b1 = η ∩ yL) := by
    intro b0 b1
    have hsub1 := colLayerSet_sub y b0 b1
    constructor
    · intro h
      constructor
      · ext v; have hv := Finset.ext_iff.mp h v
        simp only [Finset.mem_union, Finset.mem_inter] at hv ⊢
        constructor
        · intro h1; exact ⟨(hv.mp (Or.inl h1)).1, hη_a h1⟩
        · rintro ⟨h1, h2⟩
          rcases hv.mpr ⟨h1, Or.inr h2⟩ with h3 | h3
          · exact h3
          · exact absurd h2 (Finset.disjoint_left.mp hdisj (hsub1 h3))
      · ext v; have hv := Finset.ext_iff.mp h v
        simp only [Finset.mem_union, Finset.mem_inter] at hv ⊢
        constructor
        · intro h1; exact ⟨(hv.mp (Or.inr h1)).1, hsub1 h1⟩
        · rintro ⟨h1, h2⟩
          rcases hv.mpr ⟨h1, Or.inl h2⟩ with h3 | h3
          · exact absurd (hη_a h3) (Finset.disjoint_left.mp hdisj h2)
          · exact h3
    · rintro ⟨h1, h2⟩; rw [h1, h2, Finset.inter_union_distrib_left, Finset.union_comm]
  rw [expect_exposeCol]
  change (∑ b0 : Bool, ∑ b1 : Bool, (colProb b0 b1 : ℝ) *
    if η_a ∪ colLayerSet y b0 b1 = η ∩ ((insert y A) ×ˢ Finset.univ) then
      History.prodMass (p₀Rat : ℝ) (layerBoxR n \ ((insert y A) ×ˢ Finset.univ))
        (η \ ((insert y A) ×ˢ Finset.univ))
    else 0) =
    if η_a = η ∩ AL then
      History.prodMass (p₀Rat : ℝ) (layerBoxR n \ AL) (η \ AL)
    else 0
  simp only [hInsL, hcond]
  by_cases hmatch : η_a = η ∩ AL
  · simp only [hmatch, true_and, ↓reduceIte]
    have hex : ∃ b0s b1s : Bool, colLayerSet y b0s b1s = η ∩ yL := by
      refine ⟨decide ((y, 0) ∈ η), decide ((y, 1) ∈ η), ?_⟩
      ext ⟨z, j⟩; fin_cases j
      · by_cases h0 : (y, (0 : Fin 2)) ∈ η <;> by_cases h1 : (y, (1 : Fin 2)) ∈ η <;>
          simp [colLayerSet, yL, h0, h1] <;> grind
      · by_cases h0 : (y, (0 : Fin 2)) ∈ η <;> by_cases h1 : (y, (1 : Fin 2)) ∈ η <;>
          simp [colLayerSet, yL, h0, h1] <;> grind
    rcases hex with ⟨b0s, b1s, hbs⟩
    rw [hsplit, ← hbs, ← hcol_mass b0s b1s]
    have hne01 : ∀ b0 b1 : Bool,
        colLayerSet y b0 b1 = colLayerSet y b0s b1s ↔ (b0 = b0s ∧ b1 = b1s) := by
      intro b0 b1; constructor
      · intro heq; constructor
        · simpa [mem_colLayerSet_zero] using Finset.ext_iff.mp heq (y, 0)
        · simpa [mem_colLayerSet_one] using Finset.ext_iff.mp heq (y, 1)
      · rintro ⟨rfl, rfl⟩; rfl
    simp only [hne01]
    cases b0s <;> cases b1s <;> simp
  · simp [hmatch]

def exposeBit (y : Site) : Dist (Finset Site × Bool) :=
  [((∅, false), (p₀Rat : ℝ)), (({y}, true), (q₀Rat : ℝ))]

theorem expect_exposeBit_compMarginal (n : ℕ) {A : Finset Site} {y : Site}
    (hy_box : y ∈ boxR n) (hy_fresh : y ∉ A)
    {S ξ : Finset Site} (hS : S ⊆ A) :
    expect (exposeBit y) (fun p ↦
      if S ∪ p.1 = ξ ∩ insert y A then
        History.prodMass (q₀Rat : ℝ) (boxR n \ insert y A) (ξ \ insert y A)
      else 0) =
    if S = ξ ∩ A then
      History.prodMass (q₀Rat : ℝ) (boxR n \ A) (ξ \ A)
    else 0 := by
  have hy_sdiff : ({y} : Finset Site) ⊆ boxR n \ A := by
    intro v hv; simp only [Finset.mem_singleton] at hv; subst hv
    exact Finset.mem_sdiff.mpr ⟨hy_box, hy_fresh⟩
  have hsdiff : (boxR n \ A) \ {y} = boxR n \ insert y A := by ext v; simp; tauto
  have hξ_sdiff : (ξ \ A) \ {y} = ξ \ insert y A := by ext v; simp; tauto
  have hξ_inter : (ξ \ A) ∩ {y} = ξ ∩ {y} := by
    ext v; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h1, _⟩, rfl⟩; exact ⟨h1, rfl⟩
    · rintro ⟨h1, rfl⟩; exact ⟨⟨h1, hy_fresh⟩, rfl⟩
  have hsplit :
      History.prodMass (q₀Rat : ℝ) (boxR n \ A) (ξ \ A) =
        History.prodMass (q₀Rat : ℝ) {y} (ξ ∩ {y}) *
        History.prodMass (q₀Rat : ℝ) (boxR n \ insert y A) (ξ \ insert y A) := by
    rw [History.prodMass_split (q₀Rat : ℝ) hy_sdiff (ξ \ A), hξ_inter, hsdiff, hξ_sdiff]
  simp only [exposeBit, expect_cons, expect_nil, add_zero, Finset.union_empty]
  have hpq : (p₀Rat : ℝ) = 1 - (q₀Rat : ℝ) := by simp [p₀Rat]
  by_cases hmatch : S = ξ ∩ A
  · simp only [hmatch, ↓reduceIte]
    rw [hsplit]
    by_cases hyξ : y ∈ ξ
    · have h1 : ξ ∩ A ≠ ξ ∩ insert y A := by
        intro heq; have := Finset.ext_iff.mp heq y; simp [hyξ, hy_fresh] at this
      have h2 : ξ ∩ A ∪ {y} = ξ ∩ insert y A := by
        ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_singleton, Finset.mem_insert]
        constructor
        · rintro (⟨h1, h2⟩ | rfl)
          · exact ⟨h1, Or.inr h2⟩
          · exact ⟨hyξ, Or.inl rfl⟩
        · rintro ⟨h1, rfl | h2⟩
          · exact Or.inr rfl
          · exact Or.inl ⟨h1, h2⟩
      simp only [h1, h2, ↓reduceIte]; simp [History.prodMass, hyξ]
    · have h1 : ξ ∩ A = ξ ∩ insert y A := by
        ext v; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr h2⟩
        · rintro ⟨h1, rfl | h2⟩
          · exact absurd h1 hyξ
          · exact ⟨h1, h2⟩
      have h2 : ξ ∩ A ∪ {y} ≠ ξ ∩ insert y A := by
        intro heq; have := Finset.ext_iff.mp heq y; simp [hyξ] at this
      simp only [h1, ↓reduceIte]; simp [History.prodMass, hyξ, hpq]
  · simp only [hmatch, ↓reduceIte]
    have h1 : S ≠ ξ ∩ insert y A := by
      intro heq; apply hmatch; ext v
      have hv := Finset.ext_iff.mp heq v
      simp only [Finset.mem_inter, Finset.mem_insert] at hv ⊢
      constructor
      · intro h; exact ⟨(hv.mp h).1, hS h⟩
      · rintro ⟨h1, h2⟩; exact hv.mpr ⟨h1, Or.inr h2⟩
    have h2 : S ∪ {y} ≠ ξ ∩ insert y A := by
      intro heq; apply hmatch; ext v
      have hv := Finset.ext_iff.mp heq v
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_inter, Finset.mem_insert] at hv ⊢
      constructor
      · intro h; exact ⟨(hv.mp (Or.inl h)).1, hS h⟩
      · rintro ⟨h1, h2⟩
        rcases hv.mpr ⟨h1, Or.inr h2⟩ with h3 | rfl
        · exact h3
        · exact absurd h2 hy_fresh
    simp only [h1, h2, ↓reduceIte, mul_zero, add_zero]

/-! #### Output distributions for single-site and two-site couplings -/

def singleOutDist (y : Site) (dir : Bool) (typ : SlotType) (K : Mark0 → Mark0 → ℚ) (r : Mark0) :
    Dist (Finset Site × List QEntry × List QMark) :=
  [ ((∅, [], []), (K r .zero : ℝ)),
    (({y}, [.single y dir typ], [.single .W]), (K r .W : ℝ)),
    (({y}, [.single y dir typ], [.single .S]), (K r .S : ℝ)),
    (({y}, [.single y dir typ], [.single .C]), (K r .C : ℝ)) ]

theorem distNonneg_singleOutDist (y : Site) (dir : Bool) (typ : SlotType)
    (K : Mark0 → Mark0 → ℚ) (r : Mark0) (hK : ∀ out, 0 ≤ K r out) :
    DistNonneg (singleOutDist y dir typ K r) := by
  intro x hx
  simp only [singleOutDist, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> exact Rat.cast_nonneg.mpr (hK _)

theorem expect_singleOutDist (y : Site) (dir : Bool) (typ : SlotType) (K : Mark0 → Mark0 → ℚ)
    (r : Mark0) (g : Finset Site × List QEntry × List QMark → ℝ) :
    expect (singleOutDist y dir typ K r) g =
      (K r .zero : ℝ) * g (∅, [], []) +
      (K r .W : ℝ) * g ({y}, [.single y dir typ], [.single .W]) +
      (K r .S : ℝ) * g ({y}, [.single y dir typ], [.single .S]) +
      (K r .C : ℝ) * g ({y}, [.single y dir typ], [.single .C]) := by
  simp [singleOutDist, expect, add_assoc]

theorem expect_singleOutDist_one (y : Site) (dir : Bool) (typ : SlotType)
    (K : Mark0 → Mark0 → ℚ) (r : Mark0) (hrow : ∑ out : Mark0, K r out = 1) :
    expect (singleOutDist y dir typ K r) (fun _ ↦ 1) = 1 := by
  rw [expect_singleOutDist]
  have h : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
  rw [h] at hrow
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    reduceCtorEq, or_self, not_false_eq_true] at hrow
  have h' : ((K r .zero + (K r .W + (K r .S + K r .C)) : ℚ) : ℝ) = 1 := by exact_mod_cast hrow
  push_cast at h'
  linarith

/-- Outcome entry for two majority children of an `F`-parent (creating `QEntry.pair` when both succeed). -/
def fMaj2OutEntry (y₁ y₂ : Site) (dir : Bool) (out₁ out₂ : Mark0) :
    Finset Site × List QEntry × List QMark :=
  match out₁.toOption, out₂.toOption with
  | none, none => (∅, [], [])
  | some m₁, none => ({y₁}, [.single y₁ dir .F], [.single m₁])
  | none, some m₂ => ({y₂}, [.single y₂ dir .F], [.single m₂])
  | some m₁, some m₂ => ({y₁, y₂}, [.pair y₁ y₂ dir], [.pair m₁ m₂])

def fMaj2OutDist (y₁ y₂ : Site) (dir : Bool) (r₁ r₂ : Mark0) :
    Dist (Finset Site × List QEntry × List QMark) :=
  allMark0.flatMap fun out₁ ↦
    allMark0.map fun out₂ ↦
      (fMaj2OutEntry y₁ y₂ dir out₁ out₂, (fMaj2Kernel r₁ r₂ out₁ out₂ : ℝ))

theorem distNonneg_fMaj2OutDist (y₁ y₂ : Site) (dir : Bool) (r₁ r₂ : Mark0) :
    DistNonneg (fMaj2OutDist y₁ y₂ dir r₁ r₂) := by
  intro x hx
  simp only [fMaj2OutDist, List.mem_flatMap, List.mem_map] at hx
  rcases hx with ⟨o1, _, o2, _, rfl⟩
  exact Rat.cast_nonneg.mpr (fMaj2Kernel_nonneg r₁ r₂ o1 o2)

theorem expect_fMaj2OutDist (y₁ y₂ : Site) (dir : Bool) (r₁ r₂ : Mark0)
    (g : Finset Site × List QEntry × List QMark → ℝ) :
    expect (fMaj2OutDist y₁ y₂ dir r₁ r₂) g =
      ∑ out₁ : Mark0, ∑ out₂ : Mark0,
        (fMaj2Kernel r₁ r₂ out₁ out₂ : ℝ) * g (fMaj2OutEntry y₁ y₂ dir out₁ out₂) := by
  unfold fMaj2OutDist expect
  rw [list_sum_flatMap, list_sum_allMark0]
  refine Finset.sum_congr rfl fun o1 _ ↦ ?_
  rw [List.map_map, list_sum_allMark0]; rfl

theorem expect_fMaj2OutDist_one (y₁ y₂ : Site) (dir : Bool) (r₁ r₂ : Mark0) :
    expect (fMaj2OutDist y₁ y₂ dir r₁ r₂) (fun _ ↦ 1) = 1 := by
  rw [expect_fMaj2OutDist]
  simp only [mul_one, ← Rat.cast_sum, fMaj2Kernel_row_sum, Rat.cast_one]

/-- Outcome entry for two independent-type children `(v₁, v₂)` of a `Pair` (both given type `typ`). -/
def prodPairOutEntry (v₁ v₂ : Site) (dir : Bool) (typ : SlotType) (out₁ out₂ : Mark0) :
    Finset Site × List QEntry × List QMark :=
  match out₁.toOption, out₂.toOption with
  | none, none => (∅, [], [])
  | some m₁, none => ({v₁}, [.single v₁ dir typ], [.single m₁])
  | none, some m₂ => ({v₂}, [.single v₂ dir typ], [.single m₂])
  | some m₁, some m₂ => ({v₁, v₂}, [.single v₁ dir typ, .single v₂ dir typ], [.single m₁, .single m₂])

def prodPairOutDist (v₁ v₂ : Site) (dir : Bool) (typ : SlotType)
    (K : Mark0 → Mark0 → Mark0 → Mark0 → ℚ) (r₁ r₂ : Mark0) :
    Dist (Finset Site × List QEntry × List QMark) :=
  allMark0.flatMap fun out₁ ↦
    allMark0.map fun out₂ ↦
      (prodPairOutEntry v₁ v₂ dir typ out₁ out₂, (K r₁ r₂ out₁ out₂ : ℝ))

theorem distNonneg_prodPairOutDist (v₁ v₂ : Site) (dir : Bool) (typ : SlotType)
    (K : Mark0 → Mark0 → Mark0 → Mark0 → ℚ) (r₁ r₂ : Mark0)
    (hK : ∀ o1 o2, 0 ≤ K r₁ r₂ o1 o2) :
    DistNonneg (prodPairOutDist v₁ v₂ dir typ K r₁ r₂) := by
  intro x hx
  simp only [prodPairOutDist, List.mem_flatMap, List.mem_map] at hx
  rcases hx with ⟨o1, _, o2, _, rfl⟩
  exact Rat.cast_nonneg.mpr (hK o1 o2)

theorem expect_prodPairOutDist (v₁ v₂ : Site) (dir : Bool) (typ : SlotType)
    (K : Mark0 → Mark0 → Mark0 → Mark0 → ℚ) (r₁ r₂ : Mark0)
    (g : Finset Site × List QEntry × List QMark → ℝ) :
    expect (prodPairOutDist v₁ v₂ dir typ K r₁ r₂) g =
      ∑ out₁ : Mark0, ∑ out₂ : Mark0,
        (K r₁ r₂ out₁ out₂ : ℝ) * g (prodPairOutEntry v₁ v₂ dir typ out₁ out₂) := by
  unfold prodPairOutDist expect
  rw [list_sum_flatMap, list_sum_allMark0]
  refine Finset.sum_congr rfl fun o1 _ ↦ ?_
  rw [List.map_map, list_sum_allMark0]; rfl

theorem expect_prodPairOutDist_one (v₁ v₂ : Site) (dir : Bool) (typ : SlotType)
    (K : Mark0 → Mark0 → Mark0 → Mark0 → ℚ) (r₁ r₂ : Mark0)
    (hrow : ∑ o1 : Mark0, ∑ o2 : Mark0, K r₁ r₂ o1 o2 = 1) :
    expect (prodPairOutDist v₁ v₂ dir typ K r₁ r₂) (fun _ ↦ 1) = 1 := by
  rw [expect_prodPairOutDist]
  simp only [mul_one, ← Rat.cast_sum, hrow, Rat.cast_one]

/-! #### Single-parent (`F` / `L`) coupled and public batch steps -/

def stepMaj (typ : SlotType) (dir : Bool) (m : Mark) :
    List Site → Dist (Finset LayerSite × Finset Site × List QEntry × List QMark)
  | [] => [((∅, ∅, [], []), 1)]
  | [y₁] =>
    bindDist (exposeCol y₁) fun p₁ ↦
      mapDist (fun x ↦ (p₁.1, x))
        (singleOutDist y₁ dir .F (maj1Kernel typ) (colMark dir (favorableMaj m) p₁.2.1 p₁.2.2))
  | [y₁, y₂] =>
    bindDist (exposeCol y₁) fun p₁ ↦
      bindDist (exposeCol y₂) fun p₂ ↦
        mapDist (fun x ↦ (p₁.1 ∪ p₂.1, x))
          (fMaj2OutDist y₁ y₂ dir
            (colMark dir (favorableMaj m) p₁.2.1 p₁.2.2)
            (colMark dir (favorableMaj m) p₂.2.1 p₂.2.2))
  | _ => [((∅, ∅, [], []), 1)]

def stepMin (dir : Bool) (m : Mark) :
    List Site → Dist (Finset LayerSite × Finset Site × List QEntry × List QMark)
  | [] => [((∅, ∅, [], []), 1)]
  | [ym] =>
    bindDist (exposeCol ym) fun pm ↦
      mapDist (fun x ↦ (pm.1, x))
        (singleOutDist ym (!dir) .L (minKernel m.isW)
          (colMark (!dir) (favorableMin m) pm.2.1 pm.2.2))
  | _ => [((∅, ∅, [], []), 1)]

def stepBatch (typ : SlotType) (dir : Bool) (m : Mark) (majs mins : List Site) :
    Dist (Finset LayerSite × Finset Site × List QEntry × List QMark) :=
  bindDist (stepMaj typ dir m majs) fun p₁ ↦
    mapDist (fun p₂ ↦ (p₁.1 ∪ p₂.1, p₁.2.1 ∪ p₂.2.1, p₁.2.2.1 ++ p₂.2.2.1, p₁.2.2.2 ++ p₂.2.2.2))
      (stepMin dir m mins)

theorem distNonneg_stepMaj (typ : SlotType) (dir : Bool) (m : Mark) (majs : List Site) :
    DistNonneg (stepMaj typ dir m majs) := by
  cases majs with
  | nil => intro x hx; simp [stepMaj] at hx; subst hx; exact zero_le_one
  | cons y1 t1 =>
    cases t1 with
    | nil =>
      unfold stepMaj
      exact distNonneg_bindDist (distNonneg_exposeCol y1) fun _ ↦
        distNonneg_mapDist _ (distNonneg_singleOutDist _ _ _ _ _ (maj1Kernel_nonneg typ _))
    | cons y2 t2 =>
      cases t2 with
      | nil =>
        unfold stepMaj
        exact distNonneg_bindDist (distNonneg_exposeCol y1) fun _ ↦
          distNonneg_bindDist (distNonneg_exposeCol y2) fun _ ↦
            distNonneg_mapDist _ (distNonneg_fMaj2OutDist y1 y2 dir _ _)
      | cons _ _ => intro x hx; simp [stepMaj] at hx; subst hx; exact zero_le_one

theorem distNonneg_stepMin (dir : Bool) (m : Mark) (mins : List Site) :
    DistNonneg (stepMin dir m mins) := by
  cases mins with
  | nil => intro x hx; simp [stepMin] at hx; subst hx; exact zero_le_one
  | cons ym t1 =>
    cases t1 with
    | nil =>
      unfold stepMin
      exact distNonneg_bindDist (distNonneg_exposeCol ym) fun _ ↦
        distNonneg_mapDist _ (distNonneg_singleOutDist _ _ _ _ _ (minKernel_nonneg m.isW _))
    | cons _ _ => intro x hx; simp [stepMin] at hx; subst hx; exact zero_le_one

theorem distNonneg_stepBatch (typ : SlotType) (dir : Bool) (m : Mark) (majs mins : List Site) :
    DistNonneg (stepBatch typ dir m majs mins) :=
  distNonneg_bindDist (distNonneg_stepMaj typ dir m majs) fun _ ↦
    distNonneg_mapDist _ (distNonneg_stepMin dir m mins)

def pubStepMaj (dir : Bool) : List Site → Dist (Finset Site × List QEntry)
  | [] => [((∅, []), 1)]
  | [y₁] =>
    [ ((∅, []), (p₀Rat : ℝ)),
      (({y₁}, [.single y₁ dir .F]), (q₀Rat : ℝ)) ]
  | [y₁, y₂] =>
    [ ((∅, []), ((p₀Rat ^ 2 : ℚ) : ℝ)),
      (({y₁}, [.single y₁ dir .F]), ((p₀Rat * q₀Rat : ℚ) : ℝ)),
      (({y₂}, [.single y₂ dir .F]), ((p₀Rat * q₀Rat : ℚ) : ℝ)),
      (({y₁, y₂}, [.pair y₁ y₂ dir]), ((q₀Rat ^ 2 : ℚ) : ℝ)) ]
  | _ => [((∅, []), 1)]

def pubStepMin (dir : Bool) : List Site → Dist (Finset Site × List QEntry)
  | [] => [((∅, []), 1)]
  | [ym] =>
    [ ((∅, []), (p₀Rat : ℝ)),
      (({ym}, [.single ym (!dir) .L]), (q₀Rat : ℝ)) ]
  | _ => [((∅, []), 1)]

def pubStepBatch (dir : Bool) (majs mins : List Site) : Dist (Finset Site × List QEntry) :=
  bindDist (pubStepMaj dir majs) fun p₁ ↦
    mapDist (fun p₂ ↦ (p₁.1 ∪ p₂.1, p₁.2 ++ p₂.2)) (pubStepMin dir mins)

/-! #### Pushforward identity for single-parent (`F` / `L`) batch steps -/

private theorem expect_targetLaw_single (y : Site) (dir : Bool) (typ : SlotType)
    (f : Finset Site → List QEntry → List QMark → ℝ) :
    (targetLaw typ .zero : ℝ) * f ∅ [] [] +
    (targetLaw typ .W : ℝ) * f {y} [.single y dir typ] [.single .W] +
    (targetLaw typ .S : ℝ) * f {y} [.single y dir typ] [.single .S] +
    (targetLaw typ .C : ℝ) * f {y} [.single y dir typ] [.single .C] =
    (p₀Rat : ℝ) * f ∅ [] [] +
    (q₀Rat : ℝ) * expect (marksDist [.single y dir typ]) (fun ms ↦ f {y} [.single y dir typ] ms) := by
  simp only [targetLaw, marksDist, entryMarkDist, expect_bindDist, expect_mapDist, markDist,
    expect_cons, expect_nil, add_zero, one_mul]
  push_cast; ring

private theorem expect_fMaj2Target_eq (y₁ y₂ : Site) (dir : Bool)
    (f : Finset Site → List QEntry → List QMark → ℝ) :
    (∑ out₁ : Mark0, ∑ out₂ : Mark0,
      (fMaj2Target out₁ out₂ : ℝ) *
        f (fMaj2OutEntry y₁ y₂ dir out₁ out₂).1
          (fMaj2OutEntry y₁ y₂ dir out₁ out₂).2.1
          (fMaj2OutEntry y₁ y₂ dir out₁ out₂).2.2) =
    expect (pubStepMaj dir [y₁, y₂]) fun p ↦
      expect (marksDist p.2) fun ms ↦ f p.1 p.2 ms := by
  have h4 : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
  simp only [h4, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    reduceCtorEq, or_self, not_false_eq_true]
  simp only [fMaj2Target, targetLaw, Mark0.toOption, fMaj2OutEntry, pubStepMaj, marksDist,
    entryMarkDist, expect_bindDist, expect_mapDist, markDist, pairMarkDist, allMark,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
    List.nil_append, List.cons_append, expect_cons, expect_nil, add_zero, one_mul]
  push_cast; ring

private theorem stepMaj_one_eval (typ : SlotType) (dir : Bool) (m : Mark) (y₁ : Site)
    (g : Finset Site → List QEntry → List QMark → ℝ) :
    expect (stepMaj typ dir m [y₁]) (fun p₁ ↦ g p₁.2.1 p₁.2.2.1 p₁.2.2.2) =
    ∑ outMaj : Mark0,
      (∑ b0 : Bool, ∑ b1 : Bool,
        (colProb b0 b1 : ℝ) *
          (maj1Kernel typ (colMark dir (favorableMaj m) b0 b1) outMaj : ℝ)) *
      (match outMaj.toOption with
       | none => g ∅ [] []
       | some m₁ => g {y₁} [.single y₁ dir .F] [.single m₁]) := by
  simp only [stepMaj, expect_bindDist, expect_exposeCol, expect_mapDist, expect_singleOutDist]
  have h4 : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
  rw [h4]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    reduceCtorEq, or_self, not_false_eq_true, Mark0.toOption, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, mul_assoc, add_assoc]

private theorem stepMin_one_eval (dir : Bool) (m : Mark) (ym : Site)
    (g : Finset Site → List QEntry → List QMark → ℝ) :
    expect (stepMin dir m [ym]) (fun p₂ ↦ g p₂.2.1 p₂.2.2.1 p₂.2.2.2) =
    ∑ outMin : Mark0,
      (∑ c0 : Bool, ∑ c1 : Bool,
        (colProb c0 c1 : ℝ) *
          (minKernel m.isW (colMark (!dir) (favorableMin m) c0 c1) outMin : ℝ)) *
      (match outMin.toOption with
       | none => g ∅ [] []
       | some mm => g {ym} [.single ym (!dir) .L] [.single mm]) := by
  simp only [stepMin, expect_bindDist, expect_exposeCol, expect_mapDist, expect_singleOutDist]
  have h4 : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
  rw [h4]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    reduceCtorEq, or_self, not_false_eq_true, Mark0.toOption, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, mul_assoc, add_assoc]

private theorem stepMaj_two_eval (dir : Bool) (m : Mark) (y₁ y₂ : Site)
    (g : Finset Site → List QEntry → List QMark → ℝ) :
    expect (stepMaj .F dir m [y₁, y₂]) (fun p₁ ↦ g p₁.2.1 p₁.2.2.1 p₁.2.2.2) =
    ∑ out₁ : Mark0, ∑ out₂ : Mark0,
      (∑ b0 : Bool, ∑ b1 : Bool, ∑ c0 : Bool, ∑ c1 : Bool,
        (colProb b0 b1 : ℝ) * (colProb c0 c1 : ℝ) *
          (fMaj2Kernel (colMark dir (favorableMaj m) b0 b1)
            (colMark dir (favorableMaj m) c0 c1) out₁ out₂ : ℝ)) *
      g (fMaj2OutEntry y₁ y₂ dir out₁ out₂).1
        (fMaj2OutEntry y₁ y₂ dir out₁ out₂).2.1
        (fMaj2OutEntry y₁ y₂ dir out₁ out₂).2.2 := by
  simp only [stepMaj, expect_bindDist, expect_exposeCol, expect_mapDist, expect_fMaj2OutDist]
  simp only [Fintype.sum_bool, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun out₁ _ ↦ Finset.sum_congr rfl fun out₂ _ ↦ ?_
  ring

theorem expect_stepBatch_pushforward {typ : SlotType} {dir : Bool} {majs mins : List Site}
    (hmaj : majs.length ≤ 2) (hL : typ = .L → majs.length ≤ 1) (hmin : mins.length ≤ 1)
    (f : Finset Site → List QEntry → List QMark → ℝ) :
    expect (markDist typ) (fun m ↦
      expect (stepBatch typ dir m majs mins) (fun p ↦ f p.2.1 p.2.2.1 p.2.2.2)) =
    expect (pubStepBatch dir majs mins) (fun p ↦
      expect (marksDist p.2) (fun ms ↦ f p.1 p.2 ms)) := by
  have hbatch : ∀ m,
      expect (stepBatch typ dir m majs mins) (fun p ↦ f p.2.1 p.2.2.1 p.2.2.2) =
      expect (stepMaj typ dir m majs) fun p₁ ↦
        expect (stepMin dir m mins) fun p₂ ↦
          f (p₁.2.1 ∪ p₂.2.1) (p₁.2.2.1 ++ p₂.2.2.1) (p₁.2.2.2 ++ p₂.2.2.2) := by
    intro m; simp only [stepBatch, expect_bindDist, expect_mapDist]
  have hpub :
      expect (pubStepBatch dir majs mins) (fun p ↦ expect (marksDist p.2) (fun ms ↦ f p.1 p.2 ms)) =
      expect (pubStepMaj dir majs) fun p₁ ↦
        expect (pubStepMin dir mins) fun p₂ ↦
          expect (marksDist p₁.2) fun ms₁ ↦
            expect (marksDist p₂.2) fun ms₂ ↦
              f (p₁.1 ∪ p₂.1) (p₁.2 ++ p₂.2) (ms₁ ++ ms₂) := by
    simp only [pubStepBatch, expect_bindDist, expect_mapDist, expect_marksDist_append]
  simp_rw [hbatch]; rw [hpub]
  match majs, mins with
  | [], [] =>
    simp only [stepMaj, stepMin, pubStepMaj, pubStepMin, expect_cons, expect_nil, add_zero, one_mul,
      Finset.empty_union, List.nil_append, marksDist]
    rw [expect_const, expect_markDist_one, one_mul]
  | [], [ym] =>
    simp only [stepMaj, pubStepMaj, expect_cons, expect_nil, add_zero, one_mul,
      Finset.empty_union, List.nil_append, marksDist]
    simp_rw [stepMin_one_eval, expect_markDist, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum :
        (∑ outMin : Mark0, ∑ m : Mark,
          (typeLaw typ m : ℝ) *
            ((∑ c0 : Bool, ∑ c1 : Bool,
              (colProb c0 c1 : ℝ) *
                (minKernel m.isW (colMark (!dir) (favorableMin m) c0 c1) outMin : ℝ)) *
              match outMin.toOption with
              | none => f ∅ [] []
              | some mm => f {ym} [.single ym (!dir) .L] [.single mm])) =
        ∑ outMin : Mark0, (targetLaw .L outMin : ℝ) *
          match outMin.toOption with
          | none => f ∅ [] []
          | some mm => f {ym} [.single ym (!dir) .L] [.single mm] := by
      refine Finset.sum_congr rfl fun outMin _ ↦ ?_
      have hpush := congrArg (Rat.cast (K := ℝ)) (min1_pushforward typ dir outMin)
      push_cast at hpush; rw [← hpush, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; ring
    rw [hsum]
    have h4 : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
    rw [h4]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      reduceCtorEq, or_self, not_false_eq_true, Mark0.toOption, ← add_assoc]
    simpa [pubStepMin, expect_cons, expect_nil, add_zero, one_mul, marksDist] using
      expect_targetLaw_single ym (!dir) .L f
  | [y₁], [] =>
    simp only [stepMin, pubStepMin, expect_cons, expect_nil, add_zero, one_mul,
      Finset.union_empty, List.append_nil, marksDist]
    simp_rw [stepMaj_one_eval, expect_markDist, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum :
        (∑ outMaj : Mark0, ∑ m : Mark,
          (typeLaw typ m : ℝ) *
            ((∑ b0 : Bool, ∑ b1 : Bool,
              (colProb b0 b1 : ℝ) *
                (maj1Kernel typ (colMark dir (favorableMaj m) b0 b1) outMaj : ℝ)) *
              match outMaj.toOption with
              | none => f ∅ [] []
              | some m₁ => f {y₁} [.single y₁ dir .F] [.single m₁])) =
        ∑ outMaj : Mark0, (targetLaw .F outMaj : ℝ) *
          match outMaj.toOption with
          | none => f ∅ [] []
          | some m₁ => f {y₁} [.single y₁ dir .F] [.single m₁] := by
      refine Finset.sum_congr rfl fun outMaj _ ↦ ?_
      have hpush := congrArg (Rat.cast (K := ℝ)) (maj1_pushforward typ dir outMaj)
      push_cast at hpush; rw [← hpush, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; ring
    rw [hsum]
    have h4 : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
    rw [h4]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      reduceCtorEq, or_self, not_false_eq_true, Mark0.toOption, ← add_assoc]
    simpa [pubStepMaj, expect_cons, expect_nil, add_zero, one_mul, marksDist] using
      expect_targetLaw_single y₁ dir .F f
  | [y₁], [ym] =>
    rw [expect_markDist]
    have hstep_m : ∀ m : Mark,
        (expect (stepMaj typ dir m [y₁]) fun p₁ ↦
          expect (stepMin dir m [ym]) fun p₂ ↦
            f (p₁.2.1 ∪ p₂.2.1) (p₁.2.2.1 ++ p₂.2.2.1) (p₁.2.2.2 ++ p₂.2.2.2)) =
        ∑ outMaj : Mark0,
          (∑ b0 : Bool, ∑ b1 : Bool,
            (colProb b0 b1 : ℝ) *
              (maj1Kernel typ (colMark dir (favorableMaj m) b0 b1) outMaj : ℝ)) *
          (match outMaj.toOption with
           | none => expect (stepMin dir m [ym])
               fun p₂ ↦ f (∅ ∪ p₂.2.1) ([] ++ p₂.2.2.1) ([] ++ p₂.2.2.2)
           | some m₁ => expect (stepMin dir m [ym])
               fun p₂ ↦ f ({y₁} ∪ p₂.2.1) ([.single y₁ dir .F] ++ p₂.2.2.1) ([.single m₁] ++ p₂.2.2.2)) :=
      fun m ↦ stepMaj_one_eval typ dir m y₁ (fun S1 q1 m1 ↦
        expect (stepMin dir m [ym]) fun p₂ ↦ f (S1 ∪ p₂.2.1) (q1 ++ p₂.2.2.1) (m1 ++ p₂.2.2.2))
    simp_rw [hstep_m]
    have hinner : ∀ (m : Mark) (outMaj : Mark0),
        (match outMaj.toOption with
         | none => expect (stepMin dir m [ym])
             fun p₂ ↦ f (∅ ∪ p₂.2.1) ([] ++ p₂.2.2.1) ([] ++ p₂.2.2.2)
         | some m₁ => expect (stepMin dir m [ym])
             fun p₂ ↦ f ({y₁} ∪ p₂.2.1) ([.single y₁ dir .F] ++ p₂.2.2.1) ([.single m₁] ++ p₂.2.2.2)) =
        ∑ outMin : Mark0,
          (∑ c0 : Bool, ∑ c1 : Bool,
            (colProb c0 c1 : ℝ) *
              (minKernel m.isW (colMark (!dir) (favorableMin m) c0 c1) outMin : ℝ)) *
          (match outMaj.toOption, outMin.toOption with
           | none, none => f ∅ [] []
           | some m₁, none => f {y₁} [.single y₁ dir .F] [.single m₁]
           | none, some mm => f {ym} [.single ym (!dir) .L] [.single mm]
           | some m₁, some mm => f ({y₁} ∪ {ym}) [.single y₁ dir .F, .single ym (!dir) .L]
               [.single m₁, .single mm]) := by
      intro m outMaj
      cases outMaj with
      | zero =>
        simp only [Mark0.toOption, Finset.empty_union, List.nil_append]
        rw [stepMin_one_eval dir m ym f]
        refine Finset.sum_congr rfl fun outMin _ ↦ ?_
        cases outMin <;> simp [Mark0.toOption]
      | W =>
        simp only [Mark0.toOption]
        rw [stepMin_one_eval dir m ym (fun S q ms ↦ f ({y₁} ∪ S) ([QEntry.single y₁ dir .F] ++ q) ([QMark.single .W] ++ ms))]
        refine Finset.sum_congr rfl fun outMin _ ↦ ?_
        cases outMin <;> simp [Mark0.toOption]
      | S =>
        simp only [Mark0.toOption]
        rw [stepMin_one_eval dir m ym (fun S q ms ↦ f ({y₁} ∪ S) ([QEntry.single y₁ dir .F] ++ q) ([QMark.single .S] ++ ms))]
        refine Finset.sum_congr rfl fun outMin _ ↦ ?_
        cases outMin <;> simp [Mark0.toOption]
      | C =>
        simp only [Mark0.toOption]
        rw [stepMin_one_eval dir m ym (fun S q ms ↦ f ({y₁} ∪ S) ([QEntry.single y₁ dir .F] ++ q) ([QMark.single .C] ++ ms))]
        refine Finset.sum_congr rfl fun outMin _ ↦ ?_
        cases outMin <;> simp [Mark0.toOption]
    have hlhs :
        (∑ m : Mark, (typeLaw typ m : ℝ) *
          ∑ outMaj : Mark0,
            (∑ b0 : Bool, ∑ b1 : Bool,
              (colProb b0 b1 : ℝ) *
                (maj1Kernel typ (colMark dir (favorableMaj m) b0 b1) outMaj : ℝ)) *
            (match outMaj.toOption with
             | none => expect (stepMin dir m [ym])
                 fun p₂ ↦ f (∅ ∪ p₂.2.1) ([] ++ p₂.2.2.1) ([] ++ p₂.2.2.2)
             | some m₁ => expect (stepMin dir m [ym])
                 fun p₂ ↦ f ({y₁} ∪ p₂.2.1) ([.single y₁ dir .F] ++ p₂.2.2.1) ([.single m₁] ++ p₂.2.2.2))) =
        ∑ outMaj : Mark0, ∑ outMin : Mark0,
          (targetLaw .F outMaj : ℝ) * (targetLaw .L outMin : ℝ) *
            (match outMaj.toOption, outMin.toOption with
             | none, none => f ∅ [] []
             | some m₁, none => f {y₁} [.single y₁ dir .F] [.single m₁]
             | none, some mm => f {ym} [.single ym (!dir) .L] [.single mm]
             | some m₁, some mm => f ({y₁} ∪ {ym}) [.single y₁ dir .F, .single ym (!dir) .L]
                 [.single m₁, .single mm]) := by
      simp_rw [hinner, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun outMaj _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun outMin _ ↦ ?_
      have hpush := congrArg (Rat.cast (K := ℝ)) (maj1_min1_pushforward typ dir outMaj outMin)
      push_cast at hpush; rw [← hpush, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; ring
    rw [hlhs]
    have h4 : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
    simp only [h4, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      reduceCtorEq, or_self, not_false_eq_true, Mark0.toOption, targetLaw, pubStepMaj, pubStepMin,
      marksDist, entryMarkDist, expect_bindDist, expect_mapDist, markDist, expect_cons, expect_nil,
      Finset.empty_union, Finset.union_empty, List.nil_append, List.append_nil, add_zero, one_mul,
      List.cons_append]
    push_cast; ring
  | [y₁, y₂], [] =>
    have hF : typ = .F := by cases typ; rfl; exfalso; have := hL rfl; simp at this
    subst hF
    simp only [stepMin, pubStepMin, expect_cons, expect_nil, add_zero, one_mul,
      Finset.union_empty, List.append_nil, marksDist]
    simp_rw [stepMaj_two_eval, expect_markDist, Finset.mul_sum]
    rw [← expect_fMaj2Target_eq y₁ y₂ dir f]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun out₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun out₂ _ ↦ ?_
    have hpush := congrArg (Rat.cast (K := ℝ)) (maj2_pushforward dir out₁ out₂)
    push_cast at hpush; rw [← hpush, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; ring
  | [y₁, y₂], [ym] =>
    have hF : typ = .F := by cases typ; rfl; exfalso; have := hL rfl; simp at this
    subst hF
    rw [expect_markDist]
    have hstep_m : ∀ m : Mark,
        (expect (stepMaj .F dir m [y₁, y₂]) fun p₁ ↦
          expect (stepMin dir m [ym]) fun p₂ ↦
            f (p₁.2.1 ∪ p₂.2.1) (p₁.2.2.1 ++ p₂.2.2.1) (p₁.2.2.2 ++ p₂.2.2.2)) =
        ∑ out₁ : Mark0, ∑ out₂ : Mark0,
          (∑ b0 : Bool, ∑ b1 : Bool, ∑ c0 : Bool, ∑ c1 : Bool,
            (colProb b0 b1 : ℝ) * (colProb c0 c1 : ℝ) *
              (fMaj2Kernel (colMark dir (favorableMaj m) b0 b1)
                (colMark dir (favorableMaj m) c0 c1) out₁ out₂ : ℝ)) *
          expect (stepMin dir m [ym])
            (fun p₂ ↦ f ((fMaj2OutEntry y₁ y₂ dir out₁ out₂).1 ∪ p₂.2.1)
              ((fMaj2OutEntry y₁ y₂ dir out₁ out₂).2.1 ++ p₂.2.2.1)
              ((fMaj2OutEntry y₁ y₂ dir out₁ out₂).2.2 ++ p₂.2.2.2)) :=
      fun m ↦ stepMaj_two_eval dir m y₁ y₂ (fun S1 q1 m1 ↦
        expect (stepMin dir m [ym]) fun p₂ ↦ f (S1 ∪ p₂.2.1) (q1 ++ p₂.2.2.1) (m1 ++ p₂.2.2.2))
    simp_rw [hstep_m]
    have hinner : ∀ m out₁ out₂,
        expect (stepMin dir m [ym])
          (fun p₂ ↦ f ((fMaj2OutEntry y₁ y₂ dir out₁ out₂).1 ∪ p₂.2.1)
            ((fMaj2OutEntry y₁ y₂ dir out₁ out₂).2.1 ++ p₂.2.2.1)
            ((fMaj2OutEntry y₁ y₂ dir out₁ out₂).2.2 ++ p₂.2.2.2)) =
        ∑ outMin : Mark0,
          (∑ d0 : Bool, ∑ d1 : Bool,
            (colProb d0 d1 : ℝ) *
              (minKernel m.isW (colMark (!dir) (favorableMin m) d0 d1) outMin : ℝ)) *
          (match outMin.toOption with
           | none => f (fMaj2OutEntry y₁ y₂ dir out₁ out₂).1
               (fMaj2OutEntry y₁ y₂ dir out₁ out₂).2.1
               (fMaj2OutEntry y₁ y₂ dir out₁ out₂).2.2
           | some mm => f ((fMaj2OutEntry y₁ y₂ dir out₁ out₂).1 ∪ {ym})
               ((fMaj2OutEntry y₁ y₂ dir out₁ out₂).2.1 ++ [.single ym (!dir) .L])
               ((fMaj2OutEntry y₁ y₂ dir out₁ out₂).2.2 ++ [.single mm])) := by
      intro m out₁ out₂
      rw [stepMin_one_eval dir m ym (fun S2 q2 m2 ↦
        f ((fMaj2OutEntry y₁ y₂ dir out₁ out₂).1 ∪ S2)
          ((fMaj2OutEntry y₁ y₂ dir out₁ out₂).2.1 ++ q2)
          ((fMaj2OutEntry y₁ y₂ dir out₁ out₂).2.2 ++ m2))]
      refine Finset.sum_congr rfl fun outMin _ ↦ ?_
      cases outMin <;> simp [Mark0.toOption]
    simp_rw [hinner, Finset.mul_sum]
    trans (∑ out₁ : Mark0, ∑ out₂ : Mark0, ∑ outMin : Mark0,
      (fMaj2Target out₁ out₂ : ℝ) * (targetLaw .L outMin : ℝ) *
        (match outMin.toOption with
         | none => f (fMaj2OutEntry y₁ y₂ dir out₁ out₂).1
             (fMaj2OutEntry y₁ y₂ dir out₁ out₂).2.1
             (fMaj2OutEntry y₁ y₂ dir out₁ out₂).2.2
         | some mm => f ((fMaj2OutEntry y₁ y₂ dir out₁ out₂).1 ∪ {ym})
             ((fMaj2OutEntry y₁ y₂ dir out₁ out₂).2.1 ++ [.single ym (!dir) .L])
             ((fMaj2OutEntry y₁ y₂ dir out₁ out₂).2.2 ++ [.single mm])))
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun out₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun out₂ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun outMin _ ↦ ?_
      have hpush := congrArg (Rat.cast (K := ℝ)) (maj2_min1_pushforward dir out₁ out₂ outMin)
      push_cast at hpush; rw [← hpush, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; ring
    · have hmin_eq : ∀ S q ms,
          (∑ outMin : Mark0, (targetLaw .L outMin : ℝ) *
            match outMin.toOption with
            | none => f S q ms
            | some mm => f (S ∪ {ym}) (q ++ [.single ym (!dir) .L]) (ms ++ [.single mm])) =
          expect (pubStepMin dir [ym]) fun p₂ ↦
            expect (marksDist p₂.2) fun ms₂ ↦ f (S ∪ p₂.1) (q ++ p₂.2) (ms ++ ms₂) := by
        intro S q ms
        have h4 : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
        rw [h4]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          reduceCtorEq, or_self, not_false_eq_true, Mark0.toOption, targetLaw, pubStepMin,
          marksDist, entryMarkDist, expect_bindDist, expect_mapDist, markDist, expect_cons,
          expect_nil, Finset.union_empty, List.append_nil, add_zero, one_mul]
        push_cast; ring
      have hstep1 :
          (∑ out₁ : Mark0, ∑ out₂ : Mark0, ∑ outMin : Mark0,
            (fMaj2Target out₁ out₂ : ℝ) * (targetLaw .L outMin : ℝ) *
              match outMin.toOption with
              | none => f (fMaj2OutEntry y₁ y₂ dir out₁ out₂).1
                  (fMaj2OutEntry y₁ y₂ dir out₁ out₂).2.1
                  (fMaj2OutEntry y₁ y₂ dir out₁ out₂).2.2
              | some mm => f ((fMaj2OutEntry y₁ y₂ dir out₁ out₂).1 ∪ {ym})
                  ((fMaj2OutEntry y₁ y₂ dir out₁ out₂).2.1 ++ [.single ym (!dir) .L])
                  ((fMaj2OutEntry y₁ y₂ dir out₁ out₂).2.2 ++ [.single mm])) =
          ∑ out₁ : Mark0, ∑ out₂ : Mark0,
            (fMaj2Target out₁ out₂ : ℝ) *
              expect (pubStepMin dir [ym]) fun p₂ ↦
                expect (marksDist p₂.2) fun ms₂ ↦
                  f ((fMaj2OutEntry y₁ y₂ dir out₁ out₂).1 ∪ p₂.1)
                    ((fMaj2OutEntry y₁ y₂ dir out₁ out₂).2.1 ++ p₂.2)
                    ((fMaj2OutEntry y₁ y₂ dir out₁ out₂).2.2 ++ ms₂) := by
        refine Finset.sum_congr rfl fun out₁ _ ↦ Finset.sum_congr rfl fun out₂ _ ↦ ?_
        rw [← hmin_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun outMin _ ↦ ?_; ring
      rw [hstep1, expect_fMaj2Target_eq y₁ y₂ dir (fun S1 q1 ms1 ↦
        expect (pubStepMin dir [ym]) fun p₂ ↦
          expect (marksDist p₂.2) fun ms₂ ↦ f (S1 ∪ p₂.1) (q1 ++ p₂.2) (ms1 ++ ms₂))]
      congr 1; funext ⟨S1, q1⟩
      exact expect_swap (marksDist q1) (pubStepMin dir [ym]) _
  | _ :: _ :: _ :: _, _ => simp at hmaj
  | _, _ :: _ :: _ => simp at hmin

/-! #### Paired-parent (`P`) coupled and public batch steps -/

/-- Stage 1 output distribution for the shared child `u` of `Pair(s₁, s₂)`:
returns `(outU, S_u, q_u, m_u)` so Stage 2 can condition on `outU`. -/
def stage1OutDist (u : Site) (dir : Bool) (cat : PairCat) (r : Mark0) :
    Dist (Mark0 × Finset Site × List QEntry × List QMark) :=
  [ ((.zero, ∅, [], []), (stage1Kernel cat r .zero : ℝ)),
    ((.W, {u}, [.single u dir .F], [.single .W]), (stage1Kernel cat r .W : ℝ)),
    ((.S, {u}, [.single u dir .F], [.single .S]), (stage1Kernel cat r .S : ℝ)),
    ((.C, {u}, [.single u dir .F], [.single .C]), (stage1Kernel cat r .C : ℝ)) ]

theorem distNonneg_stage1OutDist (u : Site) (dir : Bool) (cat : PairCat) (r : Mark0) :
    DistNonneg (stage1OutDist u dir cat r) := by
  intro x hx
  simp only [stage1OutDist, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> exact Rat.cast_nonneg.mpr (stage1Kernel_nonneg cat r _)

theorem expect_stage1OutDist (u : Site) (dir : Bool) (cat : PairCat) (r : Mark0)
    (g : Mark0 × Finset Site × List QEntry × List QMark → ℝ) :
    expect (stage1OutDist u dir cat r) g =
      (stage1Kernel cat r .zero : ℝ) * g (.zero, ∅, [], []) +
      (stage1Kernel cat r .W : ℝ) * g (.W, {u}, [.single u dir .F], [.single .W]) +
      (stage1Kernel cat r .S : ℝ) * g (.S, {u}, [.single u dir .F], [.single .S]) +
      (stage1Kernel cat r .C : ℝ) * g (.C, {u}, [.single u dir .F], [.single .C]) := by
  simp [stage1OutDist, expect, add_assoc]

theorem expect_stage1OutDist_one (u : Site) (dir : Bool) (cat : PairCat) (r : Mark0) :
    expect (stage1OutDist u dir cat r) (fun _ ↦ 1) = 1 := by
  rw [expect_stage1OutDist]
  have hrow := stage1Kernel_row_sum cat r
  have h : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
  rw [h] at hrow
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    reduceCtorEq, or_self, not_false_eq_true] at hrow
  have h' : ((stage1Kernel cat r .zero + (stage1Kernel cat r .W +
      (stage1Kernel cat r .S + stage1Kernel cat r .C)) : ℚ) : ℝ) = 1 := by exact_mod_cast hrow
  push_cast at h'; linarith

/-- Coupled Stage 2 step on `(optV₁, optV₂)` given favorabilities `(fav₁, fav₂)` and target type `typ`. -/
def stepPairRemMaj (dir : Bool) (fav₁ fav₂ : Bool) (typ : SlotType)
    (K1 : Mark0 → Mark0 → ℚ) (K2 : Mark0 → Mark0 → Mark0 → Mark0 → ℚ)
    (optV₁ optV₂ : Option Site) :
    Dist (Finset LayerSite × Finset Site × List QEntry × List QMark) :=
  match optV₁, optV₂ with
  | none, none => [((∅, ∅, [], []), 1)]
  | some v₁, none =>
    bindDist (exposeCol v₁) fun p₁ ↦
      mapDist (fun x ↦ (p₁.1, x))
        (singleOutDist v₁ dir typ K1 (colMark dir fav₁ p₁.2.1 p₁.2.2))
  | none, some v₂ =>
    bindDist (exposeCol v₂) fun p₂ ↦
      mapDist (fun x ↦ (p₂.1, x))
        (singleOutDist v₂ dir typ K1 (colMark dir fav₂ p₂.2.1 p₂.2.2))
  | some v₁, some v₂ =>
    bindDist (exposeCol v₁) fun p₁ ↦
      bindDist (exposeCol v₂) fun p₂ ↦
        mapDist (fun x ↦ (p₁.1 ∪ p₂.1, x))
          (prodPairOutDist v₁ v₂ dir typ K2
            (colMark dir fav₁ p₁.2.1 p₁.2.2)
            (colMark dir fav₂ p₂.2.1 p₂.2.2))

/-- Coupled majority step for a `Pair` on `(optU, optV₁, optV₂)` depending only on `(b₁, b₂) = (m₁.isW, m₂.isW)`. -/
def stepPairMaj (dir : Bool) (b₁ b₂ : Bool) (optU optV₁ optV₂ : Option Site) :
    Dist (Finset LayerSite × Finset Site × List QEntry × List QMark) :=
  match optU with
  | none =>
    stepPairRemMaj dir (!b₁) (!b₂) .F pUncondMaj1Kernel pUncondMaj2Kernel optV₁ optV₂
  | some u =>
    bindDist (exposeCol u) fun pu ↦
      bindDist (stage1OutDist u dir (catOfBools b₁ b₂) (colMark dir (!b₁ || !b₂) pu.2.1 pu.2.2))
        fun s1 ↦
          mapDist (fun p2 ↦
            (pu.1 ∪ p2.1, s1.2.1 ∪ p2.2.1, s1.2.2.1 ++ p2.2.2.1, s1.2.2.2 ++ p2.2.2.2))
            (stepPairRemMaj dir (!b₁) (!b₂) (stage2Type s1.1)
              (pStage2Maj1Kernel s1.1) (pStage2Maj2Kernel s1.1) optV₁ optV₂)

/-- Coupled minority step for one optional minority child of a `Pair`. -/
def stepPairMinOpt (dir : Bool) (m : Mark) :
    Option Site → Dist (Finset LayerSite × Finset Site × List QEntry × List QMark)
  | none => [((∅, ∅, [], []), 1)]
  | some w =>
    bindDist (exposeCol w) fun pw ↦
      mapDist (fun x ↦ (pw.1, x))
        (singleOutDist w (!dir) .L (minKernel m.isW) (colMark (!dir) (favorableMin m) pw.2.1 pw.2.2))

/-- Full coupled batch step for a paired item `Pair(s₁, s₂, dir)`. -/
def stepPairBatch (dir : Bool) (m₁ m₂ : Mark) (optU optV₁ optV₂ optW₁ optW₂ : Option Site) :
    Dist (Finset LayerSite × Finset Site × List QEntry × List QMark) :=
  bindDist (stepPairMaj dir m₁.isW m₂.isW optU optV₁ optV₂) fun pM ↦
    bindDist (stepPairMinOpt dir m₁ optW₁) fun pW1 ↦
      mapDist (fun pW2 ↦
        (pM.1 ∪ (pW1.1 ∪ pW2.1),
         pM.2.1 ∪ (pW1.2.1 ∪ pW2.2.1),
         pM.2.2.1 ++ (pW1.2.2.1 ++ pW2.2.2.1),
         pM.2.2.2 ++ (pW1.2.2.2 ++ pW2.2.2.2)))
        (stepPairMinOpt dir m₂ optW₂)

theorem distNonneg_stepPairRemMaj (dir fav₁ fav₂ : Bool) (typ : SlotType)
    (K1 : Mark0 → Mark0 → ℚ) (K2 : Mark0 → Mark0 → Mark0 → Mark0 → ℚ)
    (hK1 : ∀ r o, 0 ≤ K1 r o) (hK2 : ∀ r₁ r₂ o₁ o₂, 0 ≤ K2 r₁ r₂ o₁ o₂)
    (optV₁ optV₂ : Option Site) :
    DistNonneg (stepPairRemMaj dir fav₁ fav₂ typ K1 K2 optV₁ optV₂) := by
  cases optV₁ <;> cases optV₂
  · intro x hx; simp [stepPairRemMaj] at hx; subst hx; exact zero_le_one
  · unfold stepPairRemMaj
    exact distNonneg_bindDist (distNonneg_exposeCol _) fun _ ↦
      distNonneg_mapDist _ (distNonneg_singleOutDist _ _ _ _ _ (hK1 _))
  · unfold stepPairRemMaj
    exact distNonneg_bindDist (distNonneg_exposeCol _) fun _ ↦
      distNonneg_mapDist _ (distNonneg_singleOutDist _ _ _ _ _ (hK1 _))
  · unfold stepPairRemMaj
    exact distNonneg_bindDist (distNonneg_exposeCol _) fun _ ↦
      distNonneg_bindDist (distNonneg_exposeCol _) fun _ ↦
        distNonneg_mapDist _ (distNonneg_prodPairOutDist _ _ _ _ _ _ _ (hK2 _ _))

theorem distNonneg_stepPairMaj (dir b₁ b₂ : Bool) (optU optV₁ optV₂ : Option Site) :
    DistNonneg (stepPairMaj dir b₁ b₂ optU optV₁ optV₂) := by
  cases optU with
  | none =>
    unfold stepPairMaj
    exact distNonneg_stepPairRemMaj _ _ _ _ _ _ pUncondMaj1Kernel_nonneg pUncondMaj2Kernel_nonneg _ _
  | some u =>
    unfold stepPairMaj
    exact distNonneg_bindDist (distNonneg_exposeCol u) fun _ ↦
      distNonneg_bindDist (distNonneg_stage1OutDist _ _ _ _) fun s1 ↦
        distNonneg_mapDist _ (distNonneg_stepPairRemMaj _ _ _ _ _ _
          (pStage2Maj1Kernel_nonneg s1.1) (pStage2Maj2Kernel_nonneg s1.1) _ _)

theorem distNonneg_stepPairMinOpt (dir : Bool) (m : Mark) (optW : Option Site) :
    DistNonneg (stepPairMinOpt dir m optW) := by
  cases optW with
  | none => intro x hx; simp [stepPairMinOpt] at hx; subst hx; exact zero_le_one
  | some w =>
    unfold stepPairMinOpt
    exact distNonneg_bindDist (distNonneg_exposeCol w) fun _ ↦
      distNonneg_mapDist _ (distNonneg_singleOutDist _ _ _ _ _ (minKernel_nonneg m.isW _))

theorem distNonneg_stepPairBatch (dir : Bool) (m₁ m₂ : Mark)
    (optU optV₁ optV₂ optW₁ optW₂ : Option Site) :
    DistNonneg (stepPairBatch dir m₁ m₂ optU optV₁ optV₂ optW₁ optW₂) :=
  distNonneg_bindDist (distNonneg_stepPairMaj dir m₁.isW m₂.isW optU optV₁ optV₂) fun _ ↦
    distNonneg_bindDist (distNonneg_stepPairMinOpt dir m₁ optW₁) fun _ ↦
      distNonneg_mapDist _ (distNonneg_stepPairMinOpt dir m₂ optW₂)

/-- Public single optional site exposure with given orientation and type. -/
def pubOptSite (dir : Bool) (typ : SlotType) : Option Site → Dist (Finset Site × List QEntry)
  | none => [((∅, []), 1)]
  | some y => [((∅, []), (p₀Rat : ℝ)), (({y}, [.single y dir typ]), (q₀Rat : ℝ))]

/-- Public majority step for a `Pair` on `(optU, optV₁, optV₂)`. -/
def pubStepPairMaj (dir : Bool) (optU optV₁ optV₂ : Option Site) :
    Dist (Finset Site × List QEntry) :=
  match optU with
  | none =>
    bindDist (pubOptSite dir .F optV₁) fun p₁ ↦
      mapDist (fun p₂ ↦ (p₁.1 ∪ p₂.1, p₁.2 ++ p₂.2)) (pubOptSite dir .F optV₂)
  | some u =>
    bindDist
      [((false, ∅, []), (p₀Rat : ℝ)), ((true, {u}, [.single u dir .F]), (q₀Rat : ℝ))]
      fun pu ↦
        let typ : SlotType := if pu.1 then .L else .F
        bindDist (pubOptSite dir typ optV₁) fun p₁ ↦
          mapDist (fun p₂ ↦ (pu.2.1 ∪ (p₁.1 ∪ p₂.1), pu.2.2 ++ (p₁.2 ++ p₂.2)))
            (pubOptSite dir typ optV₂)

/-- Full public batch step for a paired item `Pair(s₁, s₂, dir)`. -/
def pubStepPairBatch (dir : Bool) (optU optV₁ optV₂ optW₁ optW₂ : Option Site) :
    Dist (Finset Site × List QEntry) :=
  bindDist (pubStepPairMaj dir optU optV₁ optV₂) fun pM ↦
    bindDist (pubOptSite (!dir) .L optW₁) fun pW1 ↦
      mapDist (fun pW2 ↦ (pM.1 ∪ (pW1.1 ∪ pW2.1), pM.2 ++ (pW1.2 ++ pW2.2)))
        (pubOptSite (!dir) .L optW₂)

/-! #### Pushforward identity for paired-parent (`P`) batch steps -/

private theorem expect_pubOptSite_marks (dir : Bool) (typ : SlotType) (opt : Option Site)
    (f : Finset Site → List QEntry → List QMark → ℝ) :
    expect (pubOptSite dir typ opt) (fun p ↦ expect (marksDist p.2) (fun ms ↦ f p.1 p.2 ms)) =
    match opt with
    | none => f ∅ [] []
    | some y =>
      ∑ out : Mark0, (targetLaw typ out : ℝ) *
        match out.toOption with
        | none => f ∅ [] []
        | some m => f {y} [.single y dir typ] [.single m] := by
  cases opt with
  | none => simp [pubOptSite, marksDist, expect]
  | some y =>
    have h4 : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
    rw [h4]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      reduceCtorEq, or_self, not_false_eq_true, Mark0.toOption, ← add_assoc]
    simpa [pubOptSite, expect_cons, expect_nil, add_zero, one_mul, marksDist] using
      (expect_targetLaw_single y dir typ f).symm

private theorem stepPairMinOpt_eval (dir : Bool) (m : Mark) (optW : Option Site)
    (g : Finset Site → List QEntry → List QMark → ℝ) :
    expect (stepPairMinOpt dir m optW) (fun p ↦ g p.2.1 p.2.2.1 p.2.2.2) =
    match optW with
    | none => g ∅ [] []
    | some w =>
      ∑ outW : Mark0,
        (∑ c0 : Bool, ∑ c1 : Bool,
          (colProb c0 c1 : ℝ) *
            (minKernel m.isW (colMark (!dir) (favorableMin m) c0 c1) outW : ℝ)) *
        (match outW.toOption with
         | none => g ∅ [] []
         | some mw => g {w} [.single w (!dir) .L] [.single mw]) := by
  cases optW with
  | none => simp [stepPairMinOpt, expect]
  | some w =>
    simp only [stepPairMinOpt, expect_bindDist, expect_exposeCol, expect_mapDist, expect_singleOutDist]
    have h4 : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
    rw [h4]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      reduceCtorEq, or_self, not_false_eq_true, Mark0.toOption, mul_add, Finset.sum_add_distrib,
      Finset.sum_mul, mul_assoc, add_assoc]

private theorem stepPairMinOpt_avg_W (dir : Bool) (optW : Option Site)
    (g : Finset Site → List QEntry → List QMark → ℝ) :
    expect (stepPairMinOpt dir .W optW) (fun p ↦ g p.2.1 p.2.2.1 p.2.2.2) =
    expect (pubOptSite (!dir) .L optW) (fun p ↦ expect (marksDist p.2) (fun ms ↦ g p.1 p.2 ms)) := by
  rw [stepPairMinOpt_eval, expect_pubOptSite_marks]
  cases optW with
  | none => rfl
  | some w =>
    refine Finset.sum_congr rfl fun outW _ ↦ ?_
    simp only [Mark.isW]
    have hpush := congrArg (Rat.cast (K := ℝ)) (min_pushforward_W (!dir) outW)
    push_cast at hpush; rw [hpush]

private theorem stepPairMinOpt_avg_notW (dir : Bool) (optW : Option Site)
    (g : Finset Site → List QEntry → List QMark → ℝ) :
    ((1 - zPRat : ℚ) : ℝ) * expect (stepPairMinOpt dir .S optW) (fun p ↦ g p.2.1 p.2.2.1 p.2.2.2) +
    (zPRat : ℝ) * expect (stepPairMinOpt dir .C optW) (fun p ↦ g p.2.1 p.2.2.1 p.2.2.2) =
    expect (pubOptSite (!dir) .L optW) (fun p ↦ expect (marksDist p.2) (fun ms ↦ g p.1 p.2 ms)) := by
  rw [stepPairMinOpt_eval, stepPairMinOpt_eval, expect_pubOptSite_marks]
  cases optW with
  | none => push_cast; ring
  | some w =>
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Mark.isW]
    refine Finset.sum_congr rfl fun outW _ ↦ ?_
    have hpush := congrArg (Rat.cast (K := ℝ)) (min_pushforward_notW_zP (!dir) outW)
    push_cast at hpush
    calc
      _ = (((1 - (zPRat : ℝ)) *
            ∑ c0 : Bool, ∑ c1 : Bool,
              (colProb c0 c1 : ℝ) * (minKernel false (colMark (!dir) (favorableMin .S) c0 c1) outW : ℝ) +
          (zPRat : ℝ) *
            ∑ c0 : Bool, ∑ c1 : Bool,
              (colProb c0 c1 : ℝ) * (minKernel false (colMark (!dir) (favorableMin .C) c0 c1) outW : ℝ))) *
          (match outW.toOption with
           | none => g ∅ [] []
           | some mw => g {w} [.single w (!dir) .L] [.single mw]) := by push_cast; ring
      _ = (targetLaw .L outW : ℝ) *
          (match outW.toOption with
           | none => g ∅ [] []
           | some mw => g {w} [.single w (!dir) .L] [.single mw]) := by rw [hpush]

private theorem stepPairRemMaj_eval (dir fav₁ fav₂ : Bool) (typ : SlotType)
    (K1 : Mark0 → Mark0 → ℚ) (K2 : Mark0 → Mark0 → Mark0 → Mark0 → ℚ)
    (optV₁ optV₂ : Option Site) (g : Finset Site → List QEntry → List QMark → ℝ) :
    expect (stepPairRemMaj dir fav₁ fav₂ typ K1 K2 optV₁ optV₂) (fun p ↦ g p.2.1 p.2.2.1 p.2.2.2) =
    match optV₁, optV₂ with
    | none, none => g ∅ [] []
    | some v₁, none =>
      ∑ out₁ : Mark0,
        (∑ b0 : Bool, ∑ b1 : Bool, (colProb b0 b1 : ℝ) * (K1 (colMark dir fav₁ b0 b1) out₁ : ℝ)) *
        (match out₁.toOption with
         | none => g ∅ [] []
         | some m₁ => g {v₁} [.single v₁ dir typ] [.single m₁])
    | none, some v₂ =>
      ∑ out₂ : Mark0,
        (∑ b0 : Bool, ∑ b1 : Bool, (colProb b0 b1 : ℝ) * (K1 (colMark dir fav₂ b0 b1) out₂ : ℝ)) *
        (match out₂.toOption with
         | none => g ∅ [] []
         | some m₂ => g {v₂} [.single v₂ dir typ] [.single m₂])
    | some v₁, some v₂ =>
      ∑ out₁ : Mark0, ∑ out₂ : Mark0,
        (∑ a0 : Bool, ∑ a1 : Bool, ∑ c0 : Bool, ∑ c1 : Bool,
          (colProb a0 a1 : ℝ) * (colProb c0 c1 : ℝ) *
            (K2 (colMark dir fav₁ a0 a1) (colMark dir fav₂ c0 c1) out₁ out₂ : ℝ)) *
        g (prodPairOutEntry v₁ v₂ dir typ out₁ out₂).1
          (prodPairOutEntry v₁ v₂ dir typ out₁ out₂).2.1
          (prodPairOutEntry v₁ v₂ dir typ out₁ out₂).2.2 := by
  cases optV₁ <;> cases optV₂
  · simp [stepPairRemMaj, expect]
  · simp only [stepPairRemMaj, expect_bindDist, expect_exposeCol, expect_mapDist, expect_singleOutDist]
    have h4 : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
    rw [h4]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      reduceCtorEq, or_self, not_false_eq_true, Mark0.toOption, mul_add, Finset.sum_add_distrib,
      Finset.sum_mul, mul_assoc, add_assoc]
  · simp only [stepPairRemMaj, expect_bindDist, expect_exposeCol, expect_mapDist, expect_singleOutDist]
    have h4 : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
    rw [h4]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      reduceCtorEq, or_self, not_false_eq_true, Mark0.toOption, mul_add, Finset.sum_add_distrib,
      Finset.sum_mul, mul_assoc, add_assoc]
  · simp only [stepPairRemMaj, expect_bindDist, expect_exposeCol, expect_mapDist, expect_prodPairOutDist]
    simp only [Fintype.sum_bool, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun o1 _ ↦ Finset.sum_congr rfl fun o2 _ ↦ ?_; ring

private theorem expect_prodTarget_eq (v₁ v₂ : Site) (dir : Bool) (typ : SlotType)
    (g : Finset Site → List QEntry → List QMark → ℝ) :
    (∑ out₁ : Mark0, ∑ out₂ : Mark0,
      (prodTarget typ out₁ out₂ : ℝ) *
        g (prodPairOutEntry v₁ v₂ dir typ out₁ out₂).1
          (prodPairOutEntry v₁ v₂ dir typ out₁ out₂).2.1
          (prodPairOutEntry v₁ v₂ dir typ out₁ out₂).2.2) =
    expect (pubOptSite dir typ (some v₁)) fun p₁ ↦
      expect (pubOptSite dir typ (some v₂)) fun p₂ ↦
        expect (marksDist p₁.2) fun ms₁ ↦
          expect (marksDist p₂.2) fun ms₂ ↦
            g (p₁.1 ∪ p₂.1) (p₁.2 ++ p₂.2) (ms₁ ++ ms₂) := by
  have h4 : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
  have hpair : ({v₁} : Finset Site) ∪ {v₂} = {v₁, v₂} := by ext z; simp
  simp only [h4, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    reduceCtorEq, or_self, not_false_eq_true]
  simp only [prodTarget, targetLaw, Mark0.toOption, prodPairOutEntry, pubOptSite, marksDist,
    entryMarkDist, expect_bindDist, expect_mapDist, markDist, expect_cons, expect_nil,
    Finset.empty_union, Finset.union_empty, List.nil_append, List.append_nil, List.cons_append,
    hpair, add_zero, one_mul]
  push_cast; ring

private theorem sum_bool_bool_comm {α : Type*} [Fintype α] (f : Bool → Bool → α → ℝ) :
    (∑ b₁ : Bool, ∑ b₂ : Bool, ∑ x : α, f b₁ b₂ x) =
    ∑ x : α, ∑ b₁ : Bool, ∑ b₂ : Bool, f b₁ b₂ x := by
  calc
    (∑ b₁ : Bool, ∑ b₂ : Bool, ∑ x : α, f b₁ b₂ x)
        = ∑ b₁ : Bool, ∑ x : α, ∑ b₂ : Bool, f b₁ b₂ x :=
          Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_comm
    _ = ∑ x : α, ∑ b₁ : Bool, ∑ b₂ : Bool, f b₁ b₂ x := Finset.sum_comm

private theorem expect_stepPairMaj_pushforward (dir : Bool) (optU optV₁ optV₂ : Option Site)
    (g : Finset Site → List QEntry → List QMark → ℝ) :
    (∑ b₁ : Bool, ∑ b₂ : Bool, (catWeight b₁ b₂ : ℝ) *
      expect (stepPairMaj dir b₁ b₂ optU optV₁ optV₂) (fun p ↦ g p.2.1 p.2.2.1 p.2.2.2)) =
    expect (pubStepPairMaj dir optU optV₁ optV₂) (fun p ↦
      expect (marksDist p.2) (fun ms ↦ g p.1 p.2 ms)) := by
  cases optU with
  | none =>
    simp only [stepPairMaj, pubStepPairMaj, expect_bindDist, expect_mapDist, expect_marksDist_append]
    simp_rw [stepPairRemMaj_eval]
    cases optV₁ <;> cases optV₂
    · simp only [pubOptSite, expect_cons, expect_nil, add_zero, one_mul, Finset.empty_union,
        List.nil_append, marksDist]
      have hsum := congrArg (Rat.cast (K := ℝ)) sum_catWeight
      push_cast at hsum
      calc
        _ = (∑ b₁ : Bool, ∑ b₂ : Bool, (catWeight b₁ b₂ : ℝ)) * g ∅ [] [] := by
          simp only [Fintype.sum_bool]; ring
        _ = g ∅ [] [] := by rw [hsum, one_mul]
    · rename_i v₂
      simp only [pubOptSite, expect_cons, expect_nil, add_zero, one_mul, Finset.empty_union,
        List.nil_append, marksDist]
      simp_rw [Finset.mul_sum]
      rw [sum_bool_bool_comm]
      have hsum :
          (∑ out₂ : Mark0, ∑ b₁ : Bool, ∑ b₂ : Bool,
            (catWeight b₁ b₂ : ℝ) *
              ((∑ b0 : Bool, ∑ b1 : Bool,
                (colProb b0 b1 : ℝ) * (pUncondMaj1Kernel (colMark dir (!b₂) b0 b1) out₂ : ℝ)) *
                match out₂.toOption with
                | none => g ∅ [] []
                | some m₂ => g {v₂} [.single v₂ dir .F] [.single m₂])) =
          ∑ out₂ : Mark0, (targetLaw .F out₂ : ℝ) *
            match out₂.toOption with
            | none => g ∅ [] []
            | some m₂ => g {v₂} [.single v₂ dir .F] [.single m₂] := by
        refine Finset.sum_congr rfl fun out₂ _ ↦ ?_
        have hpush := congrArg (Rat.cast (K := ℝ)) (pUncond_maj1_right_pushforward dir out₂)
        push_cast at hpush; rw [← hpush, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b₂ _ ↦ ?_; ring
      rw [hsum]
      have h4 : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
      rw [h4]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        reduceCtorEq, or_self, not_false_eq_true, Mark0.toOption, ← add_assoc]
      exact expect_targetLaw_single v₂ dir .F g
    · rename_i v₁
      simp only [pubOptSite, expect_cons, expect_nil, add_zero, one_mul, Finset.union_empty,
        List.append_nil, marksDist]
      simp_rw [Finset.mul_sum]
      rw [sum_bool_bool_comm]
      have hsum :
          (∑ out₁ : Mark0, ∑ b₁ : Bool, ∑ b₂ : Bool,
            (catWeight b₁ b₂ : ℝ) *
              ((∑ b0 : Bool, ∑ b1 : Bool,
                (colProb b0 b1 : ℝ) * (pUncondMaj1Kernel (colMark dir (!b₁) b0 b1) out₁ : ℝ)) *
                match out₁.toOption with
                | none => g ∅ [] []
                | some m₁ => g {v₁} [.single v₁ dir .F] [.single m₁])) =
          ∑ out₁ : Mark0, (targetLaw .F out₁ : ℝ) *
            match out₁.toOption with
            | none => g ∅ [] []
            | some m₁ => g {v₁} [.single v₁ dir .F] [.single m₁] := by
        refine Finset.sum_congr rfl fun out₁ _ ↦ ?_
        have hpush := congrArg (Rat.cast (K := ℝ)) (pUncond_maj1_left_pushforward dir out₁)
        push_cast at hpush; rw [← hpush]
        simp only [Fintype.sum_bool]; ring
      rw [hsum]
      have h4 : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
      rw [h4]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        reduceCtorEq, or_self, not_false_eq_true, Mark0.toOption, ← add_assoc]
      exact expect_targetLaw_single v₁ dir .F g
    · rename_i v₁ v₂
      rw [← expect_prodTarget_eq v₁ v₂ dir .F g]
      simp_rw [Finset.mul_sum]
      rw [sum_bool_bool_comm]
      refine Finset.sum_congr rfl fun out₁ _ ↦ ?_
      rw [sum_bool_bool_comm]
      refine Finset.sum_congr rfl fun out₂ _ ↦ ?_
      have hpush := congrArg (Rat.cast (K := ℝ)) (pUncond_maj2_pushforward dir out₁ out₂)
      push_cast at hpush; rw [← hpush, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b₂ _ ↦ ?_; ring
  | some u =>
    have hstage1 : ∀ b₁ b₂ : Bool,
        expect (stepPairMaj dir b₁ b₂ (some u) optV₁ optV₂) (fun p ↦ g p.2.1 p.2.2.1 p.2.2.2) =
        ∑ outU : Mark0,
          (∑ u0 : Bool, ∑ u1 : Bool,
            (colProb u0 u1 : ℝ) *
              (stage1Kernel (catOfBools b₁ b₂) (colMark dir (!b₁ || !b₂) u0 u1) outU : ℝ)) *
          expect (stepPairRemMaj dir (!b₁) (!b₂) (stage2Type outU)
            (pStage2Maj1Kernel outU) (pStage2Maj2Kernel outU) optV₁ optV₂)
            (fun p2 ↦ match outU.toOption with
              | none => g p2.2.1 p2.2.2.1 p2.2.2.2
              | some mu => g ({u} ∪ p2.2.1) (.single u dir .F :: p2.2.2.1) (.single mu :: p2.2.2.2)) := by
      intro b₁ b₂
      simp only [stepPairMaj, expect_bindDist, expect_exposeCol, expect_stage1OutDist, expect_mapDist]
      have h4 : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
      rw [h4]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        reduceCtorEq, or_self, not_false_eq_true, Mark0.toOption, Finset.empty_union, List.nil_append,
        List.cons_append, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc, add_assoc]
    simp_rw [hstage1]
    have hadd_exp : ∀ {α} (d : Dist α) (a b : α → ℝ),
        expect d (fun x ↦ a x + b x) = expect d a + expect d b := by
      intro α d a b; induction d with
      | nil => simp [expect]
      | cons x xs ih => simp only [expect_cons, ih]; ring
    have hlin : ∀ (fW fS fC : Finset Site × List QEntry → Finset Site × List QEntry → ℝ),
        expect (pubOptSite dir .L optV₁) (fun p₁ ↦
          expect (pubOptSite dir .L optV₂) fun p₂ ↦
            (typeLaw .F .W : ℝ) * fW p₁ p₂ +
            ((typeLaw .F .S : ℝ) * fS p₁ p₂ +
             (typeLaw .F .C : ℝ) * fC p₁ p₂)) =
        (typeLaw .F .W : ℝ) * (expect (pubOptSite dir .L optV₁) fun p₁ ↦ expect (pubOptSite dir .L optV₂) fun p₂ ↦ fW p₁ p₂) +
        (typeLaw .F .S : ℝ) * (expect (pubOptSite dir .L optV₁) fun p₁ ↦ expect (pubOptSite dir .L optV₂) fun p₂ ↦ fS p₁ p₂) +
        (typeLaw .F .C : ℝ) * (expect (pubOptSite dir .L optV₁) fun p₁ ↦ expect (pubOptSite dir .L optV₂) fun p₂ ↦ fC p₁ p₂) := by
      intro fW fS fC
      have hinner : ∀ p₁,
          expect (pubOptSite dir .L optV₂) (fun p₂ ↦
            (typeLaw .F .W : ℝ) * fW p₁ p₂ +
            ((typeLaw .F .S : ℝ) * fS p₁ p₂ +
             (typeLaw .F .C : ℝ) * fC p₁ p₂)) =
          (typeLaw .F .W : ℝ) * expect (pubOptSite dir .L optV₂) (fun p₂ ↦ fW p₁ p₂) +
          ((typeLaw .F .S : ℝ) * expect (pubOptSite dir .L optV₂) (fun p₂ ↦ fS p₁ p₂) +
           (typeLaw .F .C : ℝ) * expect (pubOptSite dir .L optV₂) (fun p₂ ↦ fC p₁ p₂)) := by
        intro p₁
        rw [hadd_exp, hadd_exp, expect_const_mul, expect_const_mul, expect_const_mul]
      simp_rw [hinner]
      rw [hadd_exp, hadd_exp, expect_const_mul, expect_const_mul, expect_const_mul]
      ring
    have hrhs :
        expect (pubStepPairMaj dir (some u) optV₁ optV₂)
          (fun p ↦ expect (marksDist p.2) (fun ms ↦ g p.1 p.2 ms)) =
        ∑ outU : Mark0, (targetLaw .F outU : ℝ) *
          expect (pubOptSite dir (stage2Type outU) optV₁) fun p₁ ↦
            expect (pubOptSite dir (stage2Type outU) optV₂) fun p₂ ↦
              expect (marksDist p₁.2) fun ms₁ ↦
                expect (marksDist p₂.2) fun ms₂ ↦
                  match outU.toOption with
                  | none => g (p₁.1 ∪ p₂.1) (p₁.2 ++ p₂.2) (ms₁ ++ ms₂)
                  | some mu => g ({u} ∪ (p₁.1 ∪ p₂.1)) (.single u dir .F :: (p₁.2 ++ p₂.2))
                      (.single mu :: (ms₁ ++ ms₂)) := by
      have h4 : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
      rw [h4]
      have hmnil : ∀ h : List QMark → ℝ, expect (marksDist []) h = h [] := fun h ↦ by
        simp [marksDist, expect]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        reduceCtorEq, or_self, not_false_eq_true, Mark0.toOption, stage2Type, targetLaw,
        pubStepPairMaj, expect_bindDist, expect_mapDist, expect_cons, expect_nil, add_zero,
        Bool.false_eq_true, ↓reduceIte, Finset.empty_union, List.nil_append, List.cons_append,
        expect_marksDist_cons, expect_marksDist_append, entryMarkDist, markDist, hmnil]
      rw [hlin]
      push_cast; ring
    rw [hrhs]
    simp_rw [Finset.mul_sum]
    rw [sum_bool_bool_comm]
    refine Finset.sum_congr rfl fun outU _ ↦ ?_
    let gU : Finset Site → List QEntry → List QMark → ℝ := fun S q ms ↦
      match outU.toOption with
      | none => g S q ms
      | some mu => g ({u} ∪ S) (.single u dir .F :: q) (.single mu :: ms)
    have heval : ∀ b₁ b₂ : Bool,
        expect (stepPairRemMaj dir (!b₁) (!b₂) (stage2Type outU)
          (pStage2Maj1Kernel outU) (pStage2Maj2Kernel outU) optV₁ optV₂)
          (fun p2 ↦ match outU.toOption with
            | none => g p2.2.1 p2.2.2.1 p2.2.2.2
            | some mu => g ({u} ∪ p2.2.1) (.single u dir .F :: p2.2.2.1) (.single mu :: p2.2.2.2)) =
        expect (stepPairRemMaj dir (!b₁) (!b₂) (stage2Type outU)
          (pStage2Maj1Kernel outU) (pStage2Maj2Kernel outU) optV₁ optV₂)
          (fun p2 ↦ gU p2.2.1 p2.2.2.1 p2.2.2.2) := fun _ _ ↦ rfl
    simp_rw [heval, stepPairRemMaj_eval]
    cases optV₁ <;> cases optV₂
    · simp only [pubOptSite, expect_cons, expect_nil, add_zero, one_mul, Finset.empty_union,
        List.nil_append, marksDist]
      have hpush := congrArg (Rat.cast (K := ℝ)) (pStage1_pushforward dir outU)
      push_cast at hpush; rw [← hpush, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b₂ _ ↦ ?_; ring
    · rename_i v₂
      have hmnil : ∀ h : List QMark → ℝ, expect (marksDist []) h = h [] := fun h ↦ by
        simp [marksDist, expect]
      simp only [pubOptSite, expect_cons, expect_nil, add_zero, one_mul, Finset.empty_union,
        List.nil_append, hmnil]
      have hpub2 := expect_targetLaw_single v₂ dir (stage2Type outU)
        (fun S q ms ↦ match outU.toOption with
          | none => g S q ms
          | some mu => g ({u} ∪ S) (.single u dir .F :: q) (.single mu :: ms))
      have h4 : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
      have hsum :
          (∑ b₁ : Bool, ∑ b₂ : Bool, (catWeight b₁ b₂ : ℝ) *
            ((∑ u0 : Bool, ∑ u1 : Bool,
              (colProb u0 u1 : ℝ) *
                (stage1Kernel (catOfBools b₁ b₂) (colMark dir (!b₁ || !b₂) u0 u1) outU : ℝ)) *
            ∑ out₂ : Mark0,
              (∑ b0 : Bool, ∑ b1 : Bool,
                (colProb b0 b1 : ℝ) * (pStage2Maj1Kernel outU (colMark dir (!b₂) b0 b1) out₂ : ℝ)) *
              (match out₂.toOption with
               | none => match outU.toOption with
                   | none => g ∅ [] []
                   | some mu => g ({u} ∪ ∅) [.single u dir .F] [.single mu]
               | some m₂ => match outU.toOption with
                   | none => g {v₂} [.single v₂ dir (stage2Type outU)] [.single m₂]
                   | some mu => g ({u} ∪ {v₂}) [.single u dir .F, .single v₂ dir (stage2Type outU)]
                       [.single mu, .single m₂]))) =
          ∑ out₂ : Mark0, (targetLaw .F outU : ℝ) * (targetLaw (stage2Type outU) out₂ : ℝ) *
            (match out₂.toOption with
             | none => match outU.toOption with
                 | none => g ∅ [] []
                 | some mu => g ({u} ∪ ∅) [.single u dir .F] [.single mu]
             | some m₂ => match outU.toOption with
                 | none => g {v₂} [.single v₂ dir (stage2Type outU)] [.single m₂]
                 | some mu => g ({u} ∪ {v₂}) [.single u dir .F, .single v₂ dir (stage2Type outU)]
                     [.single mu, .single m₂]) := by
        simp_rw [Finset.mul_sum]
        rw [sum_bool_bool_comm]
        refine Finset.sum_congr rfl fun out₂ _ ↦ ?_
        have hpush := congrArg (Rat.cast (K := ℝ)) (pStage1_maj1_right_pushforward dir outU out₂)
        push_cast at hpush; rw [← hpush, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b₂ _ ↦ ?_; ring
      rw [hsum, ← hpub2]
      rw [h4]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        reduceCtorEq, or_self, not_false_eq_true, Mark0.toOption]
      ring
    · rename_i v₁
      have hmnil : ∀ h : List QMark → ℝ, expect (marksDist []) h = h [] := fun h ↦ by
        simp [marksDist, expect]
      simp only [pubOptSite, expect_cons, expect_nil, add_zero, one_mul, Finset.union_empty,
        List.append_nil, hmnil]
      have hpub1 := expect_targetLaw_single v₁ dir (stage2Type outU)
        (fun S q ms ↦ match outU.toOption with
          | none => g S q ms
          | some mu => g ({u} ∪ S) (.single u dir .F :: q) (.single mu :: ms))
      have h4 : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
      have hsum :
          (∑ b₁ : Bool, ∑ b₂ : Bool, (catWeight b₁ b₂ : ℝ) *
            ((∑ u0 : Bool, ∑ u1 : Bool,
              (colProb u0 u1 : ℝ) *
                (stage1Kernel (catOfBools b₁ b₂) (colMark dir (!b₁ || !b₂) u0 u1) outU : ℝ)) *
            ∑ out₁ : Mark0,
              (∑ b0 : Bool, ∑ b1 : Bool,
                (colProb b0 b1 : ℝ) * (pStage2Maj1Kernel outU (colMark dir (!b₁) b0 b1) out₁ : ℝ)) *
              (match out₁.toOption with
               | none => match outU.toOption with
                   | none => g ∅ [] []
                   | some mu => g ({u} ∪ ∅) [.single u dir .F] [.single mu]
               | some m₁ => match outU.toOption with
                   | none => g {v₁} [.single v₁ dir (stage2Type outU)] [.single m₁]
                   | some mu => g ({u} ∪ {v₁}) [.single u dir .F, .single v₁ dir (stage2Type outU)]
                       [.single mu, .single m₁]))) =
          ∑ out₁ : Mark0, (targetLaw .F outU : ℝ) * (targetLaw (stage2Type outU) out₁ : ℝ) *
            (match out₁.toOption with
             | none => match outU.toOption with
                 | none => g ∅ [] []
                 | some mu => g ({u} ∪ ∅) [.single u dir .F] [.single mu]
             | some m₁ => match outU.toOption with
                 | none => g {v₁} [.single v₁ dir (stage2Type outU)] [.single m₁]
                 | some mu => g ({u} ∪ {v₁}) [.single u dir .F, .single v₁ dir (stage2Type outU)]
                     [.single mu, .single m₁]) := by
        simp_rw [Finset.mul_sum]
        rw [sum_bool_bool_comm]
        refine Finset.sum_congr rfl fun out₁ _ ↦ ?_
        have hpush := congrArg (Rat.cast (K := ℝ)) (pStage1_maj1_left_pushforward dir outU out₁)
        push_cast at hpush; rw [← hpush]
        simp only [Fintype.sum_bool]; ring
      dsimp only [gU]
      simp only [Finset.union_empty] at hpub1 hsum ⊢
      rw [hsum, ← hpub1]
      rw [h4]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        reduceCtorEq, or_self, not_false_eq_true, Mark0.toOption]
      ring
    · rename_i v₁ v₂
      rw [← expect_prodTarget_eq v₁ v₂ dir (stage2Type outU)
        (fun S q ms ↦ match outU.toOption with
          | none => g S q ms
          | some mu => g ({u} ∪ S) (.single u dir .F :: q) (.single mu :: ms))]
      simp_rw [Finset.mul_sum]
      rw [sum_bool_bool_comm]
      refine Finset.sum_congr rfl fun out₁ _ ↦ ?_
      rw [sum_bool_bool_comm]
      refine Finset.sum_congr rfl fun out₂ _ ↦ ?_
      have hpush := congrArg (Rat.cast (K := ℝ)) (pStage1_maj2_pushforward dir outU out₁ out₂)
      push_cast at hpush; rw [← mul_assoc, ← hpush]
      dsimp only [gU]; simp only [Fintype.sum_bool]; ring

private theorem expect_add {α : Type*} (d : Dist α) (a b : α → ℝ) :
    expect d (fun x ↦ a x + b x) = expect d a + expect d b := by
  induction d with
  | nil => simp [expect]
  | cons x xs ih => simp only [expect_cons, ih]; ring

/-- The core pushforward identity for paired (`P`) batch steps: averaging `stepPairBatch` over
`(m₁, m₂) ~ pairMarkDist` produces `pubStepPairBatch` paired with fresh independent `marksDist`. -/
theorem expect_stepPairBatch_pushforward (dir : Bool) (optU optV₁ optV₂ optW₁ optW₂ : Option Site)
    (f : Finset Site → List QEntry → List QMark → ℝ) :
    expect pairMarkDist (fun m ↦
      expect (stepPairBatch dir m.1 m.2 optU optV₁ optV₂ optW₁ optW₂)
        (fun p ↦ f p.2.1 p.2.2.1 p.2.2.2)) =
    expect (pubStepPairBatch dir optU optV₁ optV₂ optW₁ optW₂) (fun p ↦
      expect (marksDist p.2) (fun ms ↦ f p.1 p.2 ms)) := by
  rw [expect_pairMarkDist (fun m₁ m₂ ↦
    expect (stepPairBatch dir m₁ m₂ optU optV₁ optV₂ optW₁ optW₂)
      (fun p ↦ f p.2.1 p.2.2.1 p.2.2.2))]
  have hbatch : ∀ m₁ m₂,
      expect (stepPairBatch dir m₁ m₂ optU optV₁ optV₂ optW₁ optW₂)
        (fun p ↦ f p.2.1 p.2.2.1 p.2.2.2) =
      expect (stepPairMaj dir m₁.isW m₂.isW optU optV₁ optV₂) fun pM ↦
        expect (stepPairMinOpt dir m₁ optW₁) fun pW1 ↦
          expect (stepPairMinOpt dir m₂ optW₂) fun pW2 ↦
            f (pM.2.1 ∪ (pW1.2.1 ∪ pW2.2.1))
              (pM.2.2.1 ++ (pW1.2.2.1 ++ pW2.2.2.1))
              (pM.2.2.2 ++ (pW1.2.2.2 ++ pW2.2.2.2)) := by
    intro m₁ m₂; simp only [stepPairBatch, expect_bindDist, expect_mapDist]
  simp_rw [hbatch]
  let g2 : Finset Site → List QEntry → List QMark → ℝ := fun S q ms ↦
    expect (pubOptSite (!dir) .L optW₂) fun pW2 ↦
      expect (marksDist pW2.2) fun ms2 ↦
        f (S ∪ pW2.1) (q ++ pW2.2) (ms ++ ms2)
  let g1 : Finset Site → List QEntry → List QMark → ℝ := fun S q ms ↦
    expect (pubOptSite (!dir) .L optW₁) fun pW1 ↦
      expect (marksDist pW1.2) fun ms1 ↦
        g2 (S ∪ pW1.1) (q ++ pW1.2) (ms ++ ms1)
  have hW2 : ∀ (pM : Finset LayerSite × Finset Site × List QEntry × List QMark)
      (pW1 : Finset LayerSite × Finset Site × List QEntry × List QMark),
      expect (stepPairMinOpt dir .W optW₂) (fun pW2 ↦
        f (pM.2.1 ∪ (pW1.2.1 ∪ pW2.2.1)) (pM.2.2.1 ++ (pW1.2.2.1 ++ pW2.2.2.1))
          (pM.2.2.2 ++ (pW1.2.2.2 ++ pW2.2.2.2))) =
      g2 (pM.2.1 ∪ pW1.2.1) (pM.2.2.1 ++ pW1.2.2.1) (pM.2.2.2 ++ pW1.2.2.2) := by
    intro pM pW1
    simpa [g2, Finset.union_assoc, List.append_assoc] using
      stepPairMinOpt_avg_W dir optW₂ (fun S q ms ↦
        f ((pM.2.1 ∪ pW1.2.1) ∪ S) ((pM.2.2.1 ++ pW1.2.2.1) ++ q) ((pM.2.2.2 ++ pW1.2.2.2) ++ ms))
  have hnotW2 : ∀ (pM : Finset LayerSite × Finset Site × List QEntry × List QMark)
      (pW1 : Finset LayerSite × Finset Site × List QEntry × List QMark),
      ((1 - zPRat : ℚ) : ℝ) * expect (stepPairMinOpt dir .S optW₂) (fun pW2 ↦
        f (pM.2.1 ∪ (pW1.2.1 ∪ pW2.2.1)) (pM.2.2.1 ++ (pW1.2.2.1 ++ pW2.2.2.1))
          (pM.2.2.2 ++ (pW1.2.2.2 ++ pW2.2.2.2))) +
      (zPRat : ℝ) * expect (stepPairMinOpt dir .C optW₂) (fun pW2 ↦
        f (pM.2.1 ∪ (pW1.2.1 ∪ pW2.2.1)) (pM.2.2.1 ++ (pW1.2.2.1 ++ pW2.2.2.1))
          (pM.2.2.2 ++ (pW1.2.2.2 ++ pW2.2.2.2))) =
      g2 (pM.2.1 ∪ pW1.2.1) (pM.2.2.1 ++ pW1.2.2.1) (pM.2.2.2 ++ pW1.2.2.2) := by
    intro pM pW1
    simpa [g2, Finset.union_assoc, List.append_assoc] using
      stepPairMinOpt_avg_notW dir optW₂ (fun S q ms ↦
        f ((pM.2.1 ∪ pW1.2.1) ∪ S) ((pM.2.2.1 ++ pW1.2.2.1) ++ q) ((pM.2.2.2 ++ pW1.2.2.2) ++ ms))
  have hW1 : ∀ (pM : Finset LayerSite × Finset Site × List QEntry × List QMark),
      expect (stepPairMinOpt dir .W optW₁) (fun pW1 ↦
        g2 (pM.2.1 ∪ pW1.2.1) (pM.2.2.1 ++ pW1.2.2.1) (pM.2.2.2 ++ pW1.2.2.2)) =
      g1 pM.2.1 pM.2.2.1 pM.2.2.2 := by
    intro pM
    exact stepPairMinOpt_avg_W dir optW₁ (fun S q ms ↦
      g2 (pM.2.1 ∪ S) (pM.2.2.1 ++ q) (pM.2.2.2 ++ ms))
  have hnotW1 : ∀ (pM : Finset LayerSite × Finset Site × List QEntry × List QMark),
      ((1 - zPRat : ℚ) : ℝ) * expect (stepPairMinOpt dir .S optW₁) (fun pW1 ↦
        g2 (pM.2.1 ∪ pW1.2.1) (pM.2.2.1 ++ pW1.2.2.1) (pM.2.2.2 ++ pW1.2.2.2)) +
      (zPRat : ℝ) * expect (stepPairMinOpt dir .C optW₁) (fun pW1 ↦
        g2 (pM.2.1 ∪ pW1.2.1) (pM.2.2.1 ++ pW1.2.2.1) (pM.2.2.2 ++ pW1.2.2.2)) =
      g1 pM.2.1 pM.2.2.1 pM.2.2.2 := by
    intro pM
    exact stepPairMinOpt_avg_notW dir optW₁ (fun S q ms ↦
      g2 (pM.2.1 ∪ S) (pM.2.2.1 ++ q) (pM.2.2.2 ++ ms))
  have hcomb2 : ∀ (m₁ : Mark) (b₂ : Bool),
      ((1 - zPRat : ℚ) : ℝ) *
        expect (stepPairMaj dir m₁.isW b₂ optU optV₁ optV₂) (fun pM ↦
          expect (stepPairMinOpt dir m₁ optW₁) fun pW1 ↦
            expect (stepPairMinOpt dir .S optW₂) fun pW2 ↦
              f (pM.2.1 ∪ (pW1.2.1 ∪ pW2.2.1)) (pM.2.2.1 ++ (pW1.2.2.1 ++ pW2.2.2.1))
                (pM.2.2.2 ++ (pW1.2.2.2 ++ pW2.2.2.2))) +
      (zPRat : ℝ) *
        expect (stepPairMaj dir m₁.isW b₂ optU optV₁ optV₂) (fun pM ↦
          expect (stepPairMinOpt dir m₁ optW₁) fun pW1 ↦
            expect (stepPairMinOpt dir .C optW₂) fun pW2 ↦
              f (pM.2.1 ∪ (pW1.2.1 ∪ pW2.2.1)) (pM.2.2.1 ++ (pW1.2.2.1 ++ pW2.2.2.1))
                (pM.2.2.2 ++ (pW1.2.2.2 ++ pW2.2.2.2))) =
      expect (stepPairMaj dir m₁.isW b₂ optU optV₁ optV₂) (fun pM ↦
        expect (stepPairMinOpt dir m₁ optW₁) fun pW1 ↦
          g2 (pM.2.1 ∪ pW1.2.1) (pM.2.2.1 ++ pW1.2.2.1) (pM.2.2.2 ++ pW1.2.2.2)) := by
    intro m₁ b₂
    rw [← expect_const_mul, ← expect_const_mul, ← expect_add]
    congr 1; funext pM
    rw [← expect_const_mul, ← expect_const_mul, ← expect_add]
    congr 1; funext pW1
    exact hnotW2 pM pW1
  have hcomb1 : ∀ (b₂ : Bool),
      ((1 - zPRat : ℚ) : ℝ) *
        expect (stepPairMaj dir false b₂ optU optV₁ optV₂) (fun pM ↦
          expect (stepPairMinOpt dir .S optW₁) fun pW1 ↦
            g2 (pM.2.1 ∪ pW1.2.1) (pM.2.2.1 ++ pW1.2.2.1) (pM.2.2.2 ++ pW1.2.2.2)) +
      (zPRat : ℝ) *
        expect (stepPairMaj dir false b₂ optU optV₁ optV₂) (fun pM ↦
          expect (stepPairMinOpt dir .C optW₁) fun pW1 ↦
            g2 (pM.2.1 ∪ pW1.2.1) (pM.2.2.1 ++ pW1.2.2.1) (pM.2.2.2 ++ pW1.2.2.2)) =
      expect (stepPairMaj dir false b₂ optU optV₁ optV₂) (fun pM ↦
        g1 pM.2.1 pM.2.2.1 pM.2.2.2) := by
    intro b₂
    rw [← expect_const_mul, ← expect_const_mul, ← expect_add]
    congr 1; funext pM
    exact hnotW1 pM
  have hstep1 :
      (∑ m₁ : Mark, ∑ m₂ : Mark, (pairLaw m₁ m₂ : ℝ) *
        expect (stepPairMaj dir m₁.isW m₂.isW optU optV₁ optV₂) fun pM ↦
          expect (stepPairMinOpt dir m₁ optW₁) fun pW1 ↦
            expect (stepPairMinOpt dir m₂ optW₂) fun pW2 ↦
              f (pM.2.1 ∪ (pW1.2.1 ∪ pW2.2.1)) (pM.2.2.1 ++ (pW1.2.2.1 ++ pW2.2.2.1))
                (pM.2.2.2 ++ (pW1.2.2.2 ++ pW2.2.2.2))) =
      ∑ b₁ : Bool, ∑ b₂ : Bool, (catWeight b₁ b₂ : ℝ) *
        expect (stepPairMaj dir b₁ b₂ optU optV₁ optV₂) (fun pM ↦
          g1 pM.2.1 pM.2.2.1 pM.2.2.2) := by
    have h3 : (Finset.univ : Finset Mark) = {.W, .S, .C} := rfl
    rw [h3]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      reduceCtorEq, or_self, not_false_eq_true, pairLaw, Mark.isW, catWeight, Fintype.sum_bool]
    simp_rw [hW2]
    have hWW :
        expect (stepPairMaj dir true true optU optV₁ optV₂) (fun pM ↦
          expect (stepPairMinOpt dir .W optW₁) fun pW1 ↦
            g2 (pM.2.1 ∪ pW1.2.1) (pM.2.2.1 ++ pW1.2.2.1) (pM.2.2.2 ++ pW1.2.2.2)) =
        expect (stepPairMaj dir true true optU optV₁ optV₂) (fun pM ↦
          g1 pM.2.1 pM.2.2.1 pM.2.2.2) := by simp_rw [hW1]
    have hWF :
        expect (stepPairMaj dir true false optU optV₁ optV₂) (fun pM ↦
          expect (stepPairMinOpt dir .W optW₁) fun pW1 ↦
            g2 (pM.2.1 ∪ pW1.2.1) (pM.2.2.1 ++ pW1.2.2.1) (pM.2.2.2 ++ pW1.2.2.2)) =
        expect (stepPairMaj dir true false optU optV₁ optV₂) (fun pM ↦
          g1 pM.2.1 pM.2.2.1 pM.2.2.2) := by simp_rw [hW1]
    have hcW := hcomb2 .W false
    have hcS := hcomb2 .S false
    have hcC := hcomb2 .C false
    have h1T := hcomb1 true
    have h1F := hcomb1 false
    simp only [Mark.isW] at hcW hcS hcC
    push_cast at hcW hcS hcC h1T h1F ⊢
    linear_combination
      (bRat : ℝ) * hcW + (bRat : ℝ) * h1T + (cPRat : ℝ) * (1 - (zPRat : ℝ)) * hcS +
      (cPRat : ℝ) * (zPRat : ℝ) * hcC + (cPRat : ℝ) * h1F +
      (aRat : ℝ) * hWW + (bRat : ℝ) * hWF
  rw [hstep1, expect_stepPairMaj_pushforward]
  simp only [pubStepPairBatch, expect_bindDist, expect_mapDist, expect_marksDist_append, g1, g2]
  congr 1; funext pM
  rw [expect_swap (marksDist pM.2) (pubOptSite (!dir) .L optW₁)]
  congr 1; funext pW1
  have hinner : ∀ msM,
      expect (marksDist pW1.2) (fun ms1 ↦
        expect (pubOptSite (!dir) .L optW₂) fun pW2 ↦
          expect (marksDist pW2.2) fun ms2 ↦
            f ((pM.1 ∪ pW1.1) ∪ pW2.1) ((pM.2 ++ pW1.2) ++ pW2.2) ((msM ++ ms1) ++ ms2)) =
      expect (pubOptSite (!dir) .L optW₂) (fun pW2 ↦
        expect (marksDist pW1.2) fun ms1 ↦
          expect (marksDist pW2.2) fun ms2 ↦
            f (pM.1 ∪ (pW1.1 ∪ pW2.1)) (pM.2 ++ (pW1.2 ++ pW2.2)) (msM ++ (ms1 ++ ms2))) := by
    intro msM
    simp only [Finset.union_assoc, List.append_assoc]
    exact expect_swap (marksDist pW1.2) (pubOptSite (!dir) .L optW₂) _
  simp_rw [hinner]
  exact expect_swap (marksDist pM.2) (pubOptSite (!dir) .L optW₂) _

end SquareSite.Comparison.PairType
