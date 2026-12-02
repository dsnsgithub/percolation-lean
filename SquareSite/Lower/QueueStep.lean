module

public import SquareSite.Lower.QueueState
public import SquareSite.Lower.History
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! ### Weighted-list distributions and single-step batch transitions

Implements a lightweight finite-support expectation monad `Dist α := List (α × ℝ)` together
with the one-column layer exposure (`exposeCol`), one-site comparison exposure (`exposeBit`),
and the non-root batch transition (`stepBatch` / `pubStepBatch`), proving their exact
marginal, nonnegativity, and pushforward identities. -/

@[expose] public section

open scoped BigOperators

namespace SquareSite.Comparison.TwoType

/-- Finite-support weighted list representing a discrete (sub-)probability distribution. -/
abbrev Dist (α : Type*) := List (α × ℝ)

/-- Expectation of `f` under a weighted list `d`. -/
def expect {α : Type*} (d : Dist α) (f : α → ℝ) : ℝ :=
  (d.map fun x ↦ x.2 * f x.1).sum

/-- Map the support of a weighted list without changing weights. -/
def mapDist {α β : Type*} (h : α → β) (d : Dist α) : Dist β :=
  d.map fun y ↦ (h y.1, y.2)

/-- Monadic bind on weighted lists. -/
def bindDist {α β : Type*} (d : Dist α) (k : α → Dist β) : Dist β :=
  d.flatMap fun x ↦ (k x.1).map fun y ↦ (y.1, x.2 * y.2)

/-- Every weight in `d` is nonnegative. -/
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
    simp only [List.map_cons, expect_cons, ih]
    ring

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
  | cons x xs ih =>
    simp only [expect_cons, ih]
    ring

theorem expect_const_mul {α : Type*} (d : Dist α) (c : ℝ) (f : α → ℝ) :
    expect d (fun a ↦ c * f a) = c * expect d f := by
  induction d with
  | nil => simp [expect]
  | cons x xs ih =>
    simp only [expect_cons, ih]
    ring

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

/-! #### Type-law distributions on `Mark` and `List QItem` -/

/-- Distribution of a single retained mark under `typeLaw typ`. -/
def markDist (typ : SlotType) : Dist Mark :=
  [(.W, (typeLaw typ .W : ℝ)), (.S, (typeLaw typ .S : ℝ)), (.C, (typeLaw typ .C : ℝ))]

theorem distNonneg_markDist (typ : SlotType) : DistNonneg (markDist typ) := by
  intro x hx
  simp only [markDist, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> exact Rat.cast_nonneg.mpr (typeLaw_nonneg typ _)

theorem expect_markDist (typ : SlotType) (f : Mark → ℝ) :
    expect (markDist typ) f = ∑ m : Mark, (typeLaw typ m : ℝ) * f m := by
  have h : (Finset.univ : Finset Mark) = {.W, .S, .C} := rfl
  rw [h]
  simp [markDist, expect]

theorem expect_markDist_one (typ : SlotType) : expect (markDist typ) (fun _ ↦ 1) = 1 := by
  rw [expect_markDist]
  simp only [mul_one, ← Rat.cast_sum, typeLaw_sum, Rat.cast_one]

/-- Independent product distribution of retained marks for a queue `q`. -/
def marksDist : List QItem → Dist (List Mark)
  | [] => [([], 1)]
  | hd :: rest => bindDist (markDist hd.typ) fun m ↦
      mapDist (m :: ·) (marksDist rest)

theorem expect_marksDist_cons (hd : QItem) (rest : List QItem) (f : List Mark → ℝ) :
    expect (marksDist (hd :: rest)) f =
      expect (markDist hd.typ) fun m ↦ expect (marksDist rest) fun ms ↦ f (m :: ms) := by
  simp only [marksDist, expect_bindDist, expect_mapDist]

theorem expect_marksDist_one (q : List QItem) : expect (marksDist q) (fun _ ↦ 1) = 1 := by
  induction q with
  | nil => simp [marksDist, expect]
  | cons hd rest ih =>
    rw [expect_marksDist_cons]
    simp only [ih, expect_markDist_one]

theorem expect_marksDist_append (q₁ q₂ : List QItem) (f : List Mark → ℝ) :
    expect (marksDist (q₁ ++ q₂)) f =
      expect (marksDist q₁) fun ms₁ ↦ expect (marksDist q₂) fun ms₂ ↦ f (ms₁ ++ ms₂) := by
  induction q₁ generalizing f with
  | nil => simp [marksDist, expect]
  | cons hd rest ih =>
    simp only [List.cons_append, expect_marksDist_cons]
    congr 1; funext m
    exact ih (fun ms ↦ f (m :: ms))

/-! #### Single-column layer exposure and single-site comparison exposure -/

/-- Layer sites opened in column `y` by bits `(b0, b1)`. -/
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

/-- Independent Bernoulli(`p₀`) exposure of the two layer sites in column `y`. -/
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

/-- Key one-column marginal preservation lemma: exposing column `y ∉ A` preserves the
independent Bernoulli(`p₀`) marginal on `layerBoxR n`. -/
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
  have hsdiff : (layerBoxR n \ AL) \ yL = layerBoxR n \ (yL ∪ AL) := by
    ext v; simp; tauto
  have hη_sdiff : (η \ AL) \ yL = η \ (yL ∪ AL) := by
    ext v; simp; tauto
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
      ext ⟨z, j⟩
      fin_cases j <;> simp [yL, eq_comm]
    have hne : ((y, (0 : Fin 2)) : LayerSite) ≠ (y, (1 : Fin 2)) := by
      intro h; exact Fin.zero_ne_one (congrArg Prod.snd h)
    rw [hyL_eq, History.prodMass, Finset.prod_pair hne]
    have hpq : (1 - (p₀Rat : ℝ)) = (q₀Rat : ℝ) := by
      simp [p₀Rat]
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
      · ext v
        have hv := Finset.ext_iff.mp h v
        simp only [Finset.mem_union, Finset.mem_inter] at hv ⊢
        constructor
        · intro h1; exact ⟨(hv.mp (Or.inl h1)).1, hη_a h1⟩
        · rintro ⟨h1, h2⟩
          rcases hv.mpr ⟨h1, Or.inr h2⟩ with h3 | h3
          · exact h3
          · exact absurd h2 (Finset.disjoint_left.mp hdisj (hsub1 h3))
      · ext v
        have hv := Finset.ext_iff.mp h v
        simp only [Finset.mem_union, Finset.mem_inter] at hv ⊢
        constructor
        · intro h1; exact ⟨(hv.mp (Or.inr h1)).1, hsub1 h1⟩
        · rintro ⟨h1, h2⟩
          rcases hv.mpr ⟨h1, Or.inl h2⟩ with h3 | h3
          · exact absurd (hη_a h3) (Finset.disjoint_left.mp hdisj h2)
          · exact h3
    · rintro ⟨h1, h2⟩
      rw [h1, h2, Finset.inter_union_distrib_left, Finset.union_comm]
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
      ext ⟨z, j⟩
      fin_cases j
      · by_cases h0 : (y, (0 : Fin 2)) ∈ η <;> by_cases h1 : (y, (1 : Fin 2)) ∈ η <;>
          simp [colLayerSet, yL, h0, h1] <;> grind
      · by_cases h0 : (y, (0 : Fin 2)) ∈ η <;> by_cases h1 : (y, (1 : Fin 2)) ∈ η <;>
          simp [colLayerSet, yL, h0, h1] <;> grind
    rcases hex with ⟨b0s, b1s, hbs⟩
    rw [hsplit, ← hbs, ← hcol_mass b0s b1s]
    have hne01 : ∀ b0 b1 : Bool,
        colLayerSet y b0 b1 = colLayerSet y b0s b1s ↔ (b0 = b0s ∧ b1 = b1s) := by
      intro b0 b1
      constructor
      · intro heq
        constructor
        · have h0 := Finset.ext_iff.mp heq (y, 0)
          simpa [mem_colLayerSet_zero] using h0
        · have h1 := Finset.ext_iff.mp heq (y, 1)
          simpa [mem_colLayerSet_one] using h1
      · rintro ⟨rfl, rfl⟩; rfl
    simp only [hne01]
    cases b0s <;> cases b1s <;> simp
  · simp [hmatch]

/-- Single-site Bernoulli(`q₀`) comparison bit exposure on `y`. -/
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
  have hsdiff : (boxR n \ A) \ {y} = boxR n \ insert y A := by
    ext v; simp; tauto
  have hξ_sdiff : (ξ \ A) \ {y} = ξ \ insert y A := by
    ext v; simp; tauto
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
        intro heq
        have := Finset.ext_iff.mp heq y
        simp [hyξ, hy_fresh] at this
      have h2 : ξ ∩ A ∪ {y} = ξ ∩ insert y A := by
        ext v; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_singleton, Finset.mem_insert]
        constructor
        · rintro (⟨h1, h2⟩ | rfl)
          · exact ⟨h1, Or.inr h2⟩
          · exact ⟨hyξ, Or.inl rfl⟩
        · rintro ⟨h1, rfl | h2⟩
          · exact Or.inr rfl
          · exact Or.inl ⟨h1, h2⟩
      simp only [h1, h2, ↓reduceIte]
      simp [History.prodMass, hyξ]
    · have h1 : ξ ∩ A = ξ ∩ insert y A := by
        ext v; simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr h2⟩
        · rintro ⟨h1, rfl | h2⟩
          · exact absurd h1 hyξ
          · exact ⟨h1, h2⟩
      have h2 : ξ ∩ A ∪ {y} ≠ ξ ∩ insert y A := by
        intro heq
        have := Finset.ext_iff.mp heq y
        simp [hyξ] at this
      simp only [h1, ↓reduceIte]
      simp [History.prodMass, hyξ, hpq]
  · simp only [hmatch, ↓reduceIte]
    have h1 : S ≠ ξ ∩ insert y A := by
      intro heq; apply hmatch
      ext v
      have hv := Finset.ext_iff.mp heq v
      simp only [Finset.mem_inter, Finset.mem_insert] at hv ⊢
      constructor
      · intro h; exact ⟨(hv.mp h).1, hS h⟩
      · rintro ⟨h1, h2⟩; exact hv.mpr ⟨h1, Or.inr h2⟩
    have h2 : S ∪ {y} ≠ ξ ∩ insert y A := by
      intro heq; apply hmatch
      ext v
      have hv := Finset.ext_iff.mp heq v
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_inter, Finset.mem_insert] at hv ⊢
      constructor
      · intro h; exact ⟨(hv.mp (Or.inl h)).1, hS h⟩
      · rintro ⟨h1, h2⟩
        rcases hv.mpr ⟨h1, Or.inr h2⟩ with h3 | rfl
        · exact h3
        · exact absurd h2 hy_fresh
    simp only [h1, h2, ↓reduceIte, mul_zero, add_zero]

/-! #### Kernel-driven batch outcomes for majority and minority slots -/

/-- Outcome of coupling a single site `y` with orientation `dir`, slot type `typ`,
given a rational kernel `K : Mark0 → Mark0 → ℚ` and reachable mark `r : Mark0`. -/
def singleOutDist (y : Site) (dir : Bool) (typ : SlotType) (K : Mark0 → Mark0 → ℚ) (r : Mark0) :
    Dist (Finset Site × List QItem × List Mark) :=
  [ ((∅, [], []), (K r .zero : ℝ)),
    (({y}, [⟨y, dir, typ⟩], [.W]), (K r .W : ℝ)),
    (({y}, [⟨y, dir, typ⟩], [.S]), (K r .S : ℝ)),
    (({y}, [⟨y, dir, typ⟩], [.C]), (K r .C : ℝ)) ]

theorem distNonneg_singleOutDist (y : Site) (dir : Bool) (typ : SlotType)
    (K : Mark0 → Mark0 → ℚ) (r : Mark0) (hK : ∀ out, 0 ≤ K r out) :
    DistNonneg (singleOutDist y dir typ K r) := by
  intro x hx
  simp only [singleOutDist, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> exact Rat.cast_nonneg.mpr (hK _)

theorem expect_singleOutDist (y : Site) (dir : Bool) (typ : SlotType) (K : Mark0 → Mark0 → ℚ)
    (r : Mark0) (g : Finset Site × List QItem × List Mark → ℝ) :
    expect (singleOutDist y dir typ K r) g =
      (K r .zero : ℝ) * g (∅, [], []) +
      (K r .W : ℝ) * g ({y}, [⟨y, dir, typ⟩], [.W]) +
      (K r .S : ℝ) * g ({y}, [⟨y, dir, typ⟩], [.S]) +
      (K r .C : ℝ) * g ({y}, [⟨y, dir, typ⟩], [.C]) := by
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

/-- Outcome of coupling two majority sites `y1, y2` of an `F` parent via `pairKernel`. -/
def pairOutEntry (y1 y2 : Site) (dir : Bool) (out1 out2 : Mark0) (ord : Bool) :
    Finset Site × List QItem × List Mark :=
  match out1.toOption, out2.toOption with
  | none, none => (∅, [], [])
  | some m1, none => ({y1}, [⟨y1, dir, .F⟩], [m1])
  | none, some m2 => ({y2}, [⟨y2, dir, .F⟩], [m2])
  | some m1, some m2 =>
    if ord then ({y1, y2}, [⟨y1, dir, .F⟩, ⟨y2, dir, .L⟩], [m1, m2])
    else ({y1, y2}, [⟨y2, dir, .F⟩, ⟨y1, dir, .L⟩], [m2, m1])

def allMark0 : List Mark0 := [.zero, .W, .S, .C]
def allBool : List Bool := [false, true]

def pairOutDist (y1 y2 : Site) (dir : Bool) (r1 r2 : Mark0) :
    Dist (Finset Site × List QItem × List Mark) :=
  allMark0.flatMap fun out1 ↦
    allMark0.flatMap fun out2 ↦
      allBool.map fun ord ↦
        (pairOutEntry y1 y2 dir out1 out2 ord, (pairKernel r1 r2 out1 out2 ord : ℝ))

theorem distNonneg_pairOutDist (y1 y2 : Site) (dir : Bool) (r1 r2 : Mark0) :
    DistNonneg (pairOutDist y1 y2 dir r1 r2) := by
  intro x hx
  simp only [pairOutDist, List.mem_flatMap, List.mem_map] at hx
  rcases hx with ⟨out1, _, out2, _, ord, _, rfl⟩
  exact Rat.cast_nonneg.mpr (pairKernel_nonneg r1 r2 out1 out2 ord)

private theorem list_sum_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a ↦ ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private theorem list_sum_allMark0 (g : Mark0 → ℝ) :
    (allMark0.map g).sum = ∑ x : Mark0, g x := by
  have h : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
  rw [h]
  simp [allMark0]

private theorem list_sum_allBool (g : Bool → ℝ) :
    (allBool.map g).sum = ∑ b : Bool, g b := by
  simp [allBool, add_comm]

theorem expect_pairOutDist (y1 y2 : Site) (dir : Bool) (r1 r2 : Mark0)
    (g : Finset Site × List QItem × List Mark → ℝ) :
    expect (pairOutDist y1 y2 dir r1 r2) g =
      ∑ out1 : Mark0, ∑ out2 : Mark0, ∑ ord : Bool,
        (pairKernel r1 r2 out1 out2 ord : ℝ) * g (pairOutEntry y1 y2 dir out1 out2 ord) := by
  unfold pairOutDist expect
  rw [list_sum_flatMap, list_sum_allMark0]
  refine Finset.sum_congr rfl fun out1 _ ↦ ?_
  rw [list_sum_flatMap, list_sum_allMark0]
  refine Finset.sum_congr rfl fun out2 _ ↦ ?_
  rw [List.map_map, list_sum_allBool]
  rfl

theorem expect_pairOutDist_one (y1 y2 : Site) (dir : Bool) (r1 r2 : Mark0) :
    expect (pairOutDist y1 y2 dir r1 r2) (fun _ ↦ 1) = 1 := by
  rw [expect_pairOutDist]
  simp only [mul_one, ← Rat.cast_sum, pairKernel_row_sum, Rat.cast_one]

/-- Coupled majority step for `majs` (`[]`, `[y1]`, or `[y1, y2]`). -/
def stepMaj (typ : SlotType) (dir : Bool) (m : Mark) :
    List Site → Dist (Finset LayerSite × Finset Site × List QItem × List Mark)
  | [] => [((∅, ∅, [], []), 1)]
  | [y1] =>
    bindDist (exposeCol y1) fun p1 ↦
      mapDist (fun x ↦ (p1.1, x))
        (singleOutDist y1 dir .F (maj1Kernel typ) (colMark dir (favorableMaj m) p1.2.1 p1.2.2))
  | [y1, y2] =>
    bindDist (exposeCol y1) fun p1 ↦
      bindDist (exposeCol y2) fun p2 ↦
        mapDist (fun x ↦ (p1.1 ∪ p2.1, x))
          (pairOutDist y1 y2 dir
            (colMark dir (favorableMaj m) p1.2.1 p1.2.2)
            (colMark dir (favorableMaj m) p2.2.1 p2.2.2))
  | _ => [((∅, ∅, [], []), 1)]

/-- Coupled minority step for `mins` (`[]` or `[ym]`). -/
def stepMin (typ : SlotType) (dir : Bool) (m : Mark) :
    List Site → Dist (Finset LayerSite × Finset Site × List QItem × List Mark)
  | [] => [((∅, ∅, [], []), 1)]
  | [ym] =>
    bindDist (exposeCol ym) fun pm ↦
      mapDist (fun x ↦ (pm.1, x))
        (singleOutDist ym (!dir) .L (minKernel typ m.isW)
          (colMark (!dir) (favorableMin m) pm.2.1 pm.2.2))
  | _ => [((∅, ∅, [], []), 1)]

/-- Combined coupled batch step: independent product of `stepMaj` and `stepMin`. -/
def stepBatch (typ : SlotType) (dir : Bool) (m : Mark) (majs mins : List Site) :
    Dist (Finset LayerSite × Finset Site × List QItem × List Mark) :=
  bindDist (stepMaj typ dir m majs) fun p1 ↦
    mapDist (fun p2 ↦ (p1.1 ∪ p2.1, p1.2.1 ∪ p2.2.1, p1.2.2.1 ++ p2.2.2.1, p1.2.2.2 ++ p2.2.2.2))
      (stepMin typ dir m mins)

theorem distNonneg_stepMaj (typ : SlotType) (dir : Bool) (m : Mark) (majs : List Site) :
    DistNonneg (stepMaj typ dir m majs) := by
  cases majs with
  | nil => intro x hx; simp [stepMaj] at hx; subst hx; exact zero_le_one
  | cons y1 t1 =>
    cases t1 with
    | nil =>
      unfold stepMaj
      exact distNonneg_bindDist (distNonneg_exposeCol y1) fun p1 ↦
        distNonneg_mapDist _ (distNonneg_singleOutDist y1 dir .F (maj1Kernel typ) _ (maj1Kernel_nonneg typ _))
    | cons y2 t2 =>
      cases t2 with
      | nil =>
        unfold stepMaj
        exact distNonneg_bindDist (distNonneg_exposeCol y1) fun p1 ↦
          distNonneg_bindDist (distNonneg_exposeCol y2) fun p2 ↦
            distNonneg_mapDist _ (distNonneg_pairOutDist y1 y2 dir _ _)
      | cons y3 t3 => intro x hx; simp [stepMaj] at hx; subst hx; exact zero_le_one

theorem distNonneg_stepMin (typ : SlotType) (dir : Bool) (m : Mark) (mins : List Site) :
    DistNonneg (stepMin typ dir m mins) := by
  cases mins with
  | nil => intro x hx; simp [stepMin] at hx; subst hx; exact zero_le_one
  | cons ym t1 =>
    cases t1 with
    | nil =>
      unfold stepMin
      exact distNonneg_bindDist (distNonneg_exposeCol ym) fun pm ↦
        distNonneg_mapDist _ (distNonneg_singleOutDist ym (!dir) .L (minKernel typ m.isW) _ (minKernel_nonneg typ m.isW _))
    | cons y2 t2 => intro x hx; simp [stepMin] at hx; subst hx; exact zero_le_one

theorem distNonneg_stepBatch (typ : SlotType) (dir : Bool) (m : Mark) (majs mins : List Site) :
    DistNonneg (stepBatch typ dir m majs mins) :=
  distNonneg_bindDist (distNonneg_stepMaj typ dir m majs) fun _ ↦
    distNonneg_mapDist _ (distNonneg_stepMin typ dir m mins)

/-- Public majority step (independent Bernoulli(`q₀`) bits and fair coin when 2 succeed). -/
def pubStepMaj (dir : Bool) : List Site → Dist (Finset Site × List QItem)
  | [] => [((∅, []), 1)]
  | [y1] =>
    [ ((∅, []), (p₀Rat : ℝ)),
      (({y1}, [⟨y1, dir, .F⟩]), (q₀Rat : ℝ)) ]
  | [y1, y2] =>
    [ ((∅, []), ((p₀Rat ^ 2 : ℚ) : ℝ)),
      (({y1}, [⟨y1, dir, .F⟩]), ((p₀Rat * q₀Rat : ℚ) : ℝ)),
      (({y2}, [⟨y2, dir, .F⟩]), ((p₀Rat * q₀Rat : ℚ) : ℝ)),
      (({y1, y2}, [⟨y1, dir, .F⟩, ⟨y2, dir, .L⟩]), (((1 / 2 : ℚ) * q₀Rat ^ 2 : ℚ) : ℝ)),
      (({y1, y2}, [⟨y2, dir, .F⟩, ⟨y1, dir, .L⟩]), (((1 / 2 : ℚ) * q₀Rat ^ 2 : ℚ) : ℝ)) ]
  | _ => [((∅, []), 1)]

/-- Public minority step (independent Bernoulli(`q₀`) bit with type `L`). -/
def pubStepMin (dir : Bool) : List Site → Dist (Finset Site × List QItem)
  | [] => [((∅, []), 1)]
  | [ym] =>
    [ ((∅, []), (p₀Rat : ℝ)),
      (({ym}, [⟨ym, !dir, .L⟩]), (q₀Rat : ℝ)) ]
  | _ => [((∅, []), 1)]

/-- Combined public batch step. -/
def pubStepBatch (dir : Bool) (majs mins : List Site) : Dist (Finset Site × List QItem) :=
  bindDist (pubStepMaj dir majs) fun p1 ↦
    mapDist (fun p2 ↦ (p1.1 ∪ p2.1, p1.2 ++ p2.2)) (pubStepMin dir mins)

/-! #### Key algebraic pushforward identity: `stepBatch` averaged over `markDist` = `pubStepBatch` + `marksDist` -/

private theorem expect_targetLaw_single (y : Site) (dir : Bool) (typ : SlotType)
    (f : Finset Site → List QItem → List Mark → ℝ) :
    (targetLaw typ .zero : ℝ) * f ∅ [] [] +
    (targetLaw typ .W : ℝ) * f {y} [⟨y, dir, typ⟩] [.W] +
    (targetLaw typ .S : ℝ) * f {y} [⟨y, dir, typ⟩] [.S] +
    (targetLaw typ .C : ℝ) * f {y} [⟨y, dir, typ⟩] [.C] =
    (p₀Rat : ℝ) * f ∅ [] [] +
    (q₀Rat : ℝ) * expect (marksDist [⟨y, dir, typ⟩]) (fun ms ↦ f {y} [⟨y, dir, typ⟩] ms) := by
  simp only [targetLaw, marksDist, expect_bindDist, expect_mapDist, markDist, expect_cons,
    expect_nil, add_zero, one_mul]
  push_cast
  ring

private theorem expect_pairTargetOrd_eq (y1 y2 : Site) (dir : Bool)
    (f : Finset Site → List QItem → List Mark → ℝ) :
    (∑ out1 : Mark0, ∑ out2 : Mark0, ∑ ord : Bool,
      (pairTargetOrd out1 out2 ord : ℝ) *
        f (pairOutEntry y1 y2 dir out1 out2 ord).1
          (pairOutEntry y1 y2 dir out1 out2 ord).2.1
          (pairOutEntry y1 y2 dir out1 out2 ord).2.2) =
    expect (pubStepMaj dir [y1, y2]) fun ⟨S, q⟩ ↦
      expect (marksDist q) fun ms ↦ f S q ms := by
  have h4 : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
  simp only [h4, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    reduceCtorEq, or_self, not_false_eq_true, Fintype.sum_bool]
  simp only [pairTargetOrd, pairTarget, targetLaw, Mark0.toOption, pairOutEntry, pubStepMaj,
    marksDist, expect_bindDist, expect_mapDist, markDist, expect_cons, expect_nil,
    Bool.false_eq_true, ↓reduceIte, add_zero, one_mul]
  push_cast
  ring

private theorem stepMaj_one_eval (typ : SlotType) (dir : Bool) (m : Mark) (y1 : Site)
    (g : Finset Site → List QItem → List Mark → ℝ) :
    expect (stepMaj typ dir m [y1]) (fun p1 ↦ g p1.2.1 p1.2.2.1 p1.2.2.2) =
    ∑ outMaj : Mark0,
      (∑ b0 : Bool, ∑ b1 : Bool,
        (colProb b0 b1 : ℝ) *
          (maj1Kernel typ (colMark dir (favorableMaj m) b0 b1) outMaj : ℝ)) *
      (match outMaj.toOption with
       | none => g ∅ [] []
       | some m1 => g {y1} [⟨y1, dir, .F⟩] [m1]) := by
  simp only [stepMaj, expect_bindDist, expect_exposeCol, expect_mapDist, expect_singleOutDist]
  have h4 : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
  rw [h4]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    reduceCtorEq, or_self, not_false_eq_true, Mark0.toOption, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, mul_assoc, add_assoc]

private theorem stepMin_one_eval (typ : SlotType) (dir : Bool) (m : Mark) (ym : Site)
    (g : Finset Site → List QItem → List Mark → ℝ) :
    expect (stepMin typ dir m [ym]) (fun p2 ↦ g p2.2.1 p2.2.2.1 p2.2.2.2) =
    ∑ outMin : Mark0,
      (∑ c0 : Bool, ∑ c1 : Bool,
        (colProb c0 c1 : ℝ) *
          (minKernel typ m.isW (colMark (!dir) (favorableMin m) c0 c1) outMin : ℝ)) *
      (match outMin.toOption with
       | none => g ∅ [] []
       | some mm => g {ym} [⟨ym, !dir, .L⟩] [mm]) := by
  simp only [stepMin, expect_bindDist, expect_exposeCol, expect_mapDist, expect_singleOutDist]
  have h4 : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
  rw [h4]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    reduceCtorEq, or_self, not_false_eq_true, Mark0.toOption, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, mul_assoc, add_assoc]

private theorem stepMaj_two_eval (dir : Bool) (m : Mark) (y1 y2 : Site)
    (g : Finset Site → List QItem → List Mark → ℝ) :
    expect (stepMaj .F dir m [y1, y2]) (fun p1 ↦ g p1.2.1 p1.2.2.1 p1.2.2.2) =
    ∑ out1 : Mark0, ∑ out2 : Mark0, ∑ ord : Bool,
      (∑ b0 : Bool, ∑ b1 : Bool, ∑ c0 : Bool, ∑ c1 : Bool,
        (colProb b0 b1 : ℝ) * (colProb c0 c1 : ℝ) *
          (pairKernel (colMark dir (favorableMaj m) b0 b1)
            (colMark dir (favorableMaj m) c0 c1) out1 out2 ord : ℝ)) *
      g (pairOutEntry y1 y2 dir out1 out2 ord).1
        (pairOutEntry y1 y2 dir out1 out2 ord).2.1
        (pairOutEntry y1 y2 dir out1 out2 ord).2.2 := by
  simp only [stepMaj, expect_bindDist, expect_exposeCol, expect_mapDist, expect_pairOutDist]
  simp only [Fintype.sum_bool, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun out1 _ ↦ Finset.sum_congr rfl fun out2 _ ↦ ?_
  ring

/-- The core pushforward identity for `stepBatch`: averaging `stepBatch` over the parent's
retained mark `m ~ markDist typ` produces the exact public batch law `pubStepBatch` together
with fresh independent `marksDist` on the newly queued children. -/
theorem expect_stepBatch_pushforward {typ : SlotType} {dir : Bool} {majs mins : List Site}
    (hmaj : majs.length ≤ 2) (hL : typ = .L → majs.length ≤ 1) (hmin : mins.length ≤ 1)
    (f : Finset Site → List QItem → List Mark → ℝ) :
    expect (markDist typ) (fun m ↦
      expect (stepBatch typ dir m majs mins) (fun p ↦ f p.2.1 p.2.2.1 p.2.2.2)) =
    expect (pubStepBatch dir majs mins) (fun p ↦
      expect (marksDist p.2) (fun ms ↦ f p.1 p.2 ms)) := by
  have hbatch : ∀ m,
      expect (stepBatch typ dir m majs mins) (fun p ↦ f p.2.1 p.2.2.1 p.2.2.2) =
      expect (stepMaj typ dir m majs) fun p1 ↦
        expect (stepMin typ dir m mins) fun p2 ↦
          f (p1.2.1 ∪ p2.2.1) (p1.2.2.1 ++ p2.2.2.1) (p1.2.2.2 ++ p2.2.2.2) := by
    intro m
    simp only [stepBatch, expect_bindDist, expect_mapDist]
  have hpub :
      expect (pubStepBatch dir majs mins) (fun p ↦ expect (marksDist p.2) (fun ms ↦ f p.1 p.2 ms)) =
      expect (pubStepMaj dir majs) fun p1 ↦
        expect (pubStepMin dir mins) fun p2 ↦
          expect (marksDist p1.2) fun ms1 ↦
            expect (marksDist p2.2) fun ms2 ↦
              f (p1.1 ∪ p2.1) (p1.2 ++ p2.2) (ms1 ++ ms2) := by
    simp only [pubStepBatch, expect_bindDist, expect_mapDist, expect_marksDist_append]
  simp_rw [hbatch]
  rw [hpub]
  match majs, mins with
  | [], [] =>
    simp only [stepMaj, stepMin, pubStepMaj, pubStepMin, expect_cons, expect_nil, add_zero, one_mul,
      Finset.empty_union, List.nil_append, marksDist]
    have h1 := expect_markDist_one typ
    have h2 : expect (markDist typ) (fun _ ↦ f ∅ [] []) = expect (markDist typ) (fun _ ↦ 1) * f ∅ [] [] := by
      rw [← expect_mul_const]; simp
    rw [h2, h1, one_mul]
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
                (minKernel typ m.isW (colMark (!dir) (favorableMin m) c0 c1) outMin : ℝ)) *
              match outMin.toOption with
              | none => f ∅ [] []
              | some mm => f {ym} [⟨ym, !dir, .L⟩] [mm])) =
        ∑ outMin : Mark0, (targetLaw .L outMin : ℝ) *
          match outMin.toOption with
          | none => f ∅ [] []
          | some mm => f {ym} [⟨ym, !dir, .L⟩] [mm] := by
      refine Finset.sum_congr rfl fun outMin _ ↦ ?_
      have hpush := congrArg (Rat.cast (K := ℝ)) (min1_pushforward typ dir outMin)
      push_cast at hpush
      rw [← hpush, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; ring
    rw [hsum]
    have h4 : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
    rw [h4]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      reduceCtorEq, or_self, not_false_eq_true, Mark0.toOption, ← add_assoc]
    simpa [pubStepMin, expect_cons, expect_nil, add_zero, one_mul, marksDist] using
      expect_targetLaw_single ym (!dir) .L f
  | [y1], [] =>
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
              | some m1 => f {y1} [⟨y1, dir, .F⟩] [m1])) =
        ∑ outMaj : Mark0, (targetLaw .F outMaj : ℝ) *
          match outMaj.toOption with
          | none => f ∅ [] []
          | some m1 => f {y1} [⟨y1, dir, .F⟩] [m1] := by
      refine Finset.sum_congr rfl fun outMaj _ ↦ ?_
      have hpush := congrArg (Rat.cast (K := ℝ)) (maj1_pushforward typ dir outMaj)
      push_cast at hpush
      rw [← hpush, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; ring
    rw [hsum]
    have h4 : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
    rw [h4]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      reduceCtorEq, or_self, not_false_eq_true, Mark0.toOption, ← add_assoc]
    simpa [pubStepMaj, expect_cons, expect_nil, add_zero, one_mul, marksDist] using
      expect_targetLaw_single y1 dir .F f
  | [y1], [ym] =>
    rw [expect_markDist]
    have hstep_m : ∀ m : Mark,
        (expect (stepMaj typ dir m [y1]) fun p1 ↦
          expect (stepMin typ dir m [ym]) fun p2 ↦
            f (p1.2.1 ∪ p2.2.1) (p1.2.2.1 ++ p2.2.2.1) (p1.2.2.2 ++ p2.2.2.2)) =
        ∑ outMaj : Mark0,
          (∑ b0 : Bool, ∑ b1 : Bool,
            (colProb b0 b1 : ℝ) *
              (maj1Kernel typ (colMark dir (favorableMaj m) b0 b1) outMaj : ℝ)) *
          (match outMaj.toOption with
           | none => expect (stepMin typ dir m [ym])
               fun p2 ↦ f (∅ ∪ p2.2.1) ([] ++ p2.2.2.1) ([] ++ p2.2.2.2)
           | some m1 => expect (stepMin typ dir m [ym])
               fun p2 ↦ f ({y1} ∪ p2.2.1) ([⟨y1, dir, .F⟩] ++ p2.2.2.1) ([m1] ++ p2.2.2.2)) :=
      fun m ↦ stepMaj_one_eval typ dir m y1 (fun S1 q1 m1 ↦
        expect (stepMin typ dir m [ym]) fun p2 ↦ f (S1 ∪ p2.2.1) (q1 ++ p2.2.2.1) (m1 ++ p2.2.2.2))
    simp_rw [hstep_m]
    have hlhs :
        (∑ m : Mark, (typeLaw typ m : ℝ) *
          ∑ outMaj : Mark0,
            (∑ b0 : Bool, ∑ b1 : Bool,
              (colProb b0 b1 : ℝ) *
                (maj1Kernel typ (colMark dir (favorableMaj m) b0 b1) outMaj : ℝ)) *
            (match outMaj.toOption with
             | none => expect (stepMin typ dir m [ym])
                 fun p2 ↦ f (∅ ∪ p2.2.1) ([] ++ p2.2.2.1) ([] ++ p2.2.2.2)
             | some m1 => expect (stepMin typ dir m [ym])
                 fun p2 ↦ f ({y1} ∪ p2.2.1) ([⟨y1, dir, .F⟩] ++ p2.2.2.1) ([m1] ++ p2.2.2.2))) =
        ∑ outMaj : Mark0, ∑ outMin : Mark0,
          (targetLaw .F outMaj : ℝ) * (targetLaw .L outMin : ℝ) *
            (match outMaj.toOption, outMin.toOption with
             | none, none => f ∅ [] []
             | some m1, none => f {y1} [⟨y1, dir, .F⟩] [m1]
             | none, some mm => f {ym} [⟨ym, !dir, .L⟩] [mm]
             | some m1, some mm => f ({y1} ∪ {ym}) [⟨y1, dir, .F⟩, ⟨ym, !dir, .L⟩] [m1, mm]) := by
      have hinner : ∀ (m : Mark) (outMaj : Mark0),
          (match outMaj.toOption with
           | none => expect (stepMin typ dir m [ym])
               fun p2 ↦ f (∅ ∪ p2.2.1) ([] ++ p2.2.2.1) ([] ++ p2.2.2.2)
           | some m1 => expect (stepMin typ dir m [ym])
               fun p2 ↦ f ({y1} ∪ p2.2.1) ([⟨y1, dir, .F⟩] ++ p2.2.2.1) ([m1] ++ p2.2.2.2)) =
          ∑ outMin : Mark0,
            (∑ c0 : Bool, ∑ c1 : Bool,
              (colProb c0 c1 : ℝ) *
                (minKernel typ m.isW (colMark (!dir) (favorableMin m) c0 c1) outMin : ℝ)) *
            (match outMaj.toOption, outMin.toOption with
             | none, none => f ∅ [] []
             | some m1, none => f {y1} [⟨y1, dir, .F⟩] [m1]
             | none, some mm => f {ym} [⟨ym, !dir, .L⟩] [mm]
             | some m1, some mm => f ({y1} ∪ {ym}) [⟨y1, dir, .F⟩, ⟨ym, !dir, .L⟩] [m1, mm]) := by
        intro m outMaj
        cases outMaj
        · simp only [Mark0.toOption]
          rw [stepMin_one_eval typ dir m ym (fun S2 q2 m2 ↦ f (∅ ∪ S2) ([] ++ q2) ([] ++ m2))]
          refine Finset.sum_congr rfl fun outMin _ ↦ ?_; cases outMin <;> simp [Mark0.toOption]
        · simp only [Mark0.toOption]
          rw [stepMin_one_eval typ dir m ym (fun S2 q2 m2 ↦ f ({y1} ∪ S2) ([QItem.mk y1 dir .F] ++ q2) ([Mark.W] ++ m2))]
          refine Finset.sum_congr rfl fun outMin _ ↦ ?_; cases outMin <;> simp [Mark0.toOption]
        · simp only [Mark0.toOption]
          rw [stepMin_one_eval typ dir m ym (fun S2 q2 m2 ↦ f ({y1} ∪ S2) ([QItem.mk y1 dir .F] ++ q2) ([Mark.S] ++ m2))]
          refine Finset.sum_congr rfl fun outMin _ ↦ ?_; cases outMin <;> simp [Mark0.toOption]
        · simp only [Mark0.toOption]
          rw [stepMin_one_eval typ dir m ym (fun S2 q2 m2 ↦ f ({y1} ∪ S2) ([QItem.mk y1 dir .F] ++ q2) ([Mark.C] ++ m2))]
          refine Finset.sum_congr rfl fun outMin _ ↦ ?_; cases outMin <;> simp [Mark0.toOption]
      have hrew :
          (∑ m : Mark, (typeLaw typ m : ℝ) *
            ∑ outMaj : Mark0,
              (∑ b0 : Bool, ∑ b1 : Bool,
                (colProb b0 b1 : ℝ) *
                  (maj1Kernel typ (colMark dir (favorableMaj m) b0 b1) outMaj : ℝ)) *
              (match outMaj.toOption with
               | none => expect (stepMin typ dir m [ym])
                   fun p2 ↦ f (∅ ∪ p2.2.1) ([] ++ p2.2.2.1) ([] ++ p2.2.2.2)
               | some m1 => expect (stepMin typ dir m [ym])
                   fun p2 ↦ f ({y1} ∪ p2.2.1) ([⟨y1, dir, .F⟩] ++ p2.2.2.1) ([m1] ++ p2.2.2.2))) =
          ∑ m : Mark, ∑ outMaj : Mark0, ∑ outMin : Mark0,
            (typeLaw typ m : ℝ) *
              ((∑ b0 : Bool, ∑ b1 : Bool,
                (colProb b0 b1 : ℝ) *
                  (maj1Kernel typ (colMark dir (favorableMaj m) b0 b1) outMaj : ℝ)) *
              ((∑ c0 : Bool, ∑ c1 : Bool,
                (colProb c0 c1 : ℝ) *
                  (minKernel typ m.isW (colMark (!dir) (favorableMin m) c0 c1) outMin : ℝ)) *
              (match outMaj.toOption, outMin.toOption with
               | none, none => f ∅ [] []
               | some m1, none => f {y1} [⟨y1, dir, .F⟩] [m1]
               | none, some mm => f {ym} [⟨ym, !dir, .L⟩] [mm]
               | some m1, some mm => f ({y1} ∪ {ym}) [⟨y1, dir, .F⟩, ⟨ym, !dir, .L⟩] [m1, mm]))) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun outMaj _ ↦ ?_
        rw [hinner m outMaj, Finset.mul_sum, Finset.mul_sum]
      rw [hrew, Finset.sum_comm]
      refine Finset.sum_congr rfl fun outMaj _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun outMin _ ↦ ?_
      have hpush := congrArg (Rat.cast (K := ℝ)) (maj1_min1_pushforward typ dir outMaj outMin)
      push_cast at hpush
      rw [← hpush, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; ring
    rw [hlhs]
    have h4 : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
    simp only [h4, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      reduceCtorEq, or_self, not_false_eq_true, Mark0.toOption, targetLaw, pubStepMaj, pubStepMin,
      marksDist, expect_bindDist, expect_mapDist, markDist, expect_cons, expect_nil,
      Finset.empty_union, Finset.union_empty, List.nil_append, List.append_nil, add_zero, one_mul,
      List.cons_append]
    push_cast
    ring
  | [y1, y2], [] =>
    have hF : typ = .F := by
      cases typ
      · rfl
      · exfalso; have := hL rfl; simp at this
    subst hF
    simp only [stepMin, pubStepMin, expect_cons, expect_nil, add_zero, one_mul,
      Finset.union_empty, List.append_nil, marksDist]
    simp_rw [stepMaj_two_eval, expect_markDist, Finset.mul_sum]
    rw [← expect_pairTargetOrd_eq y1 y2 dir f]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun out1 _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun out2 _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ord _ ↦ ?_
    have hpush := congrArg (Rat.cast (K := ℝ)) (maj2_pushforward dir out1 out2 ord)
    push_cast at hpush
    rw [← hpush, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; ring
  | [y1, y2], [ym] =>
    have hF : typ = .F := by
      cases typ
      · rfl
      · exfalso; have := hL rfl; simp at this
    subst hF
    rw [expect_markDist]
    have hstep_m : ∀ m : Mark,
        (expect (stepMaj .F dir m [y1, y2]) fun p1 ↦
          expect (stepMin .F dir m [ym]) fun p2 ↦
            f (p1.2.1 ∪ p2.2.1) (p1.2.2.1 ++ p2.2.2.1) (p1.2.2.2 ++ p2.2.2.2)) =
        ∑ out1 : Mark0, ∑ out2 : Mark0, ∑ ord : Bool,
          (∑ b0 : Bool, ∑ b1 : Bool, ∑ c0 : Bool, ∑ c1 : Bool,
            (colProb b0 b1 : ℝ) * (colProb c0 c1 : ℝ) *
              (pairKernel (colMark dir (favorableMaj m) b0 b1)
                (colMark dir (favorableMaj m) c0 c1) out1 out2 ord : ℝ)) *
          expect (stepMin .F dir m [ym])
            (fun p2 ↦ f ((pairOutEntry y1 y2 dir out1 out2 ord).1 ∪ p2.2.1)
              ((pairOutEntry y1 y2 dir out1 out2 ord).2.1 ++ p2.2.2.1)
              ((pairOutEntry y1 y2 dir out1 out2 ord).2.2 ++ p2.2.2.2)) :=
      fun m ↦ stepMaj_two_eval dir m y1 y2 (fun S1 q1 m1 ↦
        expect (stepMin .F dir m [ym]) fun p2 ↦ f (S1 ∪ p2.2.1) (q1 ++ p2.2.2.1) (m1 ++ p2.2.2.2))
    simp_rw [hstep_m]
    have hinner : ∀ m out1 out2 ord,
        expect (stepMin .F dir m [ym])
          (fun p2 ↦ f ((pairOutEntry y1 y2 dir out1 out2 ord).1 ∪ p2.2.1)
            ((pairOutEntry y1 y2 dir out1 out2 ord).2.1 ++ p2.2.2.1)
            ((pairOutEntry y1 y2 dir out1 out2 ord).2.2 ++ p2.2.2.2)) =
        ∑ outMin : Mark0,
          (∑ d0 : Bool, ∑ d1 : Bool,
            (colProb d0 d1 : ℝ) *
              (minKernel .F m.isW (colMark (!dir) (favorableMin m) d0 d1) outMin : ℝ)) *
          (match outMin.toOption with
           | none => f (pairOutEntry y1 y2 dir out1 out2 ord).1
               (pairOutEntry y1 y2 dir out1 out2 ord).2.1
               (pairOutEntry y1 y2 dir out1 out2 ord).2.2
           | some mm => f ((pairOutEntry y1 y2 dir out1 out2 ord).1 ∪ {ym})
               ((pairOutEntry y1 y2 dir out1 out2 ord).2.1 ++ [⟨ym, !dir, .L⟩])
               ((pairOutEntry y1 y2 dir out1 out2 ord).2.2 ++ [mm])) := by
      intro m out1 out2 ord
      rw [stepMin_one_eval .F dir m ym (fun S2 q2 m2 ↦
        f ((pairOutEntry y1 y2 dir out1 out2 ord).1 ∪ S2)
          ((pairOutEntry y1 y2 dir out1 out2 ord).2.1 ++ q2)
          ((pairOutEntry y1 y2 dir out1 out2 ord).2.2 ++ m2))]
      refine Finset.sum_congr rfl fun outMin _ ↦ ?_
      cases outMin <;> simp [Mark0.toOption]
    have hrew :
        (∑ m : Mark, (typeLaw .F m : ℝ) *
          ∑ out1 : Mark0, ∑ out2 : Mark0, ∑ ord : Bool,
            (∑ b0 : Bool, ∑ b1 : Bool, ∑ c0 : Bool, ∑ c1 : Bool,
              (colProb b0 b1 : ℝ) * (colProb c0 c1 : ℝ) *
                (pairKernel (colMark dir (favorableMaj m) b0 b1)
                  (colMark dir (favorableMaj m) c0 c1) out1 out2 ord : ℝ)) *
            expect (stepMin .F dir m [ym])
              (fun p2 ↦ f ((pairOutEntry y1 y2 dir out1 out2 ord).1 ∪ p2.2.1)
                ((pairOutEntry y1 y2 dir out1 out2 ord).2.1 ++ p2.2.2.1)
                ((pairOutEntry y1 y2 dir out1 out2 ord).2.2 ++ p2.2.2.2))) =
        ∑ m : Mark, ∑ out1 : Mark0, ∑ out2 : Mark0, ∑ ord : Bool, ∑ outMin : Mark0,
          (typeLaw .F m : ℝ) *
            ((∑ b0 : Bool, ∑ b1 : Bool, ∑ c0 : Bool, ∑ c1 : Bool,
              (colProb b0 b1 : ℝ) * (colProb c0 c1 : ℝ) *
                (pairKernel (colMark dir (favorableMaj m) b0 b1)
                  (colMark dir (favorableMaj m) c0 c1) out1 out2 ord : ℝ)) *
            ((∑ d0 : Bool, ∑ d1 : Bool,
              (colProb d0 d1 : ℝ) *
                (minKernel .F m.isW (colMark (!dir) (favorableMin m) d0 d1) outMin : ℝ)) *
            (match outMin.toOption with
             | none => f (pairOutEntry y1 y2 dir out1 out2 ord).1
                 (pairOutEntry y1 y2 dir out1 out2 ord).2.1
                 (pairOutEntry y1 y2 dir out1 out2 ord).2.2
             | some mm => f ((pairOutEntry y1 y2 dir out1 out2 ord).1 ∪ {ym})
                 ((pairOutEntry y1 y2 dir out1 out2 ord).2.1 ++ [⟨ym, !dir, .L⟩])
                 ((pairOutEntry y1 y2 dir out1 out2 ord).2.2 ++ [mm])))) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun out1 _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun out2 _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ord _ ↦ ?_
      rw [hinner m out1 out2 ord, Finset.mul_sum, Finset.mul_sum]
    rw [hrew, Finset.sum_comm]
    trans (∑ out1 : Mark0, ∑ out2 : Mark0, ∑ ord : Bool, ∑ outMin : Mark0,
      (pairTargetOrd out1 out2 ord : ℝ) * (targetLaw .L outMin : ℝ) *
        (match outMin.toOption with
         | none => f (pairOutEntry y1 y2 dir out1 out2 ord).1
             (pairOutEntry y1 y2 dir out1 out2 ord).2.1
             (pairOutEntry y1 y2 dir out1 out2 ord).2.2
         | some mm => f ((pairOutEntry y1 y2 dir out1 out2 ord).1 ∪ {ym})
             ((pairOutEntry y1 y2 dir out1 out2 ord).2.1 ++ [⟨ym, !dir, .L⟩])
             ((pairOutEntry y1 y2 dir out1 out2 ord).2.2 ++ [mm])))
    · refine Finset.sum_congr rfl fun out1 _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun out2 _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ord _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun outMin _ ↦ ?_
      have hpush := congrArg (Rat.cast (K := ℝ)) (maj2_min1_pushforward dir out1 out2 outMin ord)
      push_cast at hpush
      rw [← hpush, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; ring
    · -- Now simplify the RHS using `expect_pairTargetOrd_eq` and `expect_targetLaw_single`
      have hmin_eq : ∀ S q ms,
          (∑ outMin : Mark0, (targetLaw .L outMin : ℝ) *
            match outMin.toOption with
            | none => f S q ms
            | some mm => f (S ∪ {ym}) (q ++ [⟨ym, !dir, .L⟩]) (ms ++ [mm])) =
          expect (pubStepMin dir [ym]) fun p2 ↦
            expect (marksDist p2.2) fun ms2 ↦ f (S ∪ p2.1) (q ++ p2.2) (ms ++ ms2) := by
        intro S q ms
        have h4 : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
        rw [h4]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          reduceCtorEq, or_self, not_false_eq_true, Mark0.toOption, targetLaw, pubStepMin,
          marksDist, expect_bindDist, expect_mapDist, markDist, expect_cons, expect_nil,
          Finset.union_empty, List.append_nil, add_zero, one_mul]
        push_cast
        ring
      have hstep1 :
          (∑ out1 : Mark0, ∑ out2 : Mark0, ∑ ord : Bool, ∑ outMin : Mark0,
            (pairTargetOrd out1 out2 ord : ℝ) * (targetLaw .L outMin : ℝ) *
              match outMin.toOption with
              | none => f (pairOutEntry y1 y2 dir out1 out2 ord).1
                  (pairOutEntry y1 y2 dir out1 out2 ord).2.1
                  (pairOutEntry y1 y2 dir out1 out2 ord).2.2
              | some mm => f ((pairOutEntry y1 y2 dir out1 out2 ord).1 ∪ {ym})
                  ((pairOutEntry y1 y2 dir out1 out2 ord).2.1 ++ [⟨ym, !dir, .L⟩])
                  ((pairOutEntry y1 y2 dir out1 out2 ord).2.2 ++ [mm])) =
          ∑ out1 : Mark0, ∑ out2 : Mark0, ∑ ord : Bool,
            (pairTargetOrd out1 out2 ord : ℝ) *
              expect (pubStepMin dir [ym]) fun p2 ↦
                expect (marksDist p2.2) fun ms2 ↦
                  f ((pairOutEntry y1 y2 dir out1 out2 ord).1 ∪ p2.1)
                    ((pairOutEntry y1 y2 dir out1 out2 ord).2.1 ++ p2.2)
                    ((pairOutEntry y1 y2 dir out1 out2 ord).2.2 ++ ms2) := by
        refine Finset.sum_congr rfl fun out1 _ ↦ Finset.sum_congr rfl fun out2 _ ↦
          Finset.sum_congr rfl fun ord _ ↦ ?_
        rw [← hmin_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun outMin _ ↦ ?_; ring
      rw [hstep1, expect_pairTargetOrd_eq y1 y2 dir (fun S1 q1 ms1 ↦
        expect (pubStepMin dir [ym]) fun p2 ↦
          expect (marksDist p2.2) fun ms2 ↦ f (S1 ∪ p2.1) (q1 ++ p2.2) (ms1 ++ ms2))]
      congr 1; funext ⟨S1, q1⟩
      -- Swap `expect (marksDist q1)` and `expect (pubStepMin dir [ym])`
      simp only [pubStepMin, expect_cons, expect_nil, add_zero]
      induction marksDist q1 with
      | nil => simp [expect]
      | cons x xs ih => simp only [expect_cons, ih]; ring
  | _ :: _ :: _ :: _, _ => simp at hmaj
  | _, _ :: _ :: _ => simp at hmin

end SquareSite.Comparison.TwoType
