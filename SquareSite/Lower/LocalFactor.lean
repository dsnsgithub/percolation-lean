module

public import SquareSite.Core.Base
public import SquareSite.Lower.LocalRule
public import SquareSite.Lower.HistoryModel
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! Local factorization of the hidden DFS transition rule and the root monotone coupling.

For any shape `(m, k) ∈ shapes`, parent state `a ∈ {weak, strong, both}`, orientation `o`,
and recorded mask `y`, integrating `stepProbFromCols` over all failed child columns `i ∉ y`
yields `recordFactor` times the product of the connecting/retention indicators of the
successful children `i ∈ y`.

We also construct `rootTable`, an explicit 4-bit monotone coupling on the root neighbourhood
`{(1,0), (0,1), (-1,0), (0,-1)}` between `Bernoulli(q₀Rat)^4` and `Bernoulli(1 - q₀Rat^2)^4`. -/

@[expose] public section

namespace SquareSite.Comparison.Local

open Finset

abbrev q₀Rat : ℚ := 5592361 / 10000000
abbrev h₀Rat : ℚ := 54253476 / 100000000
abbrev p₀Rat : ℚ := 1 - q₀Rat

/-- Natural two-layer connection indicator for a majority child of parent column `x`. -/
def majEdge (o : Bool) (x c : Column) : ℚ :=
  if connects o x c then 1 else 0

/-- Natural connection and retention factor for a minority child of parent column `x`. -/
def minEdge (o : Bool) (h : ℚ) (x c : Column) : ℚ :=
  if connects (!o) x c then (if restrictedChild o c then h else 1) else 0

/-- Edge factor between nonempty parent state `a_par` and child state `a_c`, written
independently of the parent's incoming orientation `o_par`. -/
def parentEdge (isMin : Bool) (h : ℚ) (a_par a_c : Parent) : ℚ :=
  if !isMin then (if a_par = .weak ∧ a_c = .strong then 0 else 1)
  else (if a_c = .strong then (if a_par = .strong then 0 else h) else 1)

theorem columnMass_parentColumn (q : ℚ) (a : Parent) (o : Bool) :
    columnMass q (parentColumn a o) =
      match a with
      | .weak => (1 - q) * q
      | .strong => (1 - q) * q
      | .both => (1 - q) ^ 2 := by
  cases a <;> cases o <;> simp [parentColumn, columnMass] <;> ring

theorem connects_false_right (o : Bool) (x : Column) : connects o x (false, false) = false := by
  rcases x with ⟨b1, b2⟩
  cases o <;> cases b1 <;> cases b2 <;> simp [connects]

theorem connects_root_iff (c : Column) :
    connects true (true, true) c = (c.1 || c.2) := by
  rcases c with ⟨b1, b2⟩
  cases b1 <;> cases b2 <;> simp [connects]

theorem majEdge_parentColumn :
    ∀ a_par ∈ ({.weak, .strong, .both} : Finset Parent),
      ∀ a_c ∈ ({.weak, .strong, .both} : Finset Parent),
        ∀ o ∈ ({true, false} : Finset Bool),
          majEdge o (parentColumn a_par o) (parentColumn a_c o) =
            parentEdge false 1 a_par a_c := by
  decide

theorem minEdge_parentColumn (h : ℚ) (a_par a_c : Parent) (o : Bool) :
    minEdge o h (parentColumn a_par o) (parentColumn a_c (!o)) =
      parentEdge true h a_par a_c := by
  cases a_par <;> cases a_c <;> cases o <;>
    simp [minEdge, parentEdge, parentColumn, connects, restrictedChild]

theorem parentColumn_mem_ne {c : Column} (hc : c ≠ (false, false)) (o : Bool) :
    ∃ a : Parent, parentColumn a o = c := by
  rcases c with ⟨b1, b2⟩
  cases o <;> cases b1 <;> cases b2
  · exact absurd rfl hc
  · exact ⟨.strong, rfl⟩
  · exact ⟨.weak, rfl⟩
  · exact ⟨.both, rfl⟩
  · exact absurd rfl hc
  · exact ⟨.weak, rfl⟩
  · exact ⟨.strong, rfl⟩
  · exact ⟨.both, rfl⟩

/-- Probability mass of emitting record `y` given fixed parent state `a`, orientation `o`, and
fixed child column list `cs`. -/
def stepProbFromCols (H : ℚ) (cfg : Settings) (s : Shape) (a : Parent) (o : Bool)
    (cs : List Column) (y : Mask) : ℚ :=
  let m := s.majority
  let x := parentColumn a o
  let child := fun i ↦ cs.getD i (false, false)
  let nat := fun i ↦ connects o x (child i)
  let r : Option Bool := if s.minority then some (connects (!o) x (child m)) else none
  ((majorityOutcomes m nat (discard a r cfg)).map fun (M, wm) ↦
    let h := retention H m M.card
    let mins : List (Mask × ℚ) :=
      if r = some true then
        (if restrictedChild o (child m) then [({m}, h), (∅, 1 - h)] else [({m}, 1)])
      else [(∅, 1)]
    (mins.map fun (Mi, wi) ↦ if M ∪ Mi = y then wm * wi else 0).sum).sum

private theorem majorityOutcomes_congr (m : ℕ) {n₁ n₂ : ℕ → Bool} {d₁ d₂ : ℚ}
    (hn : ∀ i < m, n₁ i = n₂ i) (hd : d₁ = d₂) :
    majorityOutcomes m n₁ d₁ = majorityOutcomes m n₂ d₂ := by
  subst hd
  unfold majorityOutcomes
  by_cases hm2 : m = 2
  · subst hm2
    have h0 : n₁ 0 = n₂ 0 := hn 0 (by omega)
    have h1 : n₁ 1 = n₂ 1 := hn 1 (by omega)
    rw [h0, h1]
    split_ifs
    · rfl
    · congr 1; congr 1
      refine Finset.filter_congr fun i hi ↦ ?_
      rw [hn i (mem_range.mp hi)]
  · simp only [hm2, false_and, ↓reduceIte]
    congr 1; congr 1
    refine Finset.filter_congr fun i hi ↦ ?_
    rw [hn i (mem_range.mp hi)]

private theorem stepProbFromCols_trunc (H : ℚ) (cfg : Settings) (s : Shape) (_hs : s ∈ shapes)
    (a : Parent) (o : Bool) (cs : List Column) (y : Mask) :
    stepProbFromCols H cfg s a o ((List.range (s.majority + s.minority.toNat)).map
      (fun i ↦ cs.getD i (false, false))) y =
      stepProbFromCols H cfg s a o cs y := by
  rcases s with ⟨m, _ | _⟩
  · have hd : ∀ i < m, ((List.range (m + false.toNat)).map
        (fun j ↦ cs.getD j (false, false))).getD i (false, false) =
        cs.getD i (false, false) := fun i hi ↦ by simp [List.getD, hi]
    have hmaj : majorityOutcomes m
        (fun i ↦ connects o (parentColumn a o) (((List.range (m + false.toNat)).map
          (fun j ↦ cs.getD j (false, false))).getD i (false, false)))
        (discard a none cfg) =
        majorityOutcomes m (fun i ↦ connects o (parentColumn a o) (cs.getD i (false, false)))
          (discard a none cfg) :=
      majorityOutcomes_congr m (fun i hi ↦ by rw [hd i (mem_range.mp (mem_range.mpr hi))]) rfl
    unfold stepProbFromCols
    dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq]
    rw [hmaj]
  · have hd : ∀ i < m + 1, ((List.range (m + true.toNat)).map
        (fun j ↦ cs.getD j (false, false))).getD i (false, false) =
        cs.getD i (false, false) := fun i hi ↦ by simp [List.getD, hi]
    have hcm : ((List.range (m + true.toNat)).map
        (fun j ↦ cs.getD j (false, false))).getD m (false, false) =
        cs.getD m (false, false) := hd m (by omega)
    have hmaj : majorityOutcomes m
        (fun i ↦ connects o (parentColumn a o) (((List.range (m + true.toNat)).map
          (fun j ↦ cs.getD j (false, false))).getD i (false, false)))
        (discard a (some (connects (!o) (parentColumn a o)
          (((List.range (m + true.toNat)).map
            (fun j ↦ cs.getD j (false, false))).getD m (false, false)))) cfg) =
        majorityOutcomes m (fun i ↦ connects o (parentColumn a o) (cs.getD i (false, false)))
          (discard a (some (connects (!o) (parentColumn a o) (cs.getD m (false, false)))) cfg) := by
      refine majorityOutcomes_congr m (fun i hi ↦ ?_) ?_
      · rw [hd i (by omega)]
      · rw [hcm]
    unfold stepProbFromCols
    dsimp only
    simp only [↓reduceIte]
    rw [hmaj]
    refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
    simp only [hcm]

private theorem mem_columns (c : Column) : c ∈ columns := by
  rcases c with ⟨b1, b2⟩
  cases b1 <;> cases b2 <;> simp [columns]

private theorem map_range_mem_childTuples (n : ℕ) (f : ℕ → Column) :
    (List.range n).map f ∈ childTuples n := by
  induction n generalizing f with
  | zero => simp [childTuples]
  | succ k ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [childTuples, List.mem_flatMap, List.mem_map]
    exact ⟨_, ih (fun i ↦ f (i + 1)), f 0, mem_columns _, rfl⟩

theorem stepProbFromCols_nonneg (a : Parent) (o : Bool) (s : Shape) (cs : List Column) (y : Mask) :
    0 ≤ stepProbFromCols h₀Rat tunedSettings s a o cs y := by
  unfold stepProbFromCols
  refine List.sum_nonneg fun v hv ↦ ?_
  simp only [List.mem_map] at hv
  rcases hv with ⟨⟨M, wm⟩, hM, rfl⟩
  have hdisc : ∀ r, 0 ≤ discard a r tunedSettings ∧ discard a r tunedSettings ≤ 1 / 2 := fun r ↦ by
    cases a <;> rcases r with _ | (_ | _) <;> simp [discard, tunedSettings] <;> norm_num
  have hwm : 0 ≤ wm := by
    unfold majorityOutcomes at hM
    by_cases hmin : s.minority = true
    · simp only [hmin, ↓reduceIte] at hM
      split_ifs at hM <;> simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hM
      · have hr := hdisc (some (connects (!o) (parentColumn a o) (cs.getD s.majority (false, false))))
        rcases hM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [hr.1, hr.2]
      · obtain ⟨_, rfl⟩ := hM; norm_num
    · have hminF : s.minority = false := Bool.eq_false_iff.mpr hmin
      simp only [hminF, Bool.false_eq_true, ↓reduceIte] at hM
      split_ifs at hM <;> simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hM
      · have hr := hdisc none
        rcases hM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [hr.1, hr.2]
      · obtain ⟨_, rfl⟩ := hM; norm_num
  refine List.sum_nonneg fun u hu ↦ ?_
  simp only [List.mem_map] at hu
  rcases hu with ⟨⟨Mi, wi⟩, hMi, rfl⟩
  have hret : 0 ≤ retention h₀Rat s.majority M.card ∧ retention h₀Rat s.majority M.card ≤ 1 := by
    unfold retention; split_ifs <;> norm_num [h₀Rat]
  have hwi : 0 ≤ wi := by
    by_cases hr : (if s.minority then some (connects (!o) (parentColumn a o) (cs.getD s.majority (false, false))) else none) = some true
    · simp only [hr, ↓reduceIte] at hMi
      split_ifs at hMi <;>
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hMi
      · rcases hMi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [hret.1, hret.2]
      · obtain ⟨_, rfl⟩ := hMi; norm_num
    · simp only [hr, ↓reduceIte, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hMi
      linarith [hMi.2]
  split_ifs
  · exact mul_nonneg hwm hwi
  · exact le_rfl

private theorem sum_stepProbFromCols_kernel :
    ∀ s ∈ shapes, ∀ a ∈ ({.weak, .strong, .both} : Finset Parent),
      ∀ o ∈ ({true, false} : Finset Bool),
        ∀ cs ∈ childTuples (s.majority + s.minority.toNat),
          ∑ y ∈ s.masks, stepProbFromCols h₀Rat tunedSettings s a o cs y = 1 := by
  decide +kernel

theorem sum_stepProbFromCols (a : Parent) (o : Bool) (s : Shape) (hs : s ∈ shapes)
    (cs : List Column) :
    ∑ y ∈ s.masks, stepProbFromCols h₀Rat tunedSettings s a o cs y = 1 := by
  have ha : a ∈ ({.weak, .strong, .both} : Finset Parent) := by cases a <;> decide
  have ho : o ∈ ({true, false} : Finset Bool) := by cases o <;> decide
  have hmem := map_range_mem_childTuples (s.majority + s.minority.toNat) (fun i ↦ cs.getD i (false, false))
  calc
    ∑ y ∈ s.masks, stepProbFromCols h₀Rat tunedSettings s a o cs y =
        ∑ y ∈ s.masks, stepProbFromCols h₀Rat tunedSettings s a o
          ((List.range (s.majority + s.minority.toNat)).map (fun i ↦ cs.getD i (false, false))) y := by
      refine sum_congr rfl fun y _ ↦ (stepProbFromCols_trunc h₀Rat tunedSettings s hs a o cs y).symm
    _ = 1 := sum_stepProbFromCols_kernel s hs a ha o ho _ hmem

private theorem majorityOutcomes_subset (m : ℕ) (nat : ℕ → Bool) (d : ℚ)
    {M : Mask} {wm : ℚ} (hp : (M, wm) ∈ majorityOutcomes m nat d) :
    M ⊆ Finset.range m := by
  unfold majorityOutcomes at hp
  split_ifs at hp with hm
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (simp only [hm.1]; decide)
  · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
    rw [hp.1]; exact filter_subset _ _

theorem stepProbFromCols_eq_zero_of_not_mem (a : Parent) (o : Bool) (s : Shape) (_hs : s ∈ shapes)
    (cs : List Column) {y : Mask} (hy : y ∉ s.masks) :
    stepProbFromCols h₀Rat tunedSettings s a o cs y = 0 := by
  have hm_all : ∀ p ∈ majorityOutcomes s.majority (fun i ↦ connects o (parentColumn a o) (cs.getD i (false, false)))
      (discard a (if s.minority then some (connects (!o) (parentColumn a o) (cs.getD s.majority (false, false))) else none)
        tunedSettings),
      p.1 ⊆ Finset.range s.majority := fun ⟨_, _⟩ hp ↦ majorityOutcomes_subset _ _ _ hp
  unfold stepProbFromCols
  refine List.sum_eq_zero fun v hv ↦ ?_
  simp only [List.mem_map] at hv
  rcases hv with ⟨⟨M, wm⟩, hM, rfl⟩
  have hMsub := hm_all (M, wm) hM
  refine List.sum_eq_zero fun u hu ↦ ?_
  simp only [List.mem_map] at hu
  rcases hu with ⟨⟨Mi, wi⟩, hMi, rfl⟩
  split_ifs with heq
  · exfalso; apply hy; rw [Shape.masks, mem_powerset, ← heq]
    refine union_subset (hMsub.trans (Finset.range_mono (by omega))) ?_
    by_cases hr : (if s.minority then some (connects (!o) (parentColumn a o) (cs.getD s.majority (false, false))) else none) = some true
    · have hmin : s.minority = true := by by_contra h; simp [h] at hr
      simp only [hr, ↓reduceIte] at hMi
      split_ifs at hMi
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hMi
        rcases hMi with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact singleton_subset_iff.mpr (mem_range.mpr (by simp [hmin]))
        · exact empty_subset _
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hMi
        dsimp only; rw [hMi.1]
        exact singleton_subset_iff.mpr (mem_range.mpr (by simp [hmin]))
    · simp only [hr, ↓reduceIte, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hMi
      dsimp only; rw [hMi.1]; exact empty_subset _
  · rfl

/-- Sum over failed slots `i ∉ y` of `∏_{i ∉ y} columnMass * stepProbFromCols`, holding
successful slots `i ∈ y` equal to `target i`. -/
def partialHiddenMass (q H : ℚ) (cfg : Settings) (s : Shape) (a : Parent) (o : Bool)
    (y : Mask) (target : ℕ → Column) : ℚ :=
  let n := s.majority + s.minority.toNat
  ((childTuples n).map fun cs ↦
    if (∀ i ∈ y, cs.getD i (false, false) = target i) then
      (∏ i ∈ (Finset.range n).filter (· ∉ y), columnMass q (cs.getD i (false, false))) *
        stepProbFromCols H cfg s a o cs y
    else 0).sum

/-- Product of natural-connection / minority-retention indicators over successful slots `i ∈ y`. -/
def succEdgeProd (H : ℚ) (s : Shape) (a : Parent) (o : Bool) (y : Mask) (target : ℕ → Column) : ℚ :=
  (∏ i ∈ (Finset.range s.majority).filter (· ∈ y), majEdge o (parentColumn a o) (target i)) *
    (if s.minority ∧ s.majority ∈ y then
      minEdge o (retention H s.majority (successes s y)) (parentColumn a o) (target s.majority)
    else 1)

private def slotVec (c0 c1 c2 : Column) : ℕ → Column
  | 0 => c0
  | 1 => c1
  | _ => c2

private def columnsFin : Finset Column :=
  {(false, false), (false, true), (true, false), (true, true)}

private theorem mem_columnsFin (c : Column) : c ∈ columnsFin := by
  rcases c with ⟨b1, b2⟩
  cases b1 <;> cases b2 <;> simp [columnsFin]

private theorem tuned_partialHidden_kernel :
    ∀ s ∈ shapes, ∀ a ∈ ({.weak, .strong, .both} : Finset Parent),
      ∀ o ∈ ({true, false} : Finset Bool),
        ∀ y ∈ s.masks,
          ∀ c0 ∈ (if 0 ∈ y then columnsFin else {(false, false)}),
            ∀ c1 ∈ (if 1 ∈ y then columnsFin else {(false, false)}),
              ∀ c2 ∈ (if 2 ∈ y then columnsFin else {(false, false)}),
                partialHiddenMass q₀Rat h₀Rat tunedSettings s a o y (slotVec c0 c1 c2) =
                  recordFactor q₀Rat (retention h₀Rat s.majority (successes s y))
                    s.majority (successes s y) (minorityBit s y) a tunedSettings *
                  succEdgeProd h₀Rat s a o y (slotVec c0 c1 c2) := by
  decide +kernel

private theorem partialHiddenMass_congr {q H : ℚ} {cfg : Settings} {s : Shape}
    {a : Parent} {o : Bool} {y : Mask} {t₁ t₂ : ℕ → Column}
    (ht : ∀ i ∈ y, t₁ i = t₂ i) :
    partialHiddenMass q H cfg s a o y t₁ = partialHiddenMass q H cfg s a o y t₂ := by
  unfold partialHiddenMass
  refine congrArg List.sum (List.map_congr_left fun cs _ ↦ ?_)
  have heq : (∀ i ∈ y, cs.getD i (false, false) = t₁ i) ↔
      (∀ i ∈ y, cs.getD i (false, false) = t₂ i) :=
    ⟨fun h i hi ↦ (h i hi).trans (ht i hi), fun h i hi ↦ (h i hi).trans (ht i hi).symm⟩
  simp only [heq]

private theorem succEdgeProd_congr {H : ℚ} {s : Shape} {a : Parent} {o : Bool}
    {y : Mask} (_hy : y ⊆ Finset.range (s.majority + s.minority.toNat)) {t₁ t₂ : ℕ → Column}
    (ht : ∀ i ∈ y, t₁ i = t₂ i) :
    succEdgeProd H s a o y t₁ = succEdgeProd H s a o y t₂ := by
  unfold succEdgeProd
  congr 1
  · refine prod_congr rfl fun i hi ↦ ?_
    rw [ht i (mem_filter.mp hi).2]
  · split_ifs with h
    · rw [ht s.majority h.2]
    · rfl

/-- Exact node factorization: integrating out the failed slots leaves `recordFactor` times the
successful-child edge indicators. -/
theorem tuned_partialHidden_eq (s : Shape) (hs : s ∈ shapes) (a : Parent)
    (o : Bool) (y : Mask) (hy : y ∈ s.masks) (target : ℕ → Column) :
    partialHiddenMass q₀Rat h₀Rat tunedSettings s a o y target =
      recordFactor q₀Rat (retention h₀Rat s.majority (successes s y)) s.majority (successes s y)
        (minorityBit s y) a tunedSettings *
      succEdgeProd h₀Rat s a o y target := by
  have hy_sub : y ⊆ Finset.range (s.majority + s.minority.toNat) := mem_powerset.mp hy
  have hn3 : s.majority + s.minority.toNat ≤ 3 := by
    simp only [shapes, mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide
  let c0 : Column := if 0 ∈ y then target 0 else (false, false)
  let c1 : Column := if 1 ∈ y then target 1 else (false, false)
  let c2 : Column := if 2 ∈ y then target 2 else (false, false)
  have hc0 : c0 ∈ (if 0 ∈ y then columnsFin else {(false, false)}) := by
    dsimp only [c0]; split_ifs <;> [exact mem_columnsFin _; simp]
  have hc1 : c1 ∈ (if 1 ∈ y then columnsFin else {(false, false)}) := by
    dsimp only [c1]; split_ifs <;> [exact mem_columnsFin _; simp]
  have hc2 : c2 ∈ (if 2 ∈ y then columnsFin else {(false, false)}) := by
    dsimp only [c2]; split_ifs <;> [exact mem_columnsFin _; simp]
  have ha : a ∈ ({.weak, .strong, .both} : Finset Parent) := by cases a <;> decide
  have ho : o ∈ ({true, false} : Finset Bool) := by cases o <;> decide
  have hslot : ∀ i ∈ y, slotVec c0 c1 c2 i = target i := by
    intro i hi
    have hi3 : i < 3 := lt_of_lt_of_le (Finset.mem_range.mp (hy_sub hi)) hn3
    interval_cases i
    · simp [slotVec, c0, hi]
    · simp [slotVec, c1, hi]
    · simp [slotVec, c2, hi]
  rw [← partialHiddenMass_congr hslot, ← succEdgeProd_congr hy_sub hslot]
  exact tuned_partialHidden_kernel s hs a ha o ho y hy c0 hc0 c1 hc1 c2 hc2

def colOfBits (η : Finset (ℕ × Fin 2)) (i : ℕ) : Column :=
  (decide ((i, 0) ∈ η), decide ((i, 1) ∈ η))

private def consBits (c : Column) (η : Finset (ℕ × Fin 2)) : Finset (ℕ × Fin 2) :=
  (if c.1 then {(0, 0)} else ∅) ∪ (if c.2 then {(0, 1)} else ∅) ∪
    η.image (fun p ↦ (p.1 + 1, p.2))

private def tailBits (η : Finset (ℕ × Fin 2)) : Finset (ℕ × Fin 2) :=
  (η.filter fun p ↦ 0 < p.1).image fun p ↦ (p.1 - 1, p.2)

private theorem mem_consBits_zero (c : Column) (η : Finset (ℕ × Fin 2)) :
    colOfBits (consBits c η) 0 = c := by
  ext <;> simp [colOfBits, consBits] <;> cases c.1 <;> cases c.2 <;> simp

private theorem colOfBits_consBits_succ (c : Column) (η : Finset (ℕ × Fin 2)) (i : ℕ) :
    colOfBits (consBits c η) (i + 1) = colOfBits η i := by
  ext <;> simp [colOfBits, consBits] <;> cases c.1 <;> cases c.2 <;> simp

theorem childTuples_sum_eq_powerset (n : ℕ) (F : List Column → ℝ) :
    ((childTuples n).map F).sum =
      ∑ η ∈ ((Finset.range n) ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
        F ((List.range n).map (colOfBits η)) := by
  induction n generalizing F with
  | zero =>
    simp [childTuples]
  | succ k ih =>
    simp only [childTuples, List.map_flatMap, List.map_map, Function.comp_def]
    have hflat : ∀ (xs : List (List Column)) (f : List Column → List ℝ),
        (xs.flatMap f).sum = (xs.map fun t ↦ (f t).sum).sum := by
      intro xs f
      induction xs with
      | nil => simp
      | cons a as ih' => simp [List.sum_append, ih']
    rw [hflat]
    have hlhs : ((childTuples k).map fun t ↦ (columns.map fun c ↦ F (c :: t)).sum).sum =
        ∑ cs_pair ∈ ((({(false, false), (false, true), (true, false), (true, true)} : Finset Column)) ×ˢ
          ((Finset.range k) ×ˢ (Finset.univ : Finset (Fin 2))).powerset),
          F (cs_pair.1 :: ((List.range k).map (colOfBits cs_pair.2))) := by
      have hsum_cols : ∀ t : List Column,
          (columns.map fun c ↦ F (c :: t)).sum =
            ∑ c ∈ ({(false, false), (false, true), (true, false), (true, true)} : Finset Column), F (c :: t) := by
        intro t
        simp [columns]
      simp_rw [hsum_cols]
      rw [ih (fun t ↦ ∑ c ∈ ({(false, false), (false, true), (true, false), (true, true)} : Finset Column), F (c :: t))]
      rw [sum_comm, ← sum_product']
    rw [hlhs]
    refine sum_nbij' (fun ⟨c, η⟩ ↦ consBits c η) (fun η ↦ (colOfBits η 0, tailBits η)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨c, η⟩ h
      simp only [mem_product, mem_powerset, mem_insert, mem_singleton] at h ⊢
      rintro ⟨i, j⟩ hij
      simp only [consBits, mem_union, mem_image, mem_ite, notMem_empty] at hij
      rcases hij with (h0 | h1) | ⟨⟨i', j'⟩, hi', h_eq⟩
      · cases hc1 : c.1 <;> simp [hc1] at h0
        obtain ⟨rfl, rfl⟩ := h0; simp
      · cases hc2 : c.2 <;> simp [hc2] at h1
        obtain ⟨rfl, rfl⟩ := h1; simp
      · have hi1 := h.2 hi'
        simp only [mem_product, mem_range, mem_univ, and_true] at hi1
        rw [← h_eq]
        simp only [mem_product, mem_range, mem_univ, and_true]
        omega
    · intro η hη
      have hη' := mem_powerset.mp hη
      simp only [mem_product, mem_powerset, mem_insert, mem_singleton]
      refine ⟨?_, fun ⟨i, j⟩ hij ↦ ?_⟩
      · by_cases hb1 : (0, (0 : Fin 2)) ∈ η <;> by_cases hb2 : (0, (1 : Fin 2)) ∈ η <;>
          simp [colOfBits, hb1, hb2]
      · simp only [tailBits, mem_image, mem_filter] at hij
        rcases hij with ⟨⟨i', j'⟩, ⟨hi', hpos⟩, heq⟩
        have := hη' hi'
        simp only [mem_product, mem_range, mem_univ, and_true] at this ⊢
        cases heq; omega
    · rintro ⟨c, η⟩ h
      simp only [mem_product, mem_powerset] at h
      refine Prod.ext (mem_consBits_zero c η) ?_
      ext ⟨i, j⟩
      simp only [tailBits, consBits, mem_image, mem_filter, mem_union]
      constructor
      · rintro ⟨⟨i', j'⟩, ⟨(h0 | h1) | ⟨⟨a, b⟩, ha, heq⟩, hpos⟩, heq2⟩
        · exfalso; split_ifs at h0 <;> simp only [mem_singleton, notMem_empty, Prod.ext_iff] at h0
          dsimp only at hpos; omega
        · exfalso; split_ifs at h1 <;> simp only [mem_singleton, notMem_empty, Prod.ext_iff] at h1
          dsimp only at hpos; omega
        · cases heq; cases heq2; simpa using ha
      · intro hi
        refine ⟨(i + 1, j), ⟨Or.inr ⟨(i, j), hi, rfl⟩, by omega⟩, by simp⟩
    · intro η hη
      ext ⟨i, j⟩
      simp only [consBits, tailBits, colOfBits, mem_union, mem_image, mem_filter]
      constructor
      · rintro ((h0 | h1) | ⟨⟨a, b⟩, ⟨⟨a', b'⟩, ⟨ha', hpos⟩, heq1⟩, heq2⟩)
        · by_cases hb0 : (0, (0 : Fin 2)) ∈ η
          · simp [hb0] at h0; obtain ⟨rfl, rfl⟩ := h0; exact hb0
          · simp [hb0] at h0
        · by_cases hb1 : (0, (1 : Fin 2)) ∈ η
          · simp [hb1] at h1; obtain ⟨rfl, rfl⟩ := h1; exact hb1
          · simp [hb1] at h1
        · cases heq1; cases heq2
          dsimp only at hpos ⊢
          have hsub : (a' - 1 + 1, b') = (a', b') := Prod.ext (Nat.sub_add_cancel hpos) rfl
          rwa [hsub]
      · intro hij
        by_cases hi0 : i = 0
        · subst hi0
          rcases j with ⟨j, hj⟩
          interval_cases j
          · left; left; change (0, (0 : Fin 2)) ∈ η at hij; simp [hij]
          · left; right; change (0, (1 : Fin 2)) ∈ η at hij; simp [hij]
        · right
          refine ⟨(i - 1, j), ⟨(i, j), ⟨hij, Nat.pos_of_ne_zero hi0⟩, rfl⟩, ?_⟩
          exact Prod.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hi0)) rfl
    · rintro ⟨c, η⟩ _
      dsimp only
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, mem_consBits_zero]
      simp only [Function.comp_def, colOfBits_consBits_succ]

/-- General powerset-indicator factorization over any finite set. -/
theorem prod_powerset_bool {α : Type*} [DecidableEq α] (S : Finset α) (g : α → Bool → ℝ) :
    ∑ a ∈ S.powerset, ∏ v ∈ S, g v (decide (v ∈ a)) = ∏ v ∈ S, (g v true + g v false) := by
  rw [Finset.prod_add]
  refine sum_congr rfl fun a ha ↦ ?_
  have has := mem_powerset.mp ha
  have hite : ∀ v : α, g v (decide (v ∈ a)) = if v ∈ a then g v true else g v false := fun v ↦ by
    by_cases hv : v ∈ a <;> simp [hv]
  simp_rw [hite]
  rw [prod_ite, filter_mem_eq_inter, inter_eq_right.mpr has, ← sdiff_eq_filter]

/-! ### Explicit 4-bit root coupling (`q₀ ≤ 1 - q₀²`) -/

def bitMass (q r : ℚ) (bX bY : Bool) : ℚ :=
  match bX, bY with
  | true, true => q
  | false, true => r - q
  | false, false => 1 - r
  | true, false => 0

def rootDirsSet : Finset Site := {(1, 0), (0, 1), (-1, 0), (0, -1)}

def rootTable (ξ y : Finset Site) : ℝ :=
  if ξ ⊆ rootDirsSet ∧ y ⊆ rootDirsSet then
    ∏ v ∈ rootDirsSet, (bitMass q₀Rat (1 - q₀Rat ^ 2) (decide (v ∈ ξ)) (decide (v ∈ y)) : ℝ)
  else 0

theorem rootTable_nonneg (ξ y : Finset Site) : 0 ≤ rootTable ξ y := by
  unfold rootTable
  split_ifs
  · refine prod_nonneg fun v _ ↦ ?_
    cases decide (v ∈ ξ) <;> cases decide (v ∈ y) <;>
      norm_num [bitMass, q₀Rat]
  · exact le_rfl

theorem rootTable_supported {ξ y : Finset Site} (h : rootTable ξ y ≠ 0) : ξ ⊆ y := by
  unfold rootTable at h
  split_ifs at h with hsub
  · intro v hv
    by_contra hvy
    have hvR := hsub.1 hv
    have hz : bitMass q₀Rat (1 - q₀Rat ^ 2) (decide (v ∈ ξ)) (decide (v ∈ y)) = 0 := by
      simp [hv, hvy, bitMass]
    apply h
    exact prod_eq_zero hvR (by simp [hz])
  · exact absurd rfl h

theorem rootTable_row_sum {ξ : Finset Site} (hξ : ξ ∈ rootDirsSet.powerset) :
    ∑ y ∈ rootDirsSet.powerset, rootTable ξ y = History.prodMass (q₀Rat : ℝ) rootDirsSet ξ := by
  have hξ' := mem_powerset.mp hξ
  have heq : ∀ y ∈ rootDirsSet.powerset,
      rootTable ξ y = ∏ v ∈ rootDirsSet,
        (bitMass q₀Rat (1 - q₀Rat ^ 2) (decide (v ∈ ξ)) (decide (v ∈ y)) : ℝ) := by
    intro y hy; simp [rootTable, hξ', mem_powerset.mp hy]
  rw [sum_congr rfl heq,
    prod_powerset_bool rootDirsSet (fun v b ↦ (bitMass q₀Rat (1 - q₀Rat ^ 2) (decide (v ∈ ξ)) b : ℝ))]
  unfold History.prodMass
  refine prod_congr rfl fun v _ ↦ ?_
  by_cases hv : v ∈ ξ
  · simp [hv, bitMass]
  · simp [hv, bitMass]; ring

theorem rootTable_col_sum {y : Finset Site} (hy : y ∈ rootDirsSet.powerset) :
    ∑ ξ ∈ rootDirsSet.powerset, rootTable ξ y =
      History.prodMass (1 - (q₀Rat : ℝ) ^ 2) rootDirsSet y := by
  have hy' := mem_powerset.mp hy
  have heq : ∀ ξ ∈ rootDirsSet.powerset,
      rootTable ξ y = ∏ v ∈ rootDirsSet,
        (bitMass q₀Rat (1 - q₀Rat ^ 2) (decide (v ∈ ξ)) (decide (v ∈ y)) : ℝ) := by
    intro ξ hξ; simp [rootTable, mem_powerset.mp hξ, hy']
  rw [sum_congr rfl heq,
    prod_powerset_bool rootDirsSet (fun v b ↦ (bitMass q₀Rat (1 - q₀Rat ^ 2) b (decide (v ∈ y)) : ℝ))]
  unfold History.prodMass
  refine prod_congr rfl fun v _ ↦ ?_
  by_cases hv : v ∈ y
  · simp [hv, bitMass]
  · simp [hv, bitMass]

end SquareSite.Comparison.Local
