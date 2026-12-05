module

public import SquareSite.Upper.TwoStepCert
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! ### Real-valued lifting of `TwoStepCert` (8-bucket 2-step Hasse-edge domination at `u₀ = 6198 / 10000`) -/

@[expose] public section

open BigOperators
open scoped unitInterval

namespace SquareSite.Upper.TwoStepBridge

open SquareSite.Upper.TwoStepCert

def u0 : ℝ := (u0Q : ℝ)

def u0I : unitInterval :=
  ⟨u0, by unfold u0 u0Q; norm_num, by unfold u0 u0Q; norm_num⟩

theorem q0Q_cast : (q0Q : ℝ) = 1 - u0 := by
  unfold u0 q0Q; push_cast; rfl

theorem u0_eq : u0 = 6198 / 10000 := by
  unfold u0 u0Q; norm_num

def clearMask (y : Fin 32) (m : ℕ) : Fin 32 :=
  ⟨y.1 &&& (31 - m), by
    have h1 : (y.1 &&& (31 - m)) ≤ y.1 := Nat.and_le_left
    exact lt_of_le_of_lt h1 y.2⟩

theorem rev5_invol (x : Fin 32) : rev5 (rev5 x) = x := by
  revert x; decide

theorem rev5_bijective : Function.Bijective rev5 :=
  Function.Involutive.bijective rev5_invol

theorem rev5_bitSub (a b : Fin 32) : bitSub (rev5 a) (rev5 b) = bitSub a b := by
  revert a b; decide

/-! #### Analytical nonnegativity of `reachP5`, `reachP4`, `reachPo1`, `reachPd0`, `reachPdo` -/

private theorem u0Q_nn : (0 : ℚ) ≤ u0Q := by unfold u0Q; norm_num
private theorem ite_nn {P : Prop} [Decidable P] {a : ℚ} (ha : 0 ≤ a) : 0 ≤ if P then a else 0 := by split_ifs; exact ha; exact le_rfl
private theorem q0Q_nn : (0 : ℚ) ≤ q0Q := by unfold q0Q u0Q; norm_num

private theorem reachP5_nonneg (x : Fin 32) : 0 ≤ reachP5 x := by
  unfold reachP5
  refine Finset.sum_nonneg fun a _ ↦ mul_nonneg (mul_nonneg (pow_nonneg u0Q_nn _) (pow_nonneg q0Q_nn _)) ?_
  refine Finset.sum_nonneg fun b _ ↦ ite_nn (mul_nonneg (pow_nonneg u0Q_nn _) (pow_nonneg q0Q_nn _))

private theorem reachP4_nonneg (d : ℕ) (x : Fin 16) : 0 ≤ reachP4 d x := by
  unfold reachP4
  refine Finset.sum_nonneg fun y _ ↦ by split_ifs; exact reachP5_nonneg y; exact le_rfl

private theorem reachPo1_nonneg (z : Fin 8) : 0 ≤ reachPo1 z := by
  unfold reachPo1
  refine Finset.sum_nonneg fun a _ ↦ mul_nonneg (mul_nonneg (pow_nonneg u0Q_nn _) (pow_nonneg q0Q_nn _)) ?_
  refine Finset.sum_nonneg fun b _ ↦ ite_nn (mul_nonneg (pow_nonneg u0Q_nn _) (pow_nonneg q0Q_nn _))

private theorem reachPd0_nonneg (z : Fin 16) : 0 ≤ reachPd0 z := by
  unfold reachPd0
  refine Finset.sum_nonneg fun a _ ↦ mul_nonneg (mul_nonneg (pow_nonneg u0Q_nn _) (pow_nonneg q0Q_nn _)) ?_
  refine Finset.sum_nonneg fun b _ ↦ ite_nn (mul_nonneg (pow_nonneg u0Q_nn _) (pow_nonneg q0Q_nn _))

private theorem reachPdo_nonneg (z : Fin 32) : 0 ≤ reachPdo z := by
  unfold reachPdo
  refine Finset.sum_nonneg fun a _ ↦ mul_nonneg (mul_nonneg (pow_nonneg u0Q_nn _) (pow_nonneg q0Q_nn _)) ?_
  refine Finset.sum_nonneg fun b _ ↦ ite_nn (mul_nonneg (pow_nonneg u0Q_nn _) (pow_nonneg q0Q_nn _))

private theorem reachPo12_nonneg (z : Fin 64) : 0 ≤ reachPo12 z := by
  unfold reachPo12
  refine Finset.sum_nonneg fun a _ ↦ mul_nonneg (mul_nonneg (pow_nonneg u0Q_nn _) (pow_nonneg q0Q_nn _)) ?_
  refine Finset.sum_nonneg fun b _ ↦ ite_nn (mul_nonneg (pow_nonneg u0Q_nn _) (pow_nonneg q0Q_nn _))

/-! #### Generic Hasse-edge domination lemma -/

private theorem foldl_edgeNet_sum {α : Type} [DecidableEq α] (S : Finset α)
    (edges : List (α × α × ℚ)) (g : α → ℝ) (init : α → ℚ)
    (hmem : ∀ e ∈ edges, e.1 ∈ S ∧ e.2.1 ∈ S) :
    ∑ x ∈ S, ((edges.foldl (fun (f : α → ℚ) e ↦
        fun v ↦
          let a := if e.2.1 = v then f v + e.2.2 else f v
          if e.1 = v then a - e.2.2 else a) init x) : ℝ) * g x =
    (∑ x ∈ S, (init x : ℝ) * g x) +
      (edges.map (fun e ↦ (e.2.2 : ℝ) * (g e.2.1 - g e.1))).sum := by
  induction edges generalizing init with
  | nil => simp
  | cons e es ih =>
    have he := hmem e (List.mem_cons_self ..)
    have hes : ∀ e' ∈ es, e'.1 ∈ S ∧ e'.2.1 ∈ S := fun e' h ↦ hmem e' (List.mem_cons_of_mem _ h)
    rw [List.foldl_cons, ih _ hes, List.map_cons, List.sum_cons]
    have hstep :
        ∑ x ∈ S, ((if e.1 = x then (if e.2.1 = x then init x + e.2.2 else init x) - e.2.2
                   else if e.2.1 = x then init x + e.2.2 else init x : ℚ) : ℝ) * g x =
        (∑ x ∈ S, (init x : ℝ) * g x) + (e.2.2 : ℝ) * (g e.2.1 - g e.1) := by
      have hterm : ∀ x ∈ S,
          ((if e.1 = x then (if e.2.1 = x then init x + e.2.2 else init x) - e.2.2
            else if e.2.1 = x then init x + e.2.2 else init x : ℚ) : ℝ) * g x =
          (init x : ℝ) * g x + (if e.2.1 = x then (e.2.2 : ℝ) * g x else 0) -
            (if e.1 = x then (e.2.2 : ℝ) * g x else 0) := by
        intro x _
        by_cases h1 : e.1 = x <;> by_cases h2 : e.2.1 = x <;>
          simp [h1, h2] <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hsum1 : ∑ x ∈ S, (if e.2.1 = x then (e.2.2 : ℝ) * g x else 0) = (e.2.2 : ℝ) * g e.2.1 := by
        rw [Finset.sum_ite_eq]; simp [he.2]
      have hsum2 : ∑ x ∈ S, (if e.1 = x then (e.2.2 : ℝ) * g x else 0) = (e.2.2 : ℝ) * g e.1 := by
        rw [Finset.sum_ite_eq]; simp [he.1]
      rw [hsum1, hsum2]; ring
    rw [hstep]; ring

private theorem edgeNet1_eq_foldl_fn {α : Type} [DecidableEq α]
    (edges : List (α × α × ℚ)) (init : α → ℚ) (v : α) :
    edges.foldl (fun acc e ↦
        let a := if e.2.1 = v then acc + e.2.2 else acc
        if e.1 = v then a - e.2.2 else a) (init v) =
    edges.foldl (fun (f : α → ℚ) e ↦
        fun w ↦
          let a := if e.2.1 = w then f w + e.2.2 else f w
          if e.1 = w then a - e.2.2 else a) init v := by
  induction edges generalizing init with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons, List.foldl_cons]
    exact ih (fun w ↦ let a := if e.2.1 = w then init w + e.2.2 else init w; if e.1 = w then a - e.2.2 else a)

private theorem list_sum_nonpos (l : List ℝ) (h : ∀ x ∈ l, x ≤ 0) : l.sum ≤ 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    linarith

theorem hasse_dom {α : Type} [DecidableEq α] (S : Finset α) (le : α → α → Prop)
    (edges : List (α × α × ℚ)) (sup dem : α → ℚ) (g h : α → ℝ)
    (hedges : ∀ e ∈ edges, 0 ≤ e.2.2 ∧ le e.2.1 e.1 ∧ e.1 ∈ S ∧ e.2.1 ∈ S)
    (hcons : ∀ x ∈ S, dem x ≤ sup x + edgeNet1 edges x)
    (hsup_nn : ∀ x ∈ S, 0 ≤ sup x)
    (hg_nn : ∀ x ∈ S, 0 ≤ g x)
    (hg_mono : ∀ x ∈ S, ∀ y ∈ S, le y x → g y ≤ g x)
    (hgh : ∀ x ∈ S, g x ≤ h x) :
    ∑ x ∈ S, (dem x : ℝ) * g x ≤ ∑ x ∈ S, (sup x : ℝ) * h x := by
  have h1 : ∑ x ∈ S, (dem x : ℝ) * g x ≤
      ∑ x ∈ S, ((sup x : ℝ) + (edgeNet1 edges x : ℝ)) * g x := by
    apply Finset.sum_le_sum; intro x hx
    have hc : (dem x : ℝ) ≤ (sup x : ℝ) + (edgeNet1 edges x : ℝ) := by
      exact_mod_cast hcons x hx
    exact mul_le_mul_of_nonneg_right hc (hg_nn x hx)
  have h2 : ∑ x ∈ S, ((sup x : ℝ) + (edgeNet1 edges x : ℝ)) * g x =
      (∑ x ∈ S, (sup x : ℝ) * g x) + ∑ x ∈ S, (edgeNet1 edges x : ℝ) * g x := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _; ring
  have h3 : ∑ x ∈ S, (edgeNet1 edges x : ℝ) * g x ≤ 0 := by
    have heq : ∑ x ∈ S, (edgeNet1 edges x : ℝ) * g x =
        (edges.map (fun e ↦ (e.2.2 : ℝ) * (g e.2.1 - g e.1))).sum := by
      have hfn : ∀ x ∈ S, edgeNet1 edges x =
          edges.foldl (fun (f : α → ℚ) e ↦
            fun w ↦
              let a := if e.2.1 = w then f w + e.2.2 else f w
              if e.1 = w then a - e.2.2 else a) (fun _ ↦ 0) x :=
        fun x _ ↦ edgeNet1_eq_foldl_fn edges (fun _ ↦ 0) x
      calc ∑ x ∈ S, (edgeNet1 edges x : ℝ) * g x
          = ∑ x ∈ S, ((edges.foldl (fun (f : α → ℚ) e ↦
              fun w ↦
                let a := if e.2.1 = w then f w + e.2.2 else f w
                if e.1 = w then a - e.2.2 else a) (fun _ ↦ 0) x) : ℝ) * g x := by
            apply Finset.sum_congr rfl; intro x hx; rw [hfn x hx]
        _ = (∑ x ∈ S, ((0 : ℚ) : ℝ) * g x) +
              (edges.map (fun e ↦ (e.2.2 : ℝ) * (g e.2.1 - g e.1))).sum :=
            foldl_edgeNet_sum S edges g (fun _ ↦ 0) (fun e he ↦ ⟨(hedges e he).2.2.1, (hedges e he).2.2.2⟩)
        _ = (edges.map (fun e ↦ (e.2.2 : ℝ) * (g e.2.1 - g e.1))).sum := by simp
    rw [heq]
    apply list_sum_nonpos
    intro r hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hw, hle, h1S, h2S⟩ := hedges e he
    have hwR : (0 : ℝ) ≤ (e.2.2 : ℝ) := by exact_mod_cast hw
    have hgdiff : g e.2.1 - g e.1 ≤ 0 := sub_nonpos.mpr (hg_mono e.1 h1S e.2.1 h2S hle)
    exact mul_nonpos_of_nonneg_of_nonpos hwR hgdiff
  have h4 : ∑ x ∈ S, (sup x : ℝ) * g x ≤ ∑ x ∈ S, (sup x : ℝ) * h x := by
    apply Finset.sum_le_sum; intro x hx
    exact mul_le_mul_of_nonneg_left (hgh x hx) (by exact_mod_cast hsup_nn x hx)
  linarith

/-! #### 4-site 1-step domination theorems (`drop ∈ {0, 1, 2}`) -/

theorem dom4_d0 (g h : Fin 16 → ℝ) (hg_nn : ∀ y, 0 ≤ g y)
    (hmono : ∀ x y : Fin 16, bitSub y x = true → g y ≤ g x) (hgh : ∀ x, g x ≤ h x) :
    ∑ y : Fin 16, (targetQ 4 y : ℝ) * g y ≤ ∑ x : Fin 16, (reachP4 0 x : ℝ) * h x :=
  hasse_dom Finset.univ (fun a b ↦ bitSub a b = true) flow4_d0 (reachP4 0) (targetQ 4) g h
    (fun e he ↦ ⟨(flow4_d0_valid.1 e he).1, (flow4_d0_valid.1 e he).2, Finset.mem_univ _, Finset.mem_univ _⟩)
    (fun x _ ↦ flow4_d0_valid.2 x)
    (fun x _ ↦ reachP4_nonneg 0 x)
    (fun x _ ↦ hg_nn x)
    (fun x _ y _ hxy ↦ hmono x y hxy)
    (fun x _ ↦ hgh x)

theorem dom4_d1 (g h : Fin 16 → ℝ) (hg_nn : ∀ y, 0 ≤ g y)
    (hmono : ∀ x y : Fin 16, bitSub y x = true → g y ≤ g x) (hgh : ∀ x, g x ≤ h x) :
    ∑ y : Fin 16, (targetQ 4 y : ℝ) * g y ≤ ∑ x : Fin 16, (reachP4 1 x : ℝ) * h x :=
  hasse_dom Finset.univ (fun a b ↦ bitSub a b = true) flow4_d1 (reachP4 1) (targetQ 4) g h
    (fun e he ↦ ⟨(flow4_d1_valid.1 e he).1, (flow4_d1_valid.1 e he).2, Finset.mem_univ _, Finset.mem_univ _⟩)
    (fun x _ ↦ flow4_d1_valid.2 x)
    (fun x _ ↦ reachP4_nonneg 1 x)
    (fun x _ ↦ hg_nn x)
    (fun x _ y _ hxy ↦ hmono x y hxy)
    (fun x _ ↦ hgh x)

theorem dom4_d2 (g h : Fin 16 → ℝ) (hg_nn : ∀ y, 0 ≤ g y)
    (hmono : ∀ x y : Fin 16, bitSub y x = true → g y ≤ g x) (hgh : ∀ x, g x ≤ h x) :
    ∑ y : Fin 16, (targetQ 4 y : ℝ) * g y ≤ ∑ x : Fin 16, (reachP4 2 x : ℝ) * h x :=
  hasse_dom Finset.univ (fun a b ↦ bitSub a b = true) flow4_d2 (reachP4 2) (targetQ 4) g h
    (fun e he ↦ ⟨(flow4_d2_valid.1 e he).1, (flow4_d2_valid.1 e he).2, Finset.mem_univ _, Finset.mem_univ _⟩)
    (fun x _ ↦ flow4_d2_valid.2 x)
    (fun x _ ↦ reachP4_nonneg 2 x)
    (fun x _ ↦ hg_nn x)
    (fun x _ y _ hxy ↦ hmono x y hxy)
    (fun x _ ↦ hgh x)

/-! #### 6-bucket 2-step domination theorem (`twoStep_dom`) -/

private theorem setMask_clearMask_bit (m : ℕ) (hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 6 ∨ m = 8 ∨ m = 12 ∨ m = 16 ∨ m = 24) :
    ∀ y : Fin 32, (y.1 &&& m) = 0 → clearMask (setMask y m) m = y := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem clearMask_setMask_bit (m : ℕ) (hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 6 ∨ m = 8 ∨ m = 12 ∨ m = 16 ∨ m = 24) :
    ∀ y : Fin 32, (y.1 &&& m) = m → setMask (clearMask y m) m = y ∧ ((clearMask y m).1 &&& m) = 0 := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem rev5_and_iff :
    (∀ y : Fin 32, ((rev5 y).1 &&& 2) = 2 ↔ (y.1 &&& 8) = 8) ∧
    (∀ y : Fin 32, ((rev5 y).1 &&& 1) = 1 ↔ (y.1 &&& 16) = 16) ∧
    (∀ y : Fin 32, ((rev5 y).1 &&& 3) = 3 ↔ (y.1 &&& 24) = 24) ∧
    (∀ y : Fin 32, ((rev5 y).1 &&& 6) = 6 ↔ (y.1 &&& 12) = 12) ∧
    (∀ y : Fin 32, ((rev5 y).1 &&& 1) = 0 ↔ (y.1 &&& 16) = 0) ∧
    (∀ y : Fin 32, ((rev5 y).1 &&& 2) = 0 ↔ (y.1 &&& 8) = 0) := by
  decide

private theorem rev5_clearMask :
    (∀ y : Fin 32, rev5 (clearMask (rev5 y) 2) = clearMask y 8) ∧
    (∀ y : Fin 32, rev5 (clearMask (rev5 y) 1) = clearMask y 16) ∧
    (∀ y : Fin 32, rev5 (clearMask (rev5 y) 3) = clearMask y 24) ∧
    (∀ y : Fin 32, rev5 (clearMask y 1) = clearMask (rev5 y) 16) ∧
    (∀ y : Fin 32, rev5 (clearMask y 2) = clearMask (rev5 y) 8) ∧
    (∀ y : Fin 32, rev5 (clearMask y 3) = clearMask (rev5 y) 24) := by
  decide

private theorem sum_coll_shift (m : ℕ) (hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 6 ∨ m = 8 ∨ m = 12 ∨ m = 16 ∨ m = 24)
    (c : Fin 32 → ℝ) (f : Fin 32 → ℝ) :
    (∑ y : Fin 32, if (y.1 &&& m) = 0 then c (setMask y m) * f y else 0) =
    ∑ y : Fin 32, if (y.1 &&& m) = m then c y * f (clearMask y m) else 0 := by
  have h1 : ∀ y : Fin 32, (if (y.1 &&& m) = 0 then c (setMask y m) * f y else 0) =
      ∑ x : Fin 32, if (x.1 &&& m) = m ∧ clearMask x m = y then c x * f y else 0 := by
    intro y
    by_cases hy : (y.1 &&& m) = 0
    · simp only [hy]
      have huniq : ∀ x : Fin 32, ((x.1 &&& m) = m ∧ clearMask x m = y) ↔ x = setMask y m := by
        intro x; constructor
        · rintro ⟨hx, hcl⟩
          have := (clearMask_setMask_bit m hm x hx).1
          rw [hcl] at this; exact this.symm
        · rintro rfl
          refine ⟨?_, setMask_clearMask_bit m hm y hy⟩
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (revert y hy; decide)
      simp_rw [huniq]
      simp
    · simp only [hy, ite_false]; symm
      apply Finset.sum_eq_zero; intro x _
      split_ifs with h
      · exfalso; apply hy
        rw [← h.2]; exact (clearMask_setMask_bit m hm x h.1).2
      · rfl
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  by_cases hx : (x.1 &&& m) = m <;> simp [hx]

private theorem sum_pcoll_shift_1 (c : Fin 32 → ℝ) (f : Fin 32 → ℝ) :
    (∑ y : Fin 32, if (y.1 &&& 2) = 2 ∧ (y.1 &&& 1) = 0 then c (setMask y 1) * f y else 0) =
    ∑ y : Fin 32, if (y.1 &&& 3) = 3 then c y * f (clearMask y 1) else 0 := by
  have h1 : ∀ y : Fin 32, (if (y.1 &&& 2) = 2 ∧ (y.1 &&& 1) = 0 then c (setMask y 1) * f y else 0) =
      ∑ x : Fin 32, if (x.1 &&& 3) = 3 ∧ clearMask x 1 = y then c x * f y else 0 := by
    intro y
    by_cases hy : (y.1 &&& 2) = 2 ∧ (y.1 &&& 1) = 0
    · simp only [hy]
      have huniq : ∀ x : Fin 32, ((x.1 &&& 3) = 3 ∧ clearMask x 1 = y) ↔ x = setMask y 1 := by
        revert y hy; decide
      simp_rw [huniq]; simp
    · simp only [hy, ite_false]; symm
      apply Finset.sum_eq_zero; intro x _
      split_ifs with h
      · exfalso; apply hy
        have : ∀ a : Fin 32, (a.1 &&& 3) = 3 → ((clearMask a 1).1 &&& 2) = 2 ∧ ((clearMask a 1).1 &&& 1) = 0 := by decide
        rw [← h.2]; exact this x h.1
      · rfl
  simp_rw [h1]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  by_cases hx : (x.1 &&& 3) = 3 <;> simp [hx]

private theorem sum_pcoll_shift_2 (c : Fin 32 → ℝ) (f : Fin 32 → ℝ) :
    (∑ y : Fin 32, if (y.1 &&& 1) = 1 ∧ (y.1 &&& 2) = 0 then c (setMask y 2) * f y else 0) =
    ∑ y : Fin 32, if (y.1 &&& 3) = 3 then c y * f (clearMask y 2) else 0 := by
  have h1 : ∀ y : Fin 32, (if (y.1 &&& 1) = 1 ∧ (y.1 &&& 2) = 0 then c (setMask y 2) * f y else 0) =
      ∑ x : Fin 32, if (x.1 &&& 3) = 3 ∧ clearMask x 2 = y then c x * f y else 0 := by
    intro y
    by_cases hy : (y.1 &&& 1) = 1 ∧ (y.1 &&& 2) = 0
    · simp only [hy]
      have huniq : ∀ x : Fin 32, ((x.1 &&& 3) = 3 ∧ clearMask x 2 = y) ↔ x = setMask y 2 := by
        revert y hy; decide
      simp_rw [huniq]; simp
    · simp only [hy, ite_false]; symm
      apply Finset.sum_eq_zero; intro x _
      split_ifs with h
      · exfalso; apply hy
        have : ∀ a : Fin 32, (a.1 &&& 3) = 3 → ((clearMask a 2).1 &&& 1) = 1 ∧ ((clearMask a 2).1 &&& 2) = 0 := by decide
        rw [← h.2]; exact this x h.1
      · rfl
  simp_rw [h1]; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  by_cases hx : (x.1 &&& 3) = 3 <;> simp [hx]

private theorem rhs_bucket_le {M : ℕ} (m : ℕ) (xs : Fin 32 → ℚ)
    (hxs_nn : ∀ x, 0 ≤ xs x) (hxs0 : ∀ x, (x.1 &&& m) ≠ m → xs x = 0)
    (P2 : Fin M → ℚ) (hU : Fin 32 → ℝ) (hB : Fin 32 → Fin M → ℝ)
    (φ : Fin 32 → Fin 32) (hφ_inv : ∀ x, φ (φ x) = x)
    (hpeel : ∀ x, (x.1 &&& m) = m → ∑ z : Fin M, (P2 z : ℝ) * hB (φ x) z ≤ hU (φ x)) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin 32 × Fin M ↦ (p.1.1 &&& m) = m),
      ((xs p.1 * P2 p.2 : ℚ) : ℝ) * hB (φ p.1) p.2 ≤
    ∑ x : Fin 32, (xs (φ x) : ℝ) * hU x := by
  have h1 : ∑ p ∈ Finset.univ.filter (fun p : Fin 32 × Fin M ↦ (p.1.1 &&& m) = m),
        ((xs p.1 * P2 p.2 : ℚ) : ℝ) * hB (φ p.1) p.2 =
      ∑ x : Fin 32, (xs x : ℝ) * (if (x.1 &&& m) = m then ∑ z : Fin M, (P2 z : ℝ) * hB (φ x) z else 0) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro x _
    by_cases hx : (x.1 &&& m) = m
    · simp only [hx, ite_true, Rat.cast_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro z _; ring
    · simp [hx]
  rw [h1]
  have h2 : ∑ x : Fin 32, (xs x : ℝ) * (if (x.1 &&& m) = m then ∑ z : Fin M, (P2 z : ℝ) * hB (φ x) z else 0) ≤
      ∑ x : Fin 32, (xs x : ℝ) * hU (φ x) := by
    apply Finset.sum_le_sum; intro x _
    by_cases hx : (x.1 &&& m) = m
    · simp only [hx, ite_true]
      exact mul_le_mul_of_nonneg_left (hpeel x hx) (by exact_mod_cast hxs_nn x)
    · simp [hx, hxs0 x hx]
  have h3 : ∑ x : Fin 32, (xs x : ℝ) * hU (φ x) = ∑ x : Fin 32, (xs (φ x) : ℝ) * hU x := by
    refine Fintype.sum_bijective φ (Function.Involutive.bijective hφ_inv) _ _ fun x ↦ ?_
    rw [hφ_inv]
  linarith

private theorem sum_rev5_eq (f : Fin 32 → ℝ) :
    ∑ y : Fin 32, f (rev5 y) = ∑ y : Fin 32, f y :=
  Fintype.sum_bijective rev5 rev5_bijective _ _ fun _ ↦ rfl

theorem twoStep_dom
    (gU hU : Fin 32 → ℝ)
    (gO1 hO1 gO3 hO3 : Fin 32 → Fin 8 → ℝ)
    (gD0 hD0 gD4 hD4 : Fin 32 → Fin 16 → ℝ)
    (gDO hDO gO3D4 hO3D4 : Fin 32 → Fin 32 → ℝ)
    (gO12 hO12 gO23 hO23 : Fin 32 → Fin 64 → ℝ)
    (hgU_nn : ∀ y : Fin 32, 0 ≤ gU y)
    (hgO1_nn : ∀ (y : Fin 32) (z : Fin 8), (y.1 &&& 2) = 2 → 0 ≤ gO1 y z)
    (hgO3_nn : ∀ (y : Fin 32) (z : Fin 8), (y.1 &&& 8) = 8 → 0 ≤ gO3 y z)
    (hgD0_nn : ∀ (y : Fin 32) (z : Fin 16), (y.1 &&& 1) = 1 → 0 ≤ gD0 y z)
    (hgD4_nn : ∀ (y : Fin 32) (z : Fin 16), (y.1 &&& 16) = 16 → 0 ≤ gD4 y z)
    (hgDO_nn : ∀ (y : Fin 32) (z : Fin 32), (y.1 &&& 3) = 3 → 0 ≤ gDO y z)
    (hgO3D4_nn : ∀ (y : Fin 32) (z : Fin 32), (y.1 &&& 24) = 24 → 0 ≤ gO3D4 y z)
    (hgO12_nn : ∀ (y : Fin 32) (z : Fin 64), (y.1 &&& 6) = 6 → 0 ≤ gO12 y z)
    (hgO23_nn : ∀ (y : Fin 32) (z : Fin 64), (y.1 &&& 12) = 12 → 0 ≤ gO23 y z)
    (hgU_mono : ∀ x y : Fin 32, bitSub y x = true → gU y ≤ gU x)
    (hgO1_mono : ∀ (x y : Fin 32) (zx zy : Fin 8), (x.1 &&& 2) = 2 → (y.1 &&& 2) = 2 → bitSub y x = true → bitSub zy zx = true → gO1 y zy ≤ gO1 x zx)
    (hgO3_mono : ∀ (x y : Fin 32) (zx zy : Fin 8), (x.1 &&& 8) = 8 → (y.1 &&& 8) = 8 → bitSub y x = true → bitSub zy zx = true → gO3 y zy ≤ gO3 x zx)
    (hgD0_mono : ∀ (x y : Fin 32) (zx zy : Fin 16), (x.1 &&& 1) = 1 → (y.1 &&& 1) = 1 → bitSub y x = true → bitSub zy zx = true → gD0 y zy ≤ gD0 x zx)
    (hgD4_mono : ∀ (x y : Fin 32) (zx zy : Fin 16), (x.1 &&& 16) = 16 → (y.1 &&& 16) = 16 → bitSub y x = true → bitSub zy zx = true → gD4 y zy ≤ gD4 x zx)
    (hgDO_mono : ∀ (x y : Fin 32) (zx zy : Fin 32), (x.1 &&& 3) = 3 → (y.1 &&& 3) = 3 → bitSub y x = true → bitSub zy zx = true → gDO y zy ≤ gDO x zx)
    (hgO3D4_mono : ∀ (x y : Fin 32) (zx zy : Fin 32), (x.1 &&& 24) = 24 → (y.1 &&& 24) = 24 → bitSub y x = true → bitSub zy zx = true → gO3D4 y zy ≤ gO3D4 x zx)
    (hgO12_mono : ∀ (x y : Fin 32) (zx zy : Fin 64), (x.1 &&& 6) = 6 → (y.1 &&& 6) = 6 → bitSub y x = true → bitSub zy zx = true → gO12 y zy ≤ gO12 x zx)
    (hgO23_mono : ∀ (x y : Fin 32) (zx zy : Fin 64), (x.1 &&& 12) = 12 → (y.1 &&& 12) = 12 → bitSub y x = true → bitSub zy zx = true → gO23 y zy ≤ gO23 x zx)
    (hU_le : ∀ x : Fin 32, gU x ≤ hU x)
    (hO1_le : ∀ (x : Fin 32) (z : Fin 8), (x.1 &&& 2) = 2 → gO1 x z ≤ hO1 x z)
    (hO3_le : ∀ (x : Fin 32) (z : Fin 8), (x.1 &&& 8) = 8 → gO3 x z ≤ hO3 x z)
    (hD0_le : ∀ (x : Fin 32) (z : Fin 16), (x.1 &&& 1) = 1 → gD0 x z ≤ hD0 x z)
    (hD4_le : ∀ (x : Fin 32) (z : Fin 16), (x.1 &&& 16) = 16 → gD4 x z ≤ hD4 x z)
    (hDO_le : ∀ (x : Fin 32) (z : Fin 32), (x.1 &&& 3) = 3 → gDO x z ≤ hDO x z)
    (hO3D4_le : ∀ (x : Fin 32) (z : Fin 32), (x.1 &&& 24) = 24 → gO3D4 x z ≤ hO3D4 x z)
    (hO12_le : ∀ (x : Fin 32) (z : Fin 64), (x.1 &&& 6) = 6 → gO12 x z ≤ hO12 x z)
    (hO23_le : ∀ (x : Fin 32) (z : Fin 64), (x.1 &&& 12) = 12 → gO23 x z ≤ hO23 x z)
    (hL_O1 : ∀ y : Fin 32, (y.1 &&& 2) = 2 → gU y = ∑ z : Fin 8, (targetQ 3 z : ℝ) * gO1 y z)
    (hL_O3 : ∀ y : Fin 32, (y.1 &&& 8) = 8 → gU y = ∑ z : Fin 8, (targetQ 3 z : ℝ) * gO3 y z)
    (hL_D0 : ∀ y : Fin 32, (y.1 &&& 1) = 1 → gU y = ∑ z : Fin 16, (targetQ 4 z : ℝ) * gD0 y z)
    (hL_D4 : ∀ y : Fin 32, (y.1 &&& 16) = 16 → gU y = ∑ z : Fin 16, (targetQ 4 z : ℝ) * gD4 y z)
    (hL_DO : ∀ y : Fin 32, (y.1 &&& 3) = 3 → gU y = ∑ z : Fin 32, (targetQ 5 z : ℝ) * gDO y z)
    (hL_O3D4 : ∀ y : Fin 32, (y.1 &&& 24) = 24 → gU y = ∑ z : Fin 32, (targetQ 5 z : ℝ) * gO3D4 y z)
    (hL_O12 : ∀ y : Fin 32, (y.1 &&& 6) = 6 → gU y = ∑ z : Fin 64, (targetQ 6 z : ℝ) * gO12 y z)
    (hL_O23 : ∀ y : Fin 32, (y.1 &&& 12) = 12 → gU y = ∑ z : Fin 64, (targetQ 6 z : ℝ) * gO23 y z)
    (hR_O1 : ∀ x : Fin 32, (x.1 &&& 2) = 2 → ∑ z : Fin 8, (reachPo1 z : ℝ) * hO1 x z ≤ hU x)
    (hR_O3 : ∀ x : Fin 32, (x.1 &&& 8) = 8 → ∑ z : Fin 8, (reachPo1 z : ℝ) * hO3 x z ≤ hU x)
    (hR_D0 : ∀ x : Fin 32, (x.1 &&& 1) = 1 → ∑ z : Fin 16, (reachPd0 z : ℝ) * hD0 x z ≤ hU x)
    (hR_D4 : ∀ x : Fin 32, (x.1 &&& 16) = 16 → ∑ z : Fin 16, (reachPd0 z : ℝ) * hD4 x z ≤ hU x)
    (hR_DO : ∀ x : Fin 32, (x.1 &&& 3) = 3 → ∑ z : Fin 32, (reachPdo z : ℝ) * hDO x z ≤ hU x)
    (hR_O3D4 : ∀ x : Fin 32, (x.1 &&& 24) = 24 → ∑ z : Fin 32, (reachPdo z : ℝ) * hO3D4 x z ≤ hU x)
    (hR_O12 : ∀ x : Fin 32, (x.1 &&& 6) = 6 → ∑ z : Fin 64, (reachPo12 z : ℝ) * hO12 x z ≤ hU x)
    (hR_O23 : ∀ x : Fin 32, (x.1 &&& 12) = 12 → ∑ z : Fin 64, (reachPo12 z : ℝ) * hO23 x z ≤ hU x)
    (hC_O1 : ∀ y : Fin 32, (y.1 &&& 2) = 2 → gO1 y 0 ≤ gU (clearMask y 2))
    (hC_O3 : ∀ y : Fin 32, (y.1 &&& 8) = 8 → gO3 y 0 ≤ gU (clearMask y 8))
    (hC_D0 : ∀ y : Fin 32, (y.1 &&& 1) = 1 → gD0 y 0 ≤ gU (clearMask y 1))
    (hC_D4 : ∀ y : Fin 32, (y.1 &&& 16) = 16 → gD4 y 0 ≤ gU (clearMask y 16))
    (hC_DO : ∀ y : Fin 32, (y.1 &&& 3) = 3 → gDO y 0 ≤ gU (clearMask y 3))
    (hC_O3D4 : ∀ y : Fin 32, (y.1 &&& 24) = 24 → gO3D4 y 0 ≤ gU (clearMask y 24))
    (hC_O12 : ∀ y : Fin 32, (y.1 &&& 6) = 6 → gO12 y 0 ≤ gU (clearMask y 6))
    (hC_O23 : ∀ y : Fin 32, (y.1 &&& 12) = 12 → gO23 y 0 ≤ gU (clearMask y 12))
    (hP_DO_16 : ∀ y : Fin 32, (y.1 &&& 3) = 3 → gDO y ⟨16, by decide⟩ ≤ gO1 (clearMask y 1) ⟨4, by decide⟩)
    (hP_DO_d0 : ∀ y : Fin 32, (y.1 &&& 3) = 3 → ∀ z : Fin 32, (h : z.1 = 1 ∨ z.1 = 2 ∨ z.1 = 3) →
      gDO y z ≤ gD0 (clearMask y 2) ⟨z.1, by omega⟩)
    (hP_O3D4_16 : ∀ y : Fin 32, (y.1 &&& 24) = 24 → gO3D4 y ⟨16, by decide⟩ ≤ gO3 (clearMask y 16) ⟨4, by decide⟩)
    (hP_O3D4_d4 : ∀ y : Fin 32, (y.1 &&& 24) = 24 → ∀ z : Fin 32, (h : z.1 = 1 ∨ z.1 = 2 ∨ z.1 = 3) →
      gO3D4 y z ≤ gD4 (clearMask y 8) ⟨z.1, by omega⟩) :
    ∑ y : Fin 32, (targetQ 5 y : ℝ) * gU y ≤ ∑ x : Fin 32, (reachP5 x : ℝ) * hU x := by
  have hnn1 := splits_valid_nn1
  have hnn2 := splits_valid_nn2
  have hsupp := splits_valid_supp
  have hpcoll := splits_valid_pcoll
  have h0_o1 : ∀ x : Fin 32, (x.1 &&& 2) ≠ 2 → xsplitO1 x = 0 ∧ qsplitO1 x = 0 ∧ coll0O1 x = 0 := by
    intro x hx; exact hsupp.1 x (by revert x hx; decide)
  have h0_d0 : ∀ x : Fin 32, (x.1 &&& 1) ≠ 1 → xsplitD0 x = 0 ∧ qsplitD0 x = 0 ∧ coll0D0 x = 0 := by
    intro x hx; exact hsupp.2.1 x (by revert x hx; decide)
  have h0_do : ∀ x : Fin 32, (x.1 &&& 3) ≠ 3 → xsplitDO x = 0 ∧ qsplitDO x = 0 ∧ coll0DO x = 0 := hsupp.2.2.1
  have h0_o12 : ∀ x : Fin 32, (x.1 &&& 6) ≠ 6 → xsplitO12 x = 0 ∧ qsplitO12 x = 0 ∧ coll0O12 x = 0 := hsupp.2.2.2
  -- 1. Unexp Hasse domination
  have hDomU : ∑ y : Fin 32, (demUnexp y : ℝ) * gU y ≤ ∑ x : Fin 32, (xsplitU x : ℝ) * hU x :=
    hasse_dom Finset.univ (fun a b ↦ bitSub a b = true) huEdges xsplitU demUnexp gU hU
      (fun e he ↦ ⟨(hu_valid.1 e he).1, (hu_valid.1 e he).2, Finset.mem_univ _, Finset.mem_univ _⟩)
      (fun x _ ↦ hu_valid.2 x) (fun x _ ↦ (hnn1 x).1) (fun x _ ↦ hgU_nn x)
      (fun x _ y _ hxy ↦ hgU_mono x y hxy) (fun x _ ↦ hU_le x)
  -- 2. Bucket O1 and O3 Hasse domination
  let SO1 : Finset (Fin 32 × Fin 8) := Finset.univ.filter (fun p ↦ (p.1.1 &&& 2) = 2)
  have hDomO1 : ∑ p ∈ SO1, (demO1 p : ℝ) * gO1 p.1 p.2 ≤
      ∑ p ∈ SO1, ((xsplitO1 p.1 * reachPo1 p.2 : ℚ) : ℝ) * hO1 p.1 p.2 :=
    hasse_dom SO1 (fun a b ↦ bitSub a.1 b.1 = true ∧ bitSub a.2 b.2 = true) ho1Edges
      (fun p ↦ xsplitO1 p.1 * reachPo1 p.2) demO1 (fun p ↦ gO1 p.1 p.2) (fun p ↦ hO1 p.1 p.2)
      (fun e he ↦ ⟨(ho1_valid.1 e he).1, ⟨(ho1_valid.1 e he).2.1, (ho1_valid.1 e he).2.2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ho1_valid.1 e he).2.2.2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ho1_valid.1 e he).2.2.2.2⟩⟩)
      (fun p hp ↦ ho1_valid.2 p.1 (Finset.mem_filter.mp hp).2 p.2)
      (fun p _ ↦ mul_nonneg (hnn1 p.1).2.1 (reachPo1_nonneg p.2))
      (fun p hp ↦ hgO1_nn p.1 p.2 (Finset.mem_filter.mp hp).2)
      (fun p hp q hq hqp ↦ hgO1_mono p.1 q.1 p.2 q.2 (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 hqp.1 hqp.2)
      (fun p hp ↦ hO1_le p.1 p.2 (Finset.mem_filter.mp hp).2)
  have hDomO3 : ∑ p ∈ SO1, (demO1 p : ℝ) * gO3 (rev5 p.1) p.2 ≤
      ∑ p ∈ SO1, ((xsplitO1 p.1 * reachPo1 p.2 : ℚ) : ℝ) * hO3 (rev5 p.1) p.2 :=
    hasse_dom SO1 (fun a b ↦ bitSub a.1 b.1 = true ∧ bitSub a.2 b.2 = true) ho1Edges
      (fun p ↦ xsplitO1 p.1 * reachPo1 p.2) demO1 (fun p ↦ gO3 (rev5 p.1) p.2) (fun p ↦ hO3 (rev5 p.1) p.2)
      (fun e he ↦ ⟨(ho1_valid.1 e he).1, ⟨(ho1_valid.1 e he).2.1, (ho1_valid.1 e he).2.2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ho1_valid.1 e he).2.2.2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ho1_valid.1 e he).2.2.2.2⟩⟩)
      (fun p hp ↦ ho1_valid.2 p.1 (Finset.mem_filter.mp hp).2 p.2)
      (fun p _ ↦ mul_nonneg (hnn1 p.1).2.1 (reachPo1_nonneg p.2))
      (fun p hp ↦ hgO3_nn (rev5 p.1) p.2 ((rev5_and_iff.1 (rev5 p.1)).mp (by rw [rev5_invol]; exact (Finset.mem_filter.mp hp).2)))
      (fun p hp q hq hqp ↦ hgO3_mono (rev5 p.1) (rev5 q.1) p.2 q.2
        ((rev5_and_iff.1 (rev5 p.1)).mp (by rw [rev5_invol]; exact (Finset.mem_filter.mp hp).2))
        ((rev5_and_iff.1 (rev5 q.1)).mp (by rw [rev5_invol]; exact (Finset.mem_filter.mp hq).2))
        (by rw [rev5_bitSub]; exact hqp.1) hqp.2)
      (fun p hp ↦ hO3_le (rev5 p.1) p.2 ((rev5_and_iff.1 (rev5 p.1)).mp (by rw [rev5_invol]; exact (Finset.mem_filter.mp hp).2)))
  -- 3. Bucket D0 and D4 Hasse domination
  let SD0 : Finset (Fin 32 × Fin 16) := Finset.univ.filter (fun p ↦ (p.1.1 &&& 1) = 1)
  have hDomD0 : ∑ p ∈ SD0, (demD0 p : ℝ) * gD0 p.1 p.2 ≤
      ∑ p ∈ SD0, ((xsplitD0 p.1 * reachPd0 p.2 : ℚ) : ℝ) * hD0 p.1 p.2 :=
    hasse_dom SD0 (fun a b ↦ bitSub a.1 b.1 = true ∧ bitSub a.2 b.2 = true) hd0Edges
      (fun p ↦ xsplitD0 p.1 * reachPd0 p.2) demD0 (fun p ↦ gD0 p.1 p.2) (fun p ↦ hD0 p.1 p.2)
      (fun e he ↦ ⟨(hd0_valid.1 e he).1, ⟨(hd0_valid.1 e he).2.1, (hd0_valid.1 e he).2.2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hd0_valid.1 e he).2.2.2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hd0_valid.1 e he).2.2.2.2⟩⟩)
      (fun p hp ↦ hd0_valid.2 p.1 (Finset.mem_filter.mp hp).2 p.2)
      (fun p _ ↦ mul_nonneg (hnn1 p.1).2.2.1 (reachPd0_nonneg p.2))
      (fun p hp ↦ hgD0_nn p.1 p.2 (Finset.mem_filter.mp hp).2)
      (fun p hp q hq hqp ↦ hgD0_mono p.1 q.1 p.2 q.2 (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 hqp.1 hqp.2)
      (fun p hp ↦ hD0_le p.1 p.2 (Finset.mem_filter.mp hp).2)
  have hDomD4 : ∑ p ∈ SD0, (demD0 p : ℝ) * gD4 (rev5 p.1) p.2 ≤
      ∑ p ∈ SD0, ((xsplitD0 p.1 * reachPd0 p.2 : ℚ) : ℝ) * hD4 (rev5 p.1) p.2 :=
    hasse_dom SD0 (fun a b ↦ bitSub a.1 b.1 = true ∧ bitSub a.2 b.2 = true) hd0Edges
      (fun p ↦ xsplitD0 p.1 * reachPd0 p.2) demD0 (fun p ↦ gD4 (rev5 p.1) p.2) (fun p ↦ hD4 (rev5 p.1) p.2)
      (fun e he ↦ ⟨(hd0_valid.1 e he).1, ⟨(hd0_valid.1 e he).2.1, (hd0_valid.1 e he).2.2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hd0_valid.1 e he).2.2.2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hd0_valid.1 e he).2.2.2.2⟩⟩)
      (fun p hp ↦ hd0_valid.2 p.1 (Finset.mem_filter.mp hp).2 p.2)
      (fun p _ ↦ mul_nonneg (hnn1 p.1).2.2.1 (reachPd0_nonneg p.2))
      (fun p hp ↦ hgD4_nn (rev5 p.1) p.2 ((rev5_and_iff.2.1 (rev5 p.1)).mp (by rw [rev5_invol]; exact (Finset.mem_filter.mp hp).2)))
      (fun p hp q hq hqp ↦ hgD4_mono (rev5 p.1) (rev5 q.1) p.2 q.2
        ((rev5_and_iff.2.1 (rev5 p.1)).mp (by rw [rev5_invol]; exact (Finset.mem_filter.mp hp).2))
        ((rev5_and_iff.2.1 (rev5 q.1)).mp (by rw [rev5_invol]; exact (Finset.mem_filter.mp hq).2))
        (by rw [rev5_bitSub]; exact hqp.1) hqp.2)
      (fun p hp ↦ hD4_le (rev5 p.1) p.2 ((rev5_and_iff.2.1 (rev5 p.1)).mp (by rw [rev5_invol]; exact (Finset.mem_filter.mp hp).2)))
  -- 4. Bucket DO and O3D4 Hasse domination
  let SDO : Finset (Fin 32 × Fin 32) := Finset.univ.filter (fun p ↦ (p.1.1 &&& 3) = 3)
  have hDomDO : ∑ p ∈ SDO, (demDO p : ℝ) * gDO p.1 p.2 ≤
      ∑ p ∈ SDO, ((xsplitDO p.1 * reachPdo p.2 : ℚ) : ℝ) * hDO p.1 p.2 :=
    hasse_dom SDO (fun a b ↦ bitSub a.1 b.1 = true ∧ bitSub a.2 b.2 = true) hdoEdges
      (fun p ↦ xsplitDO p.1 * reachPdo p.2) demDO (fun p ↦ gDO p.1 p.2) (fun p ↦ hDO p.1 p.2)
      (fun e he ↦ ⟨(hdo_valid.1 e he).1, ⟨(hdo_valid.1 e he).2.1, (hdo_valid.1 e he).2.2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hdo_valid.1 e he).2.2.2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hdo_valid.1 e he).2.2.2.2⟩⟩)
      (fun p hp ↦ hdo_valid.2 p.1 (Finset.mem_filter.mp hp).2 p.2)
      (fun p _ ↦ mul_nonneg (hnn1 p.1).2.2.2.1 (reachPdo_nonneg p.2))
      (fun p hp ↦ hgDO_nn p.1 p.2 (Finset.mem_filter.mp hp).2)
      (fun p hp q hq hqp ↦ hgDO_mono p.1 q.1 p.2 q.2 (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 hqp.1 hqp.2)
      (fun p hp ↦ hDO_le p.1 p.2 (Finset.mem_filter.mp hp).2)
  have hDomO3D4 : ∑ p ∈ SDO, (demDO p : ℝ) * gO3D4 (rev5 p.1) p.2 ≤
      ∑ p ∈ SDO, ((xsplitDO p.1 * reachPdo p.2 : ℚ) : ℝ) * hO3D4 (rev5 p.1) p.2 :=
    hasse_dom SDO (fun a b ↦ bitSub a.1 b.1 = true ∧ bitSub a.2 b.2 = true) hdoEdges
      (fun p ↦ xsplitDO p.1 * reachPdo p.2) demDO (fun p ↦ gO3D4 (rev5 p.1) p.2) (fun p ↦ hO3D4 (rev5 p.1) p.2)
      (fun e he ↦ ⟨(hdo_valid.1 e he).1, ⟨(hdo_valid.1 e he).2.1, (hdo_valid.1 e he).2.2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hdo_valid.1 e he).2.2.2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hdo_valid.1 e he).2.2.2.2⟩⟩)
      (fun p hp ↦ hdo_valid.2 p.1 (Finset.mem_filter.mp hp).2 p.2)
      (fun p _ ↦ mul_nonneg (hnn1 p.1).2.2.2.1 (reachPdo_nonneg p.2))
      (fun p hp ↦ hgO3D4_nn (rev5 p.1) p.2 ((rev5_and_iff.2.2.1 (rev5 p.1)).mp (by rw [rev5_invol]; exact (Finset.mem_filter.mp hp).2)))
      (fun p hp q hq hqp ↦ hgO3D4_mono (rev5 p.1) (rev5 q.1) p.2 q.2
        ((rev5_and_iff.2.2.1 (rev5 p.1)).mp (by rw [rev5_invol]; exact (Finset.mem_filter.mp hp).2))
        ((rev5_and_iff.2.2.1 (rev5 q.1)).mp (by rw [rev5_invol]; exact (Finset.mem_filter.mp hq).2))
        (by rw [rev5_bitSub]; exact hqp.1) hqp.2)
      (fun p hp ↦ hO3D4_le (rev5 p.1) p.2 ((rev5_and_iff.2.2.1 (rev5 p.1)).mp (by rw [rev5_invol]; exact (Finset.mem_filter.mp hp).2)))
  -- 4b. Bucket O12 and O23 Hasse domination
  let SO12 : Finset (Fin 32 × Fin 64) := Finset.univ.filter (fun p ↦ (p.1.1 &&& 6) = 6)
  have hDomO12 : ∑ p ∈ SO12, (demO12 p : ℝ) * gO12 p.1 p.2 ≤
      ∑ p ∈ SO12, ((xsplitO12 p.1 * reachPo12 p.2 : ℚ) : ℝ) * hO12 p.1 p.2 :=
    hasse_dom SO12 (fun a b ↦ bitSub a.1 b.1 = true ∧ bitSub a.2 b.2 = true) ho12Edges
      (fun p ↦ xsplitO12 p.1 * reachPo12 p.2) demO12 (fun p ↦ gO12 p.1 p.2) (fun p ↦ hO12 p.1 p.2)
      (fun e he ↦ ⟨(ho12_valid.1 e he).1, ⟨(ho12_valid.1 e he).2.1, (ho12_valid.1 e he).2.2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ho12_valid.1 e he).2.2.2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ho12_valid.1 e he).2.2.2.2⟩⟩)
      (fun p hp ↦ ho12_valid.2 p.1 (Finset.mem_filter.mp hp).2 p.2)
      (fun p _ ↦ mul_nonneg (hnn1 p.1).2.2.2.2.1 (reachPo12_nonneg p.2))
      (fun p hp ↦ hgO12_nn p.1 p.2 (Finset.mem_filter.mp hp).2)
      (fun p hp q hq hqp ↦ hgO12_mono p.1 q.1 p.2 q.2 (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 hqp.1 hqp.2)
      (fun p hp ↦ hO12_le p.1 p.2 (Finset.mem_filter.mp hp).2)
  have hDomO23 : ∑ p ∈ SO12, (demO12 p : ℝ) * gO23 (rev5 p.1) p.2 ≤
      ∑ p ∈ SO12, ((xsplitO12 p.1 * reachPo12 p.2 : ℚ) : ℝ) * hO23 (rev5 p.1) p.2 :=
    hasse_dom SO12 (fun a b ↦ bitSub a.1 b.1 = true ∧ bitSub a.2 b.2 = true) ho12Edges
      (fun p ↦ xsplitO12 p.1 * reachPo12 p.2) demO12 (fun p ↦ gO23 (rev5 p.1) p.2) (fun p ↦ hO23 (rev5 p.1) p.2)
      (fun e he ↦ ⟨(ho12_valid.1 e he).1, ⟨(ho12_valid.1 e he).2.1, (ho12_valid.1 e he).2.2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ho12_valid.1 e he).2.2.2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ho12_valid.1 e he).2.2.2.2⟩⟩)
      (fun p hp ↦ ho12_valid.2 p.1 (Finset.mem_filter.mp hp).2 p.2)
      (fun p _ ↦ mul_nonneg (hnn1 p.1).2.2.2.2.1 (reachPo12_nonneg p.2))
      (fun p hp ↦ hgO23_nn (rev5 p.1) p.2 ((rev5_and_iff.2.2.2.1 (rev5 p.1)).mp (by rw [rev5_invol]; exact (Finset.mem_filter.mp hp).2)))
      (fun p hp q hq hqp ↦ hgO23_mono (rev5 p.1) (rev5 q.1) p.2 q.2
        ((rev5_and_iff.2.2.2.1 (rev5 p.1)).mp (by rw [rev5_invol]; exact (Finset.mem_filter.mp hp).2))
        ((rev5_and_iff.2.2.2.1 (rev5 q.1)).mp (by rw [rev5_invol]; exact (Finset.mem_filter.mp hq).2))
        (by rw [rev5_bitSub]; exact hqp.1) hqp.2)
      (fun p hp ↦ hO23_le (rev5 p.1) p.2 ((rev5_and_iff.2.2.2.1 (rev5 p.1)).mp (by rw [rev5_invol]; exact (Finset.mem_filter.mp hp).2)))
  -- 5. Upper-bound the sum of the 9 RHS terms by ∑ x, reachP5 x * hU x
  have hRHS_O1 := rhs_bucket_le 2 xsplitO1 (fun x ↦ (hnn1 x).2.1) (fun x hx ↦ (h0_o1 x hx).1)
    reachPo1 hU hO1 id (fun _ ↦ rfl) hR_O1
  have hRHS_O3 := rhs_bucket_le 2 xsplitO1 (fun x ↦ (hnn1 x).2.1) (fun x hx ↦ (h0_o1 x hx).1)
    reachPo1 hU hO3 rev5 rev5_invol (fun x hx ↦ hR_O3 (rev5 x) ((rev5_and_iff.1 (rev5 x)).mp (by rw [rev5_invol]; exact hx)))
  have hRHS_D0 := rhs_bucket_le 1 xsplitD0 (fun x ↦ (hnn1 x).2.2.1) (fun x hx ↦ (h0_d0 x hx).1)
    reachPd0 hU hD0 id (fun _ ↦ rfl) hR_D0
  have hRHS_D4 := rhs_bucket_le 1 xsplitD0 (fun x ↦ (hnn1 x).2.2.1) (fun x hx ↦ (h0_d0 x hx).1)
    reachPd0 hU hD4 rev5 rev5_invol (fun x hx ↦ hR_D4 (rev5 x) ((rev5_and_iff.2.1 (rev5 x)).mp (by rw [rev5_invol]; exact hx)))
  have hRHS_DO := rhs_bucket_le 3 xsplitDO (fun x ↦ (hnn1 x).2.2.2.1) (fun x hx ↦ (h0_do x hx).1)
    reachPdo hU hDO id (fun _ ↦ rfl) hR_DO
  have hRHS_O3D4 := rhs_bucket_le 3 xsplitDO (fun x ↦ (hnn1 x).2.2.2.1) (fun x hx ↦ (h0_do x hx).1)
    reachPdo hU hO3D4 rev5 rev5_invol (fun x hx ↦ hR_O3D4 (rev5 x) ((rev5_and_iff.2.2.1 (rev5 x)).mp (by rw [rev5_invol]; exact hx)))
  have hRHS_O12 := rhs_bucket_le 6 xsplitO12 (fun x ↦ (hnn1 x).2.2.2.2.1) (fun x hx ↦ (h0_o12 x hx).1)
    reachPo12 hU hO12 id (fun _ ↦ rfl) hR_O12
  have hRHS_O23 := rhs_bucket_le 6 xsplitO12 (fun x ↦ (hnn1 x).2.2.2.2.1) (fun x hx ↦ (h0_o12 x hx).1)
    reachPo12 hU hO23 rev5 rev5_invol (fun x hx ↦ hR_O23 (rev5 x) ((rev5_and_iff.2.2.2.1 (rev5 x)).mp (by rw [rev5_invol]; exact hx)))
  have hRHS_eq :
      (∑ x : Fin 32, (xsplitU x : ℝ) * hU x) +
      (∑ x : Fin 32, (xsplitO1 x : ℝ) * hU x) +
      (∑ x : Fin 32, (xsplitO1 (rev5 x) : ℝ) * hU x) +
      (∑ x : Fin 32, (xsplitD0 x : ℝ) * hU x) +
      (∑ x : Fin 32, (xsplitD0 (rev5 x) : ℝ) * hU x) +
      (∑ x : Fin 32, (xsplitDO x : ℝ) * hU x) +
      (∑ x : Fin 32, (xsplitDO (rev5 x) : ℝ) * hU x) +
      (∑ x : Fin 32, (xsplitO12 x : ℝ) * hU x) +
      (∑ x : Fin 32, (xsplitO12 (rev5 x) : ℝ) * hU x) =
      ∑ x : Fin 32, (reachP5 x : ℝ) * hU x := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _
    unfold xsplitU; push_cast; ring
  -- 6. Lower-bound the sum of the 9 LHS terms by ∑ y, targetQ 5 y * gU y
  have hLHS_U :
      (∑ y : Fin 32, (qsplitU y : ℝ) * gU y) +
      (∑ y : Fin 32, if (y.1 &&& 2) = 2 then (coll0O1 y : ℝ) * gO1 y 0 else 0) +
      (∑ y : Fin 32, if (y.1 &&& 2) = 2 then (coll0O1 y : ℝ) * gO3 (rev5 y) 0 else 0) +
      (∑ y : Fin 32, if (y.1 &&& 1) = 1 then (coll0D0 y : ℝ) * gD0 y 0 else 0) +
      (∑ y : Fin 32, if (y.1 &&& 1) = 1 then (coll0D0 y : ℝ) * gD4 (rev5 y) 0 else 0) +
      (∑ y : Fin 32, if (y.1 &&& 3) = 3 then (coll0DO y : ℝ) * gDO y 0 else 0) +
      (∑ y : Fin 32, if (y.1 &&& 3) = 3 then (coll0DO y : ℝ) * gO3D4 (rev5 y) 0 else 0) +
      (∑ y : Fin 32, if (y.1 &&& 6) = 6 then (coll0O12 y : ℝ) * gO12 y 0 else 0) +
      (∑ y : Fin 32, if (y.1 &&& 6) = 6 then (coll0O12 y : ℝ) * gO23 (rev5 y) 0 else 0) ≤
      ∑ y : Fin 32, (demUnexp y : ℝ) * gU y := by
    have hexp : ∑ y : Fin 32, (demUnexp y : ℝ) * gU y =
        (∑ y : Fin 32, (qsplitU y : ℝ) * gU y) +
        (∑ y : Fin 32, if (y.1 &&& 2) = 0 then (coll0O1 (setMask y 2) : ℝ) * gU y else 0) +
        (∑ y : Fin 32, if (y.1 &&& 8) = 0 then (coll0O1 (rev5 (setMask y 8)) : ℝ) * gU y else 0) +
        (∑ y : Fin 32, if (y.1 &&& 1) = 0 then (coll0D0 (setMask y 1) : ℝ) * gU y else 0) +
        (∑ y : Fin 32, if (y.1 &&& 16) = 0 then (coll0D0 (rev5 (setMask y 16)) : ℝ) * gU y else 0) +
        (∑ y : Fin 32, if (y.1 &&& 3) = 0 then (coll0DO (setMask y 3) : ℝ) * gU y else 0) +
        (∑ y : Fin 32, if (y.1 &&& 24) = 0 then (coll0DO (rev5 (setMask y 24)) : ℝ) * gU y else 0) +
        (∑ y : Fin 32, if (y.1 &&& 6) = 0 then (coll0O12 (setMask y 6) : ℝ) * gU y else 0) +
        (∑ y : Fin 32, if (y.1 &&& 12) = 0 then (coll0O12 (rev5 (setMask y 12)) : ℝ) * gU y else 0) := by
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro y _
      unfold demUnexp
      simp only [Rat.cast_add, apply_ite (Rat.cast (K := ℝ)), Rat.cast_zero, add_mul, ite_mul, zero_mul]
    rw [hexp]
    have h1 : (∑ y : Fin 32, if (y.1 &&& 2) = 2 then (coll0O1 y : ℝ) * gO1 y 0 else 0) ≤
        ∑ y : Fin 32, if (y.1 &&& 2) = 0 then (coll0O1 (setMask y 2) : ℝ) * gU y else 0 := by
      rw [sum_coll_shift 2 (by simp) (fun z ↦ (coll0O1 z : ℝ))]
      apply Finset.sum_le_sum; intro y _
      split_ifs with hy
      · exact mul_le_mul_of_nonneg_left (hC_O1 y hy) (by exact_mod_cast (hnn2 y).1)
      · rfl
    have h2 : (∑ y : Fin 32, if (y.1 &&& 2) = 2 then (coll0O1 y : ℝ) * gO3 (rev5 y) 0 else 0) ≤
        ∑ y : Fin 32, if (y.1 &&& 8) = 0 then (coll0O1 (rev5 (setMask y 8)) : ℝ) * gU y else 0 := by
      rw [sum_coll_shift 8 (by simp) (fun z ↦ (coll0O1 (rev5 z) : ℝ))]
      rw [← sum_rev5_eq (fun y ↦ if (y.1 &&& 8) = 8 then (coll0O1 (rev5 y) : ℝ) * gU (clearMask y 8) else 0)]
      apply Finset.sum_le_sum; intro y _
      simp only [rev5_invol, ← rev5_and_iff.1 (rev5 y)]
      split_ifs with hy
      · exact mul_le_mul_of_nonneg_left
          (hC_O3 (rev5 y) ((rev5_and_iff.1 (rev5 y)).mp (by rw [rev5_invol]; exact hy)))
          (by exact_mod_cast (hnn2 y).1)
      · rfl
    have h3 : (∑ y : Fin 32, if (y.1 &&& 1) = 1 then (coll0D0 y : ℝ) * gD0 y 0 else 0) ≤
        ∑ y : Fin 32, if (y.1 &&& 1) = 0 then (coll0D0 (setMask y 1) : ℝ) * gU y else 0 := by
      rw [sum_coll_shift 1 (by simp) (fun z ↦ (coll0D0 z : ℝ))]
      apply Finset.sum_le_sum; intro y _
      split_ifs with hy
      · exact mul_le_mul_of_nonneg_left (hC_D0 y hy) (by exact_mod_cast (hnn2 y).2.2.1)
      · rfl
    have h4 : (∑ y : Fin 32, if (y.1 &&& 1) = 1 then (coll0D0 y : ℝ) * gD4 (rev5 y) 0 else 0) ≤
        ∑ y : Fin 32, if (y.1 &&& 16) = 0 then (coll0D0 (rev5 (setMask y 16)) : ℝ) * gU y else 0 := by
      rw [sum_coll_shift 16 (by simp) (fun z ↦ (coll0D0 (rev5 z) : ℝ))]
      rw [← sum_rev5_eq (fun y ↦ if (y.1 &&& 16) = 16 then (coll0D0 (rev5 y) : ℝ) * gU (clearMask y 16) else 0)]
      apply Finset.sum_le_sum; intro y _
      simp only [rev5_invol, ← rev5_and_iff.2.1 (rev5 y)]
      split_ifs with hy
      · exact mul_le_mul_of_nonneg_left
          (hC_D4 (rev5 y) ((rev5_and_iff.2.1 (rev5 y)).mp (by rw [rev5_invol]; exact hy)))
          (by exact_mod_cast (hnn2 y).2.2.1)
      · rfl
    have h5 : (∑ y : Fin 32, if (y.1 &&& 3) = 3 then (coll0DO y : ℝ) * gDO y 0 else 0) ≤
        ∑ y : Fin 32, if (y.1 &&& 3) = 0 then (coll0DO (setMask y 3) : ℝ) * gU y else 0 := by
      rw [sum_coll_shift 3 (by simp) (fun z ↦ (coll0DO z : ℝ))]
      apply Finset.sum_le_sum; intro y _
      split_ifs with hy
      · exact mul_le_mul_of_nonneg_left (hC_DO y hy) (by exact_mod_cast (hnn2 y).2.2.2.2.1)
      · rfl
    have h6 : (∑ y : Fin 32, if (y.1 &&& 3) = 3 then (coll0DO y : ℝ) * gO3D4 (rev5 y) 0 else 0) ≤
        ∑ y : Fin 32, if (y.1 &&& 24) = 0 then (coll0DO (rev5 (setMask y 24)) : ℝ) * gU y else 0 := by
      rw [sum_coll_shift 24 (by simp) (fun z ↦ (coll0DO (rev5 z) : ℝ))]
      rw [← sum_rev5_eq (fun y ↦ if (y.1 &&& 24) = 24 then (coll0DO (rev5 y) : ℝ) * gU (clearMask y 24) else 0)]
      apply Finset.sum_le_sum; intro y _
      simp only [rev5_invol, ← rev5_and_iff.2.2.1 (rev5 y)]
      split_ifs with hy
      · exact mul_le_mul_of_nonneg_left
          (hC_O3D4 (rev5 y) ((rev5_and_iff.2.2.1 (rev5 y)).mp (by rw [rev5_invol]; exact hy)))
          (by exact_mod_cast (hnn2 y).2.2.2.2.1)
      · rfl
    have h7 : (∑ y : Fin 32, if (y.1 &&& 6) = 6 then (coll0O12 y : ℝ) * gO12 y 0 else 0) ≤
        ∑ y : Fin 32, if (y.1 &&& 6) = 0 then (coll0O12 (setMask y 6) : ℝ) * gU y else 0 := by
      rw [sum_coll_shift 6 (by simp) (fun z ↦ (coll0O12 z : ℝ))]
      apply Finset.sum_le_sum; intro y _
      split_ifs with hy
      · exact mul_le_mul_of_nonneg_left (hC_O12 y hy) (by exact_mod_cast (hnn2 y).2.2.2.2.2.2.1)
      · rfl
    have h8 : (∑ y : Fin 32, if (y.1 &&& 6) = 6 then (coll0O12 y : ℝ) * gO23 (rev5 y) 0 else 0) ≤
        ∑ y : Fin 32, if (y.1 &&& 12) = 0 then (coll0O12 (rev5 (setMask y 12)) : ℝ) * gU y else 0 := by
      rw [sum_coll_shift 12 (by simp) (fun z ↦ (coll0O12 (rev5 z) : ℝ))]
      rw [← sum_rev5_eq (fun y ↦ if (y.1 &&& 12) = 12 then (coll0O12 (rev5 y) : ℝ) * gU (clearMask y 12) else 0)]
      apply Finset.sum_le_sum; intro y _
      simp only [rev5_invol, ← rev5_and_iff.2.2.2.1 (rev5 y)]
      split_ifs with hy
      · exact mul_le_mul_of_nonneg_left
          (hC_O23 (rev5 y) ((rev5_and_iff.2.2.2.1 (rev5 y)).mp (by rw [rev5_invol]; exact hy)))
          (by exact_mod_cast (hnn2 y).2.2.2.2.2.2.1)
      · rfl
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add le_rfl h1) h2) h3) h4) h5) h6) h7) h8
  have hLHS_O1_gen : ∀ (gB : Fin 32 → Fin 8 → ℝ) (gP : Fin 32 → Fin 32 → ℝ)
      (hP16 : ∀ y, (y.1 &&& 3) = 3 → gP y ⟨16, by decide⟩ ≤ gB (clearMask y 1) ⟨4, by decide⟩),
      (∑ y : Fin 32, if (y.1 &&& 2) = 2 then
          (qsplitO1 y : ℝ) * (∑ z : Fin 8, (targetQ 3 z : ℝ) * gB y z) else 0) -
      (∑ y : Fin 32, if (y.1 &&& 2) = 2 then (coll0O1 y : ℝ) * gB y 0 else 0) +
      (∑ y : Fin 32, if (y.1 &&& 3) = 3 then (pcollDO y ⟨16, by decide⟩ : ℝ) * gP y ⟨16, by decide⟩ else 0) ≤
      ∑ p ∈ SO1, (demO1 p : ℝ) * gB p.1 p.2 := by
    intro gB gP hP16
    have hexp : ∑ p ∈ SO1, (demO1 p : ℝ) * gB p.1 p.2 =
        (∑ y : Fin 32, if (y.1 &&& 2) = 2 then
          (qsplitO1 y : ℝ) * (∑ z : Fin 8, (targetQ 3 z : ℝ) * gB y z) - (coll0O1 y : ℝ) * gB y 0 else 0) +
        (∑ y : Fin 32, if (y.1 &&& 2) = 2 ∧ (y.1 &&& 1) = 0 then
          (pcollDO (setMask y 1) ⟨16, by decide⟩ : ℝ) * gB y ⟨4, by decide⟩ else 0) := by
      rw [Finset.sum_filter, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro y _
      by_cases hy : (y.1 &&& 2) = 2
      · simp only [hy, ite_true, true_and]
        have hpart1 : ∑ z : Fin 8, (demO1 (y, z) : ℝ) * gB y z =
            (∑ z : Fin 8, ((if z.1 = 0 then keep0O1 y else qsplitO1 y * targetQ 3 z : ℚ) : ℝ) * gB y z) +
            (∑ z : Fin 8, ((if z.1 = 4 ∧ (y.1 &&& 1) = 0 then pcollDO (setMask y 1) ⟨16, by decide⟩ else 0 : ℚ) : ℝ) * gB y z) := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro z _
          unfold demO1; push_cast; ring
        rw [hpart1]
        have ha : (∑ z : Fin 8, ((if z.1 = 0 then keep0O1 y else qsplitO1 y * targetQ 3 z : ℚ) : ℝ) * gB y z) =
            (qsplitO1 y : ℝ) * (∑ z : Fin 8, (targetQ 3 z : ℝ) * gB y z) - (coll0O1 y : ℝ) * gB y 0 := by
          rw [Finset.mul_sum]
          have hsub : (∑ z : Fin 8, (qsplitO1 y : ℝ) * ((targetQ 3 z : ℝ) * gB y z)) - (coll0O1 y : ℝ) * gB y 0 =
              ∑ z : Fin 8, ((qsplitO1 y : ℝ) * ((targetQ 3 z : ℝ) * gB y z) -
                if z = 0 then (coll0O1 y : ℝ) * gB y 0 else 0) := by
            rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']; simp
          rw [hsub]; apply Finset.sum_congr rfl; intro z _
          by_cases hz : z = 0
          · subst hz; simp [keep0O1]; ring
          · have hz1 : z.1 ≠ 0 := fun h ↦ hz (Fin.ext h)
            simp [hz, hz1]; ring
        have hb : (∑ z : Fin 8, ((if z.1 = 4 ∧ (y.1 &&& 1) = 0 then pcollDO (setMask y 1) ⟨16, by decide⟩ else 0 : ℚ) : ℝ) * gB y z) =
            if (y.1 &&& 1) = 0 then (pcollDO (setMask y 1) ⟨16, by decide⟩ : ℝ) * gB y ⟨4, by decide⟩ else 0 := by
          have hz4 : ∀ z : Fin 8, (z.1 = 4) ↔ z = ⟨4, by decide⟩ := fun z ↦ ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
          simp_rw [hz4]
          by_cases h1 : (y.1 &&& 1) = 0
          · simp only [h1, and_true, ite_true, apply_ite (Rat.cast (K := ℝ)), Rat.cast_zero,
              ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
          · simp only [h1, and_false, ite_false, Rat.cast_zero, zero_mul, Finset.sum_const_zero]
        rw [ha, hb]
      · simp [hy]
    have hsplit_s : (∑ y : Fin 32, if (y.1 &&& 2) = 2 then
          (qsplitO1 y : ℝ) * (∑ z : Fin 8, (targetQ 3 z : ℝ) * gB y z) - (coll0O1 y : ℝ) * gB y 0 else 0) =
        (∑ y : Fin 32, if (y.1 &&& 2) = 2 then (qsplitO1 y : ℝ) * (∑ z : Fin 8, (targetQ 3 z : ℝ) * gB y z) else 0) -
        (∑ y : Fin 32, if (y.1 &&& 2) = 2 then (coll0O1 y : ℝ) * gB y 0 else 0) := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro y _; split_ifs <;> ring
    rw [hexp, hsplit_s]
    have hpc : (∑ y : Fin 32, if (y.1 &&& 3) = 3 then (pcollDO y ⟨16, by decide⟩ : ℝ) * gP y ⟨16, by decide⟩ else 0) ≤
        ∑ y : Fin 32, if (y.1 &&& 2) = 2 ∧ (y.1 &&& 1) = 0 then
          (pcollDO (setMask y 1) ⟨16, by decide⟩ : ℝ) * gB y ⟨4, by decide⟩ else 0 := by
      rw [sum_pcoll_shift_1 (fun y ↦ (pcollDO y ⟨16, by decide⟩ : ℝ)) (fun y ↦ gB y ⟨4, by decide⟩)]
      apply Finset.sum_le_sum; intro y _
      split_ifs with hy
      · exact mul_le_mul_of_nonneg_left (hP16 y hy) (by exact_mod_cast (hpcoll y ⟨16, by decide⟩).1)
      · rfl
    exact add_le_add le_rfl hpc
  have hLHS_D0_gen : ∀ (gB : Fin 32 → Fin 16 → ℝ) (gP : Fin 32 → Fin 32 → ℝ)
      (hPd : ∀ y, (y.1 &&& 3) = 3 → ∀ z : Fin 32, (h : z.1 = 1 ∨ z.1 = 2 ∨ z.1 = 3) →
        gP y z ≤ gB (clearMask y 2) ⟨z.1, by omega⟩),
      (∑ y : Fin 32, if (y.1 &&& 1) = 1 then
          (qsplitD0 y : ℝ) * (∑ z : Fin 16, (targetQ 4 z : ℝ) * gB y z) else 0) -
      (∑ y : Fin 32, if (y.1 &&& 1) = 1 then (coll0D0 y : ℝ) * gB y 0 else 0) +
      (∑ y : Fin 32, if (y.1 &&& 3) = 3 then
          (pcollDO y ⟨1, by decide⟩ : ℝ) * gP y ⟨1, by decide⟩ +
          (pcollDO y ⟨2, by decide⟩ : ℝ) * gP y ⟨2, by decide⟩ +
          (pcollDO y ⟨3, by decide⟩ : ℝ) * gP y ⟨3, by decide⟩ else 0) ≤
      ∑ p ∈ SD0, (demD0 p : ℝ) * gB p.1 p.2 := by
    intro gB gP hPd
    have hexp : ∑ p ∈ SD0, (demD0 p : ℝ) * gB p.1 p.2 =
        (∑ y : Fin 32, if (y.1 &&& 1) = 1 then
          (qsplitD0 y : ℝ) * (∑ z : Fin 16, (targetQ 4 z : ℝ) * gB y z) - (coll0D0 y : ℝ) * gB y 0 else 0) +
        (∑ y : Fin 32, if (y.1 &&& 1) = 1 ∧ (y.1 &&& 2) = 0 then
          (pcollDO (setMask y 2) ⟨1, by decide⟩ : ℝ) * gB y ⟨1, by decide⟩ else 0) +
        (∑ y : Fin 32, if (y.1 &&& 1) = 1 ∧ (y.1 &&& 2) = 0 then
          (pcollDO (setMask y 2) ⟨2, by decide⟩ : ℝ) * gB y ⟨2, by decide⟩ else 0) +
        (∑ y : Fin 32, if (y.1 &&& 1) = 1 ∧ (y.1 &&& 2) = 0 then
          (pcollDO (setMask y 2) ⟨3, by decide⟩ : ℝ) * gB y ⟨3, by decide⟩ else 0) := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro y _
      by_cases hy : (y.1 &&& 1) = 1
      · simp only [hy, ite_true, true_and]
        have hpart1 : ∑ z : Fin 16, (demD0 (y, z) : ℝ) * gB y z =
            (∑ z : Fin 16, ((if z.1 = 0 then keep0D0 y else qsplitD0 y * targetQ 4 z : ℚ) : ℝ) * gB y z) +
            (∑ z : Fin 16, ((if (z.1 = 1 ∨ z.1 = 2 ∨ z.1 = 3) ∧ (y.1 &&& 2) = 0 then
              pcollDO (setMask y 2) ⟨z.1, by omega⟩ else 0 : ℚ) : ℝ) * gB y z) := by
          rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro z _
          unfold demD0; push_cast; ring
        rw [hpart1]
        have ha : (∑ z : Fin 16, ((if z.1 = 0 then keep0D0 y else qsplitD0 y * targetQ 4 z : ℚ) : ℝ) * gB y z) =
            (qsplitD0 y : ℝ) * (∑ z : Fin 16, (targetQ 4 z : ℝ) * gB y z) - (coll0D0 y : ℝ) * gB y 0 := by
          rw [Finset.mul_sum]
          have hsub : (∑ z : Fin 16, (qsplitD0 y : ℝ) * ((targetQ 4 z : ℝ) * gB y z)) - (coll0D0 y : ℝ) * gB y 0 =
              ∑ z : Fin 16, ((qsplitD0 y : ℝ) * ((targetQ 4 z : ℝ) * gB y z) -
                if z = 0 then (coll0D0 y : ℝ) * gB y 0 else 0) := by
            rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']; simp
          rw [hsub]; apply Finset.sum_congr rfl; intro z _
          by_cases hz : z = 0
          · subst hz; simp [keep0D0]; ring
          · have hz1 : z.1 ≠ 0 := fun h ↦ hz (Fin.ext h)
            simp [hz, hz1]; ring
        have hb : (∑ z : Fin 16, ((if (z.1 = 1 ∨ z.1 = 2 ∨ z.1 = 3) ∧ (y.1 &&& 2) = 0 then
              pcollDO (setMask y 2) ⟨z.1, by omega⟩ else 0 : ℚ) : ℝ) * gB y z) =
            (if (y.1 &&& 2) = 0 then (pcollDO (setMask y 2) ⟨1, by decide⟩ : ℝ) * gB y ⟨1, by decide⟩ else 0) +
            (if (y.1 &&& 2) = 0 then (pcollDO (setMask y 2) ⟨2, by decide⟩ : ℝ) * gB y ⟨2, by decide⟩ else 0) +
            (if (y.1 &&& 2) = 0 then (pcollDO (setMask y 2) ⟨3, by decide⟩ : ℝ) * gB y ⟨3, by decide⟩ else 0) := by
          by_cases h2 : (y.1 &&& 2) = 0
          · simp only [h2, and_true, ite_true]
            have hconv : (∑ z : Fin 16, ((if z.1 = 1 ∨ z.1 = 2 ∨ z.1 = 3 then pcollDO (setMask y 2) ⟨z.1, by omega⟩ else 0 : ℚ) : ℝ) * gB y z) =
                ∑ z : Fin 16,
                  ((if z = ⟨1, by decide⟩ then (pcollDO (setMask y 2) ⟨1, by decide⟩ : ℝ) * gB y ⟨1, by decide⟩ else 0) +
                   (if z = ⟨2, by decide⟩ then (pcollDO (setMask y 2) ⟨2, by decide⟩ : ℝ) * gB y ⟨2, by decide⟩ else 0) +
                   (if z = ⟨3, by decide⟩ then (pcollDO (setMask y 2) ⟨3, by decide⟩ : ℝ) * gB y ⟨3, by decide⟩ else 0)) := by
              apply Finset.sum_congr rfl; intro z _
              by_cases h1 : z = ⟨1, by decide⟩
              · subst h1; simp
              · by_cases h2' : z = ⟨2, by decide⟩
                · subst h2'; simp
                · by_cases h3' : z = ⟨3, by decide⟩
                  · subst h3'; simp
                  · have hn : ¬(z.1 = 1 ∨ z.1 = 2 ∨ z.1 = 3) := by
                      rintro (h | h | h)
                      · exact h1 (Fin.ext h)
                      · exact h2' (Fin.ext h)
                      · exact h3' (Fin.ext h)
                    simp only [hn, ite_false, h1, h2', h3', Rat.cast_zero, zero_mul, add_zero]
            rw [hconv, Finset.sum_add_distrib, Finset.sum_add_distrib]
            simp
          · simp only [h2, and_false, ite_false, Rat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
        rw [ha, hb]; ring
      · simp only [hy, ite_false, false_and, add_zero, Finset.sum_const_zero]
    have hsplit_s : (∑ y : Fin 32, if (y.1 &&& 1) = 1 then
          (qsplitD0 y : ℝ) * (∑ z : Fin 16, (targetQ 4 z : ℝ) * gB y z) - (coll0D0 y : ℝ) * gB y 0 else 0) =
        (∑ y : Fin 32, if (y.1 &&& 1) = 1 then (qsplitD0 y : ℝ) * (∑ z : Fin 16, (targetQ 4 z : ℝ) * gB y z) else 0) -
        (∑ y : Fin 32, if (y.1 &&& 1) = 1 then (coll0D0 y : ℝ) * gB y 0 else 0) := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro y _; split_ifs <;> ring
    rw [hexp, hsplit_s]
    have hpc : ∀ (k : ℕ) (hk : k = 1 ∨ k = 2 ∨ k = 3),
        (∑ y : Fin 32, if (y.1 &&& 3) = 3 then (pcollDO y ⟨k, by omega⟩ : ℝ) * gP y ⟨k, by omega⟩ else 0) ≤
        ∑ y : Fin 32, if (y.1 &&& 1) = 1 ∧ (y.1 &&& 2) = 0 then
          (pcollDO (setMask y 2) ⟨k, by omega⟩ : ℝ) * gB y ⟨k, by omega⟩ else 0 := by
      intro k hk
      rw [sum_pcoll_shift_2 (fun y ↦ (pcollDO y ⟨k, by omega⟩ : ℝ)) (fun y ↦ gB y ⟨k, by omega⟩)]
      apply Finset.sum_le_sum; intro y _
      split_ifs with hy
      · exact mul_le_mul_of_nonneg_left (hPd y hy ⟨k, by omega⟩ hk) (by exact_mod_cast (hpcoll y ⟨k, by omega⟩).1)
      · rfl
    have h1 := hpc 1 (Or.inl rfl)
    have h2 := hpc 2 (Or.inr (Or.inl rfl))
    have h3 := hpc 3 (Or.inr (Or.inr rfl))
    have hcomb : (∑ y : Fin 32, if (y.1 &&& 3) = 3 then
          (pcollDO y ⟨1, by decide⟩ : ℝ) * gP y ⟨1, by decide⟩ +
          (pcollDO y ⟨2, by decide⟩ : ℝ) * gP y ⟨2, by decide⟩ +
          (pcollDO y ⟨3, by decide⟩ : ℝ) * gP y ⟨3, by decide⟩ else 0) =
        (∑ y : Fin 32, if (y.1 &&& 3) = 3 then (pcollDO y ⟨1, by decide⟩ : ℝ) * gP y ⟨1, by decide⟩ else 0) +
        (∑ y : Fin 32, if (y.1 &&& 3) = 3 then (pcollDO y ⟨2, by decide⟩ : ℝ) * gP y ⟨2, by decide⟩ else 0) +
        (∑ y : Fin 32, if (y.1 &&& 3) = 3 then (pcollDO y ⟨3, by decide⟩ : ℝ) * gP y ⟨3, by decide⟩ else 0) := by
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro y _; split_ifs <;> ring
    rw [hcomb, ← add_assoc, ← add_assoc]
    exact add_le_add (add_le_add (add_le_add le_rfl h1) h2) h3
  have hLHS_DO_gen : ∀ (gP : Fin 32 → Fin 32 → ℝ),
      ∑ p ∈ SDO, (demDO p : ℝ) * gP p.1 p.2 =
      (∑ y : Fin 32, if (y.1 &&& 3) = 3 then (qsplitDO y : ℝ) * (∑ z : Fin 32, (targetQ 5 z : ℝ) * gP y z) else 0) -
      (∑ y : Fin 32, if (y.1 &&& 3) = 3 then (coll0DO y : ℝ) * gP y 0 else 0) -
      (∑ y : Fin 32, if (y.1 &&& 3) = 3 then (pcollDO y ⟨16, by decide⟩ : ℝ) * gP y ⟨16, by decide⟩ else 0) -
      (∑ y : Fin 32, if (y.1 &&& 3) = 3 then
          (pcollDO y ⟨1, by decide⟩ : ℝ) * gP y ⟨1, by decide⟩ +
          (pcollDO y ⟨2, by decide⟩ : ℝ) * gP y ⟨2, by decide⟩ +
          (pcollDO y ⟨3, by decide⟩ : ℝ) * gP y ⟨3, by decide⟩ else 0) := by
    intro gP
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp only [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro y _
    by_cases hy : (y.1 &&& 3) = 3
    · simp only [hy, ite_true]
      rw [Finset.mul_sum]
      have hsub :
          (∑ z : Fin 32, (qsplitDO y : ℝ) * ((targetQ 5 z : ℝ) * gP y z)) -
          (coll0DO y : ℝ) * gP y 0 -
          (pcollDO y ⟨16, by decide⟩ : ℝ) * gP y ⟨16, by decide⟩ -
          ((pcollDO y ⟨1, by decide⟩ : ℝ) * gP y ⟨1, by decide⟩ +
           (pcollDO y ⟨2, by decide⟩ : ℝ) * gP y ⟨2, by decide⟩ +
           (pcollDO y ⟨3, by decide⟩ : ℝ) * gP y ⟨3, by decide⟩) =
          ∑ z : Fin 32, ((qsplitDO y : ℝ) * ((targetQ 5 z : ℝ) * gP y z) -
            (if z = 0 then (coll0DO y : ℝ) * gP y 0 else 0) -
            (if z = ⟨16, by decide⟩ then (pcollDO y ⟨16, by decide⟩ : ℝ) * gP y ⟨16, by decide⟩ else 0) -
            (if z = ⟨1, by decide⟩ then (pcollDO y ⟨1, by decide⟩ : ℝ) * gP y ⟨1, by decide⟩ else 0) -
            (if z = ⟨2, by decide⟩ then (pcollDO y ⟨2, by decide⟩ : ℝ) * gP y ⟨2, by decide⟩ else 0) -
            (if z = ⟨3, by decide⟩ then (pcollDO y ⟨3, by decide⟩ : ℝ) * gP y ⟨3, by decide⟩ else 0)) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; ring
      rw [hsub]; apply Finset.sum_congr rfl; intro z _
      unfold demDO
      by_cases h0 : z.1 = 0
      · have hz0 : z = 0 := Fin.ext h0; subst hz0; simp [keep0DO]; ring
      · by_cases h1 : z.1 = 1
        · have hz1 : z = ⟨1, by decide⟩ := Fin.ext h1; subst hz1; simp [pkeepDO]; ring
        · by_cases h2 : z.1 = 2
          · have hz2 : z = ⟨2, by decide⟩ := Fin.ext h2; subst hz2; simp [pkeepDO]; ring
          · by_cases h3 : z.1 = 3
            · have hz3 : z = ⟨3, by decide⟩ := Fin.ext h3; subst hz3; simp [pkeepDO]; ring
            · by_cases h16 : z.1 = 16
              · have hz16 : z = ⟨16, by decide⟩ := Fin.ext h16; subst hz16; simp [pkeepDO]; ring
              · have hn0 : z ≠ 0 := fun h ↦ h0 (congrArg Fin.val h)
                have hn1 : z ≠ ⟨1, by decide⟩ := fun h ↦ h1 (congrArg Fin.val h)
                have hn2 : z ≠ ⟨2, by decide⟩ := fun h ↦ h2 (congrArg Fin.val h)
                have hn3 : z ≠ ⟨3, by decide⟩ := fun h ↦ h3 (congrArg Fin.val h)
                have hn16 : z ≠ ⟨16, by decide⟩ := fun h ↦ h16 (congrArg Fin.val h)
                simp only [h0, h1, h2, h3, h16, hn0, hn1, hn2, hn3, hn16, ite_false, or_self, sub_zero, Rat.cast_mul]; ring
    · simp [hy]
  have hLHS_O12_gen : ∀ (gP : Fin 32 → Fin 64 → ℝ),
      ∑ p ∈ SO12, (demO12 p : ℝ) * gP p.1 p.2 =
      (∑ y : Fin 32, if (y.1 &&& 6) = 6 then (qsplitO12 y : ℝ) * (∑ z : Fin 64, (targetQ 6 z : ℝ) * gP y z) else 0) -
      (∑ y : Fin 32, if (y.1 &&& 6) = 6 then (coll0O12 y : ℝ) * gP y 0 else 0) := by
    intro gP
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp only [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro y _
    by_cases hy : (y.1 &&& 6) = 6
    · simp only [hy, ite_true]
      rw [Finset.mul_sum]
      have hsub :
          (∑ z : Fin 64, (qsplitO12 y : ℝ) * ((targetQ 6 z : ℝ) * gP y z)) -
          (coll0O12 y : ℝ) * gP y 0 =
          ∑ z : Fin 64, ((qsplitO12 y : ℝ) * ((targetQ 6 z : ℝ) * gP y z) -
            if z = 0 then (coll0O12 y : ℝ) * gP y 0 else 0) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsub]; apply Finset.sum_congr rfl; intro z _
      unfold demO12
      by_cases h0 : z = 0
      · subst h0; simp [keep0O12]; ring
      · have h0' : z.1 ≠ 0 := fun h ↦ h0 (Fin.ext h)
        simp [h0, h0']; ring
    · simp [hy]
  have hLO1 := hLHS_O1_gen gO1 gDO hP_DO_16
  have hLO3 := hLHS_O1_gen (fun y z ↦ gO3 (rev5 y) z) (fun y z ↦ gO3D4 (rev5 y) z)
    (fun y hy ↦ by
      rw [rev5_clearMask.2.2.2.1]
      exact hP_O3D4_16 (rev5 y) ((rev5_and_iff.2.2.1 (rev5 y)).mp (by rw [rev5_invol]; exact hy)))
  have hLD0 := hLHS_D0_gen gD0 gDO hP_DO_d0
  have hLD4 := hLHS_D0_gen (fun y z ↦ gD4 (rev5 y) z) (fun y z ↦ gO3D4 (rev5 y) z)
    (fun y hy z hz ↦ by
      rw [rev5_clearMask.2.2.2.2.1]
      exact hP_O3D4_d4 (rev5 y) ((rev5_and_iff.2.2.1 (rev5 y)).mp (by rw [rev5_invol]; exact hy)) z hz)
  have hLDO := hLHS_DO_gen gDO
  have hLO3D4 := hLHS_DO_gen (fun y z ↦ gO3D4 (rev5 y) z)
  have hLO12 := hLHS_O12_gen gO12
  have hLO23 := hLHS_O12_gen (fun y z ↦ gO23 (rev5 y) z)
  have hqO1 : (∑ y : Fin 32, if (y.1 &&& 2) = 2 then (qsplitO1 y : ℝ) * (∑ z : Fin 8, (targetQ 3 z : ℝ) * gO1 y z) else 0) =
      ∑ y : Fin 32, (qsplitO1 y : ℝ) * gU y := by
    apply Finset.sum_congr rfl; intro y _
    by_cases hy : (y.1 &&& 2) = 2
    · simp [hy, hL_O1 y hy]
    · simp [hy, (h0_o1 y hy).2.1]
  have hqO3 : (∑ y : Fin 32, if (y.1 &&& 2) = 2 then (qsplitO1 y : ℝ) * (∑ z : Fin 8, (targetQ 3 z : ℝ) * gO3 (rev5 y) z) else 0) =
      ∑ y : Fin 32, (qsplitO1 (rev5 y) : ℝ) * gU y := by
    rw [← sum_rev5_eq (fun y ↦ (qsplitO1 (rev5 y) : ℝ) * gU y)]
    apply Finset.sum_congr rfl; intro y _
    rw [rev5_invol]
    by_cases hy : (y.1 &&& 2) = 2
    · simp [hy, hL_O3 (rev5 y) ((rev5_and_iff.1 (rev5 y)).mp (by rw [rev5_invol]; exact hy))]
    · simp [hy, (h0_o1 y hy).2.1]
  have hqD0 : (∑ y : Fin 32, if (y.1 &&& 1) = 1 then (qsplitD0 y : ℝ) * (∑ z : Fin 16, (targetQ 4 z : ℝ) * gD0 y z) else 0) =
      ∑ y : Fin 32, (qsplitD0 y : ℝ) * gU y := by
    apply Finset.sum_congr rfl; intro y _
    by_cases hy : (y.1 &&& 1) = 1
    · simp [hy, hL_D0 y hy]
    · simp [(h0_d0 y hy).2.1]
  have hqD4 : (∑ y : Fin 32, if (y.1 &&& 1) = 1 then (qsplitD0 y : ℝ) * (∑ z : Fin 16, (targetQ 4 z : ℝ) * gD4 (rev5 y) z) else 0) =
      ∑ y : Fin 32, (qsplitD0 (rev5 y) : ℝ) * gU y := by
    rw [← sum_rev5_eq (fun y ↦ (qsplitD0 (rev5 y) : ℝ) * gU y)]
    apply Finset.sum_congr rfl; intro y _
    rw [rev5_invol]
    by_cases hy : (y.1 &&& 1) = 1
    · simp [hy, hL_D4 (rev5 y) ((rev5_and_iff.2.1 (rev5 y)).mp (by rw [rev5_invol]; exact hy))]
    · simp [(h0_d0 y hy).2.1]
  have hqDO : (∑ y : Fin 32, if (y.1 &&& 3) = 3 then (qsplitDO y : ℝ) * (∑ z : Fin 32, (targetQ 5 z : ℝ) * gDO y z) else 0) =
      ∑ y : Fin 32, (qsplitDO y : ℝ) * gU y := by
    apply Finset.sum_congr rfl; intro y _
    by_cases hy : (y.1 &&& 3) = 3
    · simp [hy, hL_DO y hy]
    · simp [hy, (h0_do y hy).2.1]
  have hqO3D4 : (∑ y : Fin 32, if (y.1 &&& 3) = 3 then (qsplitDO y : ℝ) * (∑ z : Fin 32, (targetQ 5 z : ℝ) * gO3D4 (rev5 y) z) else 0) =
      ∑ y : Fin 32, (qsplitDO (rev5 y) : ℝ) * gU y := by
    rw [← sum_rev5_eq (fun y ↦ (qsplitDO (rev5 y) : ℝ) * gU y)]
    apply Finset.sum_congr rfl; intro y _
    rw [rev5_invol]
    by_cases hy : (y.1 &&& 3) = 3
    · simp [hy, hL_O3D4 (rev5 y) ((rev5_and_iff.2.2.1 (rev5 y)).mp (by rw [rev5_invol]; exact hy))]
    · simp [hy, (h0_do y hy).2.1]
  have hqO12 : (∑ y : Fin 32, if (y.1 &&& 6) = 6 then (qsplitO12 y : ℝ) * (∑ z : Fin 64, (targetQ 6 z : ℝ) * gO12 y z) else 0) =
      ∑ y : Fin 32, (qsplitO12 y : ℝ) * gU y := by
    apply Finset.sum_congr rfl; intro y _
    by_cases hy : (y.1 &&& 6) = 6
    · simp [hy, hL_O12 y hy]
    · simp [hy, (h0_o12 y hy).2.1]
  have hqO23 : (∑ y : Fin 32, if (y.1 &&& 6) = 6 then (qsplitO12 y : ℝ) * (∑ z : Fin 64, (targetQ 6 z : ℝ) * gO23 (rev5 y) z) else 0) =
      ∑ y : Fin 32, (qsplitO12 (rev5 y) : ℝ) * gU y := by
    rw [← sum_rev5_eq (fun y ↦ (qsplitO12 (rev5 y) : ℝ) * gU y)]
    apply Finset.sum_congr rfl; intro y _
    rw [rev5_invol]
    by_cases hy : (y.1 &&& 6) = 6
    · simp [hy, hL_O23 (rev5 y) ((rev5_and_iff.2.2.2.1 (rev5 y)).mp (by rw [rev5_invol]; exact hy))]
    · simp [hy, (h0_o12 y hy).2.1]
  have hq_sum :
      (∑ y : Fin 32, (qsplitU y : ℝ) * gU y) +
      (∑ y : Fin 32, (qsplitO1 y : ℝ) * gU y) +
      (∑ y : Fin 32, (qsplitO1 (rev5 y) : ℝ) * gU y) +
      (∑ y : Fin 32, (qsplitD0 y : ℝ) * gU y) +
      (∑ y : Fin 32, (qsplitD0 (rev5 y) : ℝ) * gU y) +
      (∑ y : Fin 32, (qsplitDO y : ℝ) * gU y) +
      (∑ y : Fin 32, (qsplitDO (rev5 y) : ℝ) * gU y) +
      (∑ y : Fin 32, (qsplitO12 y : ℝ) * gU y) +
      (∑ y : Fin 32, (qsplitO12 (rev5 y) : ℝ) * gU y) =
      ∑ y : Fin 32, (targetQ 5 y : ℝ) * gU y := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro y _
    unfold qsplitU; push_cast; ring
  rw [hqO1] at hLO1; rw [hqO3] at hLO3; rw [hqD0] at hLD0; rw [hqD4] at hLD4
  rw [hqDO] at hLDO; rw [hqO3D4] at hLO3D4; rw [hqO12] at hLO12; rw [hqO23] at hLO23
  have hstep1 :
      ∑ y : Fin 32, (targetQ 5 y : ℝ) * gU y ≤
      (∑ y : Fin 32, (demUnexp y : ℝ) * gU y) +
      (∑ p ∈ SO1, (demO1 p : ℝ) * gO1 p.1 p.2) +
      (∑ p ∈ SO1, (demO1 p : ℝ) * gO3 (rev5 p.1) p.2) +
      (∑ p ∈ SD0, (demD0 p : ℝ) * gD0 p.1 p.2) +
      (∑ p ∈ SD0, (demD0 p : ℝ) * gD4 (rev5 p.1) p.2) +
      (∑ p ∈ SDO, (demDO p : ℝ) * gDO p.1 p.2) +
      (∑ p ∈ SDO, (demDO p : ℝ) * gO3D4 (rev5 p.1) p.2) +
      (∑ p ∈ SO12, (demO12 p : ℝ) * gO12 p.1 p.2) +
      (∑ p ∈ SO12, (demO12 p : ℝ) * gO23 (rev5 p.1) p.2) := by
    rw [← hq_sum, hLDO, hLO3D4, hLO12, hLO23]
    have hsum7 := add_le_add (add_le_add (add_le_add (add_le_add hLHS_U hLO1) hLO3) hLD0) hLD4
    have hcancel :
        (∑ y : Fin 32, (qsplitU y : ℝ) * gU y) +
        (∑ y : Fin 32, (qsplitO1 y : ℝ) * gU y) +
        (∑ y : Fin 32, (qsplitO1 (rev5 y) : ℝ) * gU y) +
        (∑ y : Fin 32, (qsplitD0 y : ℝ) * gU y) +
        (∑ y : Fin 32, (qsplitD0 (rev5 y) : ℝ) * gU y) +
        (∑ y : Fin 32, (qsplitDO y : ℝ) * gU y) +
        (∑ y : Fin 32, (qsplitDO (rev5 y) : ℝ) * gU y) +
        (∑ y : Fin 32, (qsplitO12 y : ℝ) * gU y) +
        (∑ y : Fin 32, (qsplitO12 (rev5 y) : ℝ) * gU y) =
        ((∑ y : Fin 32, (qsplitU y : ℝ) * gU y) +
         (∑ y : Fin 32, if (y.1 &&& 2) = 2 then (coll0O1 y : ℝ) * gO1 y 0 else 0) +
         (∑ y : Fin 32, if (y.1 &&& 2) = 2 then (coll0O1 y : ℝ) * gO3 (rev5 y) 0 else 0) +
         (∑ y : Fin 32, if (y.1 &&& 1) = 1 then (coll0D0 y : ℝ) * gD0 y 0 else 0) +
         (∑ y : Fin 32, if (y.1 &&& 1) = 1 then (coll0D0 y : ℝ) * gD4 (rev5 y) 0 else 0) +
         (∑ y : Fin 32, if (y.1 &&& 3) = 3 then (coll0DO y : ℝ) * gDO y 0 else 0) +
         (∑ y : Fin 32, if (y.1 &&& 3) = 3 then (coll0DO y : ℝ) * gO3D4 (rev5 y) 0 else 0) +
         (∑ y : Fin 32, if (y.1 &&& 6) = 6 then (coll0O12 y : ℝ) * gO12 y 0 else 0) +
         (∑ y : Fin 32, if (y.1 &&& 6) = 6 then (coll0O12 y : ℝ) * gO23 (rev5 y) 0 else 0)) +
        ((∑ y : Fin 32, (qsplitO1 y : ℝ) * gU y) -
         (∑ y : Fin 32, if (y.1 &&& 2) = 2 then (coll0O1 y : ℝ) * gO1 y 0 else 0) +
         (∑ y : Fin 32, if (y.1 &&& 3) = 3 then (pcollDO y ⟨16, by decide⟩ : ℝ) * gDO y ⟨16, by decide⟩ else 0)) +
        ((∑ y : Fin 32, (qsplitO1 (rev5 y) : ℝ) * gU y) -
         (∑ y : Fin 32, if (y.1 &&& 2) = 2 then (coll0O1 y : ℝ) * gO3 (rev5 y) 0 else 0) +
         (∑ y : Fin 32, if (y.1 &&& 3) = 3 then (pcollDO y ⟨16, by decide⟩ : ℝ) * gO3D4 (rev5 y) ⟨16, by decide⟩ else 0)) +
        ((∑ y : Fin 32, (qsplitD0 y : ℝ) * gU y) -
         (∑ y : Fin 32, if (y.1 &&& 1) = 1 then (coll0D0 y : ℝ) * gD0 y 0 else 0) +
         (∑ y : Fin 32, if (y.1 &&& 3) = 3 then
           (pcollDO y ⟨1, by decide⟩ : ℝ) * gDO y ⟨1, by decide⟩ +
           (pcollDO y ⟨2, by decide⟩ : ℝ) * gDO y ⟨2, by decide⟩ +
           (pcollDO y ⟨3, by decide⟩ : ℝ) * gDO y ⟨3, by decide⟩ else 0)) +
        ((∑ y : Fin 32, (qsplitD0 (rev5 y) : ℝ) * gU y) -
         (∑ y : Fin 32, if (y.1 &&& 1) = 1 then (coll0D0 y : ℝ) * gD4 (rev5 y) 0 else 0) +
         (∑ y : Fin 32, if (y.1 &&& 3) = 3 then
           (pcollDO y ⟨1, by decide⟩ : ℝ) * gO3D4 (rev5 y) ⟨1, by decide⟩ +
           (pcollDO y ⟨2, by decide⟩ : ℝ) * gO3D4 (rev5 y) ⟨2, by decide⟩ +
           (pcollDO y ⟨3, by decide⟩ : ℝ) * gO3D4 (rev5 y) ⟨3, by decide⟩ else 0)) +
        ((∑ y : Fin 32, (qsplitDO y : ℝ) * gU y) -
         (∑ y : Fin 32, if (y.1 &&& 3) = 3 then (coll0DO y : ℝ) * gDO y 0 else 0) -
         (∑ y : Fin 32, if (y.1 &&& 3) = 3 then (pcollDO y ⟨16, by decide⟩ : ℝ) * gDO y ⟨16, by decide⟩ else 0) -
         (∑ y : Fin 32, if (y.1 &&& 3) = 3 then
           (pcollDO y ⟨1, by decide⟩ : ℝ) * gDO y ⟨1, by decide⟩ +
           (pcollDO y ⟨2, by decide⟩ : ℝ) * gDO y ⟨2, by decide⟩ +
           (pcollDO y ⟨3, by decide⟩ : ℝ) * gDO y ⟨3, by decide⟩ else 0)) +
        ((∑ y : Fin 32, (qsplitDO (rev5 y) : ℝ) * gU y) -
         (∑ y : Fin 32, if (y.1 &&& 3) = 3 then (coll0DO y : ℝ) * gO3D4 (rev5 y) 0 else 0) -
         (∑ y : Fin 32, if (y.1 &&& 3) = 3 then (pcollDO y ⟨16, by decide⟩ : ℝ) * gO3D4 (rev5 y) ⟨16, by decide⟩ else 0) -
         (∑ y : Fin 32, if (y.1 &&& 3) = 3 then
           (pcollDO y ⟨1, by decide⟩ : ℝ) * gO3D4 (rev5 y) ⟨1, by decide⟩ +
           (pcollDO y ⟨2, by decide⟩ : ℝ) * gO3D4 (rev5 y) ⟨2, by decide⟩ +
           (pcollDO y ⟨3, by decide⟩ : ℝ) * gO3D4 (rev5 y) ⟨3, by decide⟩ else 0)) +
        ((∑ y : Fin 32, (qsplitO12 y : ℝ) * gU y) -
         (∑ y : Fin 32, if (y.1 &&& 6) = 6 then (coll0O12 y : ℝ) * gO12 y 0 else 0)) +
        ((∑ y : Fin 32, (qsplitO12 (rev5 y) : ℝ) * gU y) -
         (∑ y : Fin 32, if (y.1 &&& 6) = 6 then (coll0O12 y : ℝ) * gO23 (rev5 y) 0 else 0)) := by ring
    rw [hcancel]
    exact add_le_add (add_le_add (add_le_add (add_le_add hsum7 le_rfl) le_rfl) le_rfl) le_rfl
  have hstep2 := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hDomU hDomO1) hDomO3) hDomD0) hDomD4) hDomDO) hDomO3D4) hDomO12) hDomO23
  have hstep3 :
      (∑ x : Fin 32, (xsplitU x : ℝ) * hU x) +
      (∑ p ∈ SO1, ((xsplitO1 p.1 * reachPo1 p.2 : ℚ) : ℝ) * hO1 p.1 p.2) +
      (∑ p ∈ SO1, ((xsplitO1 p.1 * reachPo1 p.2 : ℚ) : ℝ) * hO3 (rev5 p.1) p.2) +
      (∑ p ∈ SD0, ((xsplitD0 p.1 * reachPd0 p.2 : ℚ) : ℝ) * hD0 p.1 p.2) +
      (∑ p ∈ SD0, ((xsplitD0 p.1 * reachPd0 p.2 : ℚ) : ℝ) * hD4 (rev5 p.1) p.2) +
      (∑ p ∈ SDO, ((xsplitDO p.1 * reachPdo p.2 : ℚ) : ℝ) * hDO p.1 p.2) +
      (∑ p ∈ SDO, ((xsplitDO p.1 * reachPdo p.2 : ℚ) : ℝ) * hO3D4 (rev5 p.1) p.2) +
      (∑ p ∈ SO12, ((xsplitO12 p.1 * reachPo12 p.2 : ℚ) : ℝ) * hO12 p.1 p.2) +
      (∑ p ∈ SO12, ((xsplitO12 p.1 * reachPo12 p.2 : ℚ) : ℝ) * hO23 (rev5 p.1) p.2) ≤
      ∑ x : Fin 32, (reachP5 x : ℝ) * hU x := by
    rw [← hRHS_eq]
    exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add le_rfl hRHS_O1) hRHS_O3) hRHS_D0) hRHS_D4) hRHS_DO) hRHS_O3D4) hRHS_O12) hRHS_O23
  exact le_trans hstep1 (le_trans hstep2 hstep3)

end SquareSite.Upper.TwoStepBridge
