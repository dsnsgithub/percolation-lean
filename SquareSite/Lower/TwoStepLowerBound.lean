module

public import SquareSite.Lower.TwoStepLowerBridge
public import SquareSite.Lower.Coupling
public import SquareSite.Duality.Zhang
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! ### Analytical 2-step finite-box lower bound `p_c(S) ≥ 2821 / 5000 = 0.5642`

Proves `0 < theta (5642/10000) → 0 < layerTheta (4358/10000)` by finite-box exploration coupling
on `ball N`, using the kernel-verified 1-step and 1153-state 2-step certificates in
`TwoStepLowerCert.lean` and `TwoStepLowerBridge.lean`, then applies
`Comparison.lower_of_layer_transfer_half` and `Duality.one_le_critical_add_matching_of_uniqueness`. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped BigOperators Topology unitInterval

namespace SquareSite.Lower.TwoStepBound

open SquareSite.Comparison
open SquareSite.Lower.TwoStep


/-! #### 1. Parameter definitions in `unitInterval` -/

noncomputable def q0I : unitInterval := ⟨2821 / 5000, by norm_num, by norm_num⟩
noncomputable def p0I : unitInterval := ⟨2179 / 5000, by norm_num, by norm_num⟩

theorem q0I_eq : (q0I : ℝ) = q0 := by rw [q0_eq]; simp [q0I]
theorem p0I_eq : (p0I : ℝ) = p0 := by rw [p0_eq]; simp [p0I]
theorem q0_nonneg : (0 : ℝ) ≤ q0 := by rw [q0_eq]; norm_num
theorem q0_le_one : q0 ≤ 1 := by rw [q0_eq]; norm_num
theorem p0_pos : (0 : ℝ) < p0 := by rw [p0_eq]; norm_num
theorem p0_nonneg : (0 : ℝ) ≤ p0 := p0_pos.le
theorem p0_le_one : p0 ≤ 1 := by rw [p0_eq]; norm_num

/-! #### 2. Directional geometry on `Site` and `LayerSite` -/

def maj1 (x : Site) (dir : Bool) : Site :=
  if dir then (x.1 + 1, x.2) else (x.1 - 1, x.2)

def maj2 (x : Site) (dir : Bool) : Site :=
  if dir then (x.1, x.2 + 1) else (x.1, x.2 - 1)

def min1 (x : Site) (dir : Bool) : Site :=
  if dir then (x.1 - 1, x.2) else (x.1 + 1, x.2)

def min2 (x : Site) (dir : Bool) : Site :=
  if dir then (x.1, x.2 - 1) else (x.1, x.2 + 1)

def isParentOf (p x : Site) (dir : Bool) : Prop :=
  p = min1 x dir ∨ p = min2 x dir

theorem isParentOf_maj1 (x : Site) (dir : Bool) : isParentOf x (maj1 x dir) dir := by
  left; cases dir <;> simp [maj1, min1]

theorem isParentOf_maj2 (x : Site) (dir : Bool) : isParentOf x (maj2 x dir) dir := by
  right; cases dir <;> simp [maj2, min2]

theorem isParentOf_min1 (x : Site) (dir : Bool) : isParentOf x (min1 x dir) (!dir) := by
  left; cases dir <;> simp [min1]

theorem isParentOf_min2 (x : Site) (dir : Bool) : isParentOf x (min2 x dir) (!dir) := by
  right; cases dir <;> simp [min2]

theorem neighbors_eq_dir (x : Site) (dir : Bool) :
    neighbors x = {maj1 x dir, maj2 x dir, min1 x dir, min2 x dir} := by
  cases dir <;> ext z <;> simp [neighbors, maj1, maj2, min1, min2] <;> tauto

theorem maj1_ne_maj2 (x : Site) (dir : Bool) : maj1 x dir ≠ maj2 x dir := by
  cases dir <;> simp [maj1, maj2, Prod.ext_iff]

theorem maj_min_disjoint (x : Site) (dir : Bool) :
    maj1 x dir ≠ min1 x dir ∧ maj1 x dir ≠ min2 x dir ∧
    maj2 x dir ≠ min1 x dir ∧ maj2 x dir ≠ min2 x dir := by
  cases dir <;> simp [maj1, maj2, min1, min2, Prod.ext_iff] <;> omega

theorem lemma1_minority {V : Finset Site} {p x y : Site} {dir : Bool}
    (hp_nbr : neighbors p ⊆ V)
    (hp_parent : isParentOf p x dir)
    (hy_min : y = min1 x dir ∨ y = min2 x dir)
    (hy_fresh : y ∉ V)
    (hp_V : p ∈ V) :
    maj1 y (!dir) ∈ V ∨ maj2 y (!dir) ∈ V := by
  have hne : y ≠ p := fun h ↦ hy_fresh (h ▸ hp_V)
  cases dir
  · rcases hp_parent with rfl | rfl <;> rcases hy_min with rfl | rfl
    · exact absurd rfl hne
    · left; apply hp_nbr; simp [maj1, min1, min2, neighbors]
    · right; apply hp_nbr; simp [maj2, min1, min2, neighbors]
    · exact absurd rfl hne
  · rcases hp_parent with rfl | rfl <;> rcases hy_min with rfl | rfl
    · exact absurd rfl hne
    · left; apply hp_nbr; simp [maj1, min1, min2, neighbors]
    · right; apply hp_nbr; simp [maj2, min1, min2, neighbors]
    · exact absurd rfl hne

theorem pair_geom (x : Site) (dir : Bool) :
    let y1 := maj1 x dir
    let y2 := maj2 x dir
    let v1 := maj1 y1 dir
    let m1 := min2 y1 dir
    let u  := maj2 y1 dir
    let m2 := min1 y2 dir
    let v2 := maj2 y2 dir
    u = maj1 y2 dir ∧
    min1 y1 dir = x ∧
    min2 y2 dir = x ∧
    maj1 m1 (!dir) ∈ neighbors x ∧
    maj2 m2 (!dir) ∈ neighbors x ∧
    ([v1, m1, u, m2, v2] : List Site).Nodup := by
  cases dir <;>
    refine ⟨by simp [maj1, maj2],
            by simp [maj1, min1],
            by simp [maj2, min2],
            by simp [maj1, min2, neighbors],
            by simp [maj2, min1, neighbors],
            by simp [maj1, maj2, min1, min2, Prod.ext_iff]; omega⟩

def weakLayer (dir : Bool) : Fin 2 := if dir then 0 else 1
def strongLayer (dir : Bool) : Fin 2 := if dir then 1 else 0

theorem weakLayer_ne_strongLayer (dir : Bool) : weakLayer dir ≠ strongLayer dir := by
  cases dir <;> decide

theorem weakLayer_not (dir : Bool) : weakLayer (!dir) = strongLayer dir := by
  cases dir <;> rfl

theorem strongLayer_not (dir : Bool) : strongLayer (!dir) = weakLayer dir := by
  cases dir <;> rfl

def markLayers (x : Site) (dir : Bool) : Mark0 → Finset LayerSite
  | .zero => ∅
  | .W => {(x, weakLayer dir)}
  | .S => {(x, strongLayer dir)}
  | .C => {(x, 0), (x, 1)}

theorem markLayers_mono {x : Site} {dir : Bool} {a b : Mark0} (h : a.le b = true) :
    markLayers x dir a ⊆ markLayers x dir b := by
  cases a <;> cases b <;> cases dir <;>
    simp [Mark0.le, markLayers, weakLayer, strongLayer] at h ⊢

theorem markLayers_nonempty (x : Site) (dir : Bool) (m : Mark) :
    ∃ i : Fin 2, (x, i) ∈ markLayers x dir m.toMark0 := by
  cases m <;> cases dir <;>
    simp [Mark.toMark0, markLayers, weakLayer, strongLayer]

theorem layerAdj_same_col (x : Site) (i j : Fin 2) (hij : i ≠ j) :
    layerAdjacent (x, i) (x, j) :=
  Or.inr (Or.inl ⟨rfl, hij⟩)

theorem layerAdj_maj_strong {x y : Site} {dir : Bool}
    (hy : y = maj1 x dir ∨ y = maj2 x dir) (j : Fin 2) :
    layerAdjacent (x, strongLayer dir) (y, j) := by
  cases dir <;> rcases hy with rfl | rfl <;> fin_cases j <;>
    simp [layerAdjacent, forwardCross, neighbors, maj1, maj2, strongLayer]

theorem layerAdj_diag_strong (x : Site) (dir : Bool) :
    layerAdjacent (x, strongLayer dir) (maj2 (maj1 x dir) dir, weakLayer dir) := by
  cases dir
  · right; right; right
    refine ⟨rfl, rfl, Or.inr (Or.inr ?_)⟩
    simp [maj1, maj2]
  · right; right; left
    refine ⟨rfl, rfl, Or.inr (Or.inr ?_)⟩
    simp [maj1, maj2]

theorem layerAdj_maj_weak {x y : Site} {dir : Bool}
    (hy : y = maj1 x dir ∨ y = maj2 x dir) :
    layerAdjacent (x, weakLayer dir) (y, weakLayer dir) := by
  cases dir <;> rcases hy with rfl | rfl <;>
    simp [layerAdjacent, neighbors, maj1, maj2, weakLayer]

theorem layerAdj_min_weak {x y : Site} {dir : Bool}
    (hy : y = min1 x dir ∨ y = min2 x dir) (j : Fin 2) :
    layerAdjacent (x, weakLayer dir) (y, j) := by
  cases dir <;> rcases hy with rfl | rfl <;> fin_cases j <;>
    simp [layerAdjacent, forwardCross, neighbors, min1, min2, weakLayer]

theorem layerAdj_min_strong {x y : Site} {dir : Bool}
    (hy : y = min1 x dir ∨ y = min2 x dir) :
    layerAdjacent (x, strongLayer dir) (y, weakLayer (!dir)) := by
  cases dir <;> rcases hy with rfl | rfl <;>
    simp [layerAdjacent, neighbors, min1, min2, strongLayer, weakLayer]

theorem layerAdj_both_nbr {x y : Site} (hy : y ∈ neighbors x) (j : Fin 2) :
    layerAdjacent (x, j) (y, j) :=
  Or.inl ⟨rfl, hy⟩

/-! #### 3. Finite-box Bernoulli averages on `Site` and `LayerSite` -/

noncomputable def siteMaskMean (U : Finset Site) (q : ℝ) (f : Finset Site → ℝ) : ℝ :=
  ∑ a ∈ U.powerset, q ^ a.card * (1 - q) ^ (U \ a).card * f a

noncomputable def layerMaskMean (U : Finset Site) (p : ℝ) (f : Finset LayerSite → ℝ) : ℝ :=
  ∑ a ∈ (U ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
    p ^ a.card * (1 - p) ^ ((U ×ˢ Finset.univ) \ a).card * f a

theorem siteMaskMean_mono {U : Finset Site} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {f g : Finset Site → ℝ} (hfg : ∀ a ⊆ U, f a ≤ g a) :
    siteMaskMean U q f ≤ siteMaskMean U q g := by
  refine Finset.sum_le_sum fun a ha ↦ ?_
  have hsub : a ⊆ U := Finset.mem_powerset.mp ha
  have hw : 0 ≤ q ^ a.card * (1 - q) ^ (U \ a).card := by
    have : 0 ≤ 1 - q := by linarith
    positivity
  exact mul_le_mul_of_nonneg_left (hfg a hsub) hw

theorem siteMaskMean_const (U : Finset Site) (q c : ℝ) :
    siteMaskMean U q (fun _ ↦ c) = c := by
  unfold siteMaskMean
  rw [← Finset.sum_mul]
  have h1 : ∑ a ∈ U.powerset, q ^ a.card * (1 - q) ^ (U \ a).card = 1 := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image (fun a _ b _ hab ↦ by
          have ha : x ∉ a := fun h ↦ hx (Finset.mem_powerset.mp ‹_› h)
          have hb : x ∉ b := fun h ↦ hx (Finset.mem_powerset.mp ‹_› h)
          have := congrArg (fun t ↦ t.erase x) hab
          simpa [Finset.erase_insert ha, Finset.erase_insert hb] using this)]
        have hA : ∑ a ∈ s.powerset, q ^ a.card * (1 - q) ^ (insert x s \ a).card =
            (1 - q) * ∑ a ∈ s.powerset, q ^ a.card * (1 - q) ^ (s \ a).card := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have hxa : x ∉ a := fun h ↦ hx (Finset.mem_powerset.mp ha h)
          have hdiff : insert x s \ a = insert x (s \ a) := by
            ext z; simp [Finset.mem_sdiff, Finset.mem_insert]; aesop
          rw [hdiff, Finset.card_insert_of_notMem (by simp [hx]), pow_succ]; ring
        have hB : ∑ a ∈ s.powerset, q ^ (insert x a).card * (1 - q) ^ (insert x s \ insert x a).card =
            q * ∑ a ∈ s.powerset, q ^ a.card * (1 - q) ^ (s \ a).card := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have hxa : x ∉ a := fun h ↦ hx (Finset.mem_powerset.mp ha h)
          have hdiff : insert x s \ insert x a = s \ a := by
            ext z; simp [Finset.mem_sdiff, Finset.mem_insert]; aesop
          rw [hdiff, Finset.card_insert_of_notMem hxa, pow_succ]; ring
        rw [hA, hB, ih]; ring
      · rw [Finset.disjoint_left]
        intro a ha1 ha2
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha2
        exact hx (Finset.mem_powerset.mp ha1 (Finset.mem_insert_self x b))
  rw [h1, one_mul]

theorem siteMaskMean_insert {U : Finset Site} {x : Site} (hx : x ∉ U) (q : ℝ)
    (f : Finset Site → ℝ) :
    siteMaskMean (insert x U) q f =
      (1 - q) * siteMaskMean U q f + q * siteMaskMean U q (fun a ↦ f (insert x a)) := by
  unfold siteMaskMean
  rw [Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image (fun a ha b hb hab ↦ by
      have hxa : x ∉ a := fun h ↦ hx (Finset.mem_powerset.mp ha h)
      have hxb : x ∉ b := fun h ↦ hx (Finset.mem_powerset.mp hb h)
      have := congrArg (fun t ↦ t.erase x) hab
      simpa [Finset.erase_insert hxa, Finset.erase_insert hxb] using this)]
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hxa : x ∉ a := fun h ↦ hx (Finset.mem_powerset.mp ha h)
      have hdiff : insert x U \ a = insert x (U \ a) := by
        ext z; simp [Finset.mem_sdiff, Finset.mem_insert]; aesop
      rw [hdiff, Finset.card_insert_of_notMem (by simp [hx]), pow_succ]; ring
    · refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hxa : x ∉ a := fun h ↦ hx (Finset.mem_powerset.mp ha h)
      have hdiff : insert x U \ insert x a = U \ a := by
        ext z; simp [Finset.mem_sdiff, Finset.mem_insert]; aesop
      rw [hdiff, Finset.card_insert_of_notMem hxa, pow_succ]; ring
  · rw [Finset.disjoint_left]
    intro a ha1 ha2
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha2
    exact hx (Finset.mem_powerset.mp ha1 (Finset.mem_insert_self x b))

theorem layerMaskMean_mono {U : Finset Site} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f g : Finset LayerSite → ℝ} (hfg : ∀ a ⊆ U ×ˢ Finset.univ, f a ≤ g a) :
    layerMaskMean U p f ≤ layerMaskMean U p g := by
  refine Finset.sum_le_sum fun a ha ↦ ?_
  have hsub : a ⊆ U ×ˢ Finset.univ := Finset.mem_powerset.mp ha
  have hw : 0 ≤ p ^ a.card * (1 - p) ^ ((U ×ˢ Finset.univ) \ a).card := by
    have : 0 ≤ 1 - p := by linarith
    positivity
  exact mul_le_mul_of_nonneg_left (hfg a hsub) hw

private theorem finsetMaskMean_const {α : Type*} [DecidableEq α] (S : Finset α) (p c : ℝ) :
    (∑ a ∈ S.powerset, p ^ a.card * (1 - p) ^ (S \ a).card * c) = c := by
  rw [← Finset.sum_mul]
  have h1 : ∑ a ∈ S.powerset, p ^ a.card * (1 - p) ^ (S \ a).card = 1 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih =>
      rw [Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image (fun a ha b hb hab ↦ by
          have hxa : x ∉ a := fun h ↦ hx (Finset.mem_powerset.mp ha h)
          have hxb : x ∉ b := fun h ↦ hx (Finset.mem_powerset.mp hb h)
          have := congrArg (fun t ↦ t.erase x) hab
          simpa [Finset.erase_insert hxa, Finset.erase_insert hxb] using this)]
        have hA : ∑ a ∈ s.powerset, p ^ a.card * (1 - p) ^ (insert x s \ a).card =
            (1 - p) * ∑ a ∈ s.powerset, p ^ a.card * (1 - p) ^ (s \ a).card := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have hxa : x ∉ a := fun h ↦ hx (Finset.mem_powerset.mp ha h)
          have hdiff : insert x s \ a = insert x (s \ a) := by
            ext z; simp [Finset.mem_sdiff, Finset.mem_insert]; aesop
          rw [hdiff, Finset.card_insert_of_notMem (by simp [hx]), pow_succ]; ring
        have hB : ∑ a ∈ s.powerset, p ^ (insert x a).card * (1 - p) ^ (insert x s \ insert x a).card =
            p * ∑ a ∈ s.powerset, p ^ a.card * (1 - p) ^ (s \ a).card := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have hxa : x ∉ a := fun h ↦ hx (Finset.mem_powerset.mp ha h)
          have hdiff : insert x s \ insert x a = s \ a := by
            ext z; simp [Finset.mem_sdiff, Finset.mem_insert]; aesop
          rw [hdiff, Finset.card_insert_of_notMem hxa, pow_succ]; ring
        rw [hA, hB, ih]; ring
      · rw [Finset.disjoint_left]
        intro a ha1 ha2
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha2
        exact hx (Finset.mem_powerset.mp ha1 (Finset.mem_insert_self x b))
  rw [h1, one_mul]

theorem layerMaskMean_const (U : Finset Site) (p c : ℝ) :
    layerMaskMean U p (fun _ ↦ c) = c :=
  finsetMaskMean_const (U ×ˢ Finset.univ) p c

private theorem finsetMaskMean_insert {α : Type*} [DecidableEq α] {S : Finset α} {x : α}
    (hx : x ∉ S) (p : ℝ) (f : Finset α → ℝ) :
    ∑ a ∈ (insert x S).powerset, p ^ a.card * (1 - p) ^ ((insert x S) \ a).card * f a =
      (1 - p) * (∑ a ∈ S.powerset, p ^ a.card * (1 - p) ^ (S \ a).card * f a) +
      p * (∑ a ∈ S.powerset, p ^ a.card * (1 - p) ^ (S \ a).card * f (insert x a)) := by
  rw [Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image (fun a ha b hb hab ↦ by
      have hxa : x ∉ a := fun h ↦ hx (Finset.mem_powerset.mp ha h)
      have hxb : x ∉ b := fun h ↦ hx (Finset.mem_powerset.mp hb h)
      have := congrArg (fun t ↦ t.erase x) hab
      simpa [Finset.erase_insert hxa, Finset.erase_insert hxb] using this)]
    rw [Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hxa : x ∉ a := fun h ↦ hx (Finset.mem_powerset.mp ha h)
      have hdiff : insert x S \ a = insert x (S \ a) := by
        ext z; simp [Finset.mem_sdiff, Finset.mem_insert]; aesop
      rw [hdiff, Finset.card_insert_of_notMem (by simp [hx]), pow_succ]; ring
    · refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hxa : x ∉ a := fun h ↦ hx (Finset.mem_powerset.mp ha h)
      have hdiff : insert x S \ insert x a = S \ a := by
        ext z; simp [Finset.mem_sdiff, Finset.mem_insert]; aesop
      rw [hdiff, Finset.card_insert_of_notMem hxa, pow_succ]; ring
  · rw [Finset.disjoint_left]
    intro a ha1 ha2
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha2
    exact hx (Finset.mem_powerset.mp ha1 (Finset.mem_insert_self x b))

/-- Peel one fresh column `y ∉ U` out of `layerMaskMean (insert y U) p0` in terms of
`(weakLayer dir, strongLayer dir)`. -/
theorem layerMaskMean_insert_col {U : Finset Site} {y : Site} (hy : y ∉ U) (dir : Bool)
    (f : Finset LayerSite → ℝ) :
    layerMaskMean (insert y U) p0 f =
      q0 ^ 2 * layerMaskMean U p0 f +
      p0 * q0 * layerMaskMean U p0 (fun a ↦ f (insert (y, weakLayer dir) a)) +
      p0 * q0 * layerMaskMean U p0 (fun a ↦ f (insert (y, strongLayer dir) a)) +
      p0 ^ 2 * layerMaskMean U p0 (fun a ↦ f (insert (y, weakLayer dir) (insert (y, strongLayer dir) a))) := by
  have hprod : (insert y U) ×ˢ (Finset.univ : Finset (Fin 2)) =
      insert (y, weakLayer dir) (insert (y, strongLayer dir) (U ×ˢ Finset.univ)) := by
    ext ⟨z, i⟩
    cases dir <;> fin_cases i <;>
      simp [weakLayer, strongLayer, Finset.mem_insert, Finset.mem_product]
  have hnot1 : (y, strongLayer dir) ∉ U ×ˢ (Finset.univ : Finset (Fin 2)) := by
    simp [hy]
  have hnot2 : (y, weakLayer dir) ∉ insert (y, strongLayer dir) (U ×ˢ (Finset.univ : Finset (Fin 2))) := by
    simp [hy, weakLayer_ne_strongLayer dir]
  unfold layerMaskMean
  rw [hprod, finsetMaskMean_insert hnot2, finsetMaskMean_insert hnot1, finsetMaskMean_insert hnot1]
  have h1p : 1 - p0 = q0 := by linarith [qp_sum]
  rw [h1p]
  ring


private theorem sdiff_eq_insert_sdiff {W V : Finset Site} {y : Site} (hyW : y ∈ W) (hyV : y ∉ V) :
    W \ V = insert y (W \ insert y V) := by
  ext z; simp only [Finset.mem_sdiff, Finset.mem_insert]
  by_cases hzy : z = y
  · subst hzy; simp [hyW, hyV]
  · simp [hzy]

/-! #### 4. Finite-box reachability probabilities and `frontLayerProb` -/

def siteReachable (A : Finset Site) (F : Finset Site) (T : Finset Site) : Prop :=
  ∃ x ∈ F, ∃ t ∈ T, Relation.ReflTransGen (fun u v ↦ v ∈ neighbors u ∧ v ∈ A) x t

noncomputable def siteInd (F T A : Finset Site) : ℝ :=
  open Classical in if siteReachable A F T then 1 else 0

noncomputable def siteReachProb (W : Finset Site) (q : ℝ) (V : Finset Site)
    (F : Finset Site) (T : Finset Site) : ℝ :=
  siteMaskMean (W \ V) q (siteInd F T)

def layerReachable (A : Finset LayerSite) (L : Finset LayerSite) (T : Finset Site) : Prop :=
  ∃ a ∈ L, ∃ z ∈ T, ∃ i : Fin 2,
    Relation.ReflTransGen (fun u v ↦ layerAdjacent u v ∧ v ∈ A) a (z, i)

noncomputable def layerInd (L : Finset LayerSite) (T : Finset Site) (A : Finset LayerSite) : ℝ :=
  open Classical in if layerReachable A L T then 1 else 0

noncomputable def layerReachProb (W : Finset Site) (p : ℝ) (V : Finset Site)
    (L : Finset LayerSite) (T : Finset Site) : ℝ :=
  layerMaskMean (W \ V) p (layerInd L T)

theorem siteInd_le_one (F T A : Finset Site) : siteInd F T A ≤ 1 := by
  unfold siteInd; split_ifs <;> norm_num

theorem layerInd_nonneg (L : Finset LayerSite) (T : Finset Site) (A : Finset LayerSite) :
    0 ≤ layerInd L T A := by
  unfold layerInd; split_ifs <;> norm_num

theorem layerInd_mono_of_imp {L₁ L₂ : Finset LayerSite} {T : Finset Site} {A₁ A₂ : Finset LayerSite}
    (h : layerReachable A₁ L₁ T → layerReachable A₂ L₂ T) :
    layerInd L₁ T A₁ ≤ layerInd L₂ T A₂ := by
  unfold layerInd
  split_ifs with h1 h2
  · exact le_rfl
  · exact False.elim (h2 (h h1))
  · norm_num
  · exact le_rfl

theorem siteInd_mono_of_imp {F₁ F₂ T A₁ A₂ : Finset Site}
    (h : siteReachable A₁ F₁ T → siteReachable A₂ F₂ T) :
    siteInd F₁ T A₁ ≤ siteInd F₂ T A₂ := by
  unfold siteInd
  split_ifs with h1 h2
  · exact le_rfl
  · exact False.elim (h2 (h h1))
  · norm_num
  · exact le_rfl

theorem siteReachProb_le_one (W V F T : Finset Site) :
    siteReachProb W q0 V F T ≤ 1 := by
  calc siteReachProb W q0 V F T
      ≤ siteMaskMean (W \ V) q0 (fun _ ↦ 1) :=
        siteMaskMean_mono q0_nonneg q0_le_one fun a _ ↦ siteInd_le_one F T a
    _ = 1 := siteMaskMean_const _ _ _

theorem siteReachProb_empty (W V T : Finset Site) :
    siteReachProb W q0 V ∅ T = 0 := by
  have h0 : siteInd ∅ T = fun _ ↦ 0 := by
    funext a; unfold siteInd; simp [siteReachable]
  unfold siteReachProb; rw [h0]; exact siteMaskMean_const _ _ _

theorem layerReachProb_nonneg (W V : Finset Site) (L : Finset LayerSite) (T : Finset Site) :
    0 ≤ layerReachProb W p0 V L T := by
  rw [← layerMaskMean_const (W \ V) p0 0]
  exact layerMaskMean_mono p0_nonneg p0_le_one fun a _ ↦ layerInd_nonneg L T a

theorem layerReachProb_mono_L {W V : Finset Site} {L₁ L₂ : Finset LayerSite} {T : Finset Site}
    (hL : L₁ ⊆ L₂) :
    layerReachProb W p0 V L₁ T ≤ layerReachProb W p0 V L₂ T := by
  refine layerMaskMean_mono p0_nonneg p0_le_one fun a _ ↦ layerInd_mono_of_imp ?_
  rintro ⟨x, hx, z, hz, i, hp⟩
  exact ⟨x, hL hx, z, hz, i, hp⟩

theorem layerReachProb_eq_one_of_mem {W V : Finset Site} {L : Finset LayerSite} {T : Finset Site}
    {z : Site} {i : Fin 2} (hz : z ∈ T) (hzi : (z, i) ∈ L) :
    layerReachProb W p0 V L T = 1 := by
  have h1 : layerInd L T = fun _ ↦ 1 := by
    funext a; unfold layerInd
    have hr : layerReachable a L T := ⟨(z, i), hzi, z, hz, i, .refl⟩
    simp [hr]
  unfold layerReachProb; rw [h1]; exact layerMaskMean_const _ _ _

private theorem layerReachable_mono_A {A₁ A₂ L : Finset LayerSite} {T : Finset Site}
    (hA : A₁ ⊆ A₂) (h : layerReachable A₁ L T) : layerReachable A₂ L T := by
  obtain ⟨x, hx, z, hz, i, hp⟩ := h
  refine ⟨x, hx, z, hz, i, ?_⟩
  exact Relation.ReflTransGen.mono (fun _ _ hs ↦ ⟨hs.1, hA hs.2⟩) _ _ hp

theorem layerReachProb_anti_V_insert {W V : Finset Site} {y : Site} (L : Finset LayerSite)
    (T : Finset Site) :
    layerReachProb W p0 (insert y V) L T ≤ layerReachProb W p0 V L T := by
  by_cases hy : y ∈ W \ V
  · have hU : W \ V = insert y (W \ insert y V) :=
      sdiff_eq_insert_sdiff (Finset.mem_sdiff.mp hy).1 (Finset.mem_sdiff.mp hy).2
    have hnot : y ∉ W \ insert y V := by simp
    unfold layerReachProb
    rw [hU, layerMaskMean_insert_col hnot true]
    have h1 : layerMaskMean (W \ insert y V) p0 (layerInd L T) ≤
        layerMaskMean (W \ insert y V) p0 (fun a ↦ layerInd L T (insert (y, weakLayer true) a)) :=
      layerMaskMean_mono p0_nonneg p0_le_one fun a _ ↦
        layerInd_mono_of_imp (layerReachable_mono_A (Finset.subset_insert _ _))
    have h2 : layerMaskMean (W \ insert y V) p0 (layerInd L T) ≤
        layerMaskMean (W \ insert y V) p0 (fun a ↦ layerInd L T (insert (y, strongLayer true) a)) :=
      layerMaskMean_mono p0_nonneg p0_le_one fun a _ ↦
        layerInd_mono_of_imp (layerReachable_mono_A (Finset.subset_insert _ _))
    have h3 : layerMaskMean (W \ insert y V) p0 (layerInd L T) ≤
        layerMaskMean (W \ insert y V) p0 (fun a ↦ layerInd L T (insert (y, weakLayer true) (insert (y, strongLayer true) a))) :=
      layerMaskMean_mono p0_nonneg p0_le_one fun a _ ↦
        layerInd_mono_of_imp (layerReachable_mono_A (fun _ hz ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)))
    have hsum : q0 ^ 2 + p0 * q0 + p0 * q0 + p0 ^ 2 = 1 := by have := qp_sum; nlinarith
    have hpq : 0 ≤ p0 * q0 := mul_nonneg p0_nonneg q0_nonneg
    have hp2 : 0 ≤ p0 ^ 2 := sq_nonneg _
    have hm1 := mul_le_mul_of_nonneg_left h1 hpq
    have hm2 := mul_le_mul_of_nonneg_left h2 hpq
    have hm3 := mul_le_mul_of_nonneg_left h3 hp2
    have h1eq : layerMaskMean (W \ insert y V) p0 (layerInd L T) =
        (q0 ^ 2 + p0 * q0 + p0 * q0 + p0 ^ 2) * layerMaskMean (W \ insert y V) p0 (layerInd L T) := by
      rw [hsum, one_mul]
    linarith
  · have hEq : W \ insert y V = W \ V := by
      ext z; simp only [Finset.mem_sdiff, Finset.mem_insert]
      by_cases hzy : z = y
      · subst hzy; simp only [true_or, not_true_eq_false, and_false, false_iff]
        exact fun h ↦ hy (Finset.mem_sdiff.mpr h)
      · simp [hzy]
    unfold layerReachProb; rw [hEq]

theorem layerReachProb_anti_V {W V₁ V₂ : Finset Site} (hsub : V₁ ⊆ V₂)
    (L : Finset LayerSite) (T : Finset Site) :
    layerReachProb W p0 V₂ L T ≤ layerReachProb W p0 V₁ L T := by
  have hdiff : V₂ = (V₂ \ V₁) ∪ V₁ := (Finset.sdiff_union_of_subset hsub).symm
  rw [hdiff]
  induction (V₂ \ V₁) using Finset.induction_on with
  | empty => simp
  | @insert y s _ ih =>
    rw [Finset.insert_union]
    exact (layerReachProb_anti_V_insert L T).trans ih

/-- Peeling one fresh column `y ∈ W \ V` under `muPlus` (both layers of `y` adjacent to `L`). -/
theorem layerReachProb_peel_plus {W V : Finset Site} {y : Site} (hyW : y ∈ W) (hyV : y ∉ V)
    (dir : Bool) {L : Finset LayerSite} (T : Finset Site)
    (hadj : ∀ j : Fin 2, ∃ a ∈ L, layerAdjacent a (y, j)) :
    ∑ r : Mark0, (muPlus r : ℝ) * layerReachProb W p0 (insert y V) (L ∪ markLayers y dir r) T ≤
      layerReachProb W p0 V L T := by
  have hU : W \ V = insert y (W \ insert y V) := sdiff_eq_insert_sdiff hyW hyV
  have hnot : y ∉ W \ insert y V := by simp
  have hsum4 : ∑ r : Mark0, (muPlus r : ℝ) * layerReachProb W p0 (insert y V) (L ∪ markLayers y dir r) T =
      q0 ^ 2 * layerReachProb W p0 (insert y V) L T +
      p0 * q0 * layerReachProb W p0 (insert y V) (L ∪ {(y, weakLayer dir)}) T +
      p0 * q0 * layerReachProb W p0 (insert y V) (L ∪ {(y, strongLayer dir)}) T +
      p0 ^ 2 * layerReachProb W p0 (insert y V) (L ∪ {(y, 0), (y, 1)}) T := by
    have hF : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
    rw [hF, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [muPlus, markLayers, Finset.union_empty, q0, p0]
    push_cast; ring
  rw [hsum4]
  unfold layerReachProb
  rw [hU, layerMaskMean_insert_col hnot dir]
  have hW : layerMaskMean (W \ insert y V) p0 (layerInd (L ∪ {(y, weakLayer dir)}) T) ≤
      layerMaskMean (W \ insert y V) p0 (fun a ↦ layerInd L T (insert (y, weakLayer dir) a)) := by
    refine layerMaskMean_mono p0_nonneg p0_le_one fun a _ ↦ layerInd_mono_of_imp ?_
    rintro ⟨x, hx, z, hz, i, hp⟩
    have hp' : Relation.ReflTransGen (fun u v ↦ layerAdjacent u v ∧ v ∈ insert (y, weakLayer dir) a) x (z, i) :=
      Relation.ReflTransGen.mono (fun _ _ hs ↦ ⟨hs.1, Finset.mem_insert_of_mem hs.2⟩) _ _ hp
    rcases Finset.mem_union.mp hx with hxL | hxS
    · exact ⟨x, hxL, z, hz, i, hp'⟩
    · simp only [Finset.mem_singleton] at hxS; subst hxS
      obtain ⟨a0, ha0L, hadj0⟩ := hadj (weakLayer dir)
      exact ⟨a0, ha0L, z, hz, i, .head ⟨hadj0, Finset.mem_insert_self _ _⟩ hp'⟩
  have hS : layerMaskMean (W \ insert y V) p0 (layerInd (L ∪ {(y, strongLayer dir)}) T) ≤
      layerMaskMean (W \ insert y V) p0 (fun a ↦ layerInd L T (insert (y, strongLayer dir) a)) := by
    refine layerMaskMean_mono p0_nonneg p0_le_one fun a _ ↦ layerInd_mono_of_imp ?_
    rintro ⟨x, hx, z, hz, i, hp⟩
    have hp' : Relation.ReflTransGen (fun u v ↦ layerAdjacent u v ∧ v ∈ insert (y, strongLayer dir) a) x (z, i) :=
      Relation.ReflTransGen.mono (fun _ _ hs ↦ ⟨hs.1, Finset.mem_insert_of_mem hs.2⟩) _ _ hp
    rcases Finset.mem_union.mp hx with hxL | hxS
    · exact ⟨x, hxL, z, hz, i, hp'⟩
    · simp only [Finset.mem_singleton] at hxS; subst hxS
      obtain ⟨a0, ha0L, hadj0⟩ := hadj (strongLayer dir)
      exact ⟨a0, ha0L, z, hz, i, .head ⟨hadj0, Finset.mem_insert_self _ _⟩ hp'⟩
  have hC : layerMaskMean (W \ insert y V) p0 (layerInd (L ∪ {(y, 0), (y, 1)}) T) ≤
      layerMaskMean (W \ insert y V) p0 (fun a ↦ layerInd L T (insert (y, weakLayer dir) (insert (y, strongLayer dir) a))) := by
    refine layerMaskMean_mono p0_nonneg p0_le_one fun a _ ↦ layerInd_mono_of_imp ?_
    rintro ⟨x, hx, z, hz, i, hp⟩
    have hp' : Relation.ReflTransGen
        (fun u v ↦ layerAdjacent u v ∧ v ∈ insert (y, weakLayer dir) (insert (y, strongLayer dir) a)) x (z, i) :=
      Relation.ReflTransGen.mono (fun _ _ hs ↦ ⟨hs.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs.2)⟩) _ _ hp
    rcases Finset.mem_union.mp hx with hxL | hxS
    · exact ⟨x, hxL, z, hz, i, hp'⟩
    · have hcases : x = (y, weakLayer dir) ∨ x = (y, strongLayer dir) := by
        cases dir <;> simp [weakLayer, strongLayer] at hxS ⊢ <;> tauto
      rcases hcases with rfl | rfl
      · obtain ⟨a0, ha0L, hadj0⟩ := hadj (weakLayer dir)
        exact ⟨a0, ha0L, z, hz, i, .head ⟨hadj0, Finset.mem_insert_self _ _⟩ hp'⟩
      · obtain ⟨a0, ha0L, hadj0⟩ := hadj (strongLayer dir)
        exact ⟨a0, ha0L, z, hz, i, .head ⟨hadj0, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩ hp'⟩
  have hpq : 0 ≤ p0 * q0 := mul_nonneg p0_nonneg q0_nonneg
  have hp2 : 0 ≤ p0 ^ 2 := sq_nonneg _
  nlinarith

/-- Peeling one fresh column `y ∈ W \ V` under `muMinus` (only `weakLayer dir` of `y` adjacent to `L`). -/
theorem layerReachProb_peel_minus {W V : Finset Site} {y : Site} (hyW : y ∈ W) (hyV : y ∉ V)
    (dir : Bool) {L : Finset LayerSite} (T : Finset Site)
    (hadj : ∃ a ∈ L, layerAdjacent a (y, weakLayer dir)) :
    ∑ r : Mark0, (muMinus r : ℝ) * layerReachProb W p0 (insert y V) (L ∪ markLayers y dir r) T ≤
      layerReachProb W p0 V L T := by
  have hU : W \ V = insert y (W \ insert y V) := sdiff_eq_insert_sdiff hyW hyV
  have hnot : y ∉ W \ insert y V := by simp
  have hsum4 : ∑ r : Mark0, (muMinus r : ℝ) * layerReachProb W p0 (insert y V) (L ∪ markLayers y dir r) T =
      q0 * layerReachProb W p0 (insert y V) L T +
      p0 * q0 * layerReachProb W p0 (insert y V) (L ∪ {(y, weakLayer dir)}) T +
      p0 ^ 2 * layerReachProb W p0 (insert y V) (L ∪ {(y, 0), (y, 1)}) T := by
    have hF : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
    rw [hF, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [muMinus, markLayers, Finset.union_empty, q0, p0]
    push_cast; ring
  rw [hsum4]
  unfold layerReachProb
  rw [hU, layerMaskMean_insert_col hnot dir]
  have h0_S : layerMaskMean (W \ insert y V) p0 (layerInd L T) ≤
      layerMaskMean (W \ insert y V) p0 (fun a ↦ layerInd L T (insert (y, strongLayer dir) a)) :=
    layerMaskMean_mono p0_nonneg p0_le_one fun a _ ↦
      layerInd_mono_of_imp (layerReachable_mono_A (Finset.subset_insert _ _))
  have hW : layerMaskMean (W \ insert y V) p0 (layerInd (L ∪ {(y, weakLayer dir)}) T) ≤
      layerMaskMean (W \ insert y V) p0 (fun a ↦ layerInd L T (insert (y, weakLayer dir) a)) := by
    refine layerMaskMean_mono p0_nonneg p0_le_one fun a _ ↦ layerInd_mono_of_imp ?_
    rintro ⟨x, hx, z, hz, i, hp⟩
    have hp' : Relation.ReflTransGen (fun u v ↦ layerAdjacent u v ∧ v ∈ insert (y, weakLayer dir) a) x (z, i) :=
      Relation.ReflTransGen.mono (fun _ _ hs ↦ ⟨hs.1, Finset.mem_insert_of_mem hs.2⟩) _ _ hp
    rcases Finset.mem_union.mp hx with hxL | hxS
    · exact ⟨x, hxL, z, hz, i, hp'⟩
    · simp only [Finset.mem_singleton] at hxS; subst hxS
      obtain ⟨a0, ha0L, hadj0⟩ := hadj
      exact ⟨a0, ha0L, z, hz, i, .head ⟨hadj0, Finset.mem_insert_self _ _⟩ hp'⟩
  have hC : layerMaskMean (W \ insert y V) p0 (layerInd (L ∪ {(y, 0), (y, 1)}) T) ≤
      layerMaskMean (W \ insert y V) p0 (fun a ↦ layerInd L T (insert (y, weakLayer dir) (insert (y, strongLayer dir) a))) := by
    refine layerMaskMean_mono p0_nonneg p0_le_one fun a _ ↦ layerInd_mono_of_imp ?_
    rintro ⟨x, hx, z, hz, i, hp⟩
    have hp' : Relation.ReflTransGen
        (fun u v ↦ layerAdjacent u v ∧ v ∈ insert (y, weakLayer dir) (insert (y, strongLayer dir) a)) x (z, i) :=
      Relation.ReflTransGen.mono (fun _ _ hs ↦ ⟨hs.1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hs.2)⟩) _ _ hp
    rcases Finset.mem_union.mp hx with hxL | hxS
    · exact ⟨x, hxL, z, hz, i, hp'⟩
    · obtain ⟨a0, ha0L, hadj0⟩ := hadj
      have hmemW : (y, weakLayer dir) ∈ insert (y, weakLayer dir) (insert (y, strongLayer dir) a) :=
        Finset.mem_insert_self _ _
      have hmemS : (y, strongLayer dir) ∈ insert (y, weakLayer dir) (insert (y, strongLayer dir) a) :=
        Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hcases : x = (y, weakLayer dir) ∨ x = (y, strongLayer dir) := by
        cases dir <;> simp [weakLayer, strongLayer] at hxS ⊢ <;> tauto
      rcases hcases with rfl | rfl
      · exact ⟨a0, ha0L, z, hz, i, .head ⟨hadj0, hmemW⟩ hp'⟩
      · exact ⟨a0, ha0L, z, hz, i, .head ⟨hadj0, hmemW⟩ (.head ⟨layerAdj_same_col y _ _ (weakLayer_ne_strongLayer dir), hmemS⟩ hp')⟩
  have hqsplit : q0 = q0 ^ 2 + p0 * q0 := by rw [q0_eq, p0_eq]; norm_num
  have hpq : 0 ≤ p0 * q0 := mul_nonneg p0_nonneg q0_nonneg
  have hp2 : 0 ≤ p0 ^ 2 := sq_nonneg _
  have hm0 := mul_le_mul_of_nonneg_left h0_S hpq
  have hmW := mul_le_mul_of_nonneg_left hW hpq
  have hmC := mul_le_mul_of_nonneg_left hC hp2
  have hq0eq : q0 * layerMaskMean (W \ insert y V) p0 (layerInd L T) =
      q0 ^ 2 * layerMaskMean (W \ insert y V) p0 (layerInd L T) +
      p0 * q0 * layerMaskMean (W \ insert y V) p0 (layerInd L T) := by
    conv_lhs => rw [hqsplit]
    ring
  linarith

/-! #### 5. `frontLayerProb` and its properties -/

noncomputable def frontLayerProb (W V : Finset Site) (L : Finset LayerSite) :
    List (Site × Bool × SlotType) → Finset Site → ℝ
  | [], T => layerReachProb W p0 V L T
  | (x, dir, typ) :: rest, T =>
      ∑ m : Mark, (typeLaw typ m : ℝ) *
        frontLayerProb W V (L ∪ markLayers x dir m.toMark0) rest T

theorem frontLayerProb_nonneg (W V : Finset Site) (L : Finset LayerSite)
    (front : List (Site × Bool × SlotType)) (T : Finset Site) :
    0 ≤ frontLayerProb W V L front T := by
  induction front generalizing L with
  | nil => exact layerReachProb_nonneg W V L T
  | cons hd rest ih =>
    rcases hd with ⟨x, dir, typ⟩
    refine Finset.sum_nonneg fun m _ ↦ mul_nonneg (typeLaw_nonneg_real typ m) (ih _)

theorem frontLayerProb_mono_L {W V : Finset Site} {L₁ L₂ : Finset LayerSite}
    (hL : L₁ ⊆ L₂) (front : List (Site × Bool × SlotType)) (T : Finset Site) :
    frontLayerProb W V L₁ front T ≤ frontLayerProb W V L₂ front T := by
  induction front generalizing L₁ L₂ with
  | nil => exact layerReachProb_mono_L hL
  | cons hd rest ih =>
    rcases hd with ⟨x, dir, typ⟩
    refine Finset.sum_le_sum fun m _ ↦
      mul_le_mul_of_nonneg_left (ih (Finset.union_subset_union_left hL)) (typeLaw_nonneg_real typ m)

theorem frontLayerProb_anti_V {W V₁ V₂ : Finset Site} (hsub : V₁ ⊆ V₂) (L : Finset LayerSite)
    (front : List (Site × Bool × SlotType)) (T : Finset Site) :
    frontLayerProb W V₂ L front T ≤ frontLayerProb W V₁ L front T := by
  induction front generalizing L with
  | nil => exact layerReachProb_anti_V hsub L T
  | cons hd rest ih =>
    rcases hd with ⟨x, dir, typ⟩
    refine Finset.sum_le_sum fun m _ ↦
      mul_le_mul_of_nonneg_left (ih _) (typeLaw_nonneg_real typ m)

theorem frontLayerProb_eq_one_of_mem {W V : Finset Site} {L : Finset LayerSite} {T : Finset Site}
    {z : Site} {i : Fin 2} (hz : z ∈ T) (hzi : (z, i) ∈ L)
    (front : List (Site × Bool × SlotType)) :
    frontLayerProb W V L front T = 1 := by
  induction front generalizing L with
  | nil => exact layerReachProb_eq_one_of_mem hz hzi
  | cons hd rest ih =>
    rcases hd with ⟨x, dir, typ⟩
    simp only [frontLayerProb]
    have hterm : ∀ m : Mark, (typeLaw typ m : ℝ) *
        frontLayerProb W V (L ∪ markLayers x dir m.toMark0) rest T = (typeLaw typ m : ℝ) := by
      intro m
      rw [ih (Finset.mem_union_left _ hzi), mul_one]
    simp_rw [hterm]
    exact typeLaw_sum_real typ

theorem frontLayerProb_peel_plus {W V : Finset Site} {y : Site} (hyW : y ∈ W) (hyV : y ∉ V)
    (dir : Bool) {L : Finset LayerSite} (front : List (Site × Bool × SlotType)) (T : Finset Site)
    (hadj : ∀ j : Fin 2, ∃ a ∈ L, layerAdjacent a (y, j)) :
    ∑ r : Mark0, (muPlus r : ℝ) *
        frontLayerProb W (insert y V) (L ∪ markLayers y dir r) front T ≤
      frontLayerProb W V L front T := by
  induction front generalizing L with
  | nil => exact layerReachProb_peel_plus hyW hyV dir T hadj
  | cons hd rest ih =>
    rcases hd with ⟨x, d, typ⟩
    simp only [frontLayerProb]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hcomm : ∀ r : Mark0,
        (muPlus r : ℝ) * ((typeLaw typ m : ℝ) *
          frontLayerProb W (insert y V) (L ∪ markLayers y dir r ∪ markLayers x d m.toMark0) rest T) =
        (typeLaw typ m : ℝ) * ((muPlus r : ℝ) *
          frontLayerProb W (insert y V) (L ∪ markLayers x d m.toMark0 ∪ markLayers y dir r) rest T) := by
      intro r
      have hu : L ∪ markLayers y dir r ∪ markLayers x d m.toMark0 =
          L ∪ markLayers x d m.toMark0 ∪ markLayers y dir r := by
        rw [Finset.union_right_comm]
      rw [hu]; ring
    simp_rw [hcomm, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (typeLaw_nonneg_real typ m)
    exact ih (fun j ↦ let ⟨a, ha, h⟩ := hadj j; ⟨a, Finset.mem_union_left _ ha, h⟩)

theorem frontLayerProb_peel_minus {W V : Finset Site} {y : Site} (hyW : y ∈ W) (hyV : y ∉ V)
    (dir : Bool) {L : Finset LayerSite} (front : List (Site × Bool × SlotType)) (T : Finset Site)
    (hadj : ∃ a ∈ L, layerAdjacent a (y, weakLayer dir)) :
    ∑ r : Mark0, (muMinus r : ℝ) *
        frontLayerProb W (insert y V) (L ∪ markLayers y dir r) front T ≤
      frontLayerProb W V L front T := by
  induction front generalizing L with
  | nil => exact layerReachProb_peel_minus hyW hyV dir T hadj
  | cons hd rest ih =>
    rcases hd with ⟨x, d, typ⟩
    simp only [frontLayerProb]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have hcomm : ∀ r : Mark0,
        (muMinus r : ℝ) * ((typeLaw typ m : ℝ) *
          frontLayerProb W (insert y V) (L ∪ markLayers y dir r ∪ markLayers x d m.toMark0) rest T) =
        (typeLaw typ m : ℝ) * ((muMinus r : ℝ) *
          frontLayerProb W (insert y V) (L ∪ markLayers x d m.toMark0 ∪ markLayers y dir r) rest T) := by
      intro r
      have hu : L ∪ markLayers y dir r ∪ markLayers x d m.toMark0 =
          L ∪ markLayers x d m.toMark0 ∪ markLayers y dir r := by
        rw [Finset.union_right_comm]
      rw [hu]; ring
    simp_rw [hcomm, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (typeLaw_nonneg_real typ m)
    exact ih (let ⟨a, ha, h⟩ := hadj; ⟨a, Finset.mem_union_left _ ha, h⟩)

theorem targetLaw_frontLayerProb (W V : Finset Site) (L : Finset LayerSite)
    (y : Site) (dir : Bool) (typ : SlotType) (rest : List (Site × Bool × SlotType)) (T : Finset Site) :
    ∑ out : Mark0, (targetLaw typ out : ℝ) *
        frontLayerProb W V (L ∪ markLayers y dir out) rest T =
      (1 - q0) * frontLayerProb W V L rest T +
      q0 * frontLayerProb W V L ((y, dir, typ) :: rest) T := by
  have hF : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
  have hM : (Finset.univ : Finset Mark) = {.W, .S, .C} := rfl
  rw [hF, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [frontLayerProb, targetLaw, markLayers, Mark.toMark0, Finset.union_empty]
  rw [hM, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hp : (p0Q : ℝ) = 1 - q0 := by change p0 = 1 - q0; linarith [qp_sum]
  have hq : (q0Q : ℝ) = q0 := rfl
  simp only [Rat.cast_mul, hq, hp]
  ring

/-! #### 6. Site-side peeling lemma -/

def frontSites (front : List (Site × Bool × SlotType)) : Finset Site :=
  (front.map Prod.fst).toFinset

theorem mem_frontSites {x : Site} {front : List (Site × Bool × SlotType)} :
    x ∈ frontSites front ↔ ∃ d t, (x, d, t) ∈ front := by
  simp [frontSites]

theorem frontSites_cons (x : Site) (d : Bool) (t : SlotType) (rest : List (Site × Bool × SlotType)) :
    frontSites ((x, d, t) :: rest) = insert x (frontSites rest) := by
  simp [frontSites]

/-- Erasing a non-target site `x` from the site frontier once all its fresh neighbors in `W \ V`
are contained in a revealed subset `S ⊆ W \ V`. -/
theorem siteReachable_erase_step {W V S aS aR F T : Finset Site} {x : Site}
    (hxT : x ∉ T) (_hS_sub : S ⊆ W \ V) (_haS : aS ⊆ S) (haR : aR ⊆ (W \ V) \ S)
    (hnbr : neighbors x ∩ (W \ V) ⊆ S)
    (hreach : siteReachable (aS ∪ aR) F T) :
    siteReachable aR ((F.erase x) ∪ aS) T := by
  obtain ⟨u0, hu0, t, ht, hp⟩ := hreach
  -- Take the last vertex along the path that lies in `F ∪ aS`.
  have hstep : ∀ (u v : Site),
      Relation.ReflTransGen (fun a b ↦ b ∈ neighbors a ∧ b ∈ aS ∪ aR) u v →
      u ∈ F ∪ aS → v ∈ T →
      ∃ w ∈ (F.erase x) ∪ aS, Relation.ReflTransGen (fun a b ↦ b ∈ neighbors a ∧ b ∈ aR) w v := by
    intro u v hpath
    induction hpath using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro hu hvt
      refine ⟨v, ?_, .refl⟩
      rcases Finset.mem_union.mp hu with hvF | hvS
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨fun h ↦ hxT (h ▸ hvt), hvF⟩)
      · exact Finset.mem_union_right _ hvS
    | @head a b hstep_ab hrest ih =>
      intro ha hvt
      by_cases hb : b ∈ F ∪ aS
      · exact ih hb hvt
      · have hbR : b ∈ aR := by
          rcases Finset.mem_union.mp hstep_ab.2 with hbS | hbR
          · exact False.elim (hb (Finset.mem_union_right _ hbS))
          · exact hbR
        have ha_ne_x : a ≠ x := by
          rintro rfl
          have hbWV : b ∈ W \ V := (Finset.sdiff_subset (haR hbR))
          have hbS : b ∈ S := hnbr (Finset.mem_inter.mpr ⟨hstep_ab.1, hbWV⟩)
          exact (Finset.mem_sdiff.mp (haR hbR)).2 hbS
        have ha' : a ∈ (F.erase x) ∪ aS := by
          rcases Finset.mem_union.mp ha with haF | haS'
          · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ha_ne_x, haF⟩)
          · exact Finset.mem_union_right _ haS'
        -- Now check whether any later vertex hits `F ∪ aS`; if not, the whole tail stays in `aR`.
        have htail : ∀ (c d : Site),
            Relation.ReflTransGen (fun p q ↦ q ∈ neighbors p ∧ q ∈ aS ∪ aR) c d →
            d ∈ T →
            Relation.ReflTransGen (fun p q ↦ q ∈ neighbors p ∧ q ∈ aR) c d ∨
              ∃ w ∈ (F.erase x) ∪ aS, Relation.ReflTransGen (fun p q ↦ q ∈ neighbors p ∧ q ∈ aR) w d := by
          intro c d hcd hdT
          induction hcd using Relation.ReflTransGen.head_induction_on with
          | refl => exact Or.inl .refl
          | @head p q hpq hqd ih2 =>
            by_cases hq : q ∈ F ∪ aS
            · exact Or.inr (ih2.elim
                (fun hqR ↦ by
                  rcases Finset.mem_union.mp hq with hqF | hqS
                  · by_cases hqx : q = x
                    · subst hqx
                      rcases Relation.ReflTransGen.cases_head hqR with rfl | ⟨r, hqr, htail_r⟩
                      · exact False.elim (hxT hdT)
                      · have hrWV : r ∈ W \ V := Finset.sdiff_subset (haR hqr.2)
                        have hrS : r ∈ S := hnbr (Finset.mem_inter.mpr ⟨hqr.1, hrWV⟩)
                        exact False.elim ((Finset.mem_sdiff.mp (haR hqr.2)).2 hrS)
                    · exact ⟨q, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hqx, hqF⟩), hqR⟩
                  · exact ⟨q, Finset.mem_union_right _ hqS, hqR⟩)
                id)
            · have hqR : q ∈ aR := by
                rcases Finset.mem_union.mp hpq.2 with hqS | hqR
                · exact False.elim (hq (Finset.mem_union_right _ hqS))
                · exact hqR
              rcases ih2 with hqdR | hfound
              · exact Or.inl (Relation.ReflTransGen.head ⟨hpq.1, hqR⟩ hqdR)
              · exact Or.inr hfound
        rcases htail b v hrest hvt with hbvR | hfound
        · exact ⟨a, ha', Relation.ReflTransGen.head ⟨hstep_ab.1, hbR⟩ hbvR⟩
        · exact hfound
  obtain ⟨w, hw, hpw⟩ := hstep u0 t hp (Finset.mem_union_left _ hu0) ht
  exact ⟨w, hw, t, ht, hpw⟩

/-- Peeling one fresh site `y ∈ W \ V` without erasing anything (`≤`). -/
theorem siteReachProb_peel_one_le {W V F T : Finset Site} {y : Site} (hyW : y ∈ W) (hyV : y ∉ V) :
    siteReachProb W q0 V F T ≤
      (1 - q0) * siteReachProb W q0 (insert y V) F T +
      q0 * siteReachProb W q0 (insert y V) (insert y F) T := by
  have hU : W \ V = insert y (W \ insert y V) := sdiff_eq_insert_sdiff hyW hyV
  have hnot : y ∉ W \ insert y V := by simp
  unfold siteReachProb
  rw [hU, siteMaskMean_insert hnot q0]
  have hle : siteMaskMean (W \ insert y V) q0 (fun a ↦ siteInd F T (insert y a)) ≤
      siteMaskMean (W \ insert y V) q0 (siteInd (insert y F) T) := by
    refine siteMaskMean_mono q0_nonneg q0_le_one fun a _ ↦ siteInd_mono_of_imp fun h1 ↦ ?_
    obtain ⟨u0, hu0, t, ht, hp⟩ := h1
    have hreach : ∀ u v, Relation.ReflTransGen (fun p q ↦ q ∈ neighbors p ∧ q ∈ insert y a) u v →
        u ∈ insert y F →
        ∃ w ∈ insert y F, Relation.ReflTransGen (fun p q ↦ q ∈ neighbors p ∧ q ∈ a) w v := by
      intro u v hpath
      induction hpath using Relation.ReflTransGen.head_induction_on with
      | refl => intro hu; exact ⟨_, hu, .refl⟩
      | @head p q hpq hrest ih =>
        intro hp'
        by_cases hqy : q = y
        · subst hqy; exact ih (Finset.mem_insert_self _ _)
        · have hqa : q ∈ a := (Finset.mem_insert.mp hpq.2).resolve_left hqy
          have htail : ∀ c d, Relation.ReflTransGen (fun r s ↦ s ∈ neighbors r ∧ s ∈ insert y a) c d →
              Relation.ReflTransGen (fun r s ↦ s ∈ neighbors r ∧ s ∈ a) c d ∨
                ∃ w ∈ insert y F, Relation.ReflTransGen (fun r s ↦ s ∈ neighbors r ∧ s ∈ a) w d := by
            intro c d hcd
            induction hcd using Relation.ReflTransGen.head_induction_on with
            | refl => exact Or.inl .refl
            | @head r s hrs hsd ih2 =>
              by_cases hsy : s = y
              · subst hsy
                exact Or.inr (ih2.elim (fun hsR ↦ ⟨_, Finset.mem_insert_self _ _, hsR⟩) id)
              · have hsa : s ∈ a := (Finset.mem_insert.mp hrs.2).resolve_left hsy
                exact ih2.elim (fun hsdR ↦ Or.inl (.head ⟨hrs.1, hsa⟩ hsdR)) Or.inr
          rcases htail q v hrest with hqv | hfound
          · exact ⟨p, hp', .head ⟨hpq.1, hqa⟩ hqv⟩
          · exact hfound
    obtain ⟨w, hw, hpw⟩ := hreach u0 t hp (Finset.mem_insert_of_mem hu0)
    exact ⟨w, hw, t, ht, hpw⟩
  nlinarith [q0_nonneg]


/-- Erasing a non-target site `x` from the site frontier when it has no fresh neighbors in `W \ V`. -/
theorem siteReachProb_erase_of_nbr_empty {W V F T : Finset Site} {x : Site}
    (hxT : x ∉ T) (hnbr : neighbors x ∩ (W \ V) = ∅) :
    siteReachProb W q0 V (insert x F) T ≤ siteReachProb W q0 V F T := by
  unfold siteReachProb
  refine siteMaskMean_mono q0_nonneg q0_le_one fun a ha ↦ siteInd_mono_of_imp fun h1 ↦ ?_
  have h1' : siteReachable (∅ ∪ a) (insert x F) T := by simpa using h1
  have h2 := siteReachable_erase_step (S := ∅) (aS := ∅) (aR := a) hxT
    (Finset.empty_subset _) (Finset.empty_subset _)
    (by simpa using ha) (by rw [hnbr]) h1'
  obtain ⟨u, hu, t, ht, hp⟩ := h2
  refine ⟨u, ?_, t, ht, hp⟩
  simp only [Finset.union_empty, Finset.mem_erase, Finset.mem_insert] at hu
  rcases hu with ⟨hne, rfl | huF⟩
  · exact False.elim (hne rfl)
  · exact huF

theorem siteReachProb_mono_F {W V F₁ F₂ T : Finset Site} (hF : F₁ ⊆ F₂) :
    siteReachProb W q0 V F₁ T ≤ siteReachProb W q0 V F₂ T := by
  unfold siteReachProb
  refine siteMaskMean_mono q0_nonneg q0_le_one fun a _ ↦ siteInd_mono_of_imp ?_
  rintro ⟨u, hu, t, ht, hp⟩
  exact ⟨u, hF hu, t, ht, hp⟩

/-! #### 7. Main finite-box coupling induction -/

theorem origin_mem_ball (k : ℕ) : (0, 0) ∈ ball k := by
  induction k with
  | zero => simp [ball, reached]
  | succ k ih =>
    simp only [ball, reached, Finset.mem_union]
    exact Or.inl ih

theorem ball_mono {k m : ℕ} (h : k ≤ m) : ball k ⊆ ball m := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih =>
    intro z hz
    simp only [ball, reached, Finset.mem_union]
    exact Or.inl (ih hz)

theorem neighbors_subset_ball_succ {k : ℕ} {x : Site} (hx : x ∈ ball k) :
    neighbors x ⊆ ball (k + 1) := by
  intro y hy
  simp only [ball, reached, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, and_true]
  exact Or.inr ⟨x, hx, hy⟩

/-- Frontier invariant for the 2-type `(F, L)` finite-box exploration on `ball N`. -/
def FrontInv (N : ℕ) (V : Finset Site) (front : List (Site × Bool × SlotType)) : Prop :=
  (∀ item ∈ front, item.1 ∈ V ∧ item.1 ∈ ball N) ∧
  (∀ item ∈ front, ∃ p ∈ V, isParentOf p item.1 item.2.1 ∧ neighbors p ∩ ball N ⊆ V) ∧
  (∀ item ∈ front, item.2.2 = .L →
    maj1 item.1 item.2.1 ∈ V ∨ maj2 item.1 item.2.1 ∈ V ∨
    maj1 item.1 item.2.1 ∉ ball N ∨ maj2 item.1 item.2.1 ∉ ball N)

theorem frontInv_mono_V {N : ℕ} {V₁ V₂ : Finset Site} {front : List (Site × Bool × SlotType)}
    (hsub : V₁ ⊆ V₂) (hinv : FrontInv N V₁ front) : FrontInv N V₂ front := by
  refine ⟨fun it hit ↦ ⟨hsub (hinv.1 it hit).1, (hinv.1 it hit).2⟩,
    fun it hit ↦ ?_, fun it hit hL ↦ ?_⟩
  · obtain ⟨p, hpV, hpP, hpN⟩ := hinv.2.1 it hit
    exact ⟨p, hsub hpV, hpP, hpN.trans hsub⟩
  · rcases hinv.2.2 it hit hL with h1 | h2 | h3 | h4
    · exact Or.inl (hsub h1)
    · exact Or.inr (Or.inl (hsub h2))
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr h4))

theorem frontInv_tail {N : ℕ} {V : Finset Site} {hd : Site × Bool × SlotType}
    {rest : List (Site × Bool × SlotType)} (hinv : FrontInv N V (hd :: rest)) :
    FrontInv N V rest :=
  ⟨fun it hit ↦ hinv.1 it (List.mem_cons_of_mem _ hit),
   fun it hit ↦ hinv.2.1 it (List.mem_cons_of_mem _ hit),
   fun it hit hL ↦ hinv.2.2 it (List.mem_cons_of_mem _ hit) hL⟩

/-- Conditional `frontLayerProb` after peeling an optional site `z` (if `z ∉ V`). -/
def optMarkLayers (V : Finset Site) (z : Site) (dir : Bool) (m : Mark0) : Finset LayerSite :=
  if z ∈ V then ∅ else markLayers z dir m

theorem optMarkLayers_mono {V : Finset Site} {z : Site} {dir : Bool} {a b : Mark0}
    (h : a.le b = true) : optMarkLayers V z dir a ⊆ optMarkLayers V z dir b := by
  unfold optMarkLayers
  split_ifs
  · exact Finset.Subset.rfl
  · exact markLayers_mono h

theorem optMarkLayers_zero (V : Finset Site) (z : Site) (dir : Bool) :
    optMarkLayers V z dir .zero = ∅ := by
  simp [optMarkLayers, markLayers]

theorem targetLaw_sum_real (typ : SlotType) : ∑ m : Mark0, (targetLaw typ m : ℝ) = 1 := by
  have hF : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
  rw [hF, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  cases typ <;> norm_num [targetLaw, typeLaw, p0Q, q0Q, w0Q, v0Q, z0Q]

theorem muPlus_sum_real : ∑ r : Mark0, (muPlus r : ℝ) = 1 := by
  have hF : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
  rw [hF, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [muPlus, q0Q, p0Q]

theorem muMinus_sum_real : ∑ r : Mark0, (muMinus r : ℝ) = 1 := by
  have hF : (Finset.univ : Finset Mark0) = {.zero, .W, .S, .C} := rfl
  rw [hF, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num [muMinus, q0Q, p0Q]

theorem muMaj_sum_real (y : Mark0) : ∑ r : Mark0, muMaj y r = 1 := by
  cases y <;> simp [muMaj, muPlus_sum_real, muMinus_sum_real]

theorem muMin_sum_real (y : Mark0) : ∑ r : Mark0, muMin y r = 1 := by
  cases y <;> simp [muMin, muPlus_sum_real, muMinus_sum_real]

theorem muU_sum_real (y1 y2 : Mark0) : ∑ r : Mark0, muU y1 y2 r = 1 := by
  cases y1 <;> cases y2 <;> simp [muU, muPlus_sum_real, muMinus_sum_real]

theorem muMaj_nonneg (y r : Mark0) : 0 ≤ muMaj y r := by
  cases y <;> cases r <;> norm_num [muMaj, muPlus, muMinus, q0Q, p0Q]

theorem muMin_nonneg (y r : Mark0) : 0 ≤ muMin y r := by
  cases y <;> cases r <;> norm_num [muMin, muPlus, muMinus, q0Q, p0Q]

theorem muU_nonneg (y1 y2 r : Mark0) : 0 ≤ muU y1 y2 r := by
  cases y1 <;> cases y2 <;> cases r <;> norm_num [muU, muPlus, muMinus, q0Q, p0Q]

/-- Optional layer peel for a single site `z ∈ W`: if `z ∈ V`, sum collapses via `sum = 1`;
if `z ∉ V`, peels `z` using `muPlus` or `muMinus`. -/
theorem frontLayerProb_peel_opt_plus {W V : Finset Site} {z : Site} (hzW : z ∈ W)
    (dir : Bool) {L : Finset LayerSite} (front : List (Site × Bool × SlotType)) (T : Finset Site)
    (hadj : ∀ j : Fin 2, ∃ a ∈ L, layerAdjacent a (z, j)) :
    ∑ r : Mark0, (muPlus r : ℝ) *
        frontLayerProb W (insert z V) (L ∪ optMarkLayers V z dir r) front T ≤
      frontLayerProb W V L front T := by
  by_cases hzV : z ∈ V
  · have hEq : insert z V = V := Finset.insert_eq_of_mem hzV
    simp only [optMarkLayers, hzV, ↓reduceIte, Finset.union_empty, hEq, ← Finset.sum_mul,
      muPlus_sum_real, one_mul, le_rfl]
  · simp only [optMarkLayers, hzV, ↓reduceIte]
    exact frontLayerProb_peel_plus hzW hzV dir front T hadj

theorem frontLayerProb_peel_opt_minus {W V : Finset Site} {z : Site} (hzW : z ∈ W)
    (dir : Bool) {L : Finset LayerSite} (front : List (Site × Bool × SlotType)) (T : Finset Site)
    (hadj : ∃ a ∈ L, layerAdjacent a (z, weakLayer dir)) :
    ∑ r : Mark0, (muMinus r : ℝ) *
        frontLayerProb W (insert z V) (L ∪ optMarkLayers V z dir r) front T ≤
      frontLayerProb W V L front T := by
  by_cases hzV : z ∈ V
  · have hEq : insert z V = V := Finset.insert_eq_of_mem hzV
    simp only [optMarkLayers, hzV, ↓reduceIte, Finset.union_empty, hEq, ← Finset.sum_mul,
      muMinus_sum_real, one_mul, le_rfl]
  · simp only [optMarkLayers, hzV, ↓reduceIte]
    exact frontLayerProb_peel_minus hzW hzV dir front T hadj

theorem frontLayerProb_peel_opt_maj {W V : Finset Site} {y z : Site} {dir : Bool} {my : Mark0}
    (hmy : my ≠ .zero) (hzW : z ∈ W) (hz : z = maj1 y dir ∨ z = maj2 y dir)
    {L : Finset LayerSite} (hL : markLayers y dir my ⊆ L)
    (front : List (Site × Bool × SlotType)) (T : Finset Site) :
    ∑ r : Mark0, muMaj my r *
        frontLayerProb W (insert z V) (L ∪ optMarkLayers V z dir r) front T ≤
      frontLayerProb W V L front T := by
  cases my with
  | zero => exact False.elim (hmy rfl)
  | W =>
    simp only [muMaj]
    exact frontLayerProb_peel_opt_minus hzW dir front T
      ⟨(y, weakLayer dir), hL (by simp [markLayers]), layerAdj_maj_weak hz⟩
  | S =>
    simp only [muMaj]
    exact frontLayerProb_peel_opt_plus hzW dir front T
      (fun j ↦ ⟨(y, strongLayer dir), hL (by simp [markLayers]), layerAdj_maj_strong hz j⟩)
  | C =>
    simp only [muMaj]
    refine frontLayerProb_peel_opt_plus hzW dir front T (fun j ↦ ?_)
    refine ⟨(y, strongLayer dir), hL ?_, layerAdj_maj_strong hz j⟩
    cases dir <;> simp [markLayers, strongLayer]

theorem frontLayerProb_peel_opt_min {W V : Finset Site} {y z : Site} {dir : Bool} {my : Mark0}
    (hmy : my ≠ .zero) (hzW : z ∈ W) (hz : z = min1 y dir ∨ z = min2 y dir)
    {L : Finset LayerSite} (hL : markLayers y dir my ⊆ L)
    (front : List (Site × Bool × SlotType)) (T : Finset Site) :
    ∑ r : Mark0, muMin my r *
        frontLayerProb W (insert z V) (L ∪ optMarkLayers V z (!dir) r) front T ≤
      frontLayerProb W V L front T := by
  cases my with
  | zero => exact False.elim (hmy rfl)
  | W =>
    simp only [muMin]
    exact frontLayerProb_peel_opt_plus hzW (!dir) front T
      (fun j ↦ ⟨(y, weakLayer dir), hL (by simp [markLayers]), layerAdj_min_weak hz j⟩)
  | S =>
    simp only [muMin]
    exact frontLayerProb_peel_opt_minus hzW (!dir) front T
      ⟨(y, strongLayer dir), hL (by simp [markLayers]), layerAdj_min_strong hz⟩
  | C =>
    simp only [muMin]
    refine frontLayerProb_peel_opt_plus hzW (!dir) front T (fun j ↦ ?_)
    refine ⟨(y, weakLayer dir), hL ?_, layerAdj_min_weak hz j⟩
    cases dir <;> simp [markLayers, weakLayer]

theorem frontLayerProb_peel_opt_U {W V : Finset Site} {y1 y2 u : Site} {dir : Bool}
    {m1 m2 : Mark0} (hm1 : m1 ≠ .zero) (hm2 : m2 ≠ .zero) (huW : u ∈ W)
    (hu1 : u = maj2 y1 dir) (hu2 : u = maj1 y2 dir)
    {L : Finset LayerSite} (hL1 : markLayers y1 dir m1 ⊆ L) (hL2 : markLayers y2 dir m2 ⊆ L)
    (front : List (Site × Bool × SlotType)) (T : Finset Site) :
    ∑ r : Mark0, muU m1 m2 r *
        frontLayerProb W (insert u V) (L ∪ optMarkLayers V u dir r) front T ≤
      frontLayerProb W V L front T := by
  cases m1 <;> cases m2
  · exact False.elim (hm1 rfl)
  · exact False.elim (hm1 rfl)
  · exact False.elim (hm1 rfl)
  · exact False.elim (hm1 rfl)
  · exact False.elim (hm2 rfl)
  · -- W, W -> muMinus from y1
    simp only [muU]
    exact frontLayerProb_peel_opt_minus huW dir front T
      ⟨(y1, weakLayer dir), hL1 (by simp [markLayers]), layerAdj_maj_weak (Or.inr hu1)⟩
  · -- W, S -> muPlus from y2
    simp only [muU]
    exact frontLayerProb_peel_opt_plus huW dir front T
      (fun j ↦ ⟨(y2, strongLayer dir), hL2 (by simp [markLayers]), layerAdj_maj_strong (Or.inl hu2) j⟩)
  · -- W, C -> muPlus from y2
    simp only [muU]
    refine frontLayerProb_peel_opt_plus huW dir front T (fun j ↦ ?_)
    refine ⟨(y2, strongLayer dir), hL2 ?_, layerAdj_maj_strong (Or.inl hu2) j⟩
    cases dir <;> simp [markLayers, strongLayer]
  · exact False.elim (hm2 rfl)
  · -- S, W -> muPlus from y1
    simp only [muU]
    exact frontLayerProb_peel_opt_plus huW dir front T
      (fun j ↦ ⟨(y1, strongLayer dir), hL1 (by simp [markLayers]), layerAdj_maj_strong (Or.inr hu1) j⟩)
  · -- S, S -> muPlus from y1
    simp only [muU]
    exact frontLayerProb_peel_opt_plus huW dir front T
      (fun j ↦ ⟨(y1, strongLayer dir), hL1 (by simp [markLayers]), layerAdj_maj_strong (Or.inr hu1) j⟩)
  · -- S, C -> muPlus from y1
    simp only [muU]
    exact frontLayerProb_peel_opt_plus huW dir front T
      (fun j ↦ ⟨(y1, strongLayer dir), hL1 (by simp [markLayers]), layerAdj_maj_strong (Or.inr hu1) j⟩)
  · exact False.elim (hm2 rfl)
  · -- C, W -> muPlus from y1
    simp only [muU]
    refine frontLayerProb_peel_opt_plus huW dir front T (fun j ↦ ?_)
    refine ⟨(y1, strongLayer dir), hL1 ?_, layerAdj_maj_strong (Or.inr hu1) j⟩
    cases dir <;> simp [markLayers, strongLayer]
  · -- C, S -> muPlus from y1
    simp only [muU]
    refine frontLayerProb_peel_opt_plus huW dir front T (fun j ↦ ?_)
    refine ⟨(y1, strongLayer dir), hL1 ?_, layerAdj_maj_strong (Or.inr hu1) j⟩
    cases dir <;> simp [markLayers, strongLayer]
  · -- C, C -> muPlus from y1
    simp only [muU]
    refine frontLayerProb_peel_opt_plus huW dir front T (fun j ↦ ?_)
    refine ⟨(y1, strongLayer dir), hL1 ?_, layerAdj_maj_strong (Or.inr hu1) j⟩
    cases dir <;> simp [markLayers, strongLayer]

/-- Nested `targetLaw` expectation over a list of optional boundary items. -/
noncomputable def targetLayerProb (W V0 V : Finset Site) (L : Finset LayerSite)
    (front : List (Site × Bool × SlotType)) (T : Finset Site) :
    List (Site × Bool × SlotType) → ℝ
  | [] => frontLayerProb W V L front T
  | (z, dz, tz) :: tl =>
      ∑ m : Mark0, (targetLaw tz m : ℝ) *
        targetLayerProb W V0 V (L ∪ optMarkLayers V0 z dz m) front T tl

theorem targetLayerProb_pull_L (W V0 V : Finset Site) (L : Finset LayerSite)
    (z : Site) (dz : Bool) (tz : SlotType) (front : List (Site × Bool × SlotType)) (T : Finset Site)
    (items : List (Site × Bool × SlotType)) :
    ∑ m : Mark0, (targetLaw tz m : ℝ) *
        targetLayerProb W V0 V (L ∪ optMarkLayers V0 z dz m) front T items =
      if z ∈ V0 then targetLayerProb W V0 V L front T items
      else (1 - q0) * targetLayerProb W V0 V L front T items +
           q0 * targetLayerProb W V0 V L ((z, dz, tz) :: front) T items := by
  induction items generalizing L with
  | nil =>
    simp only [targetLayerProb]
    by_cases hz : z ∈ V0
    · simp only [optMarkLayers, hz, ↓reduceIte, Finset.union_empty, ← Finset.sum_mul,
        targetLaw_sum_real, one_mul]
    · simp only [optMarkLayers, hz, ↓reduceIte]
      exact targetLayerProb_nil_eq W V L z dz tz front T
  | cons hd tl ih =>
    rcases hd with ⟨w, dw, tw⟩
    simp only [targetLayerProb]
    have hcomm : ∀ (f : Mark0 → Mark0 → ℝ),
        ∑ m : Mark0, (targetLaw tz m : ℝ) * (∑ k : Mark0, (targetLaw tw k : ℝ) * f m k) =
        ∑ k : Mark0, (targetLaw tw k : ℝ) * (∑ m : Mark0, (targetLaw tz m : ℝ) * f m k) := by
      intro f
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    have hreord : ∀ m k : Mark0,
        L ∪ optMarkLayers V0 z dz m ∪ optMarkLayers V0 w dw k =
        L ∪ optMarkLayers V0 w dw k ∪ optMarkLayers V0 z dz m :=
      fun m k ↦ Finset.union_right_comm _ _ _
    simp_rw [hreord]
    rw [hcomm]
    simp_rw [ih]
    by_cases hz : z ∈ V0
    · simp only [hz, ↓reduceIte]
    · simp only [hz, ↓reduceIte, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> (refine Finset.sum_congr rfl fun k _ ↦ by ring)
where
  targetLayerProb_nil_eq (W V : Finset Site) (L : Finset LayerSite)
      (z : Site) (dz : Bool) (tz : SlotType) (front : List (Site × Bool × SlotType)) (T : Finset Site) :
      ∑ m : Mark0, (targetLaw tz m : ℝ) * frontLayerProb W V (L ∪ markLayers z dz m) front T =
        (1 - q0) * frontLayerProb W V L front T +
        q0 * frontLayerProb W V L ((z, dz, tz) :: front) T :=
    targetLaw_frontLayerProb W V L z dz tz front T

/-- Universal list-peeling lemma: peeling any nodup list of sites `items ⊆ ball N` on the site side
is bounded by `targetLayerProb` on the layer side, given IH on every subset of fresh items. -/
theorem site_vs_targetLaw_list {N : ℕ} {V0 V : Finset Site} {F : Finset Site}
    {front : List (Site × Bool × SlotType)} (items : List (Site × Bool × SlotType))
    (hdisj : ∀ it ∈ items, it.1 ∈ V0 ↔ it.1 ∈ V)
    (hnodup : (items.map Prod.fst).Nodup)
    (hinW : ∀ it ∈ items, it.1 ∈ ball N)
    (hIH : ∀ (sub : List (Site × Bool × SlotType)),
      (∀ it ∈ sub, it ∈ items ∧ it.1 ∉ V0) →
      (sub.map Prod.fst).Nodup →
      siteReachProb (ball N) q0 (V ∪ frontSites items) (F ∪ frontSites sub) (ball N \ ball (N - 1)) ≤
        frontLayerProb (ball N) (V ∪ frontSites items) ∅ (sub ++ front) (ball N \ ball (N - 2))) :
    siteReachProb (ball N) q0 V F (ball N \ ball (N - 1)) ≤
      targetLayerProb (ball N) V0 (V ∪ frontSites items) ∅ front (ball N \ ball (N - 2)) items := by
  induction items generalizing V F front with
  | nil =>
    have h0 := hIH [] (by simp) (by simp)
    simpa [targetLayerProb, frontSites] using h0
  | cons hd tl ih =>
    rcases hd with ⟨z, dz, tz⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    obtain ⟨hz_not_tl, hnodup_tl⟩ := hnodup
    have hUeq : V ∪ frontSites ((z, dz, tz) :: tl) = insert z V ∪ frontSites tl := by
      ext w; simp [frontSites, Finset.mem_union, Finset.mem_insert]
    simp only [targetLayerProb]
    rw [targetLayerProb_pull_L]
    have hdisj_tl : ∀ it ∈ tl, it.1 ∈ V0 ↔ it.1 ∈ insert z V := by
      intro it hit
      have hne : it.1 ≠ z := fun h ↦ hz_not_tl ⟨it, hit, h⟩
      rw [Finset.mem_insert, or_iff_right hne]
      exact hdisj it (List.mem_cons_of_mem _ hit)
    have hinW_tl : ∀ it ∈ tl, it.1 ∈ ball N := fun it hit ↦ hinW it (List.mem_cons_of_mem _ hit)
    by_cases hz0 : z ∈ V0
    · simp only [hz0, ↓reduceIte]
      have hzV : z ∈ V := (hdisj (z, dz, tz) (List.mem_cons_self ..)).mp hz0
      have hins : insert z V = V := Finset.insert_eq_of_mem hzV
      rw [hUeq, hins]
      refine ih (V := V) (F := F) (front := front)
        (fun it hit ↦ by rw [← hins]; exact hdisj_tl it hit) hnodup_tl hinW_tl ?_
      intro sub hsub hsub_nd
      have hsub' : ∀ it ∈ sub, it ∈ (z, dz, tz) :: tl ∧ it.1 ∉ V0 :=
        fun it hit ↦ ⟨List.mem_cons_of_mem _ (hsub it hit).1, (hsub it hit).2⟩
      simpa [hUeq, hins] using hIH sub hsub' hsub_nd
    · simp only [hz0, ↓reduceIte]
      have hzV : z ∉ V := fun h ↦ hz0 ((hdisj (z, dz, tz) (List.mem_cons_self ..)).mpr h)
      have hzW : z ∈ ball N := hinW (z, dz, tz) (List.mem_cons_self ..)
      have hpeel := siteReachProb_peel_one_le (W := ball N) (V := V) (F := F)
        (T := ball N \ ball (N - 1)) hzW hzV
      have h0 : siteReachProb (ball N) q0 (insert z V) F (ball N \ ball (N - 1)) ≤
          targetLayerProb (ball N) V0 (insert z V ∪ frontSites tl) ∅ front (ball N \ ball (N - 2)) tl := by
        refine ih hdisj_tl hnodup_tl hinW_tl fun sub hsub hsub_nd ↦ ?_
        have hsub' : ∀ it ∈ sub, it ∈ (z, dz, tz) :: tl ∧ it.1 ∉ V0 :=
          fun it hit ↦ ⟨List.mem_cons_of_mem _ (hsub it hit).1, (hsub it hit).2⟩
        simpa [hUeq] using hIH sub hsub' hsub_nd
      have h1 : siteReachProb (ball N) q0 (insert z V) (insert z F) (ball N \ ball (N - 1)) ≤
          targetLayerProb (ball N) V0 (insert z V ∪ frontSites tl) ∅ ((z, dz, tz) :: front) (ball N \ ball (N - 2)) tl := by
        refine ih hdisj_tl hnodup_tl hinW_tl fun sub hsub hsub_nd ↦ ?_
        have hsub_nd' : ((sub ++ [(z, dz, tz)]).map Prod.fst).Nodup := by
          rw [List.map_append, List.map_singleton, List.nodup_append]
          refine ⟨hsub_nd, List.nodup_singleton z, ?_⟩
          intro a ha b hb hab
          simp only [List.mem_singleton] at hb; subst hb; subst hab
          rw [List.mem_map] at ha; obtain ⟨it, hit, hita⟩ := ha
          exact hz_not_tl ⟨it, (hsub it hit).1, hita⟩
        have hsub' : ∀ it ∈ sub ++ [(z, dz, tz)], it ∈ (z, dz, tz) :: tl ∧ it.1 ∉ V0 := by
          intro it hit
          rcases List.mem_append.mp hit with h | h
          · exact ⟨List.mem_cons_of_mem _ (hsub it h).1, (hsub it h).2⟩
          · simp only [List.mem_singleton] at h; subst h
            exact ⟨List.mem_cons_self .., hz0⟩
        have hF_eq : insert z F ∪ frontSites sub = F ∪ frontSites (sub ++ [(z, dz, tz)]) := by
          ext w; simp [frontSites, Finset.mem_insert, Finset.mem_union]
        have hfr_eq : (sub ++ [(z, dz, tz)]) ++ front = sub ++ ((z, dz, tz) :: front) := by
          simp [List.append_assoc]
        have hres := hIH (sub ++ [(z, dz, tz)]) hsub' hsub_nd'
        rw [hUeq, ← hF_eq, hfr_eq] at hres
        exact hres
      rw [hUeq]
      have h1q : 0 ≤ 1 - q0 := by linarith [q0_le_one]
      have h0' := mul_le_mul_of_nonneg_left h0 h1q
      have h1' := mul_le_mul_of_nonneg_left h1 q0_nonneg
      linarith

/-- Helper: `frontLayerProb` head-peeling for the minority neighbor `m0` (or no fresh minority neighbor)
reduces `frontLayerProb W V ∅ ((x, dir, typ) :: rest) T` to the `(W, S)` bracket with weight `w_typ`. -/
def wType : SlotType → ℝ | .F => w0 | .L => v0

theorem wType_nonneg (typ : SlotType) : 0 ≤ wType typ := by
  cases typ <;> simp only [wType, w0, v0, w0Q, v0Q] <;> norm_num

theorem wType_le_one (typ : SlotType) : wType typ ≤ 1 := by
  cases typ <;> simp only [wType, w0, v0, w0Q, v0Q] <;> norm_num

theorem frontLayerProb_head_split (W V : Finset Site) (x : Site) (dir : Bool) (typ : SlotType)
    (rest : List (Site × Bool × SlotType)) (T : Finset Site) :
    frontLayerProb W V ∅ ((x, dir, typ) :: rest) T =
      wType typ * frontLayerProb W V (markLayers x dir .W) rest T +
      (1 - wType typ) * ((1 - z0) * frontLayerProb W V (markLayers x dir .S) rest T +
                         z0 * frontLayerProb W V (markLayers x dir .C) rest T) := by
  have hM : (Finset.univ : Finset Mark) = {.W, .S, .C} := rfl
  simp only [frontLayerProb, Finset.empty_union]
  rw [hM, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  cases typ <;> simp only [typeLaw, wType, w0, v0, z0, Mark.toMark0] <;> push_cast <;> ring

/-- Peel an optional fresh minority neighbor `m0` of `x` from `frontLayerProb W V ∅ ((x, dir, typ) :: rest) T`. -/
theorem frontLayerProb_peel_min_head {W V : Finset Site} {x m0 : Site} {dir : Bool} {typ : SlotType}
    (hm0W : m0 ∈ W) (hm0V : m0 ∉ V) (hm0 : m0 = min1 x dir ∨ m0 = min2 x dir)
    (rest : List (Site × Bool × SlotType)) (T : Finset Site) :
    (1 - q0) * (wType typ * frontLayerProb W (insert m0 V) (markLayers x dir .W) rest T +
                (1 - wType typ) * frontLayerProb W (insert m0 V) (markLayers x dir .S) rest T) +
    q0 * (wType typ * frontLayerProb W (insert m0 V) (markLayers x dir .W) ((m0, !dir, .L) :: rest) T +
          (1 - wType typ) * frontLayerProb W (insert m0 V) (markLayers x dir .S) ((m0, !dir, .L) :: rest) T) ≤
      frontLayerProb W V ∅ ((x, dir, typ) :: rest) T := by
  rw [frontLayerProb_head_split]
  -- W branch: single_dom_of_mem (1, .L)
  have hW_branch :
      ∑ out : Mark0, (targetLaw .L out : ℝ) *
          frontLayerProb W (insert m0 V) (markLayers x dir .W ∪ markLayers m0 (!dir) out) rest T ≤
        frontLayerProb W V (markLayers x dir .W) rest T := by
    have hdom := single_dom_of_mem (z := 1) (typ := .L) (by simp)
      (fun out ↦ frontLayerProb W (insert m0 V) (markLayers x dir .W ∪ markLayers m0 (!dir) out) rest T)
      (fun r ↦ frontLayerProb W (insert m0 V) (markLayers x dir .W ∪ markLayers m0 (!dir) r) rest T)
      (fun r out hle ↦ frontLayerProb_mono_L (Finset.union_subset_union_right (markLayers_mono hle)) rest T)
    have hmu1 : ∀ r : Mark0, (muMix 1 r : ℝ) = (muPlus r : ℝ) := by
      intro r; simp [muMix]
    simp_rw [hmu1] at hdom
    refine hdom.trans (frontLayerProb_peel_plus hm0W hm0V (!dir) rest T fun j ↦ ?_)
    exact ⟨(x, weakLayer dir), by simp [markLayers], layerAdj_min_weak hm0 j⟩
  -- S/C branch: single_dom_of_mem (z0Q, .L)
  have hSC_branch :
      ∑ out : Mark0, (targetLaw .L out : ℝ) *
          frontLayerProb W (insert m0 V) (markLayers x dir .S ∪ markLayers m0 (!dir) out) rest T ≤
        (1 - z0) * frontLayerProb W V (markLayers x dir .S) rest T +
        z0 * frontLayerProb W V (markLayers x dir .C) rest T := by
    have hdom := single_dom_of_mem (z := z0Q) (typ := .L) (by simp)
      (fun out ↦ frontLayerProb W (insert m0 V) (markLayers x dir .S ∪ markLayers m0 (!dir) out) rest T)
      (fun r ↦ frontLayerProb W (insert m0 V) (markLayers x dir .S ∪ markLayers m0 (!dir) r) rest T)
      (fun r out hle ↦ frontLayerProb_mono_L (Finset.union_subset_union_right (markLayers_mono hle)) rest T)
    have hsplit : ∑ r : Mark0, (muMix z0Q r : ℝ) *
          frontLayerProb W (insert m0 V) (markLayers x dir .S ∪ markLayers m0 (!dir) r) rest T =
        (1 - z0) * (∑ r : Mark0, (muMinus r : ℝ) *
          frontLayerProb W (insert m0 V) (markLayers x dir .S ∪ markLayers m0 (!dir) r) rest T) +
        z0 * (∑ r : Mark0, (muPlus r : ℝ) *
          frontLayerProb W (insert m0 V) (markLayers x dir .S ∪ markLayers m0 (!dir) r) rest T) := by
      simp_rw [muMix, z0]; push_cast
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> (refine Finset.sum_congr rfl fun r _ ↦ by ring)
    rw [hsplit] at hdom
    have hS_peel : ∑ r : Mark0, (muMinus r : ℝ) *
          frontLayerProb W (insert m0 V) (markLayers x dir .S ∪ markLayers m0 (!dir) r) rest T ≤
        frontLayerProb W V (markLayers x dir .S) rest T :=
      frontLayerProb_peel_minus hm0W hm0V (!dir) rest T
        ⟨(x, strongLayer dir), by simp [markLayers], layerAdj_min_strong hm0⟩
    have hC_peel : ∑ r : Mark0, (muPlus r : ℝ) *
          frontLayerProb W (insert m0 V) (markLayers x dir .S ∪ markLayers m0 (!dir) r) rest T ≤
        frontLayerProb W V (markLayers x dir .C) rest T := by
      have hSC : markLayers x dir .S ⊆ markLayers x dir .C := markLayers_mono (by decide)
      calc ∑ r : Mark0, (muPlus r : ℝ) *
            frontLayerProb W (insert m0 V) (markLayers x dir .S ∪ markLayers m0 (!dir) r) rest T
          ≤ ∑ r : Mark0, (muPlus r : ℝ) *
            frontLayerProb W (insert m0 V) (markLayers x dir .C ∪ markLayers m0 (!dir) r) rest T :=
            Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
              (frontLayerProb_mono_L (Finset.union_subset_union_left hSC) rest T)
              (by cases r <;> norm_num [muPlus, q0Q, p0Q])
        _ ≤ frontLayerProb W V (markLayers x dir .C) rest T := by
            refine frontLayerProb_peel_plus hm0W hm0V (!dir) rest T fun j ↦ ?_
            refine ⟨(x, weakLayer dir), ?_, layerAdj_min_weak hm0 j⟩
            cases dir <;> simp [markLayers, weakLayer]
    have hz0 : 0 ≤ z0 := by simp only [z0, z0Q]; norm_num
    have h1z0 : 0 ≤ 1 - z0 := by simp only [z0, z0Q]; norm_num
    have h1 := mul_le_mul_of_nonneg_left hS_peel h1z0
    have h2 := mul_le_mul_of_nonneg_left hC_peel hz0
    linarith
  rw [targetLaw_frontLayerProb] at hW_branch hSC_branch
  have hw := wType_nonneg typ
  have h1w : 0 ≤ 1 - wType typ := by linarith [wType_le_one typ]
  have h1 := mul_le_mul_of_nonneg_left hW_branch hw
  have h2 := mul_le_mul_of_nonneg_left hSC_branch h1w
  linarith

/-- Without a fresh minority neighbor, reduce `frontLayerProb W V ∅ ((x, dir, typ) :: rest) T`
directly to the `(W, S)` bracket using `markLayers x dir .S ⊆ markLayers x dir .C`. -/
theorem frontLayerProb_head_to_WS (W V : Finset Site) (x : Site) (dir : Bool) (typ : SlotType)
    (rest : List (Site × Bool × SlotType)) (T : Finset Site) :
    wType typ * frontLayerProb W V (markLayers x dir .W) rest T +
    (1 - wType typ) * frontLayerProb W V (markLayers x dir .S) rest T ≤
      frontLayerProb W V ∅ ((x, dir, typ) :: rest) T := by
  rw [frontLayerProb_head_split]
  have hSC : frontLayerProb W V (markLayers x dir .S) rest T ≤
      frontLayerProb W V (markLayers x dir .C) rest T :=
    frontLayerProb_mono_L (markLayers_mono (by decide)) rest T
  have hz0 : 0 ≤ z0 := by simp only [z0, z0Q]; norm_num
  have h1w : 0 ≤ 1 - wType typ := by linarith [wType_le_one typ]
  have h1 : frontLayerProb W V (markLayers x dir .S) rest T ≤
      (1 - z0) * frontLayerProb W V (markLayers x dir .S) rest T +
      z0 * frontLayerProb W V (markLayers x dir .C) rest T := by
    have := mul_le_mul_of_nonneg_left hSC hz0
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 h1w
  linarith


/-- Cardinality decrease when inserting `y ∈ W \ V` into `V`. -/
theorem card_sdiff_insert_lt {W V : Finset Site} {y : Site} (hyW : y ∈ W) (hyV : y ∉ V) :
    (W \ insert y V).card + 1 = (W \ V).card := by
  have hU : W \ V = insert y (W \ insert y V) := sdiff_eq_insert_sdiff hyW hyV
  rw [hU, Finset.card_insert_of_notMem (by simp)]

theorem card_sdiff_union_le {W V S : Finset Site} :
    (W \ (V ∪ S)).card + (S ∩ (W \ V)).card = (W \ V).card := by
  have h1 : W \ V = (W \ (V ∪ S)) ∪ (S ∩ (W \ V)) := by
    ext z; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    by_cases hzS : z ∈ S <;> simp [hzS]
  have hdisj : Disjoint (W \ (V ∪ S)) (S ∩ (W \ V)) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter] at hz1 hz2
    exact hz1.2 (Or.inr hz2.1)
  conv_rhs => rw [h1]
  rw [Finset.card_union_of_disjoint hdisj]

/-- Relate `targetLayerProb` on a 3-element list to the explicit triple sum in `twoStepLower_dom_real`. -/
theorem targetLayerProb_3 (W V0 V : Finset Site) (front : List (Site × Bool × SlotType)) (T : Finset Site)
    (a b c : Site) (da db dc : Bool) (ta tb tc : SlotType) :
    targetLayerProb W V0 V ∅ front T [(a, da, ta), (b, db, tb), (c, dc, tc)] =
      ∑ ma : Mark0, ∑ mb : Mark0, ∑ mc : Mark0,
        (targetLaw ta ma : ℝ) * (targetLaw tb mb : ℝ) * (targetLaw tc mc : ℝ) *
        frontLayerProb W V (optMarkLayers V0 a da ma ∪ optMarkLayers V0 b db mb ∪ optMarkLayers V0 c dc mc) front T := by
  simp only [targetLayerProb, Finset.empty_union, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ma _ ↦ Finset.sum_congr rfl fun mb _ ↦ Finset.sum_congr rfl fun mc _ ↦ by ring

/-- Relate `targetLayerProb` on a 5-element list to the explicit 5-fold sum in `twoStepLower_dom_real`. -/
theorem targetLayerProb_5 (W V0 V : Finset Site) (front : List (Site × Bool × SlotType)) (T : Finset Site)
    (a b c d e : Site) (da db dc dd de : Bool) (ta tb tc td te : SlotType) :
    targetLayerProb W V0 V ∅ front T [(a, da, ta), (b, db, tb), (c, dc, tc), (d, dd, td), (e, de, te)] =
      ∑ ma : Mark0, ∑ mb : Mark0, ∑ mc : Mark0, ∑ md : Mark0, ∑ me : Mark0,
        (targetLaw ta ma : ℝ) * (targetLaw tb mb : ℝ) * (targetLaw tc mc : ℝ) *
        (targetLaw td md : ℝ) * (targetLaw te me : ℝ) *
        frontLayerProb W V
          (optMarkLayers V0 a da ma ∪ optMarkLayers V0 b db mb ∪ optMarkLayers V0 c dc mc ∪
           optMarkLayers V0 d dd md ∪ optMarkLayers V0 e de me) front T := by
  simp only [targetLayerProb, Finset.empty_union, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ma _ ↦ Finset.sum_congr rfl fun mb _ ↦
    Finset.sum_congr rfl fun mc _ ↦ Finset.sum_congr rfl fun md _ ↦
    Finset.sum_congr rfl fun me _ ↦ by ring

theorem frontSites_append (a b : List (Site × Bool × SlotType)) :
    frontSites (a ++ b) = frontSites a ∪ frontSites b := by
  simp [frontSites]

set_option maxHeartbeats 2400000 in
/-- **Main finite-box coupling induction**: for `N ≥ 3` and any valid frontier `(V, front)`,
`siteReachProb (ball N) q0 V (frontSites front) (ball N \ ball (N - 1)) ≤ frontLayerProb (ball N) V ∅ front (ball N \ ball (N - 2))`. -/
theorem siteReachProb_le_frontLayerProb (N : ℕ) (hN : 3 ≤ N) :
    ∀ (n : ℕ) (V : Finset Site) (front : List (Site × Bool × SlotType)),
      2 * (ball N \ V).card + front.length ≤ n →
      FrontInv N V front →
      siteReachProb (ball N) q0 V (frontSites front) (ball N \ ball (N - 1)) ≤
        frontLayerProb (ball N) V ∅ front (ball N \ ball (N - 2)) := by
  intro n
  induction n with
  | zero =>
    intro V front hlen _
    have hfl : front = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hfl
    simp only [frontSites, List.map_nil, List.toFinset_nil, siteReachProb_empty]
    exact frontLayerProb_nonneg _ _ _ _ _
  | succ n ih =>
    intro V front hlen hinv
    cases front with
    | nil =>
      simp only [frontSites, List.map_nil, List.toFinset_nil, siteReachProb_empty]
      exact frontLayerProb_nonneg _ _ _ _ _
    | cons hd rest =>
      rcases hd with ⟨x, dir, typ⟩
      have hxV : x ∈ V := (hinv.1 (x, dir, typ) (List.mem_cons_self ..)).1
      have hxW : x ∈ ball N := (hinv.1 (x, dir, typ) (List.mem_cons_self ..)).2
      -- Case A: `x ∉ ball (N - 2)` -> `x ∈ T_L = ball N \ ball (N - 2)`, so layer prob = 1!
      by_cases hx_in : x ∈ ball (N - 2)
      swap
      · have hxTL : x ∈ ball N \ ball (N - 2) := Finset.mem_sdiff.mpr ⟨hxW, hx_in⟩
        have hFL1 : frontLayerProb (ball N) V ∅ ((x, dir, typ) :: rest) (ball N \ ball (N - 2)) = 1 := by
          simp only [frontLayerProb, Finset.empty_union]
          have hterm : ∀ m : Mark, (typeLaw typ m : ℝ) *
              frontLayerProb (ball N) V (markLayers x dir m.toMark0) rest (ball N \ ball (N - 2)) =
              (typeLaw typ m : ℝ) := by
            intro m
            obtain ⟨i, hi⟩ := markLayers_nonempty x dir m
            rw [frontLayerProb_eq_one_of_mem hxTL hi, mul_one]
          simp_rw [hterm]
          exact typeLaw_sum_real typ
        rw [hFL1]
        exact siteReachProb_le_one _ _ _ _
      -- Case B: `x ∈ ball (N - 2)` -> all neighbors of `x` are in `ball (N - 1) ⊆ ball N` and `∉ T_S`.
      have hN1 : N - 2 + 1 = N - 1 := by omega
      have hN2 : N - 1 + 1 = N := by omega
      have hx_nbr_ball : neighbors x ⊆ ball (N - 1) := hN1 ▸ neighbors_subset_ball_succ hx_in
      have hx_nbr_W : neighbors x ⊆ ball N := hx_nbr_ball.trans (ball_mono (by omega))
      have hx_not_TS : x ∉ ball N \ ball (N - 1) := by
        simp only [Finset.mem_sdiff, not_and, not_not]
        intro _; exact ball_mono (by omega) hx_in
      have hmin1W : min1 x dir ∈ ball N := hx_nbr_W (by rw [neighbors_eq_dir x dir]; simp)
      have hmin2W : min2 x dir ∈ ball N := hx_nbr_W (by rw [neighbors_eq_dir x dir]; simp)
      have hmaj1W : maj1 x dir ∈ ball N := hx_nbr_W (by rw [neighbors_eq_dir x dir]; simp)
      have hmaj2W : maj2 x dir ∈ ball N := hx_nbr_W (by rw [neighbors_eq_dir x dir]; simp)
      have hmaj1_ball : maj1 x dir ∈ ball (N - 1) := hx_nbr_ball (by rw [neighbors_eq_dir x dir]; simp)
      have hmaj2_ball : maj2 x dir ∈ ball (N - 1) := hx_nbr_ball (by rw [neighbors_eq_dir x dir]; simp)
      -- Core majority-expansion step from `(V1, rest')` where both `min1 x dir, min2 x dir ∈ V1`:
      have hMajStep : ∀ (V1 : Finset Site) (rest' : List (Site × Bool × SlotType)),
          V ⊆ V1 →
          min1 x dir ∈ V1 → min2 x dir ∈ V1 →
          2 * (ball N \ V1).card + rest'.length ≤ n →
          (∀ V', neighbors x ⊆ V' → V1 ⊆ V' → FrontInv N V' rest') →
          siteReachProb (ball N) q0 V1 (insert x (frontSites rest')) (ball N \ ball (N - 1)) ≤
            wType typ * frontLayerProb (ball N) V1 (markLayers x dir .W) rest' (ball N \ ball (N - 2)) +
            (1 - wType typ) * frontLayerProb (ball N) V1 (markLayers x dir .S) rest' (ball N \ ball (N - 2)) := by
        intro V1 rest' hVV1 hmin1V1 hmin2V1 hlen1 hinv1
        have hxV1 : x ∈ V1 := hVV1 hxV
        have h1w : 0 ≤ 1 - wType typ := by linarith [wType_le_one typ]
        -- Case split on whether `maj1 x dir ∈ V1` and `maj2 x dir ∈ V1`
        by_cases hm1 : maj1 x dir ∈ V1 <;> by_cases hm2 : maj2 x dir ∈ V1
        · -- Subcase 0: 0 fresh majority neighbors -> erase `x` immediately!
          have hnbr_empty : neighbors x ∩ (ball N \ V1) = ∅ := by
            ext z; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and]
            intro hz
            rw [neighbors_eq_dir x dir] at hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl <;> simp [hm1, hm2, hmin1V1, hmin2V1]
          have herase := siteReachProb_erase_of_nbr_empty (W := ball N) (V := V1)
            (F := frontSites rest') (T := ball N \ ball (N - 1)) hx_not_TS hnbr_empty
          have hx_nbr_V1 : neighbors x ⊆ V1 := by
            intro z hz; rw [neighbors_eq_dir x dir] at hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl <;> assumption
          have hih := ih V1 rest' hlen1 (hinv1 V1 hx_nbr_V1 Finset.Subset.rfl)
          have hW_ge := frontLayerProb_mono_L (W := ball N) (V := V1) (Finset.empty_subset (markLayers x dir .W)) rest' (ball N \ ball (N - 2))
          have hS_ge := frontLayerProb_mono_L (W := ball N) (V := V1) (Finset.empty_subset (markLayers x dir .S)) rest' (ball N \ ball (N - 2))
          have h1 := mul_le_mul_of_nonneg_left hW_ge (wType_nonneg typ)
          have h2 := mul_le_mul_of_nonneg_left hS_ge h1w
          linarith
        · -- Subcase 1a: only `y := maj2 x dir` is fresh!
          set y := maj2 x dir
          have hV2_card : (ball N \ insert y V1).card + 1 = (ball N \ V1).card :=
            card_sdiff_insert_lt hmaj2W hm2
          have hnbr_empty : neighbors x ∩ (ball N \ insert y V1) = ∅ := by
            ext z; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and]
            intro hz; rw [neighbors_eq_dir x dir] at hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl <;> simp [hm1, hmin1V1, hmin2V1, y]
          have hpeel := siteReachProb_peel_one_le (W := ball N) (V := V1)
            (F := insert x (frontSites rest')) (T := ball N \ ball (N - 1)) hmaj2W hm2
          have herase0 := siteReachProb_erase_of_nbr_empty (W := ball N) (V := insert y V1)
            (F := frontSites rest') (T := ball N \ ball (N - 1)) hx_not_TS hnbr_empty
          have herase1 : siteReachProb (ball N) q0 (insert y V1) (insert y (insert x (frontSites rest'))) (ball N \ ball (N - 1)) ≤
              siteReachProb (ball N) q0 (insert y V1) (frontSites ((y, dir, .F) :: rest')) (ball N \ ball (N - 1)) := by
            rw [Finset.insert_comm, ← frontSites_cons]
            exact siteReachProb_erase_of_nbr_empty hx_not_TS hnbr_empty
          have hx_nbr_y : neighbors x ⊆ insert y V1 := by
            intro z hz; rw [neighbors_eq_dir x dir] at hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl <;> simp [*, y]
          have hinv_rest' : FrontInv N (insert y V1) rest' :=
            hinv1 (insert y V1) hx_nbr_y (Finset.subset_insert y V1)
          have hinv_y : FrontInv N (insert y V1) ((y, dir, .F) :: rest') := by
            refine ⟨?_, ?_, ?_⟩
            · intro it hit; rcases List.mem_cons.mp hit with rfl | hit
              · exact ⟨Finset.mem_insert_self .., hmaj2W⟩
              · exact hinv_rest'.1 it hit
            · intro it hit; rcases List.mem_cons.mp hit with rfl | hit
              · refine ⟨x, Finset.mem_insert_of_mem hxV1, isParentOf_maj2 x dir, ?_⟩
                intro z hz; simp only [Finset.mem_inter] at hz
                rw [neighbors_eq_dir x dir] at hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz.1 with rfl | rfl | rfl | rfl <;> simp [hm1, hmin1V1, hmin2V1, y]
              · exact hinv_rest'.2.1 it hit
            · intro it hit hL; rcases List.mem_cons.mp hit with rfl | hit
              · simp at hL
              · exact hinv_rest'.2.2 it hit hL
          have hih0 := ih (insert y V1) rest' (by omega) hinv_rest'
          have hih1 := ih (insert y V1) ((y, dir, .F) :: rest') (by simp; omega) hinv_y
          have h1q : 0 ≤ 1 - q0 := by linarith [q0_le_one]
          have hsite_le : siteReachProb (ball N) q0 V1 (insert x (frontSites rest')) (ball N \ ball (N - 1)) ≤
              ∑ out : Mark0, (targetLaw .F out : ℝ) *
                frontLayerProb (ball N) (insert y V1) (markLayers y dir out) rest' (ball N \ ball (N - 2)) := by
            have htg := targetLaw_frontLayerProb (ball N) (insert y V1) ∅ y dir .F rest' (ball N \ ball (N - 2))
            simp only [Finset.empty_union] at htg
            rw [htg]
            have ha := mul_le_mul_of_nonneg_left (herase0.trans hih0) h1q
            have hb := mul_le_mul_of_nonneg_left (herase1.trans hih1) q0_nonneg
            linarith
          -- Apply `single_dom_of_mem` with `(1 - w0Q, .F)` or `(1 - v0Q, .F)`
          have hdom_single :
              ∑ out : Mark0, (targetLaw .F out : ℝ) *
                  frontLayerProb (ball N) (insert y V1) (markLayers y dir out) rest' (ball N \ ball (N - 2)) ≤
                wType typ * (∑ r : Mark0, (muMinus r : ℝ) *
                  frontLayerProb (ball N) (insert y V1) (markLayers x dir .W ∪ markLayers y dir r) rest' (ball N \ ball (N - 2))) +
                (1 - wType typ) * (∑ r : Mark0, (muPlus r : ℝ) *
                  frontLayerProb (ball N) (insert y V1) (markLayers x dir .S ∪ markLayers y dir r) rest' (ball N \ ball (N - 2))) := by
            have hstep : ∀ (zQ : ℚ) (hzmem : (zQ, SlotType.F) ∈ ([(1, SlotType.F), (1 - w0Q, .F), (1 - v0Q, .F), (1, .L), (z0Q, .L)] : List (ℚ × SlotType)))
                (hz_eq : (zQ : ℝ) = 1 - wType typ),
                ∑ out : Mark0, (targetLaw .F out : ℝ) *
                    frontLayerProb (ball N) (insert y V1) (markLayers y dir out) rest' (ball N \ ball (N - 2)) ≤
                  wType typ * (∑ r : Mark0, (muMinus r : ℝ) *
                    frontLayerProb (ball N) (insert y V1) (markLayers x dir .W ∪ markLayers y dir r) rest' (ball N \ ball (N - 2))) +
                  (1 - wType typ) * (∑ r : Mark0, (muPlus r : ℝ) *
                    frontLayerProb (ball N) (insert y V1) (markLayers x dir .S ∪ markLayers y dir r) rest' (ball N \ ball (N - 2))) := by
              intro zQ hzmem hz_eq
              have hsd := single_dom_of_mem hzmem
                (fun out ↦ frontLayerProb (ball N) (insert y V1) (markLayers y dir out) rest' (ball N \ ball (N - 2)))
                (fun r ↦ frontLayerProb (ball N) (insert y V1) (markLayers y dir r) rest' (ball N \ ball (N - 2)))
                (fun r out hle ↦ frontLayerProb_mono_L (markLayers_mono hle) rest' _)
              have hsplit : ∑ r : Mark0, (muMix zQ r : ℝ) *
                    frontLayerProb (ball N) (insert y V1) (markLayers y dir r) rest' (ball N \ ball (N - 2)) =
                  wType typ * (∑ r : Mark0, (muMinus r : ℝ) *
                    frontLayerProb (ball N) (insert y V1) (markLayers y dir r) rest' (ball N \ ball (N - 2))) +
                  (1 - wType typ) * (∑ r : Mark0, (muPlus r : ℝ) *
                    frontLayerProb (ball N) (insert y V1) (markLayers y dir r) rest' (ball N \ ball (N - 2))) := by
                simp_rw [muMix]; push_cast; rw [hz_eq]
                simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
                congr 1 <;> (refine Finset.sum_congr rfl fun r _ ↦ by ring)
              rw [hsplit] at hsd
              have hleW : ∑ r : Mark0, (muMinus r : ℝ) * frontLayerProb (ball N) (insert y V1) (markLayers y dir r) rest' (ball N \ ball (N - 2)) ≤
                  ∑ r : Mark0, (muMinus r : ℝ) * frontLayerProb (ball N) (insert y V1) (markLayers x dir .W ∪ markLayers y dir r) rest' (ball N \ ball (N - 2)) :=
                Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
                  (frontLayerProb_mono_L Finset.subset_union_right rest' _) (by cases r <;> norm_num [muMinus, q0Q, p0Q])
              have hleS : ∑ r : Mark0, (muPlus r : ℝ) * frontLayerProb (ball N) (insert y V1) (markLayers y dir r) rest' (ball N \ ball (N - 2)) ≤
                  ∑ r : Mark0, (muPlus r : ℝ) * frontLayerProb (ball N) (insert y V1) (markLayers x dir .S ∪ markLayers y dir r) rest' (ball N \ ball (N - 2)) :=
                Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
                  (frontLayerProb_mono_L Finset.subset_union_right rest' _) (by cases r <;> norm_num [muPlus, q0Q, p0Q])
              have ha := mul_le_mul_of_nonneg_left hleW (wType_nonneg typ)
              have hb := mul_le_mul_of_nonneg_left hleS h1w
              linarith
            cases typ
            · exact hstep (1 - w0Q) (by simp) (by simp [wType, w0])
            · exact hstep (1 - v0Q) (by simp) (by simp [wType, v0])
          have hpeelW : ∑ r : Mark0, (muMinus r : ℝ) *
                frontLayerProb (ball N) (insert y V1) (markLayers x dir .W ∪ markLayers y dir r) rest' (ball N \ ball (N - 2)) ≤
              frontLayerProb (ball N) V1 (markLayers x dir .W) rest' (ball N \ ball (N - 2)) :=
            frontLayerProb_peel_minus hmaj2W hm2 dir rest' _
              ⟨(x, weakLayer dir), by simp [markLayers], layerAdj_maj_weak (Or.inr rfl)⟩
          have hpeelS : ∑ r : Mark0, (muPlus r : ℝ) *
                frontLayerProb (ball N) (insert y V1) (markLayers x dir .S ∪ markLayers y dir r) rest' (ball N \ ball (N - 2)) ≤
              frontLayerProb (ball N) V1 (markLayers x dir .S) rest' (ball N \ ball (N - 2)) :=
            frontLayerProb_peel_plus hmaj2W hm2 dir rest' _
              (fun j ↦ ⟨(x, strongLayer dir), by simp [markLayers], layerAdj_maj_strong (Or.inr rfl) j⟩)
          have ha := mul_le_mul_of_nonneg_left hpeelW (wType_nonneg typ)
          have hb := mul_le_mul_of_nonneg_left hpeelS h1w
          linarith
        · -- Subcase 1b: only `y := maj1 x dir` is fresh!
          set y := maj1 x dir
          have hV2_card : (ball N \ insert y V1).card + 1 = (ball N \ V1).card :=
            card_sdiff_insert_lt hmaj1W hm1
          have hnbr_empty : neighbors x ∩ (ball N \ insert y V1) = ∅ := by
            ext z; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and]
            intro hz; rw [neighbors_eq_dir x dir] at hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl <;> simp [hm2, hmin1V1, hmin2V1, y]
          have hpeel := siteReachProb_peel_one_le (W := ball N) (V := V1)
            (F := insert x (frontSites rest')) (T := ball N \ ball (N - 1)) hmaj1W hm1
          have herase0 := siteReachProb_erase_of_nbr_empty (W := ball N) (V := insert y V1)
            (F := frontSites rest') (T := ball N \ ball (N - 1)) hx_not_TS hnbr_empty
          have herase1 : siteReachProb (ball N) q0 (insert y V1) (insert y (insert x (frontSites rest'))) (ball N \ ball (N - 1)) ≤
              siteReachProb (ball N) q0 (insert y V1) (frontSites ((y, dir, .F) :: rest')) (ball N \ ball (N - 1)) := by
            rw [Finset.insert_comm, ← frontSites_cons]
            exact siteReachProb_erase_of_nbr_empty hx_not_TS hnbr_empty
          have hx_nbr_y : neighbors x ⊆ insert y V1 := by
            intro z hz; rw [neighbors_eq_dir x dir] at hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl <;> simp [*, y]
          have hinv_rest' : FrontInv N (insert y V1) rest' :=
            hinv1 (insert y V1) hx_nbr_y (Finset.subset_insert y V1)
          have hinv_y : FrontInv N (insert y V1) ((y, dir, .F) :: rest') := by
            refine ⟨?_, ?_, ?_⟩
            · intro it hit; rcases List.mem_cons.mp hit with rfl | hit
              · exact ⟨Finset.mem_insert_self .., hmaj1W⟩
              · exact hinv_rest'.1 it hit
            · intro it hit; rcases List.mem_cons.mp hit with rfl | hit
              · refine ⟨x, Finset.mem_insert_of_mem hxV1, isParentOf_maj1 x dir, ?_⟩
                intro z hz; simp only [Finset.mem_inter] at hz
                rw [neighbors_eq_dir x dir] at hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz.1 with rfl | rfl | rfl | rfl <;> simp [hm2, hmin1V1, hmin2V1, y]
              · exact hinv_rest'.2.1 it hit
            · intro it hit hL; rcases List.mem_cons.mp hit with rfl | hit
              · simp at hL
              · exact hinv_rest'.2.2 it hit hL
          have hih0 := ih (insert y V1) rest' (by omega) hinv_rest'
          have hih1 := ih (insert y V1) ((y, dir, .F) :: rest') (by simp; omega) hinv_y
          have h1q : 0 ≤ 1 - q0 := by linarith [q0_le_one]
          have hsite_le : siteReachProb (ball N) q0 V1 (insert x (frontSites rest')) (ball N \ ball (N - 1)) ≤
              ∑ out : Mark0, (targetLaw .F out : ℝ) *
                frontLayerProb (ball N) (insert y V1) (markLayers y dir out) rest' (ball N \ ball (N - 2)) := by
            have htg := targetLaw_frontLayerProb (ball N) (insert y V1) ∅ y dir .F rest' (ball N \ ball (N - 2))
            simp only [Finset.empty_union] at htg
            rw [htg]
            have ha := mul_le_mul_of_nonneg_left (herase0.trans hih0) h1q
            have hb := mul_le_mul_of_nonneg_left (herase1.trans hih1) q0_nonneg
            linarith
          have hdom_single :
              ∑ out : Mark0, (targetLaw .F out : ℝ) *
                  frontLayerProb (ball N) (insert y V1) (markLayers y dir out) rest' (ball N \ ball (N - 2)) ≤
                wType typ * (∑ r : Mark0, (muMinus r : ℝ) *
                  frontLayerProb (ball N) (insert y V1) (markLayers x dir .W ∪ markLayers y dir r) rest' (ball N \ ball (N - 2))) +
                (1 - wType typ) * (∑ r : Mark0, (muPlus r : ℝ) *
                  frontLayerProb (ball N) (insert y V1) (markLayers x dir .S ∪ markLayers y dir r) rest' (ball N \ ball (N - 2))) := by
            have hstep : ∀ (zQ : ℚ) (hzmem : (zQ, SlotType.F) ∈ ([(1, SlotType.F), (1 - w0Q, .F), (1 - v0Q, .F), (1, .L), (z0Q, .L)] : List (ℚ × SlotType)))
                (hz_eq : (zQ : ℝ) = 1 - wType typ),
                ∑ out : Mark0, (targetLaw .F out : ℝ) *
                    frontLayerProb (ball N) (insert y V1) (markLayers y dir out) rest' (ball N \ ball (N - 2)) ≤
                  wType typ * (∑ r : Mark0, (muMinus r : ℝ) *
                    frontLayerProb (ball N) (insert y V1) (markLayers x dir .W ∪ markLayers y dir r) rest' (ball N \ ball (N - 2))) +
                  (1 - wType typ) * (∑ r : Mark0, (muPlus r : ℝ) *
                    frontLayerProb (ball N) (insert y V1) (markLayers x dir .S ∪ markLayers y dir r) rest' (ball N \ ball (N - 2))) := by
              intro zQ hzmem hz_eq
              have hsd := single_dom_of_mem hzmem
                (fun out ↦ frontLayerProb (ball N) (insert y V1) (markLayers y dir out) rest' (ball N \ ball (N - 2)))
                (fun r ↦ frontLayerProb (ball N) (insert y V1) (markLayers y dir r) rest' (ball N \ ball (N - 2)))
                (fun r out hle ↦ frontLayerProb_mono_L (markLayers_mono hle) rest' _)
              have hsplit : ∑ r : Mark0, (muMix zQ r : ℝ) *
                    frontLayerProb (ball N) (insert y V1) (markLayers y dir r) rest' (ball N \ ball (N - 2)) =
                  wType typ * (∑ r : Mark0, (muMinus r : ℝ) *
                    frontLayerProb (ball N) (insert y V1) (markLayers y dir r) rest' (ball N \ ball (N - 2))) +
                  (1 - wType typ) * (∑ r : Mark0, (muPlus r : ℝ) *
                    frontLayerProb (ball N) (insert y V1) (markLayers y dir r) rest' (ball N \ ball (N - 2))) := by
                simp_rw [muMix]; push_cast; rw [hz_eq]
                simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
                congr 1 <;> (refine Finset.sum_congr rfl fun r _ ↦ by ring)
              rw [hsplit] at hsd
              have hleW : ∑ r : Mark0, (muMinus r : ℝ) * frontLayerProb (ball N) (insert y V1) (markLayers y dir r) rest' (ball N \ ball (N - 2)) ≤
                  ∑ r : Mark0, (muMinus r : ℝ) * frontLayerProb (ball N) (insert y V1) (markLayers x dir .W ∪ markLayers y dir r) rest' (ball N \ ball (N - 2)) :=
                Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
                  (frontLayerProb_mono_L Finset.subset_union_right rest' _) (by cases r <;> norm_num [muMinus, q0Q, p0Q])
              have hleS : ∑ r : Mark0, (muPlus r : ℝ) * frontLayerProb (ball N) (insert y V1) (markLayers y dir r) rest' (ball N \ ball (N - 2)) ≤
                  ∑ r : Mark0, (muPlus r : ℝ) * frontLayerProb (ball N) (insert y V1) (markLayers x dir .S ∪ markLayers y dir r) rest' (ball N \ ball (N - 2)) :=
                Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
                  (frontLayerProb_mono_L Finset.subset_union_right rest' _) (by cases r <;> norm_num [muPlus, q0Q, p0Q])
              have ha := mul_le_mul_of_nonneg_left hleW (wType_nonneg typ)
              have hb := mul_le_mul_of_nonneg_left hleS h1w
              linarith
            cases typ
            · exact hstep (1 - w0Q) (by simp) (by simp [wType, w0])
            · exact hstep (1 - v0Q) (by simp) (by simp [wType, v0])
          have hpeelW : ∑ r : Mark0, (muMinus r : ℝ) *
                frontLayerProb (ball N) (insert y V1) (markLayers x dir .W ∪ markLayers y dir r) rest' (ball N \ ball (N - 2)) ≤
              frontLayerProb (ball N) V1 (markLayers x dir .W) rest' (ball N \ ball (N - 2)) :=
            frontLayerProb_peel_minus hmaj1W hm1 dir rest' _
              ⟨(x, weakLayer dir), by simp [markLayers], layerAdj_maj_weak (Or.inl rfl)⟩
          have hpeelS : ∑ r : Mark0, (muPlus r : ℝ) *
                frontLayerProb (ball N) (insert y V1) (markLayers x dir .S ∪ markLayers y dir r) rest' (ball N \ ball (N - 2)) ≤
              frontLayerProb (ball N) V1 (markLayers x dir .S) rest' (ball N \ ball (N - 2)) :=
            frontLayerProb_peel_plus hmaj1W hm1 dir rest' _
              (fun j ↦ ⟨(x, strongLayer dir), by simp [markLayers], layerAdj_maj_strong (Or.inl rfl) j⟩)
          have ha := mul_le_mul_of_nonneg_left hpeelW (wType_nonneg typ)
          have hb := mul_le_mul_of_nonneg_left hpeelS h1w
          linarith
        · -- Subcase 2: BOTH `y1 := maj1 x dir` and `y2 := maj2 x dir` are fresh!
          -- By `FrontInv`, `typ` MUST be `.F`!
          have htypF : typ = .F := by
            cases typ with
            | F => rfl
            | L =>
              exfalso
              rcases hinv.2.2 (x, dir, .L) (List.mem_cons_self ..) rfl with h1 | h2 | h3 | h4
              · exact hm1 (hVV1 h1)
              · exact hm2 (hVV1 h2)
              · exact h3 hmaj1W
              · exact h4 hmaj2W
          subst htypF
          simp only [wType]
          set y1 := maj1 x dir
          set y2 := maj2 x dir
          set v1 := maj1 y1 dir
          set m1 := min2 y1 dir
          set u  := maj2 y1 dir
          set m2 := min1 y2 dir
          set v2 := maj2 y2 dir
          obtain ⟨hu_y2, hmin1_y1, hmin2_y2, hm1_nbr, hm2_nbr, hnodup5⟩ := pair_geom x dir
          have hy1_ne_y2 : y1 ≠ y2 := maj1_ne_maj2 x dir
          have hy2_not_V1' : y2 ∉ insert y1 V1 := by simp [hm2, hy1_ne_y2.symm]
          set V2 := insert y2 (insert y1 V1)
          have hV2_card : (ball N \ V2).card + 2 = (ball N \ V1).card := by
            have h1 := card_sdiff_insert_lt hmaj1W hm1
            have h2 : (ball N \ V2).card + 1 = (ball N \ insert y1 V1).card :=
              card_sdiff_insert_lt hmaj2W hy2_not_V1'
            omega
          -- All 5 boundary sites are in `ball N`
          have hy1_nbr_W : neighbors y1 ⊆ ball N := hN2 ▸ neighbors_subset_ball_succ hmaj1_ball
          have hy2_nbr_W : neighbors y2 ⊆ ball N := hN2 ▸ neighbors_subset_ball_succ hmaj2_ball
          have hv1W : v1 ∈ ball N := hy1_nbr_W (by rw [neighbors_eq_dir y1 dir]; simp [v1])
          have hm1W : m1 ∈ ball N := hy1_nbr_W (by rw [neighbors_eq_dir y1 dir]; simp [m1])
          have huW  : u  ∈ ball N := hy1_nbr_W (by rw [neighbors_eq_dir y1 dir]; simp [u])
          have hm2W : m2 ∈ ball N := hy2_nbr_W (by rw [neighbors_eq_dir y2 dir]; simp [m2])
          have hv2W : v2 ∈ ball N := hy2_nbr_W (by rw [neighbors_eq_dir y2 dir]; simp [v2])
          have hy1_not_TS : y1 ∉ ball N \ ball (N - 1) := by simp [hmaj1_ball]
          have hy2_not_TS : y2 ∉ ball N \ ball (N - 1) := by simp [hmaj2_ball]
          have hx_nbr_V2 : neighbors x ⊆ V2 := by
            intro z hz; rw [neighbors_eq_dir x dir] at hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl <;>
              simp [V2, y1, y2, hmin1V1, hmin2V1]
          have hx_nbr_empty : neighbors x ∩ (ball N \ V2) = ∅ := by
            ext z; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and]
            intro hz; simp [hx_nbr_V2 hz]
          -- Define the 3 lists of boundary items
          set itemsL : List (Site × Bool × SlotType) := [(v1, dir, .F), (m1, !dir, .L), (u, dir, .F)]
          set itemsR : List (Site × Bool × SlotType) := [(u, dir, .F), (m2, !dir, .L), (v2, dir, .F)]
          set itemsB : List (Site × Bool × SlotType) := [(v1, dir, .F), (m1, !dir, .L), (u, dir, .F), (m2, !dir, .L), (v2, dir, .F)]
          set VL := V2 ∪ frontSites itemsL
          set VR := V2 ∪ frontSites itemsR
          set VB := V2 ∪ frontSites itemsB
          -- Step 1: peel `y1` and `y2` on site side and erase `x`
          have hpeel_y12 :
              siteReachProb (ball N) q0 V1 (insert x (frontSites rest')) (ball N \ ball (N - 1)) ≤
                p0 ^ 2 * siteReachProb (ball N) q0 V2 (frontSites rest') (ball N \ ball (N - 1)) +
                q0 * p0 * siteReachProb (ball N) q0 V2 (insert y1 (frontSites rest')) (ball N \ ball (N - 1)) +
                p0 * q0 * siteReachProb (ball N) q0 V2 (insert y2 (frontSites rest')) (ball N \ ball (N - 1)) +
                q0 ^ 2 * siteReachProb (ball N) q0 V2 (insert y1 (insert y2 (frontSites rest'))) (ball N \ ball (N - 1)) := by
            have hp1 := siteReachProb_peel_one_le (W := ball N) (V := V1)
              (F := insert x (frontSites rest')) (T := ball N \ ball (N - 1)) hmaj1W hm1
            have hp2a := siteReachProb_peel_one_le (W := ball N) (V := insert y1 V1)
              (F := insert x (frontSites rest')) (T := ball N \ ball (N - 1)) hmaj2W hy2_not_V1'
            have hp2b := siteReachProb_peel_one_le (W := ball N) (V := insert y1 V1)
              (F := insert y1 (insert x (frontSites rest'))) (T := ball N \ ball (N - 1)) hmaj2W hy2_not_V1'
            have he0 := siteReachProb_erase_of_nbr_empty (W := ball N) (V := V2)
              (F := frontSites rest') (T := ball N \ ball (N - 1)) hx_not_TS hx_nbr_empty
            have heR : siteReachProb (ball N) q0 V2 (insert y2 (insert x (frontSites rest'))) (ball N \ ball (N - 1)) ≤
                siteReachProb (ball N) q0 V2 (insert y2 (frontSites rest')) (ball N \ ball (N - 1)) := by
              rw [Finset.insert_comm]; exact siteReachProb_erase_of_nbr_empty hx_not_TS hx_nbr_empty
            have heL : siteReachProb (ball N) q0 V2 (insert y1 (insert x (frontSites rest'))) (ball N \ ball (N - 1)) ≤
                siteReachProb (ball N) q0 V2 (insert y1 (frontSites rest')) (ball N \ ball (N - 1)) := by
              rw [Finset.insert_comm]; exact siteReachProb_erase_of_nbr_empty hx_not_TS hx_nbr_empty
            have heB : siteReachProb (ball N) q0 V2 (insert y2 (insert y1 (insert x (frontSites rest')))) (ball N \ ball (N - 1)) ≤
                siteReachProb (ball N) q0 V2 (insert y1 (insert y2 (frontSites rest'))) (ball N \ ball (N - 1)) := by
              have hsw : insert y2 (insert y1 (insert x (frontSites rest'))) =
                  insert x (insert y1 (insert y2 (frontSites rest'))) := by
                ext z; simp only [Finset.mem_insert]; tauto
              rw [hsw]; exact siteReachProb_erase_of_nbr_empty hx_not_TS hx_nbr_empty
            have h1q : 1 - q0 = p0 := by linarith [qp_sum]
            rw [h1q] at hp1 hp2a hp2b
            have ha := mul_le_mul_of_nonneg_left hp2a p0_nonneg
            have hb := mul_le_mul_of_nonneg_left hp2b q0_nonneg
            have hc0 := mul_le_mul_of_nonneg_left he0 (sq_nonneg p0)
            have hcL := mul_le_mul_of_nonneg_left heL (mul_nonneg q0_nonneg p0_nonneg)
            have hcR := mul_le_mul_of_nonneg_left heR (mul_nonneg p0_nonneg q0_nonneg)
            have hcB := mul_le_mul_of_nonneg_left heB (sq_nonneg q0)
            nlinarith
          -- Step 2: bound each of the 4 site branches by `h0, targetLayerProb itemsL/R/B` via IH!
          have hinv_V2 : FrontInv N V2 rest' :=
            hinv1 V2 hx_nbr_V2 (fun z hz ↦ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz))
          have hB0 : siteReachProb (ball N) q0 V2 (frontSites rest') (ball N \ ball (N - 1)) ≤
              frontLayerProb (ball N) V2 ∅ rest' (ball N \ ball (N - 2)) :=
            ih V2 rest' (by omega) hinv_V2
          -- Helper for measure decrease on `V2 ∪ frontSites items` with `sub ++ rest'`
          have hlen_sub : ∀ (items sub : List (Site × Bool × SlotType)),
              (∀ it ∈ sub, it ∈ items ∧ it.1 ∉ V2) →
              (∀ it ∈ items, it.1 ∈ ball N) →
              (sub.map Prod.fst).Nodup →
              2 * (ball N \ (V2 ∪ frontSites items)).card + (sub ++ rest').length ≤ n := by
            intro items sub hsub hitemsW hsub_nodup
            have hcard_eq := card_sdiff_union_le (W := ball N) (V := V2) (S := frontSites items)
            have hsub_le : sub.length ≤ (frontSites items ∩ (ball N \ V2)).card := by
              have hlen_map : sub.length = (sub.map Prod.fst).toFinset.card := by
                rw [List.toFinset_card_of_nodup hsub_nodup, List.length_map]
              rw [hlen_map]
              refine Finset.card_le_card fun z hz ↦ ?_
              rw [List.mem_toFinset, List.mem_map] at hz
              obtain ⟨it, hit, rfl⟩ := hz
              have ⟨hit_in, hit_fresh⟩ := hsub it hit
              exact Finset.mem_inter.mpr ⟨mem_frontSites.mpr ⟨it.2.1, it.2.2, hit_in⟩,
                Finset.mem_sdiff.mpr ⟨hitemsW it hit_in, hit_fresh⟩⟩
            rw [List.length_append]
            omega
          have hnodupL : (itemsL.map Prod.fst).Nodup := by
            simp only [itemsL, List.map_cons, List.map_nil]
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnodup5 ⊢
            tauto
          have hnodupR : (itemsR.map Prod.fst).Nodup := by
            simp only [itemsR, List.map_cons, List.map_nil]
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnodup5 ⊢
            tauto
          have hnodupB : (itemsB.map Prod.fst).Nodup := by
            simpa [itemsB] using hnodup5
          have hy1_nbr_VL : neighbors y1 ⊆ VL := by
            intro z hz; rw [neighbors_eq_dir y1 dir] at hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · exact Finset.mem_union_right _ (by simp [itemsL, frontSites, v1])
            · exact Finset.mem_union_right _ (by simp [itemsL, frontSites, u])
            · exact Finset.mem_union_left _ (by rw [hmin1_y1]; simp [V2, hxV1])
            · exact Finset.mem_union_right _ (by simp [itemsL, frontSites, m1])
          have hy2_nbr_VR : neighbors y2 ⊆ VR := by
            intro z hz; rw [neighbors_eq_dir y2 dir] at hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · exact Finset.mem_union_right _ (by rw [← hu_y2]; simp [itemsR, frontSites, u, y1])
            · exact Finset.mem_union_right _ (by simp [itemsR, frontSites, v2])
            · exact Finset.mem_union_right _ (by simp [itemsR, frontSites, m2])
            · exact Finset.mem_union_left _ (by rw [hmin2_y2]; simp [V2, hxV1])
          have hVL_sub_VB : VL ⊆ VB := Finset.union_subset_union_right (by
            intro z hz; simp only [itemsL, itemsB, frontSites, List.map_cons, List.map_nil,
              List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at hz ⊢
            tauto)
          have hVR_sub_VB : VR ⊆ VB := Finset.union_subset_union_right (by
            intro z hz; simp only [itemsR, itemsB, frontSites, List.map_cons, List.map_nil,
              List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false] at hz ⊢
            tauto)
          have hy1_nbr_VB : neighbors y1 ⊆ VB := hy1_nbr_VL.trans hVL_sub_VB
          have hy2_nbr_VB : neighbors y2 ⊆ VB := hy2_nbr_VR.trans hVR_sub_VB
          -- Bound branch L
          have hBL : siteReachProb (ball N) q0 V2 (insert y1 (frontSites rest')) (ball N \ ball (N - 1)) ≤
              targetLayerProb (ball N) V2 VL ∅ rest' (ball N \ ball (N - 2)) itemsL := by
            refine site_vs_targetLaw_list (V0 := V2) (V := V2) (F := insert y1 (frontSites rest')) itemsL
              (fun _ _ ↦ Iff.rfl) hnodupL
              (by intro it hit; simp only [itemsL, List.mem_cons, List.not_mem_nil, or_false] at hit
                  rcases hit with rfl | rfl | rfl <;> assumption) ?_
            intro sub hsub hsub_nd
            have hnbr_y1_empty : neighbors y1 ∩ (ball N \ VL) = ∅ := by
              ext z; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and]
              intro hz; simp [hy1_nbr_VL hz]
            have hF_eq : insert y1 (frontSites rest') ∪ frontSites sub = insert y1 (frontSites (sub ++ rest')) := by
              rw [frontSites_append, Finset.insert_union, Finset.union_comm (frontSites rest')]
            rw [hF_eq]
            refine (siteReachProb_erase_of_nbr_empty hy1_not_TS hnbr_y1_empty).trans ?_
            refine ih VL (sub ++ rest') (hlen_sub itemsL sub hsub
              (by intro it hit; simp only [itemsL, List.mem_cons, List.not_mem_nil, or_false] at hit
                  rcases hit with rfl | rfl | rfl <;> assumption) hsub_nd) ?_
            have hinvR := frontInv_mono_V (Finset.subset_union_left (s₂ := frontSites itemsL)) hinv_V2
            refine ⟨fun it hit ↦ ?_, fun it hit ↦ ?_, fun it hit hL ↦ ?_⟩
            · rcases List.mem_append.mp hit with h | h
              · have hm := (hsub it h).1
                simp only [itemsL, List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl | rfl <;>
                  exact ⟨Finset.mem_union_right _ (by simp [itemsL, frontSites]), by assumption⟩
              · exact hinvR.1 it h
            · rcases List.mem_append.mp hit with h | h
              · have hm := (hsub it h).1
                simp only [itemsL, List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl | rfl
                · exact ⟨y1, Finset.mem_union_left _ (by simp [V2]), isParentOf_maj1 y1 dir, Finset.inter_subset_left.trans hy1_nbr_VL⟩
                · exact ⟨y1, Finset.mem_union_left _ (by simp [V2]), isParentOf_min2 y1 dir, Finset.inter_subset_left.trans hy1_nbr_VL⟩
                · exact ⟨y1, Finset.mem_union_left _ (by simp [V2]), isParentOf_maj2 y1 dir, Finset.inter_subset_left.trans hy1_nbr_VL⟩
              · exact hinvR.2.1 it h
            · rcases List.mem_append.mp hit with h | h
              · have hm := (hsub it h).1
                simp only [itemsL, List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl | rfl
                · simp at hL
                · exact Or.inl (Finset.mem_union_left _ (hx_nbr_V2 hm1_nbr))
                · simp at hL
              · exact hinvR.2.2 it h hL
          -- Bound branch R
          have hBR : siteReachProb (ball N) q0 V2 (insert y2 (frontSites rest')) (ball N \ ball (N - 1)) ≤
              targetLayerProb (ball N) V2 VR ∅ rest' (ball N \ ball (N - 2)) itemsR := by
            refine site_vs_targetLaw_list (V0 := V2) (V := V2) (F := insert y2 (frontSites rest')) itemsR
              (fun _ _ ↦ Iff.rfl) hnodupR
              (by intro it hit; simp only [itemsR, List.mem_cons, List.not_mem_nil, or_false] at hit
                  rcases hit with rfl | rfl | rfl <;> assumption) ?_
            intro sub hsub hsub_nd
            have hnbr_y2_empty : neighbors y2 ∩ (ball N \ VR) = ∅ := by
              ext z; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and]
              intro hz; simp [hy2_nbr_VR hz]
            have hF_eq : insert y2 (frontSites rest') ∪ frontSites sub = insert y2 (frontSites (sub ++ rest')) := by
              rw [frontSites_append, Finset.insert_union, Finset.union_comm (frontSites rest')]
            rw [hF_eq]
            refine (siteReachProb_erase_of_nbr_empty hy2_not_TS hnbr_y2_empty).trans ?_
            refine ih VR (sub ++ rest') (hlen_sub itemsR sub hsub
              (by intro it hit; simp only [itemsR, List.mem_cons, List.not_mem_nil, or_false] at hit
                  rcases hit with rfl | rfl | rfl <;> assumption) hsub_nd) ?_
            have hinvR := frontInv_mono_V (Finset.subset_union_left (s₂ := frontSites itemsR)) hinv_V2
            refine ⟨fun it hit ↦ ?_, fun it hit ↦ ?_, fun it hit hL ↦ ?_⟩
            · rcases List.mem_append.mp hit with h | h
              · have hm := (hsub it h).1
                simp only [itemsR, List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl | rfl <;>
                  exact ⟨Finset.mem_union_right _ (by simp [itemsR, frontSites]), by assumption⟩
              · exact hinvR.1 it h
            · rcases List.mem_append.mp hit with h | h
              · have hm := (hsub it h).1
                simp only [itemsR, List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl | rfl
                · exact ⟨y2, Finset.mem_union_left _ (by simp [V2]), (by dsimp; rw [show u = maj1 y2 dir from hu_y2]; exact isParentOf_maj1 y2 dir), Finset.inter_subset_left.trans hy2_nbr_VR⟩
                · exact ⟨y2, Finset.mem_union_left _ (by simp [V2]), isParentOf_min1 y2 dir, Finset.inter_subset_left.trans hy2_nbr_VR⟩
                · exact ⟨y2, Finset.mem_union_left _ (by simp [V2]), isParentOf_maj2 y2 dir, Finset.inter_subset_left.trans hy2_nbr_VR⟩
              · exact hinvR.2.1 it h
            · rcases List.mem_append.mp hit with h | h
              · have hm := (hsub it h).1
                simp only [itemsR, List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl | rfl
                · simp at hL
                · exact Or.inr (Or.inl (Finset.mem_union_left _ (hx_nbr_V2 hm2_nbr)))
                · simp at hL
              · exact hinvR.2.2 it h hL
          -- Bound branch B
          have hBB : siteReachProb (ball N) q0 V2 (insert y1 (insert y2 (frontSites rest'))) (ball N \ ball (N - 1)) ≤
              targetLayerProb (ball N) V2 VB ∅ rest' (ball N \ ball (N - 2)) itemsB := by
            refine site_vs_targetLaw_list (V0 := V2) (V := V2) (F := insert y1 (insert y2 (frontSites rest'))) itemsB
              (fun _ _ ↦ Iff.rfl) hnodupB
              (by intro it hit; simp only [itemsB, List.mem_cons, List.not_mem_nil, or_false] at hit
                  rcases hit with rfl | rfl | rfl | rfl | rfl <;> assumption) ?_
            intro sub hsub hsub_nd
            have hnbr_y1_empty : neighbors y1 ∩ (ball N \ VB) = ∅ := by
              ext z; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and]
              intro hz; simp [hy1_nbr_VB hz]
            have hnbr_y2_empty : neighbors y2 ∩ (ball N \ VB) = ∅ := by
              ext z; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and]
              intro hz; simp [hy2_nbr_VB hz]
            have hF_eq : insert y1 (insert y2 (frontSites rest')) ∪ frontSites sub =
                insert y1 (insert y2 (frontSites (sub ++ rest'))) := by
              rw [frontSites_append, Finset.insert_union, Finset.insert_union, Finset.union_comm (frontSites rest')]
            rw [hF_eq]
            refine (siteReachProb_erase_of_nbr_empty hy1_not_TS hnbr_y1_empty).trans ?_
            refine (siteReachProb_erase_of_nbr_empty hy2_not_TS hnbr_y2_empty).trans ?_
            refine ih VB (sub ++ rest') (hlen_sub itemsB sub hsub
              (by intro it hit; simp only [itemsB, List.mem_cons, List.not_mem_nil, or_false] at hit
                  rcases hit with rfl | rfl | rfl | rfl | rfl <;> assumption) hsub_nd) ?_
            have hinvR := frontInv_mono_V (Finset.subset_union_left (s₂ := frontSites itemsB)) hinv_V2
            refine ⟨fun it hit ↦ ?_, fun it hit ↦ ?_, fun it hit hL ↦ ?_⟩
            · rcases List.mem_append.mp hit with h | h
              · have hm := (hsub it h).1
                simp only [itemsB, List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl | rfl | rfl | rfl <;>
                  exact ⟨Finset.mem_union_right _ (by simp [itemsB, frontSites]), by assumption⟩
              · exact hinvR.1 it h
            · rcases List.mem_append.mp hit with h | h
              · have hm := (hsub it h).1
                simp only [itemsB, List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl | rfl | rfl | rfl
                · exact ⟨y1, Finset.mem_union_left _ (by simp [V2]), isParentOf_maj1 y1 dir, Finset.inter_subset_left.trans hy1_nbr_VB⟩
                · exact ⟨y1, Finset.mem_union_left _ (by simp [V2]), isParentOf_min2 y1 dir, Finset.inter_subset_left.trans hy1_nbr_VB⟩
                · exact ⟨y1, Finset.mem_union_left _ (by simp [V2]), isParentOf_maj2 y1 dir, Finset.inter_subset_left.trans hy1_nbr_VB⟩
                · exact ⟨y2, Finset.mem_union_left _ (by simp [V2]), isParentOf_min1 y2 dir, Finset.inter_subset_left.trans hy2_nbr_VB⟩
                · exact ⟨y2, Finset.mem_union_left _ (by simp [V2]), isParentOf_maj2 y2 dir, Finset.inter_subset_left.trans hy2_nbr_VB⟩
              · exact hinvR.2.1 it h
            · rcases List.mem_append.mp hit with h | h
              · have hm := (hsub it h).1
                simp only [itemsB, List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with rfl | rfl | rfl | rfl | rfl
                · simp at hL
                · exact Or.inl (Finset.mem_union_left _ (hx_nbr_V2 hm1_nbr))
                · simp at hL
                · exact Or.inr (Or.inl (Finset.mem_union_left _ (hx_nbr_V2 hm2_nbr)))
                · simp at hL
              · exact hinvR.2.2 it h hL
          -- Step 3: apply `twoStepLower_dom_real`!
          let h0 : ℝ := frontLayerProb (ball N) V2 ∅ rest' (ball N \ ball (N - 2))
          let hL : Mark0 → Mark0 → Mark0 → ℝ := fun mv1 mm1 mu =>
            frontLayerProb (ball N) VL (optMarkLayers V2 v1 dir mv1 ∪ optMarkLayers V2 m1 (!dir) mm1 ∪ optMarkLayers V2 u dir mu) rest' (ball N \ ball (N - 2))
          let hR : Mark0 → Mark0 → Mark0 → ℝ := fun mu mm2 mv2 =>
            frontLayerProb (ball N) VR (optMarkLayers V2 u dir mu ∪ optMarkLayers V2 m2 (!dir) mm2 ∪ optMarkLayers V2 v2 dir mv2) rest' (ball N \ ball (N - 2))
          let hB : Mark0 → Mark0 → Mark0 → Mark0 → Mark0 → ℝ := fun mv1 mm1 mu mm2 mv2 =>
            frontLayerProb (ball N) VB
              (optMarkLayers V2 v1 dir mv1 ∪ optMarkLayers V2 m1 (!dir) mm1 ∪ optMarkLayers V2 u dir mu ∪
               optMarkLayers V2 m2 (!dir) mm2 ∪ optMarkLayers V2 v2 dir mv2) rest' (ball N \ ball (N - 2))
          let G : Mark0 → Mark0 → ℝ := fun my1 my2 =>
            frontLayerProb (ball N) V2 (markLayers y1 dir my1 ∪ markLayers y2 dir my2) rest' (ball N \ ball (N - 2))
          -- Verify `hGL`, `hGR`, `hGB` by peeling the 3 or 5 boundary columns sequentially!
          have hVL_eq : VL = insert u (insert m1 (insert v1 V2)) := by
            ext z; simp [VL, itemsL, frontSites, Finset.mem_insert]; tauto
          have hVR_eq : VR = insert v2 (insert m2 (insert u V2)) := by
            ext z; simp [VR, itemsR, frontSites, Finset.mem_insert]; tauto
          have hVB_eq : VB = insert v2 (insert m2 (insert u (insert m1 (insert v1 V2)))) := by
            ext z; simp [VB, itemsB, frontSites, Finset.mem_insert]; tauto
          have hnd_v1_m1 : v1 ≠ m1 := by cases dir <;> simp [v1, m1, y1, maj1, min2, Prod.ext_iff]
          have hnd_v1_u  : v1 ≠ u  := by cases dir <;> simp [v1, u, y1, maj1, maj2, Prod.ext_iff]
          have hnd_v1_m2 : v1 ≠ m2 := by
            cases dir with
            | false => simp [v1, m2, y1, y2, maj1, maj2, min1, Prod.ext_iff]; omega
            | true => simp [v1, m2, y1, y2, maj1, maj2, min1, Prod.ext_iff]
          have hnd_v1_v2 : v1 ≠ v2 := by cases dir <;> simp [v1, v2, y1, y2, maj1, maj2, Prod.ext_iff] <;> omega
          have hnd_m1_u  : m1 ≠ u  := by cases dir <;> simp [m1, u, y1, maj2, min2, Prod.ext_iff] <;> omega
          have hnd_m1_m2 : m1 ≠ m2 := by cases dir <;> simp [m1, m2, y1, y2, maj1, maj2, min1, min2, Prod.ext_iff] <;> omega
          have hnd_m1_v2 : m1 ≠ v2 := by cases dir <;> simp [m1, v2, y1, y2, maj1, maj2, min2, Prod.ext_iff]
          have hnd_u_m2  : u  ≠ m2 := by cases dir <;> simp [u, m2, y1, y2, maj1, maj2, min1, Prod.ext_iff] <;> omega
          have hnd_u_v2  : u  ≠ v2 := by cases dir <;> simp [u, v2, y1, y2, maj1, maj2, Prod.ext_iff]
          have hnd_m2_v2 : m2 ≠ v2 := by cases dir <;> simp [m2, v2, y2, maj2, min1, Prod.ext_iff]
          have hopt_ins : ∀ (V' : Finset Site) (a b : Site) (d : Bool) (m : Mark0),
              a ≠ b → optMarkLayers (insert a V') b d m = optMarkLayers V' b d m := by
            intro V' a b d m hab; simp [optMarkLayers, hab.symm]
          let G_S00 : ℝ :=
            frontLayerProb (ball N) V2 (markLayers x dir .S) rest' (ball N \ ball (N - 2))
          have hG_S00_0 : h0 ≤ G_S00 :=
            frontLayerProb_mono_L (Finset.empty_subset _) _ _
          have hG_S00_L : ∑ mu : Mark0, (muMinus mu : ℝ) * hL .zero .zero mu ≤ G_S00 := by
            calc ∑ mu : Mark0, (muMinus mu : ℝ) * hL .zero .zero mu
                ≤ ∑ mu : Mark0, (muMinus mu : ℝ) *
                    frontLayerProb (ball N) (insert u V2)
                      (markLayers x dir .S ∪ optMarkLayers V2 u dir mu) rest' (ball N \ ball (N - 2)) := by
                  refine Finset.sum_le_sum fun mu _ ↦ mul_le_mul_of_nonneg_left ?_ (by cases mu <;> norm_num [muMinus, q0Q, p0Q])
                  simp only [hL, optMarkLayers_zero, Finset.empty_union, hVL_eq]
                  exact (frontLayerProb_anti_V (by intro z hz; simp only [Finset.mem_insert] at hz ⊢; tauto) _ _ _).trans
                    (frontLayerProb_mono_L Finset.subset_union_right _ _)
              _ ≤ G_S00 :=
                  frontLayerProb_peel_opt_minus huW dir rest' (ball N \ ball (N - 2))
                    ⟨(x, strongLayer dir), by simp [markLayers], layerAdj_diag_strong x dir⟩
          have hG_S00_R : ∑ mu : Mark0, (muMinus mu : ℝ) * hR mu .zero .zero ≤ G_S00 := by
            calc ∑ mu : Mark0, (muMinus mu : ℝ) * hR mu .zero .zero
                ≤ ∑ mu : Mark0, (muMinus mu : ℝ) *
                    frontLayerProb (ball N) (insert u V2)
                      (markLayers x dir .S ∪ optMarkLayers V2 u dir mu) rest' (ball N \ ball (N - 2)) := by
                  refine Finset.sum_le_sum fun mu _ ↦ mul_le_mul_of_nonneg_left ?_ (by cases mu <;> norm_num [muMinus, q0Q, p0Q])
                  simp only [hR, optMarkLayers_zero, Finset.union_empty, hVR_eq]
                  exact (frontLayerProb_anti_V (by intro z hz; simp only [Finset.mem_insert] at hz ⊢; tauto) _ _ _).trans
                    (frontLayerProb_mono_L Finset.subset_union_right _ _)
              _ ≤ G_S00 :=
                  frontLayerProb_peel_opt_minus huW dir rest' (ball N \ ball (N - 2))
                    ⟨(x, strongLayer dir), by simp [markLayers], layerAdj_diag_strong x dir⟩
          have h2step := twoStepLower_dom_real h0 hL hR hB G G_S00 hG_S00_0 hG_S00_L hG_S00_R
            (fun _ _ _ _ _ _ h1 h2 h3 ↦ frontLayerProb_mono_L
              (Finset.union_subset_union (Finset.union_subset_union (optMarkLayers_mono h1) (optMarkLayers_mono h2)) (optMarkLayers_mono h3)) _ _)
            (fun _ _ _ _ _ _ h1 h2 h3 ↦ frontLayerProb_mono_L
              (Finset.union_subset_union (Finset.union_subset_union (optMarkLayers_mono h1) (optMarkLayers_mono h2)) (optMarkLayers_mono h3)) _ _)
            (fun _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 ↦ frontLayerProb_mono_L
              (Finset.union_subset_union (Finset.union_subset_union (Finset.union_subset_union (Finset.union_subset_union
                (optMarkLayers_mono h1) (optMarkLayers_mono h2)) (optMarkLayers_mono h3)) (optMarkLayers_mono h4)) (optMarkLayers_mono h5)) _ _)
            (by simp only [h0, hL, optMarkLayers_zero, Finset.union_empty]; exact frontLayerProb_anti_V Finset.subset_union_left _ _ _)
            (by simp only [h0, hR, optMarkLayers_zero, Finset.union_empty]; exact frontLayerProb_anti_V Finset.subset_union_left _ _ _)
            (by simp only [h0, hB, optMarkLayers_zero, Finset.union_empty]; exact frontLayerProb_anti_V Finset.subset_union_left _ _ _)
            (fun _ _ _ ↦ by simp only [hL, hB, optMarkLayers_zero, Finset.union_empty]; exact frontLayerProb_anti_V hVL_sub_VB _ _ _)
            (fun _ _ _ ↦ by simp only [hR, hB, optMarkLayers_zero, Finset.empty_union]; exact frontLayerProb_anti_V hVR_sub_VB _ _ _)
            (by simp [h0, G, markLayers])
            (fun my1 my2 hsp ↦ by
              have hmy1 : my1 ≠ .zero := by intro hz; subst hz; cases my2 <;> simp [splitLN, Mark0.toNat] at hsp
              have hLsub : ∀ (mv1 mm1 mu : Mark0),
                  hL mv1 mm1 mu ≤ frontLayerProb (ball N) (insert u (insert m1 (insert v1 V2)))
                    ((markLayers y1 dir my1 ∪ markLayers y2 dir my2) ∪ optMarkLayers V2 v1 dir mv1 ∪
                      optMarkLayers (insert v1 V2) m1 (!dir) mm1 ∪ optMarkLayers (insert m1 (insert v1 V2)) u dir mu) rest' (ball N \ ball (N - 2)) := by
                intro mv1 mm1 mu
                rw [hopt_ins _ _ _ _ _ hnd_v1_m1, hopt_ins _ _ _ _ _ hnd_m1_u, hopt_ins _ _ _ _ _ hnd_v1_u]
                simp only [hL, ← hVL_eq]
                refine frontLayerProb_mono_L ?_ _ _
                intro a ha; simp only [Finset.mem_union] at ha ⊢
                rcases ha with (ha | ha) | ha <;> simp [ha]
              calc ∑ mv1, ∑ mm1, ∑ mu, muMaj my1 mv1 * muMin my1 mm1 * muMaj my1 mu * hL mv1 mm1 mu
                  ≤ ∑ mv1, ∑ mm1, muMaj my1 mv1 * muMin my1 mm1 *
                      (∑ mu, muMaj my1 mu * frontLayerProb (ball N) (insert u (insert m1 (insert v1 V2)))
                        (((markLayers y1 dir my1 ∪ markLayers y2 dir my2) ∪ optMarkLayers V2 v1 dir mv1 ∪
                          optMarkLayers (insert v1 V2) m1 (!dir) mm1) ∪ optMarkLayers (insert m1 (insert v1 V2)) u dir mu) rest' (ball N \ ball (N - 2))) := by
                    refine Finset.sum_le_sum fun mv1 _ ↦ Finset.sum_le_sum fun mm1 _ ↦ ?_
                    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun mu _ ↦ ?_
                    rw [← mul_assoc (muMaj my1 mv1 * muMin my1 mm1)]
                    exact mul_le_mul_of_nonneg_left (hLsub mv1 mm1 mu)
                      (mul_nonneg (mul_nonneg (muMaj_nonneg _ _) (muMin_nonneg _ _)) (muMaj_nonneg _ _))
                _ ≤ ∑ mv1, muMaj my1 mv1 *
                      (∑ mm1, muMin my1 mm1 * frontLayerProb (ball N) (insert m1 (insert v1 V2))
                        (((markLayers y1 dir my1 ∪ markLayers y2 dir my2) ∪ optMarkLayers V2 v1 dir mv1) ∪
                          optMarkLayers (insert v1 V2) m1 (!dir) mm1) rest' (ball N \ ball (N - 2))) := by
                    refine Finset.sum_le_sum fun mv1 _ ↦ ?_
                    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun mm1 _ ↦ ?_
                    rw [← mul_assoc]
                    refine mul_le_mul_of_nonneg_left
                      (frontLayerProb_peel_opt_maj hmy1 huW (Or.inr rfl) (by intro a ha; simp [ha]) rest' (ball N \ ball (N - 2)))
                      (mul_nonneg (muMaj_nonneg _ _) (muMin_nonneg _ _))
                _ ≤ ∑ mv1, muMaj my1 mv1 * frontLayerProb (ball N) (insert v1 V2)
                      ((markLayers y1 dir my1 ∪ markLayers y2 dir my2) ∪ optMarkLayers V2 v1 dir mv1) rest' (ball N \ ball (N - 2)) := by
                    refine Finset.sum_le_sum fun mv1 _ ↦ mul_le_mul_of_nonneg_left ?_ (muMaj_nonneg _ _)
                    exact frontLayerProb_peel_opt_min (V := insert v1 V2) hmy1 hm1W (Or.inr rfl)
                      (by intro a ha; simp [ha]) rest' (ball N \ ball (N - 2))
                _ ≤ G my1 my2 :=
                    frontLayerProb_peel_opt_maj (V := V2) hmy1 hv1W (Or.inl rfl)
                      Finset.subset_union_left rest' (ball N \ ball (N - 2)))
            (fun my1 my2 hsp ↦ by
              have hmy2 : my2 ≠ .zero := by intro hz; subst hz; cases my1 <;> simp [splitRN, Mark0.toNat] at hsp
              have hRsub : ∀ (mu mm2 mv2 : Mark0),
                  hR mu mm2 mv2 ≤ frontLayerProb (ball N) (insert v2 (insert m2 (insert u V2)))
                    ((markLayers y1 dir my1 ∪ markLayers y2 dir my2) ∪ optMarkLayers V2 u dir mu ∪
                      optMarkLayers (insert u V2) m2 (!dir) mm2 ∪ optMarkLayers (insert m2 (insert u V2)) v2 dir mv2) rest' (ball N \ ball (N - 2)) := by
                intro mu mm2 mv2
                rw [hopt_ins _ _ _ _ _ hnd_u_m2, hopt_ins _ _ _ _ _ hnd_m2_v2, hopt_ins _ _ _ _ _ hnd_u_v2]
                simp only [hR, ← hVR_eq]
                refine frontLayerProb_mono_L ?_ _ _
                intro a ha; simp only [Finset.mem_union] at ha ⊢
                rcases ha with (ha | ha) | ha <;> simp [ha]
              calc ∑ mu, ∑ mm2, ∑ mv2, muMaj my2 mu * muMin my2 mm2 * muMaj my2 mv2 * hR mu mm2 mv2
                  ≤ ∑ mu, ∑ mm2, muMaj my2 mu * muMin my2 mm2 *
                      (∑ mv2, muMaj my2 mv2 * frontLayerProb (ball N) (insert v2 (insert m2 (insert u V2)))
                        (((markLayers y1 dir my1 ∪ markLayers y2 dir my2) ∪ optMarkLayers V2 u dir mu ∪
                          optMarkLayers (insert u V2) m2 (!dir) mm2) ∪ optMarkLayers (insert m2 (insert u V2)) v2 dir mv2) rest' (ball N \ ball (N - 2))) := by
                    refine Finset.sum_le_sum fun mu _ ↦ Finset.sum_le_sum fun mm2 _ ↦ ?_
                    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun mv2 _ ↦ ?_
                    rw [← mul_assoc (muMaj my2 mu * muMin my2 mm2)]
                    exact mul_le_mul_of_nonneg_left (hRsub mu mm2 mv2)
                      (mul_nonneg (mul_nonneg (muMaj_nonneg _ _) (muMin_nonneg _ _)) (muMaj_nonneg _ _))
                _ ≤ ∑ mu, muMaj my2 mu *
                      (∑ mm2, muMin my2 mm2 * frontLayerProb (ball N) (insert m2 (insert u V2))
                        (((markLayers y1 dir my1 ∪ markLayers y2 dir my2) ∪ optMarkLayers V2 u dir mu) ∪
                          optMarkLayers (insert u V2) m2 (!dir) mm2) rest' (ball N \ ball (N - 2))) := by
                    refine Finset.sum_le_sum fun mu _ ↦ ?_
                    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun mm2 _ ↦ ?_
                    rw [← mul_assoc]
                    refine mul_le_mul_of_nonneg_left
                      (frontLayerProb_peel_opt_maj hmy2 hv2W (Or.inr rfl) (by intro a ha; simp [ha]) rest' (ball N \ ball (N - 2)))
                      (mul_nonneg (muMaj_nonneg _ _) (muMin_nonneg _ _))
                _ ≤ ∑ mu, muMaj my2 mu * frontLayerProb (ball N) (insert u V2)
                      ((markLayers y1 dir my1 ∪ markLayers y2 dir my2) ∪ optMarkLayers V2 u dir mu) rest' (ball N \ ball (N - 2)) := by
                    refine Finset.sum_le_sum fun mu _ ↦ mul_le_mul_of_nonneg_left ?_ (muMaj_nonneg _ _)
                    exact frontLayerProb_peel_opt_min (V := insert u V2) hmy2 hm2W (Or.inl rfl)
                      (by intro a ha; simp [ha]) rest' (ball N \ ball (N - 2))
                _ ≤ G my1 my2 :=
                    frontLayerProb_peel_opt_maj (V := V2) hmy2 huW (Or.inl hu_y2)
                      Finset.subset_union_right rest' (ball N \ ball (N - 2)))
            (fun my1 my2 hsp ↦ by
              have hmy12 : my1 ≠ .zero ∧ my2 ≠ .zero := by
                cases my1 <;> cases my2 <;> simp [splitBN, splitLN, splitRN, Mark0.toNat] at hsp ⊢
              obtain ⟨hmy1, hmy2⟩ := hmy12
              have hBsub : ∀ (mv1 mm1 mu mm2 mv2 : Mark0),
                  hB mv1 mm1 mu mm2 mv2 ≤ frontLayerProb (ball N) (insert v2 (insert m2 (insert u (insert m1 (insert v1 V2)))))
                    ((markLayers y1 dir my1 ∪ markLayers y2 dir my2) ∪ optMarkLayers V2 v1 dir mv1 ∪
                      optMarkLayers (insert v1 V2) m1 (!dir) mm1 ∪ optMarkLayers (insert m1 (insert v1 V2)) u dir mu ∪
                      optMarkLayers (insert u (insert m1 (insert v1 V2))) m2 (!dir) mm2 ∪
                      optMarkLayers (insert m2 (insert u (insert m1 (insert v1 V2)))) v2 dir mv2) rest' (ball N \ ball (N - 2)) := by
                intro mv1 mm1 mu mm2 mv2
                rw [hopt_ins _ _ _ _ _ hnd_v1_m1, hopt_ins _ _ _ _ _ hnd_m1_u, hopt_ins _ _ _ _ _ hnd_v1_u,
                  hopt_ins _ _ _ _ _ hnd_u_m2, hopt_ins _ _ _ _ _ hnd_m1_m2, hopt_ins _ _ _ _ _ hnd_v1_m2,
                  hopt_ins _ _ _ _ _ hnd_m2_v2, hopt_ins _ _ _ _ _ hnd_u_v2, hopt_ins _ _ _ _ _ hnd_m1_v2,
                  hopt_ins _ _ _ _ _ hnd_v1_v2]
                simp only [hB, ← hVB_eq]
                refine frontLayerProb_mono_L ?_ _ _
                intro a ha; simp only [Finset.mem_union] at ha ⊢
                rcases ha with (((ha | ha) | ha) | ha) | ha <;> simp [ha]
              calc ∑ mv1, ∑ mm1, ∑ mu, ∑ mm2, ∑ mv2,
                    muMaj my1 mv1 * muMin my1 mm1 * muU my1 my2 mu * muMin my2 mm2 * muMaj my2 mv2 * hB mv1 mm1 mu mm2 mv2
                  ≤ ∑ mv1, ∑ mm1, ∑ mu, ∑ mm2, muMaj my1 mv1 * muMin my1 mm1 * muU my1 my2 mu * muMin my2 mm2 *
                      (∑ mv2, muMaj my2 mv2 * frontLayerProb (ball N) (insert v2 (insert m2 (insert u (insert m1 (insert v1 V2)))))
                        (((markLayers y1 dir my1 ∪ markLayers y2 dir my2) ∪ optMarkLayers V2 v1 dir mv1 ∪
                          optMarkLayers (insert v1 V2) m1 (!dir) mm1 ∪ optMarkLayers (insert m1 (insert v1 V2)) u dir mu ∪
                          optMarkLayers (insert u (insert m1 (insert v1 V2))) m2 (!dir) mm2) ∪
                          optMarkLayers (insert m2 (insert u (insert m1 (insert v1 V2)))) v2 dir mv2) rest' (ball N \ ball (N - 2))) := by
                    refine Finset.sum_le_sum fun mv1 _ ↦ Finset.sum_le_sum fun mm1 _ ↦
                      Finset.sum_le_sum fun mu _ ↦ Finset.sum_le_sum fun mm2 _ ↦ ?_
                    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun mv2 _ ↦ ?_
                    rw [← mul_assoc (muMaj my1 mv1 * muMin my1 mm1 * muU my1 my2 mu * muMin my2 mm2)]
                    exact mul_le_mul_of_nonneg_left (hBsub mv1 mm1 mu mm2 mv2)
                      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (muMaj_nonneg _ _) (muMin_nonneg _ _))
                        (muU_nonneg _ _ _)) (muMin_nonneg _ _)) (muMaj_nonneg _ _))
                _ ≤ ∑ mv1, ∑ mm1, ∑ mu, muMaj my1 mv1 * muMin my1 mm1 * muU my1 my2 mu *
                      (∑ mm2, muMin my2 mm2 * frontLayerProb (ball N) (insert m2 (insert u (insert m1 (insert v1 V2))))
                        (((markLayers y1 dir my1 ∪ markLayers y2 dir my2) ∪ optMarkLayers V2 v1 dir mv1 ∪
                          optMarkLayers (insert v1 V2) m1 (!dir) mm1 ∪ optMarkLayers (insert m1 (insert v1 V2)) u dir mu) ∪
                          optMarkLayers (insert u (insert m1 (insert v1 V2))) m2 (!dir) mm2) rest' (ball N \ ball (N - 2))) := by
                    refine Finset.sum_le_sum fun mv1 _ ↦ Finset.sum_le_sum fun mm1 _ ↦ Finset.sum_le_sum fun mu _ ↦ ?_
                    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun mm2 _ ↦ ?_
                    rw [← mul_assoc]
                    refine mul_le_mul_of_nonneg_left
                      (frontLayerProb_peel_opt_maj hmy2 hv2W (Or.inr rfl) (by intro a ha; simp [ha]) rest' (ball N \ ball (N - 2)))
                      (mul_nonneg (mul_nonneg (mul_nonneg (muMaj_nonneg _ _) (muMin_nonneg _ _)) (muU_nonneg _ _ _)) (muMin_nonneg _ _))
                _ ≤ ∑ mv1, ∑ mm1, muMaj my1 mv1 * muMin my1 mm1 *
                      (∑ mu, muU my1 my2 mu * frontLayerProb (ball N) (insert u (insert m1 (insert v1 V2)))
                        (((markLayers y1 dir my1 ∪ markLayers y2 dir my2) ∪ optMarkLayers V2 v1 dir mv1 ∪
                          optMarkLayers (insert v1 V2) m1 (!dir) mm1) ∪
                          optMarkLayers (insert m1 (insert v1 V2)) u dir mu) rest' (ball N \ ball (N - 2))) := by
                    refine Finset.sum_le_sum fun mv1 _ ↦ Finset.sum_le_sum fun mm1 _ ↦ ?_
                    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun mu _ ↦ ?_
                    rw [← mul_assoc]
                    refine mul_le_mul_of_nonneg_left
                      (frontLayerProb_peel_opt_min hmy2 hm2W (Or.inl rfl) (by intro a ha; simp [ha]) rest' (ball N \ ball (N - 2)))
                      (mul_nonneg (mul_nonneg (muMaj_nonneg _ _) (muMin_nonneg _ _)) (muU_nonneg _ _ _))
                _ ≤ ∑ mv1, muMaj my1 mv1 *
                      (∑ mm1, muMin my1 mm1 * frontLayerProb (ball N) (insert m1 (insert v1 V2))
                        (((markLayers y1 dir my1 ∪ markLayers y2 dir my2) ∪ optMarkLayers V2 v1 dir mv1) ∪
                          optMarkLayers (insert v1 V2) m1 (!dir) mm1) rest' (ball N \ ball (N - 2))) := by
                    refine Finset.sum_le_sum fun mv1 _ ↦ ?_
                    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun mm1 _ ↦ ?_
                    rw [← mul_assoc]
                    refine mul_le_mul_of_nonneg_left
                      (frontLayerProb_peel_opt_U hmy1 hmy2 huW rfl hu_y2 (by intro a ha; simp [y1, ha]) (by intro a ha; simp [y2, ha]) rest' (ball N \ ball (N - 2)))
                      (mul_nonneg (muMaj_nonneg _ _) (muMin_nonneg _ _))
                _ ≤ ∑ mv1, muMaj my1 mv1 * frontLayerProb (ball N) (insert v1 V2)
                      ((markLayers y1 dir my1 ∪ markLayers y2 dir my2) ∪ optMarkLayers V2 v1 dir mv1) rest' (ball N \ ball (N - 2)) := by
                    refine Finset.sum_le_sum fun mv1 _ ↦ mul_le_mul_of_nonneg_left ?_ (muMaj_nonneg _ _)
                    exact frontLayerProb_peel_opt_min (V := insert v1 V2) hmy1 hm1W (Or.inr rfl)
                      (by intro a ha; simp [ha]) rest' (ball N \ ball (N - 2))
                _ ≤ G my1 my2 :=
                    frontLayerProb_peel_opt_maj (V := V2) hmy1 hv1W (Or.inl rfl)
                      Finset.subset_union_left rest' (ball N \ ball (N - 2)))
          -- Step 4: peel `y1, y2` on the layer side from `(W, S)` of `x`!
          have hpeel_W12 :
              ∑ my1 : Mark0, ∑ my2 : Mark0, (muMinus my1 : ℝ) * (muMinus my2 : ℝ) * G my1 my2 ≤
                frontLayerProb (ball N) V1 (markLayers x dir .W) rest' (ball N \ ball (N - 2)) := by
            calc ∑ my1, ∑ my2, (muMinus my1 : ℝ) * (muMinus my2 : ℝ) * G my1 my2
                ≤ ∑ my1, (muMinus my1 : ℝ) *
                    (∑ my2, (muMinus my2 : ℝ) * frontLayerProb (ball N) (insert y2 (insert y1 V1))
                      ((markLayers x dir .W ∪ markLayers y1 dir my1) ∪ markLayers y2 dir my2) rest' (ball N \ ball (N - 2))) := by
                  refine Finset.sum_le_sum fun my1 _ ↦ ?_
                  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun my2 _ ↦ ?_
                  have hnn : 0 ≤ (muMinus my1 : ℝ) * (muMinus my2 : ℝ) :=
                    mul_nonneg (by cases my1 <;> norm_num [muMinus, q0Q, p0Q]) (by cases my2 <;> norm_num [muMinus, q0Q, p0Q])
                  have hmono : G my1 my2 ≤ frontLayerProb (ball N) (insert y2 (insert y1 V1))
                      ((markLayers x dir .W ∪ markLayers y1 dir my1) ∪ markLayers y2 dir my2) rest' (ball N \ ball (N - 2)) := by
                    refine frontLayerProb_mono_L ?_ _ _
                    intro a ha; simp only [Finset.mem_union] at ha ⊢; tauto
                  have := mul_le_mul_of_nonneg_left hmono hnn; linarith
              _ ≤ ∑ my1, (muMinus my1 : ℝ) * frontLayerProb (ball N) (insert y1 V1)
                    (markLayers x dir .W ∪ markLayers y1 dir my1) rest' (ball N \ ball (N - 2)) := by
                  refine Finset.sum_le_sum fun my1 _ ↦ mul_le_mul_of_nonneg_left ?_ (by cases my1 <;> norm_num [muMinus, q0Q, p0Q])
                  exact frontLayerProb_peel_minus hmaj2W hy2_not_V1' dir rest' _
                    ⟨(x, weakLayer dir), Finset.mem_union_left _ (by simp [markLayers]), layerAdj_maj_weak (Or.inr rfl)⟩
              _ ≤ frontLayerProb (ball N) V1 (markLayers x dir .W) rest' (ball N \ ball (N - 2)) :=
                  frontLayerProb_peel_minus hmaj1W hm1 dir rest' _
                    ⟨(x, weakLayer dir), by simp [markLayers], layerAdj_maj_weak (Or.inl rfl)⟩
          have hpeel_S12 :
              ∑ my1 : Mark0, ∑ my2 : Mark0, (muPlus my1 : ℝ) * (muPlus my2 : ℝ) *
                  (if my1 = .zero ∧ my2 = .zero then G_S00 else G my1 my2) ≤
                frontLayerProb (ball N) V1 (markLayers x dir .S) rest' (ball N \ ball (N - 2)) := by
            calc ∑ my1, ∑ my2, (muPlus my1 : ℝ) * (muPlus my2 : ℝ) *
                    (if my1 = .zero ∧ my2 = .zero then G_S00 else G my1 my2)
                ≤ ∑ my1, (muPlus my1 : ℝ) *
                    (∑ my2, (muPlus my2 : ℝ) * frontLayerProb (ball N) (insert y2 (insert y1 V1))
                      ((markLayers x dir .S ∪ markLayers y1 dir my1) ∪ markLayers y2 dir my2) rest' (ball N \ ball (N - 2))) := by
                  refine Finset.sum_le_sum fun my1 _ ↦ ?_
                  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun my2 _ ↦ ?_
                  have hnn : 0 ≤ (muPlus my1 : ℝ) * (muPlus my2 : ℝ) :=
                    mul_nonneg (by cases my1 <;> norm_num [muPlus, q0Q, p0Q]) (by cases my2 <;> norm_num [muPlus, q0Q, p0Q])
                  have hmono : (if my1 = .zero ∧ my2 = .zero then G_S00 else G my1 my2) ≤
                      frontLayerProb (ball N) (insert y2 (insert y1 V1))
                        ((markLayers x dir .S ∪ markLayers y1 dir my1) ∪ markLayers y2 dir my2) rest' (ball N \ ball (N - 2)) := by
                    split_ifs
                    · exact frontLayerProb_mono_L (fun a ha ↦ by simp [ha]) _ _
                    · exact frontLayerProb_mono_L (fun a ha ↦ by simp only [Finset.mem_union] at ha ⊢; tauto) _ _
                  have := mul_le_mul_of_nonneg_left hmono hnn; linarith
              _ ≤ ∑ my1, (muPlus my1 : ℝ) * frontLayerProb (ball N) (insert y1 V1)
                    (markLayers x dir .S ∪ markLayers y1 dir my1) rest' (ball N \ ball (N - 2)) := by
                  refine Finset.sum_le_sum fun my1 _ ↦ mul_le_mul_of_nonneg_left ?_ (by cases my1 <;> norm_num [muPlus, q0Q, p0Q])
                  exact frontLayerProb_peel_plus hmaj2W hy2_not_V1' dir rest' _
                    (fun j ↦ ⟨(x, strongLayer dir), Finset.mem_union_left _ (by simp [markLayers]), layerAdj_maj_strong (Or.inr rfl) j⟩)
              _ ≤ frontLayerProb (ball N) V1 (markLayers x dir .S) rest' (ball N \ ball (N - 2)) :=
                  frontLayerProb_peel_plus hmaj1W hm1 dir rest' _
                    (fun j ↦ ⟨(x, strongLayer dir), by simp [markLayers], layerAdj_maj_strong (Or.inl rfl) j⟩)
          rw [targetLayerProb_3] at hBL hBR
          rw [targetLayerProb_5] at hBB
          have hw0 : 0 ≤ w0 := wType_nonneg .F
          have h1w0 : 0 ≤ 1 - w0 := by simp only [w0, w0Q]; norm_num
          dsimp only [h0, hL, hR, hB] at h2step
          have hW' := mul_le_mul_of_nonneg_left hpeel_W12 hw0
          have hS' := mul_le_mul_of_nonneg_left hpeel_S12 h1w0
          have hc0 := mul_le_mul_of_nonneg_left hB0 (sq_nonneg p0)
          have hcL := mul_le_mul_of_nonneg_left hBL (mul_nonneg q0_nonneg p0_nonneg)
          have hcR := mul_le_mul_of_nonneg_left hBR (mul_nonneg p0_nonneg q0_nonneg)
          have hcB := mul_le_mul_of_nonneg_left hBB (sq_nonneg q0)
          linarith
      -- Combine minority peel (or no fresh minority) with `hMajStep`
      by_cases hmin1 : min1 x dir ∈ V
      · by_cases hmin2 : min2 x dir ∈ V
        · -- Both minority neighbors already in V
          have hM := hMajStep V rest Finset.Subset.rfl hmin1 hmin2 (by simp at hlen; omega)
            (fun V' _ hVV' ↦ frontInv_mono_V hVV' (frontInv_tail hinv))
          rw [frontSites_cons]
          exact hM.trans (frontLayerProb_head_to_WS (ball N) V x dir typ rest (ball N \ ball (N - 2)))
        · -- `m0 := min2 x dir` is fresh!
          set m0 := min2 x dir
          have hV1_card : (ball N \ insert m0 V).card + 1 = (ball N \ V).card :=
            card_sdiff_insert_lt hmin2W hmin2
          obtain ⟨p, hpV, hpP, hpN⟩ := hinv.2.1 (x, dir, typ) (List.mem_cons_self ..)
          have hinv_m0 : ∀ V', neighbors x ⊆ V' → insert m0 V ⊆ V' → FrontInv N V' ((m0, !dir, .L) :: rest) := by
            intro V' hxn hsub
            have hinvR := frontInv_mono_V (Finset.subset_insert m0 V |>.trans hsub) (frontInv_tail hinv)
            refine ⟨fun it hit ↦ ?_, fun it hit ↦ ?_, fun it hit hL ↦ ?_⟩
            · rcases List.mem_cons.mp hit with rfl | hit
              · exact ⟨hsub (Finset.mem_insert_self ..), hmin2W⟩
              · exact hinvR.1 it hit
            · rcases List.mem_cons.mp hit with rfl | hit
              · exact ⟨x, hsub (Finset.mem_insert_of_mem hxV), isParentOf_min2 x dir, Finset.inter_subset_left.trans hxn⟩
              · exact hinvR.2.1 it hit
            · rcases List.mem_cons.mp hit with rfl | hit
              · have hne : m0 ≠ p := fun h ↦ hmin2 (h ▸ hpV)
                have hmaj_in : maj1 m0 (!dir) ∈ neighbors p ∨ maj2 m0 (!dir) ∈ neighbors p := by
                  cases dir <;> rcases hpP with rfl | rfl
                  · left; simp [m0, maj1, min1, min2, neighbors]
                  · exact absurd rfl hne
                  · left; simp [m0, maj1, min1, min2, neighbors]
                  · exact absurd rfl hne
                rcases hmaj_in with h1 | h2
                · by_cases hW : maj1 m0 (!dir) ∈ ball N
                  · exact Or.inl (hsub (Finset.mem_insert_of_mem (hpN (Finset.mem_inter.mpr ⟨h1, hW⟩))))
                  · exact Or.inr (Or.inr (Or.inl hW))
                · by_cases hW : maj2 m0 (!dir) ∈ ball N
                  · exact Or.inr (Or.inl (hsub (Finset.mem_insert_of_mem (hpN (Finset.mem_inter.mpr ⟨h2, hW⟩)))))
                  · exact Or.inr (Or.inr (Or.inr hW))
              · exact hinvR.2.2 it hit hL
          have hpeel := siteReachProb_peel_one_le (W := ball N) (V := V)
            (F := insert x (frontSites rest)) (T := ball N \ ball (N - 1)) hmin2W hmin2
          have hM0 := hMajStep (insert m0 V) rest (Finset.subset_insert ..)
            (Finset.mem_insert_of_mem hmin1) (Finset.mem_insert_self ..) (by simp at hlen; omega)
            (fun V' _ hsub ↦ frontInv_mono_V ((Finset.subset_insert m0 V).trans hsub) (frontInv_tail hinv))
          have hM1 := hMajStep (insert m0 V) ((m0, !dir, .L) :: rest) (Finset.subset_insert ..)
            (Finset.mem_insert_of_mem hmin1) (Finset.mem_insert_self ..) (by simp at hlen ⊢; omega) hinv_m0
          rw [frontSites_cons] at hM1 ⊢
          rw [Finset.insert_comm] at hM1
          have hhead := frontLayerProb_peel_min_head (W := ball N) (V := V) (x := x) (m0 := m0)
            (dir := dir) (typ := typ) hmin2W hmin2 (Or.inr rfl) rest (ball N \ ball (N - 2))
          have h1q : 0 ≤ 1 - q0 := by linarith [q0_le_one]
          have ha := mul_le_mul_of_nonneg_left hM0 h1q
          have hb := mul_le_mul_of_nonneg_left hM1 q0_nonneg
          linarith
      · -- `m0 := min1 x dir` is fresh! By `FrontInv`, `min2 x dir ∈ V`!
        obtain ⟨p, hpV, hpP, hpN⟩ := hinv.2.1 (x, dir, typ) (List.mem_cons_self ..)
        have hmin2 : min2 x dir ∈ V := by
          rcases hpP with rfl | rfl
          · exact False.elim (hmin1 hpV)
          · exact hpV
        set m0 := min1 x dir
        have hV1_card : (ball N \ insert m0 V).card + 1 = (ball N \ V).card :=
          card_sdiff_insert_lt hmin1W hmin1
        have hinv_m0 : ∀ V', neighbors x ⊆ V' → insert m0 V ⊆ V' → FrontInv N V' ((m0, !dir, .L) :: rest) := by
          intro V' hxn hsub
          have hinvR := frontInv_mono_V (Finset.subset_insert m0 V |>.trans hsub) (frontInv_tail hinv)
          refine ⟨fun it hit ↦ ?_, fun it hit ↦ ?_, fun it hit hL ↦ ?_⟩
          · rcases List.mem_cons.mp hit with rfl | hit
            · exact ⟨hsub (Finset.mem_insert_self ..), hmin1W⟩
            · exact hinvR.1 it hit
          · rcases List.mem_cons.mp hit with rfl | hit
            · exact ⟨x, hsub (Finset.mem_insert_of_mem hxV), isParentOf_min1 x dir, Finset.inter_subset_left.trans hxn⟩
            · exact hinvR.2.1 it hit
          · rcases List.mem_cons.mp hit with rfl | hit
            · have hne : m0 ≠ p := fun h ↦ hmin1 (h ▸ hpV)
              have hmaj_in : maj1 m0 (!dir) ∈ neighbors p ∨ maj2 m0 (!dir) ∈ neighbors p := by
                cases dir <;> rcases hpP with rfl | rfl
                · exact absurd rfl hne
                · right; simp [m0, maj2, min1, min2, neighbors]
                · exact absurd rfl hne
                · right; simp [m0, maj2, min1, min2, neighbors]
              rcases hmaj_in with h1 | h2
              · by_cases hW : maj1 m0 (!dir) ∈ ball N
                · exact Or.inl (hsub (Finset.mem_insert_of_mem (hpN (Finset.mem_inter.mpr ⟨h1, hW⟩))))
                · exact Or.inr (Or.inr (Or.inl hW))
              · by_cases hW : maj2 m0 (!dir) ∈ ball N
                · exact Or.inr (Or.inl (hsub (Finset.mem_insert_of_mem (hpN (Finset.mem_inter.mpr ⟨h2, hW⟩)))))
                · exact Or.inr (Or.inr (Or.inr hW))
            · exact hinvR.2.2 it hit hL
        have hpeel := siteReachProb_peel_one_le (W := ball N) (V := V)
          (F := insert x (frontSites rest)) (T := ball N \ ball (N - 1)) hmin1W hmin1
        have hM0 := hMajStep (insert m0 V) rest (Finset.subset_insert ..)
          (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hmin2) (by simp at hlen; omega)
          (fun V' _ hsub ↦ frontInv_mono_V ((Finset.subset_insert m0 V).trans hsub) (frontInv_tail hinv))
        have hM1 := hMajStep (insert m0 V) ((m0, !dir, .L) :: rest) (Finset.subset_insert ..)
          (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hmin2) (by simp at hlen ⊢; omega) hinv_m0
        rw [frontSites_cons] at hM1 ⊢
        rw [Finset.insert_comm] at hM1
        have hhead := frontLayerProb_peel_min_head (W := ball N) (V := V) (x := x) (m0 := m0)
          (dir := dir) (typ := typ) hmin1W hmin1 (Or.inl rfl) rest (ball N \ ball (N - 2))
        have h1q : 0 ≤ 1 - q0 := by linarith [q0_le_one]
        have ha := mul_le_mul_of_nonneg_left hM0 h1q
        have hb := mul_le_mul_of_nonneg_left hM1 q0_nonneg
        linarith


/-! #### 8. Origin expansion and finite-box probability bridge -/

/-- Expanding the origin `(0, 0)` (all 4 neighbors receive `muPlus` from `{((0,0),0), ((0,0),1)}`):
`siteReachProb (ball N) q0 {(0,0)} {(0,0)} (ball N \ ball (N - 1)) ≤ layerReachProb (ball N) p0 {(0,0)} {((0,0),0), ((0,0),1)} (ball N \ ball (N - 2))`. -/
theorem origin_coupling (N : ℕ) (hN : 3 ≤ N) :
    siteReachProb (ball N) q0 {(0, 0)} {(0, 0)} (ball N \ ball (N - 1)) ≤
      layerReachProb (ball N) p0 {(0, 0)} {((0, 0), 0), ((0, 0), 1)} (ball N \ ball (N - 2)) := by
  set V0 : Finset Site := {(0, 0)}
  set items0 : List (Site × Bool × SlotType) :=
    [((1, 0), true, .F), ((0, 1), true, .F), ((-1, 0), false, .F), ((0, -1), false, .F)]
  set V1 : Finset Site := V0 ∪ frontSites items0
  have h0_nbr_ball : neighbors (0, 0) ⊆ ball 1 := neighbors_subset_ball_succ (origin_mem_ball 0)
  have h0_nbr_W : neighbors (0, 0) ⊆ ball N := h0_nbr_ball.trans (ball_mono (by omega))
  have h0_not_TS : (0, 0) ∉ ball N \ ball (N - 1) := by
    simp only [Finset.mem_sdiff, not_and, not_not]; intro _; exact origin_mem_ball _
  have h0_nbr_V1 : neighbors (0, 0) ⊆ V1 := by
    intro z hz; simp only [neighbors, Finset.mem_insert, Finset.mem_singleton] at hz
    refine Finset.mem_union_right _ ?_
    rcases hz with rfl | rfl | rfl | rfl <;> simp [items0, frontSites]
  have h0_nbr_empty : neighbors (0, 0) ∩ (ball N \ V1) = ∅ := by
    ext z; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and]
    intro hz; simp [h0_nbr_V1 hz]
  have hnodup0 : (items0.map Prod.fst).Nodup := by decide
  have hinW0 : ∀ it ∈ items0, it.1 ∈ ball N := by
    intro it hit; simp only [items0, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl | rfl | rfl <;> exact h0_nbr_W (by simp [neighbors])
  -- Step 1: site side via `site_vs_targetLaw_list`
  have hsite : siteReachProb (ball N) q0 V0 {(0, 0)} (ball N \ ball (N - 1)) ≤
      targetLayerProb (ball N) V0 V1 ∅ [] (ball N \ ball (N - 2)) items0 := by
    refine site_vs_targetLaw_list (V0 := V0) (V := V0) (F := {(0, 0)}) items0
      (fun _ _ ↦ Iff.rfl) hnodup0 hinW0 ?_
    intro sub hsub _
    have hF_eq : ({(0, 0)} : Finset Site) ∪ frontSites sub = insert (0, 0) (frontSites sub) :=
      Finset.singleton_union _ _
    rw [hF_eq, List.append_nil]
    refine (siteReachProb_erase_of_nbr_empty h0_not_TS h0_nbr_empty).trans ?_
    refine siteReachProb_le_frontLayerProb N hN _ V1 sub le_rfl ?_
    refine ⟨fun it hit ↦ ?_, fun it hit ↦ ?_, fun it hit hL ↦ ?_⟩
    · have hm := (hsub it hit).1
      exact ⟨Finset.mem_union_right _ (mem_frontSites.mpr ⟨it.2.1, it.2.2, hm⟩), hinW0 it hm⟩
    · have hm := (hsub it hit).1
      simp only [items0, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      · exact ⟨(0, 0), Finset.mem_union_left _ (by simp [V0]), by left; simp [min1], Finset.inter_subset_left.trans h0_nbr_V1⟩
      · exact ⟨(0, 0), Finset.mem_union_left _ (by simp [V0]), by right; simp [min2], Finset.inter_subset_left.trans h0_nbr_V1⟩
      · exact ⟨(0, 0), Finset.mem_union_left _ (by simp [V0]), by left; simp [min1], Finset.inter_subset_left.trans h0_nbr_V1⟩
      · exact ⟨(0, 0), Finset.mem_union_left _ (by simp [V0]), by right; simp [min2], Finset.inter_subset_left.trans h0_nbr_V1⟩
    · have hm := (hsub it hit).1
      simp only [items0, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> simp at hL
  -- Step 2: layer side via 4 applications of `single_dom_of_mem (1, .F)` + `layerReachProb_peel_plus`
  set L0 : Finset LayerSite := {((0, 0), 0), ((0, 0), 1)}
  have hpeel_dom : ∀ (V' : Finset Site) (L : Finset LayerSite) (y : Site) (d : Bool),
      y ∈ ball N → y ∉ V' → y ∈ neighbors (0, 0) → L0 ⊆ L →
      ∑ out : Mark0, (targetLaw .F out : ℝ) * layerReachProb (ball N) p0 (insert y V') (L ∪ markLayers y d out) (ball N \ ball (N - 2)) ≤
        layerReachProb (ball N) p0 V' L (ball N \ ball (N - 2)) := by
    intro V' L y d hyW hyV' hy_nbr hL0
    have hsd := single_dom_of_mem (z := 1) (typ := .F) (by simp)
      (fun out ↦ layerReachProb (ball N) p0 (insert y V') (L ∪ markLayers y d out) (ball N \ ball (N - 2)))
      (fun r ↦ layerReachProb (ball N) p0 (insert y V') (L ∪ markLayers y d r) (ball N \ ball (N - 2)))
      (fun r out hle ↦ layerReachProb_mono_L (Finset.union_subset_union_right (markLayers_mono hle)))
    have hmu1 : ∀ r : Mark0, (muMix 1 r : ℝ) = (muPlus r : ℝ) := fun r ↦ by simp [muMix]
    simp_rw [hmu1] at hsd
    refine hsd.trans (layerReachProb_peel_plus hyW hyV' d _ fun j ↦ ?_)
    refine ⟨((0, 0), j), hL0 ?_, layerAdj_both_nbr hy_nbr j⟩
    fin_cases j <;> simp [L0]
  have hV1_eq : V1 = insert (0, -1) (insert (-1, 0) (insert (0, 1) (insert (1, 0) V0))) := by
    ext z; simp [V1, V0, items0, frontSites, Finset.mem_insert]; tauto
  have htgt_nn : ∀ m : Mark0, 0 ≤ (targetLaw .F m : ℝ) := by
    intro m; cases m <;> norm_num [targetLaw, typeLaw, p0Q, q0Q, w0Q, z0Q]
  have hlayer : targetLayerProb (ball N) V0 V1 ∅ [] (ball N \ ball (N - 2)) items0 ≤
      layerReachProb (ball N) p0 V0 L0 (ball N \ ball (N - 2)) := by
    simp only [items0, targetLayerProb, frontLayerProb, optMarkLayers, V0, Finset.mem_singleton,
      show ((1, 0) : Site) ≠ (0, 0) by decide, show ((0, 1) : Site) ≠ (0, 0) by decide,
      show ((-1, 0) : Site) ≠ (0, 0) by decide, show ((0, -1) : Site) ≠ (0, 0) by decide,
      ↓reduceIte, Finset.empty_union, hV1_eq]
    calc ∑ m1, (targetLaw .F m1 : ℝ) * ∑ m2, (targetLaw .F m2 : ℝ) * ∑ m3, (targetLaw .F m3 : ℝ) * ∑ m4, (targetLaw .F m4 : ℝ) *
          layerReachProb (ball N) p0 (insert (0, -1) (insert (-1, 0) (insert (0, 1) (insert (1, 0) {(0, 0)}))))
            (markLayers (1, 0) true m1 ∪ markLayers (0, 1) true m2 ∪ markLayers (-1, 0) false m3 ∪ markLayers (0, -1) false m4)
            (ball N \ ball (N - 2))
        ≤ ∑ m1, (targetLaw .F m1 : ℝ) * ∑ m2, (targetLaw .F m2 : ℝ) * ∑ m3, (targetLaw .F m3 : ℝ) * ∑ m4, (targetLaw .F m4 : ℝ) *
          layerReachProb (ball N) p0 (insert (0, -1) (insert (-1, 0) (insert (0, 1) (insert (1, 0) {(0, 0)}))))
            ((L0 ∪ markLayers (1, 0) true m1 ∪ markLayers (0, 1) true m2 ∪ markLayers (-1, 0) false m3) ∪ markLayers (0, -1) false m4)
            (ball N \ ball (N - 2)) := by
          refine Finset.sum_le_sum fun m1 _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m2 _ ↦
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m3 _ ↦ mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun m4 _ ↦ mul_le_mul_of_nonneg_left (layerReachProb_mono_L (by
                intro a ha; simp only [Finset.mem_union] at ha ⊢
                rcases ha with ((ha | ha) | ha) | ha <;> simp [ha])) (htgt_nn m4))
              (htgt_nn m3)) (htgt_nn m2)) (htgt_nn m1)
      _ ≤ ∑ m1, (targetLaw .F m1 : ℝ) * ∑ m2, (targetLaw .F m2 : ℝ) * ∑ m3, (targetLaw .F m3 : ℝ) *
          layerReachProb (ball N) p0 (insert (-1, 0) (insert (0, 1) (insert (1, 0) {(0, 0)})))
            ((L0 ∪ markLayers (1, 0) true m1 ∪ markLayers (0, 1) true m2) ∪ markLayers (-1, 0) false m3)
            (ball N \ ball (N - 2)) := by
          refine Finset.sum_le_sum fun m1 _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m2 _ ↦
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m3 _ ↦ mul_le_mul_of_nonneg_left
              (hpeel_dom _ _ (0, -1) false (h0_nbr_W (by simp [neighbors])) (by decide) (by simp [neighbors])
                (by intro a ha; simp [ha])) (htgt_nn m3)) (htgt_nn m2)) (htgt_nn m1)
      _ ≤ ∑ m1, (targetLaw .F m1 : ℝ) * ∑ m2, (targetLaw .F m2 : ℝ) *
          layerReachProb (ball N) p0 (insert (0, 1) (insert (1, 0) {(0, 0)}))
            ((L0 ∪ markLayers (1, 0) true m1) ∪ markLayers (0, 1) true m2) (ball N \ ball (N - 2)) := by
          refine Finset.sum_le_sum fun m1 _ ↦ mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m2 _ ↦
            mul_le_mul_of_nonneg_left
              (hpeel_dom _ _ (-1, 0) false (h0_nbr_W (by simp [neighbors])) (by decide) (by simp [neighbors])
                (by intro a ha; simp [ha])) (htgt_nn m2)) (htgt_nn m1)
      _ ≤ ∑ m1, (targetLaw .F m1 : ℝ) *
          layerReachProb (ball N) p0 (insert (1, 0) {(0, 0)})
            (L0 ∪ markLayers (1, 0) true m1) (ball N \ ball (N - 2)) := by
          refine Finset.sum_le_sum fun m1 _ ↦ mul_le_mul_of_nonneg_left
            (hpeel_dom _ _ (0, 1) true (h0_nbr_W (by simp [neighbors])) (by decide) (by simp [neighbors])
              (by intro a ha; simp [ha])) (htgt_nn m1)
      _ ≤ layerReachProb (ball N) p0 {(0, 0)} L0 (ball N \ ball (N - 2)) :=
          hpeel_dom _ _ (1, 0) true (h0_nbr_W (by simp [neighbors])) (by decide) (by simp [neighbors]) Finset.Subset.rfl
  exact hsite.trans hlayer

/-! #### 9. Infinite-lattice measure bridge and `threshold_lower_05642` -/

/-- Layer cylinder pattern on a finite set of layer sites `S`. -/
def layerPattern (p : unitInterval) (S a : Finset LayerSite) : Set LayerRanks :=
  (S : Set LayerSite).pi fun v ↦ if v ∈ a then Iic p else Ioi p

theorem layerPattern_mem {p : unitInterval} {S a : Finset LayerSite} {u : LayerRanks} :
    u ∈ layerPattern p S a ↔ ∀ v ∈ S, (u v ≤ p) ↔ v ∈ a := by
  simp only [layerPattern, Set.mem_pi, Finset.mem_coe]
  refine forall₂_congr fun v _ ↦ ?_
  by_cases hv : v ∈ a <;> simp [hv]

theorem layerPattern_measurable (p : unitInterval) (S a : Finset LayerSite) :
    MeasurableSet (layerPattern p S a) :=
  MeasurableSet.pi S.countable_toSet fun v _ ↦ by
    by_cases hv : v ∈ a <;> simp [hv, measurableSet_Iic, measurableSet_Ioi]

theorem layerPattern_mass (p : unitInterval) {S a : Finset LayerSite} (ha : a ⊆ S) :
    layerMarks (layerPattern p S a) =
      ENNReal.ofReal ((p : ℝ) ^ a.card * (1 - (p : ℝ)) ^ (S \ a).card) := by
  rw [layerPattern, layerMarks, Measure.infinitePi_pi]
  swap
  · intro v _; by_cases hv : v ∈ a <;> simp [hv, measurableSet_Iic, measurableSet_Ioi]
  have hterm : ∀ v ∈ S, (volume : Measure unitInterval) (if v ∈ a then Iic p else Ioi p) =
      ENNReal.ofReal (if v ∈ a then (p : ℝ) else 1 - (p : ℝ)) := by
    intro v _
    by_cases hv : v ∈ a
    · simp [hv, unitInterval.volume_Iic]
    · simp only [hv, ↓reduceIte]
      have hunion : Iic p ∪ Ioi p = (univ : Set unitInterval) := Iic_union_Ioi
      have hdisj : Disjoint (Iic p) (Ioi p) := Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1 h2
      have hadd := measure_union hdisj measurableSet_Ioi (μ := (volume : Measure unitInterval))
      rw [hunion, measure_univ, unitInterval.volume_Iic] at hadd
      have hp1 : ENNReal.ofReal (p : ℝ) ≤ 1 := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal p.2.2
      have hsub : (volume : Measure unitInterval) (Ioi p) = 1 - ENNReal.ofReal (p : ℝ) := by
        have := congrArg (· - ENNReal.ofReal (p : ℝ)) hadd.symm
        simpa [ENNReal.add_sub_cancel_left (ENNReal.ofReal_ne_top)] using this
      rw [hsub, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ p.2.1]
  rw [Finset.prod_congr rfl hterm, ← ENNReal.ofReal_prod_of_nonneg (fun v _ ↦ by
    split_ifs; exact p.2.1; exact sub_nonneg.mpr p.2.2)]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not S (· ∈ a)]
  have hf1 : S.filter (· ∈ a) = a := by ext z; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨ha h, h⟩⟩
  have hf2 : S.filter (fun v ↦ ¬ v ∈ a) = S \ a := by ext z; simp [Finset.mem_filter, Finset.mem_sdiff]
  rw [hf1, hf2]
  have hp1 : ∏ v ∈ a, (if v ∈ a then (p : ℝ) else 1 - (p : ℝ)) = (p : ℝ) ^ a.card := by
    rw [Finset.prod_congr rfl (g := fun _ ↦ (p : ℝ)) (fun v hv ↦ by simp [hv]), Finset.prod_const]
  have hp2 : ∏ v ∈ S \ a, (if v ∈ a then (p : ℝ) else 1 - (p : ℝ)) = (1 - (p : ℝ)) ^ (S \ a).card := by
    rw [Finset.prod_congr rfl (g := fun _ ↦ 1 - (p : ℝ)) (fun v hv ↦ by simp [(Finset.mem_sdiff.mp hv).2]), Finset.prod_const]
  rw [hp1, hp2]

theorem measure_layerPattern_family (p : unitInterval) (S : Finset LayerSite)
    (family : Finset (Finset LayerSite)) (hsub : ∀ a ∈ family, a ⊆ S) :
    layerMarks.real (⋃ a ∈ family, layerPattern p S a) =
      ∑ a ∈ family, (p : ℝ) ^ a.card * (1 - (p : ℝ)) ^ (S \ a).card := by
  have hdisj : (family : Set (Finset LayerSite)).PairwiseDisjoint (layerPattern p S) := by
    intro a ha b hb hab
    rw [Function.onFun, Set.disjoint_left]
    intro u hua hub
    apply hab
    ext v
    by_cases hvS : v ∈ S
    · exact (layerPattern_mem.mp hua v hvS).symm.trans (layerPattern_mem.mp hub v hvS)
    · exact iff_of_false (fun h ↦ hvS (hsub a ha h)) (fun h ↦ hvS (hsub b hb h))
  rw [measureReal_biUnion_finset hdisj (fun a _ ↦ layerPattern_measurable p S a)]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [measureReal_def, layerPattern_mass p (hsub a ha), ENNReal.toReal_ofReal (by
    have : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
    have := p.2.1; positivity)]

/-- Site event inside `ball N`: origin is open and there is an open path in `ball N \ {(0,0)}`
to `ball N \ ball (N - 1)`. -/
def siteBoxEvent (N : ℕ) (q : unitInterval) : Set Ranks :=
  {u : Ranks | u (0, 0) ≤ q ∧
    siteReachable ((ball N \ {(0, 0)}).filter (fun z ↦ u z ≤ q)) {(0, 0)} (ball N \ ball (N - 1))}

theorem percolates_subset_siteBoxEvent (N : ℕ) (hN : 1 ≤ N) (q : unitInterval) :
    percolates q ⊆ siteBoxEvent N q := by
  intro u hu
  have hinf : (Set.ofPred (BReach (occupiedAt q u))).Infinite := hu
  obtain ⟨w, hw_reach, hw_out⟩ : ∃ w, BReach (occupiedAt q u) w ∧ w ∉ ball (N - 1) := by
    by_contra h
    push Not at h
    exact hinf ((ball (N - 1)).finite_toSet.subset fun z hz ↦ h z hz)
  have hind : ∀ z, BReach (occupiedAt q u) z →
      u (0, 0) ≤ q ∧
      ((z ∈ ball (N - 1) ∧ siteReachable ((ball (N - 1) \ {(0, 0)}).filter (fun v ↦ u v ≤ q)) {(0, 0)} {z}) ∨
       siteReachable ((ball N \ {(0, 0)}).filter (fun v ↦ u v ≤ q)) {(0, 0)} (ball N \ ball (N - 1))) := by
    intro z hz
    induction hz with
    | origin h0 =>
      have h0' : u (0, 0) ≤ q := by simpa [occupiedAt] using h0
      exact ⟨h0', Or.inl ⟨origin_mem_ball _, (0, 0), Finset.mem_singleton_self _, (0, 0), Finset.mem_singleton_self _, .refl⟩⟩
    | @step a b _ hedge hb ih =>
      obtain ⟨h0, hcase⟩ := ih
      refine ⟨h0, ?_⟩
      rcases hcase with ⟨ha_ball, hpath⟩ | hdone
      · have hb' : u b ≤ q := by simpa [occupiedAt] using hb
        by_cases hb0 : b = (0, 0)
        · subst hb0
          exact Or.inl ⟨origin_mem_ball _, (0, 0), Finset.mem_singleton_self _, (0, 0), Finset.mem_singleton_self _, .refl⟩
        · by_cases hb_ball : b ∈ ball (N - 1)
          · obtain ⟨s, hs, t, ht, hp⟩ := hpath
            simp only [Finset.mem_singleton] at hs ht; subst hs; subst ht
            exact Or.inl ⟨hb_ball, (0, 0), Finset.mem_singleton_self _, b, Finset.mem_singleton_self _,
              hp.tail ⟨hedge, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hb_ball, by simp [hb0]⟩, hb'⟩⟩⟩
          · obtain ⟨s, hs, t, ht, hp⟩ := hpath
            simp only [Finset.mem_singleton] at hs ht; subst hs; subst ht
            have hbN : b ∈ ball N := by
              have hN1 : N - 1 + 1 = N := by omega
              exact hN1 ▸ neighbors_subset_ball_succ ha_ball hedge
            have hpN : Relation.ReflTransGen
                (fun x y ↦ y ∈ neighbors x ∧ y ∈ (ball N \ {(0, 0)}).filter (fun v ↦ u v ≤ q)) (0, 0) t :=
              Relation.ReflTransGen.mono (fun _ _ hst ↦ ⟨hst.1, by
                have hf := Finset.mem_filter.mp hst.2
                exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ball_mono (by omega) (Finset.mem_sdiff.mp hf.1).1,
                  (Finset.mem_sdiff.mp hf.1).2⟩, hf.2⟩⟩) _ _ hp
            exact Or.inr ⟨(0, 0), Finset.mem_singleton_self _, b, Finset.mem_sdiff.mpr ⟨hbN, hb_ball⟩,
              hpN.tail ⟨hedge, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hbN, by simp [hb0]⟩, hb'⟩⟩⟩
      · exact Or.inr hdone
  obtain ⟨h0, hcase⟩ := hind w hw_reach
  rcases hcase with ⟨hw_in, _⟩ | hreach
  · exact False.elim (hw_out hw_in)
  · exact ⟨h0, hreach⟩

theorem theta_le_siteReachProb (N : ℕ) (hN : 1 ≤ N) :
    theta q0I ≤ siteReachProb (ball N) q0 {(0, 0)} {(0, 0)} (ball N \ ball (N - 1)) := by
  classical
  rw [theta_eq_percolates]
  have hsub := percolates_subset_siteBoxEvent N hN q0I
  let fam := (ball N).powerset.filter fun a ↦
    (0, 0) ∈ a ∧ siteReachable (a \ {(0, 0)}) {(0, 0)} (ball N \ ball (N - 1))
  have hdecomp : siteBoxEvent N q0I = ⋃ a ∈ fam, pattern q0I (ball N) a := by
    ext u
    simp only [siteBoxEvent, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨h0, hreach⟩
      let a := (ball N).filter (fun z ↦ occupiedAt q0I u z = true)
      have ha : u ∈ pattern q0I (ball N) a := pattern_mem.mpr fun z hz ↦ by simp [a, hz]
      have ha0 : (0, 0) ∈ a := Finset.mem_filter.mpr ⟨origin_mem_ball N, by simpa [occupiedAt] using h0⟩
      have hadiff : a \ {(0, 0)} = (ball N \ {(0, 0)}).filter (fun z ↦ u z ≤ q0I) := by
        ext z; simp [a, occupiedAt, Finset.mem_sdiff, Finset.mem_filter]; tauto
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset ..), ha0, hadiff ▸ hreach⟩, ha⟩
    · rintro ⟨a, ha, hu⟩
      have hfam := Finset.mem_filter.mp ha
      have h0 : u (0, 0) ≤ q0I := by
        have hpm := pattern_mem.mp hu (0, 0) (origin_mem_ball N)
        simp only [occupiedAt, hfam.2.1, decide_true, decide_eq_true_eq] at hpm
        exact hpm
      have hadiff : (ball N \ {(0, 0)}).filter (fun z ↦ u z ≤ q0I) = a \ {(0, 0)} := by
        ext z; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hzN, hne⟩, hle⟩
          have hpm := pattern_mem.mp hu z hzN
          simp only [occupiedAt, hle, decide_true] at hpm
          exact ⟨of_decide_eq_true hpm.symm, hne⟩
        · rintro ⟨hza, hne⟩
          have hzN := Finset.mem_powerset.mp hfam.1 hza
          have hpm := pattern_mem.mp hu z hzN
          simp only [occupiedAt, hza, decide_true, decide_eq_true_eq] at hpm
          exact ⟨⟨hzN, hne⟩, hpm⟩
      exact ⟨h0, hadiff ▸ hfam.2.2⟩
  have hmeas : marks.real (siteBoxEvent N q0I) =
      q0 * siteReachProb (ball N) q0 {(0, 0)} {(0, 0)} (ball N \ ball (N - 1)) := by
    rw [hdecomp, measure_pattern_family q0I (ball N) fam (fun a ha ↦ Finset.mem_powerset.mp (Finset.mem_filter.mp ha).1)]
    unfold siteReachProb siteMaskMean
    rw [Finset.mul_sum]
    have hbij : ∑ a ∈ fam, (q0I : ℝ) ^ a.card * (1 - (q0I : ℝ)) ^ (ball N \ a).card =
        ∑ b ∈ (ball N \ {(0, 0)}).powerset,
          q0 * (q0 ^ b.card * (1 - q0) ^ ((ball N \ {(0, 0)}) \ b).card * siteInd {(0, 0)} (ball N \ ball (N - 1)) b) := by
      have hfam_img : fam = ((ball N \ {(0, 0)}).powerset.filter
          (fun b ↦ siteReachable b {(0, 0)} (ball N \ ball (N - 1)))).image (insert (0, 0)) := by
        ext a; simp only [fam, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
        constructor
        · rintro ⟨haN, h0a, hreach⟩
          refine ⟨a \ {(0, 0)}, ⟨?_, hreach⟩, ?_⟩
          · intro z hz; simp only [Finset.mem_sdiff, Finset.mem_singleton] at hz ⊢; exact ⟨haN hz.1, hz.2⟩
          · ext z; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
            by_cases hz0 : z = (0, 0) <;> simp [hz0, h0a]
        · rintro ⟨b, ⟨hb, hreach⟩, rfl⟩
          have h0b : (0, 0) ∉ b := fun h ↦ (Finset.mem_sdiff.mp (hb h)).2 (Finset.mem_singleton_self _)
          have hdiff : insert (0, 0) b \ {(0, 0)} = b := by
            ext z; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            by_cases hz0 : z = (0, 0) <;> simp [hz0, h0b]
          exact ⟨Finset.insert_subset (origin_mem_ball N) (hb.trans Finset.sdiff_subset),
            Finset.mem_insert_self .., by rwa [hdiff]⟩
      rw [hfam_img, Finset.sum_image (fun b1 hb1 b2 hb2 heq ↦ by
        have h01 : (0, 0) ∉ b1 := fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hb1).1 h)).2 (Finset.mem_singleton_self _)
        have h02 : (0, 0) ∉ b2 := fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hb2).1 h)).2 (Finset.mem_singleton_self _)
        have := congrArg (fun t ↦ t.erase (0, 0)) heq
        simpa [Finset.erase_insert h01, Finset.erase_insert h02] using this)]
      have hR : ∑ b ∈ (ball N \ {(0, 0)}).powerset,
            q0 * (q0 ^ b.card * (1 - q0) ^ ((ball N \ {(0, 0)}) \ b).card * siteInd {(0, 0)} (ball N \ ball (N - 1)) b) =
          ∑ b ∈ (ball N \ {(0, 0)}).powerset.filter (fun b ↦ siteReachable b {(0, 0)} (ball N \ ball (N - 1))),
            q0 * (q0 ^ b.card * (1 - q0) ^ ((ball N \ {(0, 0)}) \ b).card) := by
        simp only [siteInd, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_filter]
      rw [hR]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hb_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hb).1
      have h0b : (0, 0) ∉ b := fun h ↦ (Finset.mem_sdiff.mp (hb_sub h)).2 (Finset.mem_singleton_self _)
      have hdiff : ball N \ insert (0, 0) b = (ball N \ {(0, 0)}) \ b := by
        ext z; simp [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]; tauto
      rw [Finset.card_insert_of_notMem h0b, hdiff, q0I_eq, pow_succ]; ring
    exact hbij
  calc marks.real (percolates q0I)
      ≤ marks.real (siteBoxEvent N q0I) := measureReal_mono hsub (measure_ne_top _ _)
    _ = q0 * siteReachProb (ball N) q0 {(0, 0)} {(0, 0)} (ball N \ ball (N - 1)) := hmeas
    _ ≤ 1 * siteReachProb (ball N) q0 {(0, 0)} {(0, 0)} (ball N \ ball (N - 1)) := by
        have hnn : 0 ≤ siteReachProb (ball N) q0 {(0, 0)} {(0, 0)} (ball N \ ball (N - 1)) := by
          rw [← siteMaskMean_const (ball N \ {(0, 0)}) q0 0]
          exact siteMaskMean_mono q0_nonneg q0_le_one fun a _ ↦ by unfold siteInd; split_ifs <;> norm_num
        exact mul_le_mul_of_nonneg_right q0_le_one hnn
    _ = siteReachProb (ball N) q0 {(0, 0)} {(0, 0)} (ball N \ ball (N - 1)) := one_mul _

/-- Every `layerAdjacent` step stays in the same column, moves to a `neighbors` column,
or moves diagonally by `(±1, ±1)` (at most 2 steps in `neighbors`). -/
theorem layerAdjacent_fst {a b : LayerSite} (h : layerAdjacent a b) :
    b.1 = a.1 ∨ b.1 ∈ neighbors a.1 ∨ ∃ c ∈ neighbors a.1, b.1 ∈ neighbors c := by
  rcases h with ⟨_, hn⟩ | ⟨heq, _⟩ | ⟨_, _, hfc⟩ | ⟨_, _, hfc⟩
  · exact Or.inr (Or.inl hn)
  · exact Or.inl heq.symm
  · rcases hfc with hfc | hfc | hfc
    · exact Or.inr (Or.inl (by simp [hfc, neighbors]))
    · exact Or.inr (Or.inl (by simp [hfc, neighbors]))
    · exact Or.inr (Or.inr ⟨(a.1.1 + 1, a.1.2), by simp [neighbors], by simp [hfc, neighbors]⟩)
  · rcases a with ⟨⟨ax, ay⟩, ai⟩; rcases b with ⟨⟨bx, by_⟩, bi⟩
    simp only [Prod.mk.injEq] at hfc
    rcases hfc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl (by simp [neighbors, Prod.ext_iff]; omega))
    · exact Or.inr (Or.inl (by simp [neighbors, Prod.ext_iff]; omega))
    · refine Or.inr (Or.inr ⟨(ax - 1, ay), by simp [neighbors], ?_⟩)
      simp [neighbors, Prod.ext_iff]; omega

/-- Finite-cylinder layer exit event at radius `k ≥ 2`: there is an open `layerAdjacent` path
inside `ball k × Fin 2` from `((0,0), 0)` to `(ball k \ ball (k - 2)) × Fin 2`. -/
def layerExitInBall (k : ℕ) (p : unitInterval) : Set LayerRanks :=
  {u : LayerRanks | u ((0, 0), 0) ≤ p ∧
    layerReachable ((ball k ×ˢ Finset.univ).filter (fun v ↦ u v ≤ p)) {((0, 0), 0)} (ball k \ ball (k - 2))}

theorem layerExitInBall_measurable (k : ℕ) (p : unitInterval) :
    MeasurableSet (layerExitInBall k p) := by
  classical
  let S : Finset LayerSite := ball k ×ˢ Finset.univ
  let fam := S.powerset.filter fun a ↦
    ((0, 0), 0) ∈ a ∧ layerReachable a {((0, 0), 0)} (ball k \ ball (k - 2))
  have hEq : layerExitInBall k p = ⋃ a ∈ fam, layerPattern p S a := by
    ext u; simp only [layerExitInBall, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨h0, hreach⟩
      let a := S.filter (fun v ↦ u v ≤ p)
      have ha : u ∈ layerPattern p S a := layerPattern_mem.mpr fun v hv ↦ by simp [a, hv]
      have ha0 : ((0, 0), 0) ∈ a := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨origin_mem_ball k, Finset.mem_univ _⟩, h0⟩
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset ..), ha0, hreach⟩, ha⟩
    · rintro ⟨a, ha, hu⟩
      have hfam := Finset.mem_filter.mp ha
      have h0 : u ((0, 0), 0) ≤ p :=
        (layerPattern_mem.mp hu ((0, 0), 0) (Finset.mem_product.mpr ⟨origin_mem_ball k, Finset.mem_univ _⟩)).mpr hfam.2.1
      have haeq : S.filter (fun v ↦ u v ≤ p) = a := by
        ext v; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hvS, hle⟩ ↦ (layerPattern_mem.mp hu v hvS).mp hle,
               fun hva ↦ ⟨Finset.mem_powerset.mp hfam.1 hva, (layerPattern_mem.mp hu v (Finset.mem_powerset.mp hfam.1 hva)).mpr hva⟩⟩
      exact ⟨h0, haeq ▸ hfam.2.2⟩
  rw [hEq]
  exact fam.measurableSet_biUnion fun a _ ↦ layerPattern_measurable p S a

/-- Any `layerAdjacent` path from `((0,0), 0)` to a site outside `ball (k - 2)` (with `k ≥ 2`)
must first hit `ball k \ ball (k - 2)` while staying inside `ball k`. -/
theorem layerPath_first_exit {k : ℕ} (hk : 2 ≤ k) {A : Finset LayerSite}
    {v : LayerSite} (hp : Relation.ReflTransGen (fun a b ↦ layerAdjacent a b ∧ b ∈ A) ((0, 0), 0) v)
    (hv_out : v.1 ∉ ball (k - 2)) :
    layerReachable (A.filter (fun w ↦ w.1 ∈ ball k)) {((0, 0), 0)} (ball k \ ball (k - 2)) := by
  have hind : ∀ w, Relation.ReflTransGen (fun a b ↦ layerAdjacent a b ∧ b ∈ A) ((0, 0), 0) w →
      (w.1 ∈ ball (k - 2) ∧ Relation.ReflTransGen (fun a b ↦ layerAdjacent a b ∧ b ∈ A.filter (fun z ↦ z.1 ∈ ball k)) ((0, 0), 0) w) ∨
      layerReachable (A.filter (fun z ↦ z.1 ∈ ball k)) {((0, 0), 0)} (ball k \ ball (k - 2)) := by
    intro w hpw
    induction hpw with
    | refl => exact Or.inl ⟨origin_mem_ball _, .refl⟩
    | @tail a b _ hstep ih =>
      rcases ih with ⟨ha_ball, hp_a⟩ | hdone
      · have hb_ball_k : b.1 ∈ ball k := by
          rcases layerAdjacent_fst hstep.1 with heq | hnbr | ⟨c, hc1, hc2⟩
          · exact heq ▸ ball_mono (by omega) ha_ball
          · exact ball_mono (by omega) (neighbors_subset_ball_succ ha_ball hnbr)
          · have hk2 : k - 2 + 1 + 1 = k := by omega
            exact hk2 ▸ neighbors_subset_ball_succ (neighbors_subset_ball_succ ha_ball hc1) hc2
        have hb_filt : b ∈ A.filter (fun z ↦ z.1 ∈ ball k) := Finset.mem_filter.mpr ⟨hstep.2, hb_ball_k⟩
        by_cases hb_in : b.1 ∈ ball (k - 2)
        · exact Or.inl ⟨hb_in, hp_a.tail ⟨hstep.1, hb_filt⟩⟩
        · exact Or.inr ⟨((0, 0), 0), Finset.mem_singleton_self _, b.1,
            Finset.mem_sdiff.mpr ⟨hb_ball_k, hb_in⟩, b.2, hp_a.tail ⟨hstep.1, hb_filt⟩⟩
      · exact Or.inr hdone
  rcases hind v hp with ⟨hv_in, _⟩ | hreach
  · exact False.elim (hv_out hv_in)
  · exact hreach

theorem layerExitInBall_antitone (p : unitInterval) :
    Antitone (fun k : ℕ ↦ layerExitInBall (k + 2) p) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  intro u ⟨h0, hreach⟩
  refine ⟨h0, ?_⟩
  obtain ⟨a, ha, z, hz, i, hp⟩ := hreach
  simp only [Finset.mem_singleton] at ha; subst ha
  have hz_out : z ∉ ball k := fun h ↦ (Finset.mem_sdiff.mp hz).2 (ball_mono (by omega) h)
  have hexit := layerPath_first_exit (k := k + 2) (by omega) hp (by simpa using hz_out)
  obtain ⟨a', ha', z', hz', i', hp'⟩ := hexit
  refine ⟨a', ha', z', hz', i', Relation.ReflTransGen.mono (fun _ _ hst ↦ ⟨hst.1, ?_⟩) _ _ hp'⟩
  have hf := Finset.mem_filter.mp hst.2
  have hf2 := Finset.mem_filter.mp hf.1
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hf.2, Finset.mem_univ _⟩, hf2.2⟩

theorem iInter_layerExitInBall_subset_percolates (p : unitInterval) :
    (⋂ k : ℕ, layerExitInBall (k + 2) p) ⊆ graphPercolates layerAdjacent ((0, 0), 0) p := by
  intro u hu
  simp only [mem_iInter] at hu
  change (Set.ofPred (openPath layerAdjacent (fun v ↦ u v ≤ p) ((0, 0), 0))).Infinite
  have hpick : ∀ k : ℕ, ∃ v : LayerSite, v.1 ∈ ball (2 * k + 2) \ ball (2 * k) ∧
      openPath layerAdjacent (fun w ↦ u w ≤ p) ((0, 0), 0) v := by
    intro k
    obtain ⟨h0, a, ha, z, hz, i, hp⟩ := hu (2 * k)
    simp only [Finset.mem_singleton] at ha; subst ha
    refine ⟨(z, i), by simpa using hz, h0, Relation.ReflTransGen.mono (fun _ _ hst ↦ ⟨hst.1, (Finset.mem_filter.mp hst.2).2⟩) _ _ hp⟩
  choose f hf using hpick
  refine Set.infinite_of_injective_forall_mem (f := f) ?_ (fun k ↦ (hf k).2)
  intro k1 k2 heq
  by_contra hne
  wlog hlt : k1 < k2 generalizing k1 k2
  · exact this heq.symm (Ne.symm hne) (by omega)
  have h1 : (f k1).1 ∈ ball (2 * k1 + 2) := (Finset.mem_sdiff.mp (hf k1).1).1
  have h2 : (f k2).1 ∉ ball (2 * k2) := (Finset.mem_sdiff.mp (hf k2).1).2
  rw [heq] at h1
  exact h2 (ball_mono (by omega) h1)

theorem layerReachProb_le_layerExitInBall (N : ℕ) (hN : 3 ≤ N) :
    p0 ^ 2 * layerReachProb (ball N) p0 {(0, 0)} {((0, 0), 0), ((0, 0), 1)} (ball N \ ball (N - 2)) ≤
      layerMarks.real (layerExitInBall N p0I) := by
  classical
  let S : Finset LayerSite := ball N ×ˢ Finset.univ
  let L0 : Finset LayerSite := {((0, 0), 0), ((0, 0), 1)}
  let fam := S.powerset.filter fun a ↦
    L0 ⊆ a ∧ layerReachable (a \ L0) L0 (ball N \ ball (N - 2))
  -- Every `u ∈ ⋃ a ∈ fam, layerPattern p0I S a` lies in `layerExitInBall (N - 1) p0I`
  have hsub : (⋃ a ∈ fam, layerPattern p0I S a) ⊆ layerExitInBall N p0I := by
    intro u hu
    simp only [mem_iUnion] at hu
    obtain ⟨a, ha, hua⟩ := hu
    have hfam := Finset.mem_filter.mp ha
    have h0_mem : ((0, 0), 0) ∈ S := Finset.mem_product.mpr ⟨origin_mem_ball N, Finset.mem_univ _⟩
    have h1_mem : ((0, 0), 1) ∈ S := Finset.mem_product.mpr ⟨origin_mem_ball N, Finset.mem_univ _⟩
    have h0 : u ((0, 0), 0) ≤ p0I := (layerPattern_mem.mp hua _ h0_mem).mpr (hfam.2.1 (by simp [L0]))
    have h1 : u ((0, 0), 1) ≤ p0I := (layerPattern_mem.mp hua _ h1_mem).mpr (hfam.2.1 (by simp [L0]))
    refine ⟨h0, ?_⟩
    obtain ⟨x0, hx0, z, hz, i, hp⟩ := hfam.2.2
    -- Extend `hp` to start at `((0,0), 0)` in `A_u := S.filter (u · ≤ p0I)`
    have hp_A : Relation.ReflTransGen (fun v w ↦ layerAdjacent v w ∧ w ∈ S.filter (fun w ↦ u w ≤ p0I)) ((0, 0), 0) (z, i) := by
      have hp' : Relation.ReflTransGen (fun v w ↦ layerAdjacent v w ∧ w ∈ S.filter (fun w ↦ u w ≤ p0I)) x0 (z, i) :=
        Relation.ReflTransGen.mono (fun _ _ hst ↦ ⟨hst.1, by
          have hw_a : _ ∈ a := (Finset.mem_sdiff.mp hst.2).1
          have hw_S : _ ∈ S := Finset.mem_powerset.mp hfam.1 hw_a
          exact Finset.mem_filter.mpr ⟨hw_S, (layerPattern_mem.mp hua _ hw_S).mpr hw_a⟩⟩) _ _ hp
      simp only [L0, Finset.mem_insert, Finset.mem_singleton] at hx0
      rcases hx0 with rfl | rfl
      · exact hp'
      · exact .head ⟨layerAdj_same_col (0, 0) 0 1 (by decide), Finset.mem_filter.mpr ⟨h1_mem, h1⟩⟩ hp'
    have hz_out : z ∉ ball (N - 2) := (Finset.mem_sdiff.mp hz).2
    have hexit := layerPath_first_exit (k := N) (by omega) hp_A hz_out
    obtain ⟨a', ha', z', hz', i', hp'⟩ := hexit
    refine ⟨a', ha', z', hz', i', Relation.ReflTransGen.mono (fun _ _ hst ↦ ⟨hst.1, ?_⟩) _ _ hp'⟩
    have hf := Finset.mem_filter.mp hst.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hf.2, Finset.mem_univ _⟩, (Finset.mem_filter.mp hf.1).2⟩
  -- Compute exact measure of `⋃ a ∈ fam, layerPattern p0I S a`
  have hmeas : layerMarks.real (⋃ a ∈ fam, layerPattern p0I S a) =
      p0 ^ 2 * layerReachProb (ball N) p0 {(0, 0)} L0 (ball N \ ball (N - 2)) := by
    rw [measure_layerPattern_family p0I S fam (fun a ha ↦ Finset.mem_powerset.mp (Finset.mem_filter.mp ha).1)]
    unfold layerReachProb layerMaskMean
    rw [Finset.mul_sum]
    have hSdiff : S \ L0 = (ball N \ {(0, 0)}) ×ˢ (Finset.univ : Finset (Fin 2)) := by
      ext ⟨z, j⟩
      fin_cases j <;> simp [S, L0, Finset.mem_sdiff, Finset.mem_product]
    have hfam_img : fam = (((ball N \ {(0, 0)}) ×ˢ (Finset.univ : Finset (Fin 2))).powerset.filter
        (fun b ↦ layerReachable b L0 (ball N \ ball (N - 2)))).image (fun b ↦ L0 ∪ b) := by
      ext a; simp only [fam, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
      constructor
      · rintro ⟨haS, hL0a, hreach⟩
        refine ⟨a \ L0, ⟨?_, hreach⟩, Finset.union_sdiff_of_subset hL0a⟩
        rw [← hSdiff]; exact Finset.sdiff_subset_sdiff haS Finset.Subset.rfl
      · rintro ⟨b, ⟨hb, hreach⟩, rfl⟩
        have hdisj : Disjoint L0 b := by
          rw [Finset.disjoint_left]; intro v hvL hvb
          have hv := hb hvb; rw [← hSdiff] at hv
          exact (Finset.mem_sdiff.mp hv).2 hvL
        have hdiff : (L0 ∪ b) \ L0 = b := by
          ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
          by_cases hvL : v ∈ L0
          · simp [hvL, Finset.disjoint_left.mp hdisj hvL]
          · simp [hvL]
        have hL0S : L0 ⊆ S := by
          intro v hv; simp only [L0, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl <;> exact Finset.mem_product.mpr ⟨origin_mem_ball N, Finset.mem_univ _⟩
        exact ⟨Finset.union_subset hL0S (hb.trans (hSdiff ▸ Finset.sdiff_subset)), Finset.subset_union_left, by rwa [hdiff]⟩
    rw [hfam_img, Finset.sum_image (fun b1 hb1 b2 hb2 heq ↦ by
      have hd1 : Disjoint L0 b1 := by
        rw [Finset.disjoint_left]; intro v hvL hvb
        have hv := Finset.mem_powerset.mp (Finset.mem_filter.mp hb1).1 hvb; rw [← hSdiff] at hv
        exact (Finset.mem_sdiff.mp hv).2 hvL
      have hd2 : Disjoint L0 b2 := by
        rw [Finset.disjoint_left]; intro v hvL hvb
        have hv := Finset.mem_powerset.mp (Finset.mem_filter.mp hb2).1 hvb; rw [← hSdiff] at hv
        exact (Finset.mem_sdiff.mp hv).2 hvL
      have h1 : (L0 ∪ b1) \ L0 = b1 := by ext v; simp only [Finset.mem_sdiff, Finset.mem_union]; by_cases hvL : v ∈ L0 <;> simp [hvL, Finset.disjoint_left.mp hd1]
      have h2 : (L0 ∪ b2) \ L0 = b2 := by ext v; simp only [Finset.mem_sdiff, Finset.mem_union]; by_cases hvL : v ∈ L0 <;> simp [hvL, Finset.disjoint_left.mp hd2]
      rw [← h1, ← h2, heq])]
    have hR : ∑ b ∈ ((ball N \ {(0, 0)}) ×ˢ (Finset.univ : Finset (Fin 2))).powerset,
          p0 ^ 2 * (p0 ^ b.card * (1 - p0) ^ (((ball N \ {(0, 0)}) ×ˢ Finset.univ) \ b).card * layerInd L0 (ball N \ ball (N - 2)) b) =
        ∑ b ∈ ((ball N \ {(0, 0)}) ×ˢ (Finset.univ : Finset (Fin 2))).powerset.filter (fun b ↦ layerReachable b L0 (ball N \ ball (N - 2))),
          p0 ^ 2 * (p0 ^ b.card * (1 - p0) ^ (((ball N \ {(0, 0)}) ×ˢ Finset.univ) \ b).card) := by
      simp only [layerInd, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_filter]
    rw [hR]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hb_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hb).1
    have hdisj : Disjoint L0 b := by
      rw [Finset.disjoint_left]; intro v hvL hvb
      have hv := hb_sub hvb; rw [← hSdiff] at hv
      exact (Finset.mem_sdiff.mp hv).2 hvL
    have hcardL0 : L0.card = 2 := by decide
    have hdiff : S \ (L0 ∪ b) = ((ball N \ {(0, 0)}) ×ˢ (Finset.univ : Finset (Fin 2))) \ b := by
      rw [← hSdiff]; ext v; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
    rw [Finset.card_union_of_disjoint hdisj, hcardL0, hdiff, p0I_eq, pow_add]; ring
  calc p0 ^ 2 * layerReachProb (ball N) p0 {(0, 0)} L0 (ball N \ ball (N - 2))
      = layerMarks.real (⋃ a ∈ fam, layerPattern p0I S a) := hmeas.symm
    _ ≤ layerMarks.real (layerExitInBall N p0I) := measureReal_mono hsub (measure_ne_top _ _)

theorem transfer_05642 : 0 < theta q0I → 0 < layerTheta p0I := by
  intro hθ
  have hbound : ∀ k : ℕ, 1 ≤ k → p0 ^ 2 * theta q0I ≤ layerMarks.real (layerExitInBall (k + 2) p0I) := by
    intro k hk
    have hN : 3 ≤ k + 2 := by omega
    have h1 := theta_le_siteReachProb (k + 2) (by omega)
    have h2 := origin_coupling (k + 2) hN
    have h3 := layerReachProb_le_layerExitInBall (k + 2) hN
    calc p0 ^ 2 * theta q0I
        ≤ p0 ^ 2 * siteReachProb (ball (k + 2)) q0 {(0, 0)} {(0, 0)} (ball (k + 2) \ ball (k + 2 - 1)) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ ≤ p0 ^ 2 * layerReachProb (ball (k + 2)) p0 {(0, 0)} {((0, 0), 0), ((0, 0), 1)} (ball (k + 2) \ ball (k + 2 - 2)) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ ≤ layerMarks.real (layerExitInBall (k + 2) p0I) := h3
  have htend_enn : Tendsto (fun k : ℕ ↦ layerMarks (layerExitInBall (k + 2) p0I)) atTop
      (𝓝 (layerMarks (⋂ k : ℕ, layerExitInBall (k + 2) p0I))) :=
    tendsto_measure_iInter_atTop (fun k ↦ (layerExitInBall_measurable (k + 2) p0I).nullMeasurableSet)
      (layerExitInBall_antitone p0I) ⟨0, measure_ne_top _ _⟩
  have htend : Tendsto (fun k : ℕ ↦ layerMarks.real (layerExitInBall (k + 2) p0I)) atTop
      (𝓝 (layerMarks.real (⋂ k : ℕ, layerExitInBall (k + 2) p0I))) :=
    (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp htend_enn
  have hle_inter : p0 ^ 2 * theta q0I ≤ layerMarks.real (⋂ k : ℕ, layerExitInBall (k + 2) p0I) :=
    ge_of_tendsto htend (by filter_upwards [eventually_ge_atTop 1] with k hk; exact hbound k hk)
  have hle_theta : layerMarks.real (⋂ k : ℕ, layerExitInBall (k + 2) p0I) ≤ layerTheta p0I :=
    measureReal_mono (iInter_layerExitInBall_subset_percolates p0I) (measure_ne_top _ _)
  have hpos : 0 < p0 ^ 2 * theta q0I := mul_pos (sq_pos_of_pos p0_pos) hθ
  linarith

/-- **Purely analytical 2-step 2-type `(F, L)` lower bound**:
`2821 / 5000 ≤ p_c(S)` (i.e. `0.5642 ≤ p_c(S)`). -/
public theorem threshold_lower_05642 :
    (5642 / 10000 : ℝ) ≤ (criticalProbability : ℝ) := by
  have hpq : (q0I : ℝ) + (p0I : ℝ) = 1 := by rw [q0I_eq, p0I_eq]; exact qp_sum
  have hle : q0I ≤ criticalProbability :=
    Comparison.lower_of_layer_transfer_half q0I p0I hpq
      Duality.one_le_critical_add_matching_of_uniqueness transfer_05642
  change (q0I : ℝ) ≤ (criticalProbability : ℝ) at hle
  have hq : (q0I : ℝ) = 5642 / 10000 := by simp [q0I]; norm_num
  linarith

end SquareSite.Lower.TwoStepBound
