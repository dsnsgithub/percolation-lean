module

public import SquareSite.ExitProbability
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue

/-! Exact evaluation of the exit test on the 13-site Manhattan ball of radius two. -/

public section

open MeasureTheory Set
open scoped BigOperators unitInterval

namespace SquareSite

private def pathsToExit (x : Site) : Finset (Finset Site) :=
  (neighbors (0,0)).biUnion fun a ↦ ((neighbors a).filter fun b ↦ x ∈ neighbors b).image
    fun b ↦ {(0,0), a, b}

private def support (x : Site) : Finset Site := (pathsToExit x).biUnion id

private def pathMasks (x : Site) : Finset (Finset Site) :=
  (support x).powerset.filter fun a ↦ ∃ w ∈ pathsToExit x, w ⊆ a

/-- In this diamond every possible last interior step towards an exit comes from
an immediate neighbour of the origin. -/
private theorem diamond_geometry : ∀ v ∈ ball 2, ∀ x ∈ neighbors v, x ∉ ball 2 →
    v ≠ (0,0) ∧ ∀ w ∈ ball 2, v ∈ neighbors w → w ∈ neighbors (0,0) := by decide +kernel

private theorem two_steps_inside : ∀ a ∈ neighbors (0,0), a ∈ ball 2 ∧
    ∀ b ∈ neighbors a, b ∈ ball 2 := by decide +kernel

private theorem exit_iff_open_path (o : Site → Bool) {x : Site} (hx : x ∉ ball 2) :
    x ∈ exits (ball 2) (insideCluster (ball 2) o) ↔
      ∃ w ∈ pathsToExit x, ∀ z ∈ w, o z = true := by
  constructor
  · intro he
    obtain ⟨v, hv, hve⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp he).1
    have geom := diamond_geometry v (insideCluster_subset _ _ hv) x hve hx
    have hr := (insideCluster_iff _ _ _).mp hv
    have ho := (Bool.and_eq_true_iff.mp hr.origin_open).2
    cases hr with
    | origin _ => exact False.elim (geom.1 rfl)
    | @step a b path edge hb =>
      obtain ⟨ha, hopen⟩ := Bool.and_eq_true_iff.mp path.isOpen
      have ha0 := geom.2 a (of_decide_eq_true ha) edge
      refine ⟨{(0,0),a,v}, Finset.mem_biUnion.mpr ⟨a, ha0, Finset.mem_image.mpr
        ⟨v, Finset.mem_filter.mpr ⟨edge, hve⟩, rfl⟩⟩, ?_⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact ho
      · exact hopen
      · exact (Bool.and_eq_true_iff.mp hb).2
  · rintro ⟨w, hw, hopen⟩
    obtain ⟨a, ha, hpath⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hpath
    obtain ⟨hab, hbx⟩ := Finset.mem_filter.mp hb
    obtain ⟨had, hbd⟩ := two_steps_inside a ha
    have hd0 : ((0,0) : Site) ∈ ball 2 := by decide +kernel
    have h0 := hopen (0,0) (by simp)
    have hoa := hopen a (by simp)
    have hob := hopen b (by simp)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨b, (insideCluster_iff _ _ _).mpr
      (.step (.step (.origin (by simp [hd0, h0])) ha (by simp [had, hoa])) hab
        (by simp [hbd b hab, hob])), hbx⟩, hx⟩

private theorem exit_mask_event (p : unitInterval) {x : Site} (hx : x ∉ ball 2) :
    exitEvent (ball 2) p x = ⋃ a ∈ pathMasks x, pattern p (support x) a := by
  ext u
  change x ∈ exits (ball 2) (insideCluster _ _) ↔ _
  rw [exit_iff_open_path _ hx]
  simp only [mem_iUnion]
  have sub {w} (hw : w ∈ pathsToExit x) : w ⊆ support x :=
    fun _ hz ↦ Finset.mem_biUnion.mpr ⟨w, hw, hz⟩
  constructor
  · rintro ⟨w, hw, ho⟩
    let a := (support x).filter fun z ↦ occupiedAt p u z = true
    have ha : u ∈ pattern p (support x) a := pattern_mem.mpr fun z hz ↦ by simp [a, hz]
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset ..),
      w, hw, fun z hz ↦ Finset.mem_filter.mpr ⟨sub hw hz, ho z hz⟩⟩, ha⟩
  · rintro ⟨a, ha, hu⟩
    obtain ⟨w, hw, hwsub⟩ := (Finset.mem_filter.mp ha).2
    exact ⟨w, hw, fun z hz ↦ (pattern_mem.mp hu z (sub hw hz)).trans (decide_eq_true (hwsub hz))⟩

private def profile (x : Site) : Multiset (ℕ × ℕ) :=
  (pathMasks x).val.map fun a ↦ (a.card, (support x \ a).card)

/-- The multiplicities pool the four axial exits and eight other exits. -/
private theorem diamond_profile : (∑ x ∈ exits (ball 2) (ball 2), profile x) =
    4 • {(3,0)} + 24 • {(3,2)} + 32 • {(4,1)} + 8 • {(5,0)} := by decide +kernel

private noncomputable def evaluate (p : ℝ) : Multiset (ℕ × ℕ) →+ ℝ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun i ↦ p ^ i.1 * (1-p) ^ i.2)

private theorem evaluate_single (p : ℝ) (i j : ℕ) :
    evaluate p {(i,j)} = p^i * (1-p)^j := by simp [evaluate]

theorem diamond_cost (p : unitInterval) :
    exitCost (ball 2) (p : ℝ) = 28*(p : ℝ)^3 - 16*(p : ℝ)^4 := by
  rw [exitCost_eq_sum _ (by decide +kernel)]
  have term (x : Site) (hx : x ∈ exits (ball 2) (ball 2)) :
      marks.real (exitEvent (ball 2) p x) = evaluate p (profile x) := by
    rw [exit_mask_event p (Finset.mem_sdiff.mp hx).2, measure_pattern_family p (support x) (pathMasks x)
      (fun a ha ↦ Finset.mem_powerset.mp (Finset.mem_filter.mp ha).1)]
    change _ = (((pathMasks x).val.map _).map _).sum
    rw [Multiset.map_map]
    rfl
  rw [Finset.sum_congr rfl term, ← map_sum, diamond_profile]
  simp only [map_add, map_nsmul, evaluate_single, nsmul_eq_mul, pow_zero, mul_one]
  ring

/-- The root of the radius-two test is an algebraic lower bound on p_c. -/
theorem diamond_root_bound : ∃! a : ℝ,
    a ∈ Ioo (35518486/100000000 : ℝ) (35518487/100000000) ∧
    28*a^3 - 16*a^4 = 1 ∧ a ≤ (criticalProbability : ℝ) := by
  let f := fun x : ℝ ↦ 28*x^3 - 16*x^4
  have mono : StrictMonoOn f (Icc (0 : ℝ) 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (by dsimp [f]; fun_prop)
    intro x hx
    rw [interior_Icc] at hx
    have hd : deriv f x = x^2 * (84-64*x) := by
      dsimp [f]
      simp (disch := fun_prop) only [deriv_fun_sub, deriv_const_mul_field, deriv_pow_field]
      ring
    rw [hd]
    exact mul_pos (sq_pos_of_pos hx.1) (by linarith [hx.2])
  have hl : f (35518486/100000000) < 1 := by norm_num [f]
  have hr : 1 < f (35518487/100000000) := by norm_num [f]
  obtain ⟨a, ha, heq⟩ := intermediate_value_Icc
    (by norm_num : (35518486/100000000 : ℝ) ≤ 35518487/100000000)
    (f := f) (by dsimp [f]; fun_prop) ⟨hl.le, hr.le⟩
  have hi : a ∈ Ioo (35518486/100000000 : ℝ) (35518487/100000000) :=
    ⟨lt_of_le_of_ne ha.1 (fun h ↦ hl.ne (h ▸ heq)), lt_of_le_of_ne ha.2 (fun h ↦ hr.ne' (h ▸ heq))⟩
  have mem {z : ℝ} (hz : z ∈ Ioo (35518486/100000000 : ℝ) (35518487/100000000)) :
      z ∈ Icc 0 1 := ⟨le_trans (by norm_num) hz.1.le, le_trans hz.2.le (by norm_num)⟩
  refine ⟨a, ⟨hi, heq, ?_⟩, fun b hb ↦ mono.injOn (mem hb.1) (mem hi) (hb.2.1.trans heq.symm)⟩
  by_contra! h
  obtain ⟨r, hpr, hra⟩ := exists_between h
  let q : unitInterval := ⟨r, criticalProbability.2.1.trans hpr.le, hra.le.trans (mem hi).2⟩
  have hcost : exitCost (ball 2) (q : ℝ) < 1 := by
    rw [diamond_cost]
    exact (mono q.2 (mem hi) hra).trans_eq heq
  exact hpr.not_ge (finite_exit_criterion (ball 2) (by decide +kernel) q hcost).2

end SquareSite
