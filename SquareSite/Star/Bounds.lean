module

public import SquareSite.Star.Exit

/-! Specialization of the local SquareSite finite-cluster argument to the
eight-neighbour matching graph. See the project note for provenance. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology BigOperators unitInterval

namespace SquareSite.Star

def inSquare (n : ℕ) (z : Site) : Prop :=
  -(n : ℤ) ≤ z.1 ∧ z.1 ≤ n ∧ -(n : ℤ) ≤ z.2 ∧ z.2 ≤ n

private theorem ball_step (n : ℕ) (z : Site) :
    z ∈ ball (n+1) ↔ z ∈ ball n ∨ ∃ v ∈ ball n, z ∈ neighbors v := by simp [ball, reached]

/-- The matching ball is exactly the box of Chebyshev radius n. -/
theorem ball_geometry (n : ℕ) (z : Site) : z ∈ ball n ↔ inSquare n z := by
  induction n generalizing z with
  | zero =>
    rcases z with ⟨x,y⟩
    simp [ball, reached, inSquare, Prod.ext_iff]
    omega
  | succ n ih =>
    rw [ball_step]
    rcases z with ⟨x,y⟩
    constructor
    · rintro (hz | ⟨⟨a,b⟩, hv, he⟩)
      · have := (ih _).mp hz
        simp only [inSquare, Nat.cast_succ] at *
        omega
      · have := (ih _).mp hv
        rw [mem_neighbors_iff_adj] at he
        simp only [Comparison.matchingAdjacent, inSquare, Nat.cast_succ] at *
        omega
    · intro h
      let a := max (-(n : ℤ)) (min x (n : ℤ))
      let b := max (-(n : ℤ)) (min y (n : ℤ))
      have prev : (a,b) ∈ ball n := by
        rw [ih]
        simp only [inSquare, a, b]
        omega
      by_cases eq : (a,b) = (x,y)
      · exact Or.inl (eq ▸ prev)
      refine Or.inr ⟨(a,b), prev, (mem_neighbors_iff_adj _ _).mpr ⟨eq, ?_⟩⟩
      simp only [a,b,inSquare,Nat.cast_succ] at h ⊢
      omega

theorem origin_mem_ball (n : ℕ) : ((0,0) : Site) ∈ ball n :=
  (ball_geometry n _).mpr (by simp [inSquare])

private def sidePoints (m i : ℤ) : Finset Site :=
  {(i,m), (m,-i), (-i,-m), (-m,i)}

/-- The four disjoint half-open sides of the outer square cover all exits. -/
theorem exits_ball_card (n : ℕ) : (exits (ball n) (ball n)).card ≤ 8*(n+1) := by
  let m : ℤ := (n : ℤ)+1
  have sub : exits (ball n) (ball n) ⊆ (Finset.Ico (-m) m).biUnion (sidePoints m) := by
    rintro ⟨x,y⟩ hx
    obtain ⟨hb, ho⟩ := Finset.mem_sdiff.mp hx
    have hi := (ball_geometry (n+1) (x,y)).mp ((ball_step _ _).mpr (Or.inr (Finset.mem_biUnion.mp hb)))
    rw [ball_geometry] at ho
    simp only [inSquare, Nat.cast_succ] at hi ho
    apply Finset.mem_biUnion.mpr
    by_cases h₁ : y = m ∧ x < m
    · exact ⟨x, by simp [m] at *; omega, by simp [sidePoints, h₁.1]⟩
    by_cases h₂ : x = m ∧ -m < y
    · exact ⟨-y, by simp [m] at *; omega, by simp [sidePoints, h₂.1]⟩
    by_cases h₃ : y = -m ∧ -m < x
    · exact ⟨-x, by simp [m] at *; omega, by simp [sidePoints, h₃.1]⟩
    · have hx : x = -m ∧ y < m := by unfold m at *; omega
      exact ⟨y, by simp [m] at *; omega, by simp [sidePoints, hx.1]⟩
  calc
    _ ≤ _ := Finset.card_le_card sub
    _ ≤ ∑ i ∈ Finset.Ico (-m) m, (sidePoints m i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ Finset.Ico (-m) m, 4 := Finset.sum_le_sum fun i _ ↦ by
      unfold sidePoints
      exact (Finset.card_insert_le ..).trans (by
        have h := Finset.card_insert_le (m,-i) ({(-i,-m),(-m,i)} : Finset Site)
        have h' := Finset.card_le_two (a := (-i,-m)) (b := (-m,i))
        omega)
    _ = _ := by simp [m]; omega

theorem exitCost_ball_le (n : ℕ) (p : unitInterval) :
    exitCost (ball (n+1)) (p : ℝ) ≤ 8 * (n+2 : ℝ) * clusterTail n p := by
  let d := ball (n+1)
  have sub (x : Site) : exitEvent d p x ⊆ clusterSizeEvent p n := by
    intro u he
    by_contra hsmall
    have hn : ¬ n < (reached (occupiedAt p u) n).card :=
      fun h ↦ hsmall ((cluster_larger_iff n).mpr h)
    have hs : stops (occupiedAt p u) n := by
      by_contra h
      exact hn (card_reached_of_not_stops h)
    obtain ⟨hb, hout⟩ := Finset.mem_sdiff.mp he
    obtain ⟨v, hv, hedge⟩ := Finset.mem_biUnion.mp hb
    have hr := (insideCluster_iff d _ v).mp hv
    have allpath := hr.mono_occupied (fun z hz ↦ (Bool.and_eq_true_iff.mp hz).2)
    have hvn := mem_reached_of_stops hs allpath
    have hball := reached_mono_sites (o' := fun _ ↦ true) (fun _ _ ↦ rfl) n hvn
    exact hout ((ball_step n x).mpr (Or.inr ⟨v, hball, hedge⟩))
  rw [exitCost_eq_sum _ (origin_mem_ball _) p]
  calc
    _ ≤ ∑ _x ∈ exits d d, clusterTail n p := Finset.sum_le_sum fun x _ ↦ by
      rw [clusterTail_eq_measure]
      exact measureReal_mono (sub x) (measure_ne_top _ _)
    _ = ((exits d d).card : ℝ) * clusterTail n p := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by rw [clusterTail_eq_measure]; exact measureReal_nonneg)
      exact_mod_cast exits_ball_card (n+1)

/-- Full occupancy percolates with probability one. -/
theorem theta_one : Comparison.matchingTheta 1 = 1 := by
  have hu : percolates 1 = univ := by
    apply eq_univ_of_forall
    intro u
    have occ : occupiedAt 1 u = fun _ ↦ true := by
      funext z
      exact decide_eq_true (unitInterval.le_one (u z))
    change (Set.ofPred (BReach (occupiedAt 1 u))).Infinite
    rw [occ]
    have full : Set.ofPred (BReach (fun _ ↦ true)) = univ := by
      apply eq_univ_of_forall
      rintro ⟨x,y⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (max (max (-x) x) (max (-y) y))
      apply reach_iff_mem_reached.mpr
      refine ⟨n, (ball_geometry n _).mpr ?_⟩
      simp only [max_le_iff] at hn
      simp only [inSquare]; omega
    rw [full]
    exact infinite_univ
  simp [theta_eq_percolates, hu]

/-- At criticality every finite domain has at least one expected exit. -/
theorem critical_exitCost_ge_one (d : Finset Site) (hd : (0,0) ∈ d) :
    1 ≤ exitCost d (Comparison.matchingCritical : ℝ) := by
  have hc : IsClosed {p : unitInterval | 1 ≤ exitCost d (p : ℝ)} :=
    isClosed_le continuous_const (by unfold exitCost; fun_prop)
  apply (closure_minimal (s := {p : unitInterval | 0 < Comparison.matchingTheta p}) _ hc)
    (sInf_mem_closure (s := {p : unitInterval | 0 < Comparison.matchingTheta p}) ⟨1, by simp [theta_one]⟩)
  intro p hp
  exact le_of_not_gt (fun hlt ↦ (show 0 < Comparison.matchingTheta p from hp).ne' (finite_exit_criterion d hd p hlt).1)

/-- A critical cluster-size tail lower bound at every n, with explicit constant. -/
theorem critical_tail_bound (n : ℕ) :
    1 ≤ 8 * (n+2 : ℝ) * clusterTail n Comparison.matchingCritical :=
  (critical_exitCost_ge_one (ball (n+1)) (origin_mem_ball _)).trans
    (exitCost_ball_le n Comparison.matchingCritical)

theorem finite_test_below_of_tail (p : unitInterval)
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ) * clusterTail n p) atTop (𝓝 0)) :
    ∃ n : ℕ, exitCost (ball n) (p : ℝ) < 1 := by
  have hzero : Tendsto (fun n ↦ clusterTail n p) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ h
    · exact Eventually.of_forall fun n ↦ by rw [clusterTail_eq_measure]; exact measureReal_nonneg
    · filter_upwards [eventually_ge_atTop 1] with n hn
      exact le_mul_of_one_le_left (by rw [clusterTail_eq_measure]; exact measureReal_nonneg)
        (by exact_mod_cast hn)
  have lim : Tendsto (fun n : ℕ ↦ 8 * (n+2 : ℝ) * clusterTail n p) atTop (𝓝 0) := by
    convert (h.add (hzero.const_mul 2)).const_mul 8 using 2 <;> ring
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const (by norm_num : (0 : ℝ) < 1)).exists
  exact ⟨n+1, lt_of_le_of_lt (exitCost_ball_le n p) hn⟩

/-- Each successful square test bounds p_c unconditionally. The converse here uses
the stated subcritical cluster-size decay hypothesis. -/
theorem critical_eq_sup_exit_tests
    (hsub : ∀ p < Comparison.matchingCritical, Tendsto (fun n : ℕ ↦ (n : ℝ) * clusterTail n p) atTop (𝓝 0)) :
    Comparison.matchingCritical = sSup {p : unitInterval | ∃ n, exitCost (ball n) (p : ℝ) < 1} := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨q, hq, hq'⟩ := exists_between h
    exact hq.not_ge (le_sSup (s := {p : unitInterval | ∃ n, exitCost (ball n) (p : ℝ) < 1})
      (finite_test_below_of_tail q (hsub q hq')))
  · apply sSup_le
    rintro p ⟨n, hn⟩
    exact (finite_exit_criterion _ (origin_mem_ball n) p hn).2

private theorem cast_exitCost (d : Finset Site) (q : ℚ) :
    ((exitCost d q : ℚ) : ℝ) = exitCost d (q : ℝ) := by
  simp [exitCost]

private theorem testedLowerBound_le (q : ℚ) (r : ℕ) :
    (testedLowerBound q r : ℝ) ≤ (Comparison.matchingCritical : ℝ) := by
  unfold testedLowerBound
  split
  · rename_i h
    let p : unitInterval := ⟨(q : ℝ), by exact_mod_cast h.1, by exact_mod_cast h.2.1⟩
    have cost : exitCost (ball r) (p : ℝ) < 1 := by
      rw [show (p : ℝ) = (q : ℝ) from rfl, ← cast_exitCost]
      exact_mod_cast h.2.2
    exact (finite_exit_criterion _ (origin_mem_ball r) p cost).2
  · simpa using Comparison.matchingCritical.2.1

theorem rationalLowerBound_mono : Monotone rationalLowerBound :=
  monotone_nat_of_le_succ fun _ ↦ le_max_left _ _

/-- Every entry is a lower bound for the infinite-lattice threshold. -/
theorem rationalLowerBound_le (n : ℕ) :
    (rationalLowerBound n : ℝ) ≤ (Comparison.matchingCritical : ℝ) := by
  induction n with
  | zero => simpa [rationalLowerBound] using Comparison.matchingCritical.2.1
  | succ n ih =>
    rw [rationalLowerBound, Rat.cast_max]
    apply max_le ih
    split
    · exact testedLowerBound_le _ _
    · simpa using Comparison.matchingCritical.2.1

/-- The rational lower bounds exhaust the subcritical interval under the indicated
cluster-tail estimate. The algorithm itself uses only finite, decidable tests. -/
theorem rationalLowerBound_tendsto
    (hsub : ∀ p < Comparison.matchingCritical, Tendsto (fun n : ℕ ↦ (n : ℝ) * clusterTail n p) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (rationalLowerBound n : ℝ)) atTop (𝓝 (Comparison.matchingCritical : ℝ)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases hneg : a < 0
    · apply Eventually.of_forall
      intro n
      have hn := rationalLowerBound_mono (Nat.zero_le n)
      exact lt_of_lt_of_le hneg (by exact_mod_cast hn)
    obtain ⟨q, haq, hqc⟩ := exists_rat_btwn ha
    have hq : (0 : ℝ) ≤ q := (le_of_not_gt hneg).trans haq.le
    have hq' : (q : ℝ) ≤ 1 := hqc.le.trans Comparison.matchingCritical.2.2
    let p : unitInterval := ⟨q, hq, hq'⟩
    obtain ⟨r, hr⟩ := finite_test_below_of_tail p (hsub p hqc)
    have htest : testedLowerBound q r = q := by
      unfold testedLowerBound
      apply ite_eq_left
      refine ⟨by exact_mod_cast hq, by exact_mod_cast hq', ?_⟩
      change exitCost (ball r) (q : ℝ) < 1 at hr
      rw [← cast_exitCost] at hr
      exact_mod_cast hr
    let k := Encodable.encode (q,r)
    have hseen : q ≤ rationalLowerBound (k+1) := by
      simp only [rationalLowerBound, k, Encodable.encodek, htest]
      exact le_max_right _ _
    filter_upwards [eventually_ge_atTop (k+1)] with n hn
    exact lt_of_lt_of_le haq (by exact_mod_cast hseen.trans (rationalLowerBound_mono hn))
  · intro b hb
    exact Eventually.of_forall fun n ↦ (rationalLowerBound_le n).trans_lt hb

end SquareSite.Star
