module

public import SquareSite.Escape

/-! Sharpness of the phase transition for site percolation on the square lattice, by the
Duminil-Copin–Tassion argument with `exitCost` as `φ_p(S)`.

* If every finite rooted domain has at least one expected exit on an interval `(q, r)`,
  then `θ(r) > 0`.
* Hence `p_c` is the supremum of parameters admitting a finite domain with fewer than one
  expected exit, and below `p_c` the one-arm probability decays exponentially. In particular
  `n * clusterTail n p → 0` for every `p < p_c`, unconditionally. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators unitInterval Topology

namespace SquareSite

/-- Integrated form of the differential inequality `(1-p) g' ≥ 1 - g`. -/
theorem escProb_integrated {q r : unitInterval} (hqr : q < r)
    (hcost : ∀ c : unitInterval, q < c → c < r →
      ∀ S : Finset Site, S ⊆ ball (n+1) → (0,0) ∈ S → 1 ≤ exitCost S (c : ℝ)) :
    ((r : ℝ) - q) * (1 - escProb r n) ≤ escProb r n := by
  let V := ball (n+2)
  let G := cylPoly V (escapeProp n)
  let G' := fun y : ℝ ↦ ∑ x ∈ V, ∑ b ∈ pivMasks V (escapeProp n) x,
    y ^ b.card * (1 - y) ^ (V \ insert x b).card
  have hd : ∀ y, HasDerivAt G (G' y) y := fun y ↦ cylPoly_hasDerivAt (escapeProp_increasing n) y
  have hqr' : (q : ℝ) < r := hqr
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope G G' hqr'
    (fun y _ ↦ (hd y).continuousAt.continuousWithinAt) (fun y _ ↦ hd y)
  have c0 : 0 ≤ c := le_trans q.2.1 hc.1.le
  have c1 : c ≤ 1 := le_trans hc.2.le r.2.2
  let cu : unitInterval := ⟨c, c0, c1⟩
  have hqc : q < cu := hc.1
  have hcr : cu < r := hc.2
  have piv := pivotal_sum_lower cu n (hcost cu hqc hcr)
  have hpoly : ∑ x ∈ V, marks.real {u | closedPivotal (escapeProp n) x (occupiedAt cu u)} =
      (1 - c) * G' c := by
    rw [russo_pivotal_sum]
    apply Finset.sum_congr rfl
    intro x hx
    exact cyl_mass (closedPivotal_dependsOnly (escapeProp_dependsOnly n) hx) cu
  rw [hpoly] at piv
  have G'0 : 0 ≤ G' c := Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun b _ ↦
    mul_nonneg (pow_nonneg c0 _) (pow_nonneg (sub_nonneg.mpr c1) _)
  have hmono : escProb cu n ≤ escProb r n := escProb_mono n hcr.le
  have hGr : escProb r n = G r := escProb_eq_poly r n
  have hGq : escProb q n = G q := escProb_eq_poly q n
  have hq0 : 0 ≤ escProb q n := measureReal_nonneg
  have hdiff : G' c * ((r : ℝ) - q) = G r - G q := by
    rw [hslope]
    field_simp [(sub_pos.mpr hqr').ne']
  have h1 : 1 - escProb r n ≤ G' c := by nlinarith
  nlinarith

/-- Translation invariance: escaping from the origin needs an open neighbour whose cluster
has more than `n` sites. -/
theorem escProb_le_clusterTail (p : unitInterval) (n : ℕ) :
    escProb p n ≤ 4 * clusterTail n p := by
  let shift := fun (w : Site) (u : Ranks) (v : Site) ↦ u (w + v)
  have sub : {u : Ranks | escapeProp n (occupiedAt p u)} ⊆
      ⋃ w ∈ neighbors (0,0), shift w ⁻¹' clusterSizeEvent p n := by
    intro u hu
    change Escapes (occupiedAt p u) n (0,0) at hu
    cases hu with
    | out h => exact absurd (origin_mem_ball _) h
    | @step _ w hw ho he =>
      simp only [mem_iUnion]
      refine ⟨w, hw, ?_⟩
      let ow := occupiedAt p (shift w u)
      have key : ∀ y, Escapes (occupiedAt p u) n y → Reach ow (y - w) →
          ∃ z, z ∉ ball (n+1) ∧ Reach ow (z - w) := by
        intro y hy
        induction hy with
        | @out y h => exact fun hr ↦ ⟨y, h, hr⟩
        | @step y y' hyy ho' _ ih =>
          intro hr
          apply ih
          apply Reach.step hr (neighbors_sub' w hyy)
          change occupiedAt p u (w + (y' - w)) = true
          simpa using ho'
      have base : Reach ow (w - w) := by
        rw [sub_self]
        apply Reach.origin
        change occupiedAt p u (w + (0,0)) = true
        have e : w + ((0,0) : Site) = w := by ext <;> simp
        rw [e]
        exact ho
      obtain ⟨z, hz, hr⟩ := key w he base
      change ∃ s : Finset Site, n < s.card ∧ ∀ z ∈ s, Reach ow z
      rw [cluster_larger_iff]
      by_contra hsmall
      have hs : stops ow n := by
        by_contra h
        exact hsmall (card_reached_of_not_stops h)
      have hzr := mem_reached_of_stops hs hr
      have hball := reached_mono_sites (o' := fun _ ↦ true) (fun _ _ ↦ rfl) n hzr
      have hw1 : w ∈ ball 1 := by
        have := neighbor_mem_ball (origin_mem_ball 0) hw
        simpa using this
      have := ball_add hball hw1
      exact hz (by simpa using this)
  have hmp : ∀ w, MeasurePreserving (shift w) marks marks := by
    intro w
    refine ⟨Measurable.of_eval fun v ↦ measurable_pi_apply _, ?_⟩
    exact Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : Site ↦ (volume : Measure unitInterval)) (f := fun v ↦ w+v)
      (fun _ _ h ↦ add_left_cancel h)
  calc escProb p n ≤ marks.real (⋃ w ∈ neighbors (0,0), shift w ⁻¹' clusterSizeEvent p n) :=
        measureReal_mono sub (measure_ne_top _ _)
    _ ≤ ∑ w ∈ neighbors (0,0), marks.real (shift w ⁻¹' clusterSizeEvent p n) :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ _w ∈ neighbors (0,0), clusterTail n p := by
        apply Finset.sum_congr rfl
        intro w _
        rw [(hmp w).measureReal_preimage (clusterSizeEvent_measurable p n).nullMeasurableSet,
          clusterTail_eq_measure]
    _ ≤ 4 * clusterTail n p := by
        rw [Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by rw [clusterTail_eq_measure]; exact measureReal_nonneg)
        have : (neighbors ((0,0) : Site)).card ≤ 4 := Finset.card_le_four
        exact_mod_cast this

/-- Mean-field-type conclusion of the DCT argument: if every finite rooted domain has at
least one expected exit throughout `(q, r)`, then the origin percolates at `r`. -/
theorem theta_pos_of_exitCost_ge_one {q r : unitInterval} (hqr : q < r)
    (hcost : ∀ c : unitInterval, q < c → c < r →
      ∀ S : Finset Site, (0,0) ∈ S → 1 ≤ exitCost S (c : ℝ)) :
    0 < theta r := by
  by_contra hθ
  have hθ0 : theta r = 0 := le_antisymm (not_lt.mp hθ) measureReal_nonneg
  have htail : Tendsto (fun n ↦ clusterTail n r) atTop (𝓝 0) := hθ0 ▸ tendsto_clusterTail r
  have hesc : Tendsto (fun n ↦ escProb r n) atTop (𝓝 0) := by
    apply squeeze_zero (fun n ↦ measureReal_nonneg) (fun n ↦ escProb_le_clusterTail r n)
    simpa using htail.const_mul 4
  have hlow : Tendsto (fun n ↦ ((r : ℝ) - q) * (1 - escProb r n)) atTop (𝓝 ((r : ℝ) - q)) := by
    simpa using (tendsto_const_nhds.sub hesc).const_mul ((r : ℝ) - q)
  have hle := le_of_tendsto_of_tendsto' hlow hesc
    (fun n ↦ escProb_integrated hqr (fun c h1 h2 S _ h0 ↦ hcost c h1 h2 S h0))
  have : (q : ℝ) < r := hqr
  linarith

/-- Parameters admitting a finite rooted domain with fewer than one expected exit. -/
@[expose] def finiteTestSet : Set unitInterval :=
  {p | ∃ D : Finset Site, (0,0) ∈ D ∧ exitCost D (p : ℝ) < 1}

theorem exists_ball_superset (D : Finset Site) : ∃ R, D ⊆ ball R := by
  induction D using Finset.induction_on with
  | empty => exact ⟨0, Finset.empty_subset _⟩
  | @insert z D _ ih =>
    obtain ⟨R, hR⟩ := ih
    obtain ⟨m, hm⟩ : ∃ m : ℕ, z ∈ ball m := by
      rcases z with ⟨x, y⟩
      have hx : ((x, 0) : Site) ∈ ball x.natAbs := by
        induction' h : x.natAbs with k ihk generalizing x
        · have : x = 0 := Int.natAbs_eq_zero.mp h
          subst this; simp [ball_zero]
        · rcases Int.natAbs_eq x with hx | hx
          · have hk : (x - 1).natAbs = k := by omega
            have := neighbor_mem_ball (ihk (x-1) hk)
              (show ((x, 0) : Site) ∈ neighbors (x-1, 0) by simp [neighbors])
            exact this
          · have hk : (x + 1).natAbs = k := by omega
            exact neighbor_mem_ball (ihk (x+1) hk)
              (show ((x, 0) : Site) ∈ neighbors (x+1, 0) by simp [neighbors])
      have hy : ((0, y) : Site) ∈ ball y.natAbs := by
        induction' h : y.natAbs with k ihk generalizing y
        · have : y = 0 := Int.natAbs_eq_zero.mp h
          subst this; simp [ball_zero]
        · rcases Int.natAbs_eq y with hy | hy
          · have hk : (y - 1).natAbs = k := by omega
            exact neighbor_mem_ball (ihk (y-1) hk)
              (show ((0, y) : Site) ∈ neighbors (0, y-1) by simp [neighbors])
          · have hk : (y + 1).natAbs = k := by omega
            exact neighbor_mem_ball (ihk (y+1) hk)
              (show ((0, y) : Site) ∈ neighbors (0, y+1) by simp [neighbors])
      exact ⟨_, by simpa using ball_add hx hy⟩
    refine ⟨max R m, Finset.insert_subset (ball_mono (le_max_right _ _) hm)
      (hR.trans (ball_mono (le_max_left _ _)))⟩

theorem finiteTestSet_le_critical {p : unitInterval} (hp : p ∈ finiteTestSet) :
    p ≤ criticalProbability := by
  obtain ⟨D, hd, hc⟩ := hp
  exact (finite_exit_criterion D hd p hc).2

/-- Sharpness: the critical point is the supremum of finitely testable parameters. -/
theorem critical_eq_sSup_finiteTestSet : criticalProbability = sSup finiteTestSet := by
  apply le_antisymm
  · by_contra h
    push Not at h
    set a : ℝ := (sSup finiteTestSet : unitInterval)
    set b : ℝ := (criticalProbability : unitInterval)
    have hab : a < b := h
    have a0 : 0 ≤ a := (sSup finiteTestSet).2.1
    have b1 : b ≤ 1 := criticalProbability.2.2
    let q : unitInterval := ⟨(2*a+b)/3, by constructor <;> linarith⟩
    let r : unitInterval := ⟨(a+2*b)/3, by constructor <;> linarith⟩
    have hqr : q < r := show (2*a+b)/3 < (a+2*b)/3 by linarith
    have hpos := theta_pos_of_exitCost_ge_one hqr (by
      intro c hqc _ S h0
      by_contra hlt
      push Not at hlt
      have hcS : c ≤ sSup finiteTestSet := le_sSup ⟨S, h0, hlt⟩
      have : (c : ℝ) ≤ a := hcS
      have : (2*a+b)/3 < (c : ℝ) := hqc
      linarith)
    have hrc : criticalProbability ≤ r := sInf_le hpos
    have : b ≤ (a+2*b)/3 := hrc
    linarith
  · exact sSup_le fun p hp ↦ finiteTestSet_le_critical hp

/-- Below the critical point some finite domain has fewer than one expected exit. -/
theorem finite_test_of_lt_critical {p : unitInterval} (hp : p < criticalProbability) :
    ∃ q : unitInterval, p < q ∧ q ∈ finiteTestSet := by
  rw [critical_eq_sSup_finiteTestSet] at hp
  obtain ⟨q, hq, hpq⟩ := lt_sSup_iff.mp hp
  exact ⟨q, hpq, hq⟩

/-- Exponential decay of the one-arm probability below the critical point. -/
theorem one_arm_exponential_decay {p : unitInterval} (hp : p < criticalProbability) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∃ K : ℕ, 0 < K ∧ ∀ N : ℕ, farProb p N ≤ c ^ (N / K) := by
  obtain ⟨q, hpq, D, hd, hc⟩ := finite_test_of_lt_critical hp
  obtain ⟨R, hR⟩ := exists_ball_superset D
  refine ⟨exitCost D (q : ℝ), exitCost_nonneg hd q, hc, R+1, Nat.succ_pos R, fun N ↦ ?_⟩
  refine le_trans ?_ (farProb_le_pow hd hR q N)
  apply measureReal_mono _ (measure_ne_top _ _)
  rintro u ⟨z, hz, hr⟩
  refine ⟨z, hz, hr.mono_occupied fun v hv ↦ ?_⟩
  exact decide_eq_true (le_trans (of_decide_eq_true hv) hpq.le)

/-- The subcritical cluster-tail estimate assumed by the conditional targets. -/
theorem subcritical_tail_estimate :
    ∀ p < criticalProbability, Tendsto (fun n : ℕ ↦ (n : ℝ) * clusterTail n p) atTop (𝓝 0) := by
  intro p hp
  obtain ⟨q, hpq, D, hd, hc⟩ := finite_test_of_lt_critical hp
  obtain ⟨R, hR⟩ := exists_ball_superset D
  apply squeeze_zero (fun n ↦ mul_nonneg (Nat.cast_nonneg _)
    (by rw [clusterTail_eq_measure]; exact measureReal_nonneg)) _ (tail_decay_of_exitCost hd hR hc)
  intro n
  exact mul_le_mul_of_nonneg_left (clusterTail_mono n hpq.le) (Nat.cast_nonneg _)

end SquareSite
