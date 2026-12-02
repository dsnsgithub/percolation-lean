module

public import SquareSite.Duality.Rectangle
public import SquareSite.Duality.Exclusion
public import SquareSite.Duality.MatchingBasics
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Tactic.Linarith

/-! # Crossing probabilities and the duality `p_c + p_c* = 1` from crossing estimates

* `crossProb p n`: probability of an open nearest-neighbour left-right crossing of the square
  board `[0,n]²` at density `p`.
* `starCrossProb q n`: probability of an open bottom-top crossing of `[0,n]²` in the matching
  graph at density `q`.

Unconditionally: `crossProb p n + starCrossProb (1-p) n = 1` for all `p` and `n`
(`crossProb_add_starCrossProb`), from the two halves of the rectangle duality, the symmetry
`u ↦ 1-u` of the uniform marks, and the fact that ties `u z = p` have probability zero.

Conditionally on the standard crossing estimates of the two models (supercritical crossings
have probability tending to one, subcritical ones to zero), the critical probabilities add to
one. Each half uses only one of the two estimates for each model. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology unitInterval

namespace SquareSite.Duality

open SquareSite.Comparison

theorem openStep_congr {c c' : Site → Bool} {m n : ℕ} (h : ∀ z, inBoard m n z → c z = c' z)
    {u v : Site} (hs : openStep c m n u v) : openStep c' m n u v :=
  ⟨hs.1, hs.2.1, (h v hs.2.1) ▸ hs.2.2⟩

theorem closedStarStep_congr {c c' : Site → Bool} {m n : ℕ}
    (h : ∀ z, inBoard m n z → c z = c' z) {u v : Site} (hs : closedStarStep c m n u v) :
    closedStarStep c' m n u v :=
  ⟨hs.1, hs.2.1, (h v hs.2.1) ▸ hs.2.2⟩

theorem openCrossingLR_congr {c c' : Site → Bool} {m n : ℕ}
    (h : ∀ z, inBoard m n z → c z = c' z) : openCrossingLR c m n → openCrossingLR c' m n := by
  rintro ⟨a, b, ha, ha0, hac, hb, hab⟩
  exact ⟨a, b, ha, ha0, (h a ha) ▸ hac, hb,
    Relation.ReflTransGen.mono (fun _ _ hs ↦ openStep_congr h hs) _ _ hab⟩

theorem closedStarCrossingBT_congr {c c' : Site → Bool} {m n : ℕ}
    (h : ∀ z, inBoard m n z → c z = c' z) :
    closedStarCrossingBT c m n → closedStarCrossingBT c' m n := by
  rintro ⟨a, b, ha, ha0, hac, hb, hab⟩
  exact ⟨a, b, ha, ha0, (h a ha) ▸ hac, hb,
    Relation.ReflTransGen.mono (fun _ _ hs ↦ closedStarStep_congr h hs) _ _ hab⟩

/-- The board as a finset. -/
def boardFS (m n : ℕ) : Finset Site := Finset.Icc (0 : ℤ) m ×ˢ Finset.Icc (0 : ℤ) n

theorem mem_boardFS {m n : ℕ} {z : Site} : z ∈ boardFS m n ↔ inBoard m n z := by
  simp [boardFS, inBoard, and_assoc]

/-- Events determined by the colours on the board are measurable. -/
theorem measurableSet_board {m n : ℕ} {P : (Site → Bool) → Prop}
    (hP : ∀ c c', (∀ z, inBoard m n z → c z = c' z) → P c → P c')
    {g : unitInterval → Bool} (hg : Measurable g) :
    MeasurableSet {u : Ranks | P (fun z ↦ g (u z))} := by
  classical
  let B := boardFS m n
  let φ : Ranks → (B → Bool) := fun u z ↦ g (u z.1)
  have hφ : Measurable φ := Measurable.of_eval fun z ↦ hg.comp (measurable_pi_apply z.1)
  let ext : (B → Bool) → Site → Bool := fun f z ↦ if h : z ∈ B then f ⟨z, h⟩ else false
  have hset : {u : Ranks | P (fun z ↦ g (u z))} = φ ⁻¹' {f | P (ext f)} := by
    ext u
    have hag : ∀ z, inBoard m n z → g (u z) = ext (φ u) z := by
      intro z hz
      have hz' : z ∈ B := mem_boardFS.2 hz
      simp [ext, φ, hz']
    exact ⟨hP _ _ hag, hP _ _ fun z hz ↦ (hag z hz).symm⟩
  rw [hset]
  exact hφ (Set.to_countable _).measurableSet

theorem measurable_occ (p : unitInterval) : Measurable fun x : unitInterval ↦ decide (x ≤ p) :=
  measurable_to_countable' fun b ↦ by
    cases b
    · have : (fun x : unitInterval ↦ decide (x ≤ p)) ⁻¹' {false} = {x | p < x} := by
        ext x; simp
      rw [this]; exact measurableSet_lt measurable_const measurable_id
    · have : (fun x : unitInterval ↦ decide (x ≤ p)) ⁻¹' {true} = {x | x ≤ p} := by
        ext x; simp
      rw [this]; exact measurableSet_le measurable_id measurable_const

theorem measurable_star (q : unitInterval) : Measurable fun x : unitInterval ↦ !decide (x ≤ q) :=
  measurable_to_countable' fun b ↦ by
    cases b
    · have : (fun x : unitInterval ↦ !decide (x ≤ q)) ⁻¹' {false} = {x | x ≤ q} := by
        ext x; simp
      rw [this]; exact measurableSet_le measurable_id measurable_const
    · have : (fun x : unitInterval ↦ !decide (x ≤ q)) ⁻¹' {true} = {x | q < x} := by
        ext x; simp
      rw [this]; exact measurableSet_lt measurable_const measurable_id

/-- Exactly one of the two crossings occurs, so their probabilities add to one. -/
theorem crossProb_add_closed (p : unitInterval) (n : ℕ) :
    crossProb p n + marks.real {u | closedStarCrossingBT (occupiedAt p u) n n} = 1 := by
  have hm : MeasurableSet {u : Ranks | openCrossingLR (occupiedAt p u) n n} :=
    measurableSet_board (P := fun c ↦ openCrossingLR c n n)
      (fun c c' h ↦ openCrossingLR_congr h) (measurable_occ p)
  have hc : {u : Ranks | closedStarCrossingBT (occupiedAt p u) n n} =
      {u : Ranks | openCrossingLR (occupiedAt p u) n n}ᶜ := by
    ext u
    simp only [mem_ofPred_eq, mem_compl_iff]
    constructor
    · exact fun h h' ↦ crossing_exclusion _ n n ⟨h', h⟩
    · exact fun h ↦ (crossing_dichotomy _ n n).resolve_left h
  rw [hc, measureReal_compl hm, probReal_univ, crossProb]
  ring

/-- Ties have probability zero. -/
theorem tie_null (p : unitInterval) (s : Finset Site) :
    marks (⋃ z ∈ s, {u : Ranks | u z = p}) = 0 := by
  refine (measure_biUnion_null_iff s.countable_toSet).2 fun z _ ↦ ?_
  have mp : MeasurePreserving (Function.eval z) marks (volume : Measure unitInterval) :=
    measurePreserving_eval_infinitePi (fun _ : Site ↦ (volume : Measure unitInterval)) z
  have : {u : Ranks | u z = p} = Function.eval z ⁻¹' ({p} : Set unitInterval) := rfl
  rw [this, mp.measure_preimage (measurableSet_singleton p).nullMeasurableSet]
  exact measure_singleton p

/-- Reflecting the marks `u ↦ 1-u` preserves the product law. -/
theorem reflect_preserving :
    MeasurePreserving (fun (u : Ranks) z ↦ σ (u z)) marks marks := by
  refine ⟨Measurable.of_eval fun z ↦ unitInterval.measurable_symm.comp (measurable_pi_apply z), ?_⟩
  unfold marks
  rw [Measure.infinitePi_map_pi (fun _ : Site ↦ (volume : Measure unitInterval))
    (fun _ ↦ unitInterval.measurable_symm)]
  congr 1
  funext z
  exact unitInterval.measurePreserving_symm.map_eq

/-- The closed `*`-crossing at density `p` has the law of the open matching crossing at `1-p`. -/
theorem closed_eq_starCrossProb (p : unitInterval) (n : ℕ) :
    marks.real {u | closedStarCrossingBT (occupiedAt p u) n n} = starCrossProb (σ p) n := by
  let E : Set Ranks := {v | closedStarCrossingBT (fun z ↦ !decide (v z ≤ σ p)) n n}
  have hE : MeasurableSet E :=
    measurableSet_board (P := fun c ↦ closedStarCrossingBT c n n)
      (fun c c' h ↦ closedStarCrossingBT_congr h) (measurable_star (σ p))
  have hpre : marks.real ((fun (u : Ranks) z ↦ σ (u z)) ⁻¹' E) = marks.real E := by
    unfold Measure.real
    rw [reflect_preserving.measure_preimage hE.nullMeasurableSet]
  rw [starCrossProb, ← hpre]
  -- the two events differ only on ties
  have hN := tie_null p (boardFS n n)
  unfold Measure.real
  congr 1
  have hag : ∀ u : Ranks, u ∉ (⋃ z ∈ boardFS n n, {u : Ranks | u z = p}) →
      ∀ z, inBoard n n z → occupiedAt p u z = !decide (σ (u z) ≤ σ p) := by
    intro u hu z hz
    simp only [mem_iUnion, not_exists] at hu
    have hne : u z ≠ p := hu z (mem_boardFS.2 hz)
    simp only [occupiedAt, unitInterval.symm_le_symm]
    by_cases h : u z ≤ p
    · have : ¬ p ≤ u z := fun h' ↦ hne (le_antisymm h h')
      simp [h, this]
    · simp [h, le_of_lt (not_le.1 h)]
  refine measure_congr (ae_eq_set.2 ⟨measure_mono_null ?_ hN, measure_mono_null ?_ hN⟩)
  · rintro u ⟨h1, h2⟩
    by_contra hu
    exact h2 (closedStarCrossingBT_congr (hag u hu) h1)
  · rintro u ⟨h1, h2⟩
    by_contra hu
    exact h2 (closedStarCrossingBT_congr (fun z hz ↦ (hag u hu z hz).symm) h1)

/-- **Unconditional finite-volume duality identity.** -/
theorem crossProb_add_starCrossProb (p : unitInterval) (n : ℕ) :
    crossProb p n + starCrossProb (σ p) n = 1 := by
  rw [← closed_eq_starCrossProb]; exact crossProb_add_closed p n

private theorem midpoint_mem (a b : unitInterval) :
    ((a : ℝ) + 1 - b) / 2 ∈ unitInterval := by
  have := a.2; have := b.2
  simp only [Set.mem_Icc] at *
  constructor <;> linarith

/-- **Half of the duality from supercritical crossing estimates.** If above criticality the
left-right crossing probability of squares tends to one for site percolation, and likewise the
bottom-top crossing probability for the matching graph, then `1 ≤ p_c + p_c*`. -/
theorem one_le_critical_add_matching
    (hcross : ∀ p : unitInterval, criticalProbability < p → Tendsto (crossProb p) atTop (𝓝 1))
    (hstar : ∀ q : unitInterval, matchingCritical < q → Tendsto (starCrossProb q) atTop (𝓝 1)) :
    1 ≤ (criticalProbability : ℝ) + (matchingCritical : ℝ) := by
  by_contra hlt
  push Not at hlt
  let p : unitInterval := ⟨_, midpoint_mem criticalProbability matchingCritical⟩
  have h1 : criticalProbability < p := by
    show (criticalProbability : ℝ) < ((criticalProbability : ℝ) + 1 - matchingCritical) / 2
    linarith
  have h2 : matchingCritical < σ p := by
    show (matchingCritical : ℝ) < 1 - ((criticalProbability : ℝ) + 1 - matchingCritical) / 2
    linarith
  have hsum := (hcross p h1).add (hstar (σ p) h2)
  simp only [crossProb_add_starCrossProb] at hsum
  have := tendsto_nhds_unique hsum tendsto_const_nhds
  norm_num at this

/-- **Other half from subcritical crossing estimates.** -/
theorem critical_add_matching_le_one
    (hcross : ∀ p : unitInterval, p < criticalProbability → Tendsto (crossProb p) atTop (𝓝 0))
    (hstar : ∀ q : unitInterval, q < matchingCritical → Tendsto (starCrossProb q) atTop (𝓝 0)) :
    (criticalProbability : ℝ) + (matchingCritical : ℝ) ≤ 1 := by
  by_contra hlt
  push Not at hlt
  let p : unitInterval := ⟨_, midpoint_mem criticalProbability matchingCritical⟩
  have h1 : p < criticalProbability := by
    show ((criticalProbability : ℝ) + 1 - matchingCritical) / 2 < (criticalProbability : ℝ)
    linarith
  have h2 : σ p < matchingCritical := by
    show 1 - ((criticalProbability : ℝ) + 1 - matchingCritical) / 2 < (matchingCritical : ℝ)
    linarith
  have hsum := (hcross p h1).add (hstar (σ p) h2)
  simp only [crossProb_add_starCrossProb] at hsum
  have := tendsto_nhds_unique hsum tendsto_const_nhds
  norm_num at this

/-- **`hdual` from the four standard crossing estimates.** -/
theorem critical_duality_of_crossing_estimates
    (hsup : ∀ p : unitInterval, criticalProbability < p → Tendsto (crossProb p) atTop (𝓝 1))
    (hsub : ∀ p : unitInterval, p < criticalProbability → Tendsto (crossProb p) atTop (𝓝 0))
    (hsup' : ∀ q : unitInterval, matchingCritical < q → Tendsto (starCrossProb q) atTop (𝓝 1))
    (hsub' : ∀ q : unitInterval, q < matchingCritical → Tendsto (starCrossProb q) atTop (𝓝 0)) :
    (criticalProbability : ℝ) + (matchingCritical : ℝ) = 1 :=
  le_antisymm (critical_add_matching_le_one hsub hsub') (one_le_critical_add_matching hsup hsup')

end SquareSite.Duality
