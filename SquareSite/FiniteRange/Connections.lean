module

public import SquareSite.FiniteRange.Infinite
public import SquareSite.FiniteRange.Convolution

/-! A finite exit witness gives summable infinite-volume connection probabilities. -/

public section

open Set MeasureTheory

namespace SquareSite.FiniteRange

variable {N : Neighbours}

@[expose] noncomputable def connectivity (N : Neighbours) (p : unitInterval) (z : Site) : ℝ :=
  marks.real {u | Path N (occupiedAt p u) z}

private theorem connection_exit_bound (shift : ∀ t {v w}, w ∈ N v → w-t ∈ N (v-t)) (d : Finset Site) (hd : (0,0) ∈ d) (p : unitInterval) (z : Site) :
    connectivity N p z ≤ (if z ∈ d then 1 else 0) +
      ∑ k ∈ animals N d, ∑ x ∈ exits N d k,
        marks.real (pattern p (exposed N d k) k) * connectivity N p (z-x) := by
  classical
  by_cases hzd : z ∈ d
  · rw [ite_eq_left hzd]
    apply (show connectivity N p z ≤ 1 from measureReal_le_one).trans
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg measureReal_nonneg measureReal_nonneg)
  rw [ite_eq_right hzd, zero_add]
  let event := fun (k : Finset Site) (x : Site) ↦ pattern p (exposed N d k) k ∩
    {u : Ranks | z-x ∈ residual N (occupiedAt p u) (exposed N d k) x}
  have cover : {u | Path N (occupiedAt p u) z} ⊆ ⋃ k ∈ animals N d, ⋃ x ∈ exits N d k, event k x := by
    intro u hu
    have hr : Path N (occupiedAt p u) z := hu
    obtain h | ⟨x,hx,hrem⟩ := reached_after_exit shift hd hr
    · exact False.elim (hzd (inside_subset _ _ h))
    · simp only [mem_iUnion]
      exact ⟨_, actual_rootedAnimal hd hr.origin_open, x, hx, actual_pattern d p u, hrem⟩
  calc
    _ ≤ marks.real (⋃ k ∈ animals N d, ⋃ x ∈ exits N d k, event k x) :=
      measureReal_mono cover (measure_ne_top _ _)
    _ ≤ ∑ k ∈ animals N d, marks.real (⋃ x ∈ exits N d k, event k x) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ animals N d, ∑ x ∈ exits N d k, marks.real (event k x) :=
      Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _
    _ ≤ _ := Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun x _ ↦
      pattern_residual_bound p _ k x (fun o ↦ Path N o (z-x))
        (fun h hreach ↦ Path.mono h hreach) (path_event_measurable N p _)

theorem summable_connectivity (shift : ∀ t {v w}, w ∈ N v → w-t ∈ N (v-t))
    (d : Finset Site) (hd : (0,0) ∈ d) (p : unitInterval) (hcost : potential N d p < 1) :
    Summable (connectivity N p) := by
  apply summable_of_sum_le (c := d.card / (1-potential N d p)) (fun _ ↦ measureReal_nonneg)
  exact translated_sum_bound (connectivity N p) (fun _ ↦ measureReal_le_one) d (animals N d)
    (exits N d) (fun k ↦ marks.real (pattern p (exposed N d k) k)) (fun _ ↦ measureReal_nonneg)
    _ (potential_by_clusters d hd p) hcost (connection_exit_bound shift d hd p)

end SquareSite.FiniteRange
