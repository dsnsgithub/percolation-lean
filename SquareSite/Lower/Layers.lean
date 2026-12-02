module

public import SquareSite.Core.Base
public import SquareSite.Core.FiniteClusters
public import Mathlib.Probability.Independence.InfinitePi

/-! Transporting a percolating two-layer configuration to the matching lattice. -/

public section

open MeasureTheory Set

namespace SquareSite.Comparison

private def fromMatching (z : Site) : LayerSite :=
  let k := z.2-z.1
  ((z.1+k/2,k/2), ⟨(k%2).toNat, by omega⟩)

private def layerEquiv : LayerSite ≃ Site where
  toFun := layerCoordinates
  invFun := fromMatching
  left_inv := by
    rintro ⟨⟨x,y⟩, ⟨j,hj⟩⟩
    ext <;> dsimp [fromMatching, layerCoordinates] <;> omega
  right_inv := by
    rintro ⟨a,b⟩
    ext <;> dsimp [fromMatching, layerCoordinates] <;> omega

private theorem adjacent_image {a b : LayerSite} (h : layerAdjacent a b) :
    matchingAdjacent (layerCoordinates a) (layerCoordinates b) := by
  rcases a with ⟨⟨x,y⟩, i⟩
  rcases b with ⟨⟨z,w⟩, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [layerAdjacent, forwardCross, neighbors, matchingAdjacent, layerCoordinates, Prod.ext_iff] at * <;>
    omega

theorem layer_embedding : Function.Bijective layerCoordinates ∧
    ∀ a b, layerAdjacent a b → matchingAdjacent (layerCoordinates a) (layerCoordinates b) :=
  ⟨layerEquiv.bijective, fun _ _ h ↦ adjacent_image h⟩

private def pullRanks : Ranks ≃ᵐ LayerRanks where
  toFun u v := u (layerEquiv v)
  invFun u z := u (layerEquiv.symm z)
  left_inv u := by funext z; exact congrArg u (layerEquiv.apply_symm_apply z)
  right_inv u := by funext v; exact congrArg u (layerEquiv.symm_apply_apply v)
  measurable_toFun := Measurable.of_eval fun v ↦ measurable_pi_apply _
  measurable_invFun := Measurable.of_eval fun z ↦ measurable_pi_apply _

/-- Relabelling the independent square-lattice marks gives the full independent
product law on the two-layer column sites. -/
theorem layer_product_law : marks.map (fun (u : Ranks) v ↦ u (layerCoordinates v)) = layerMarks :=
  Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Site ↦ (volume : Measure unitInterval))
    layerEquiv.injective

/-- The probability of an infinite open cluster from the lower origin in the column
graph is bounded by the matching-lattice origin probability at the same density. -/
theorem layer_le_matching (p : unitInterval) : layerTheta p ≤ matchingTheta p := by
  let start : LayerSite := ((0,0),0)
  have sub : pullRanks ⁻¹' graphPercolates layerAdjacent start p ⊆
      graphPercolates matchingAdjacent (0,0) p := by
    intro u hu
    change (Set.ofPred (openPath layerAdjacent (fun v ↦ u (layerCoordinates v) ≤ p) start)).Infinite at hu
    apply (hu.image layerEquiv.injective.injOn).mono
    rintro z ⟨a, ha, rfl⟩
    obtain ⟨hr, hpath⟩ := ha
    refine ⟨hr, ?_⟩
    exact Relation.ReflTransGen.lift
      (r := fun a b ↦ layerAdjacent a b ∧ u (layerCoordinates b) ≤ p)
      (p := fun a b ↦ matchingAdjacent a b ∧ u b ≤ p) layerCoordinates
      (fun _ _ he ↦ And.intro (adjacent_image he.1) he.2) start a hpath
  have mp : MeasurePreserving pullRanks marks layerMarks := ⟨pullRanks.measurable, layer_product_law⟩
  unfold layerTheta matchingTheta
  calc
    _ = marks.real (pullRanks ⁻¹' graphPercolates layerAdjacent start p) :=
      congrArg ENNReal.toReal (mp.measure_preimage_emb pullRanks.measurableEmbedding _).symm
    _ ≤ _ := measureReal_mono sub (measure_ne_top _ _)

/-- The two outstanding hypotheses in the comparison reduction are the matching
identity for the critical probabilities and the transfer from the exploration. -/
theorem lower_of_layer_transfer (q p : unitInterval) (hpq : (q : ℝ) + (p : ℝ) = 1)
    (hdual : (criticalProbability : ℝ) + (matchingCritical : ℝ) = 1)
    (htransfer : 0 < theta q → 0 < layerTheta p) : q ≤ criticalProbability := by
  by_cases hq : 0 < theta q
  · have hm : 0 < matchingTheta p := (htransfer hq).trans_le (layer_le_matching p)
    have hc : matchingCritical ≤ p := sInf_le (s := {s | 0 < matchingTheta s}) hm
    change (matchingCritical : ℝ) ≤ (p : ℝ) at hc
    change (q : ℝ) ≤ (criticalProbability : ℝ)
    linarith
  · apply le_sInf
    intro r hr
    by_contra! h
    exact hq ((show 0 < theta r from hr).trans_le (theta_mono h.le))

end SquareSite.Comparison
