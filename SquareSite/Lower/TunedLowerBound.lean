module

public import SquareSite.Core.Base
import SquareSite.Core.FiniteClusters
import SquareSite.Duality.Zhang
import SquareSite.Lower.DFSPosterior
import SquareSite.Lower.LayerCylinders

/-! ### Tuned lower bound `0.5592361 ≤ p_c`

Packages the finite-volume DFS coupled tree posterior (`DFSPosterior.sum_hidden_coupledWeight`)
and its deterministic cluster-transfer certificate (`DFS.dfsCoupledTree_certificate`) into a
`FiniteConditionedCouplings` witness at `q₀ = 5592361 / 10000000`, and applies
`Comparison.lower_of_finite_conditioned` together with Zhang's duality inequality. -/

open MeasureTheory Set
open scoped BigOperators ENNReal unitInterval

namespace SquareSite.Comparison.DFS

private def q₀I : unitInterval :=
  ⟨(Local.q₀Rat : ℝ), by norm_num [Local.q₀Rat]⟩

private def p₀I : unitInterval :=
  ⟨1 - (Local.q₀Rat : ℝ), by norm_num [Local.q₀Rat]⟩

private theorem hpq₀ : (q₀I : ℝ) + (p₀I : ℝ) = 1 := by
  simp [q₀I, p₀I]

private theorem hp₀_pos : 0 < (p₀I : ℝ) := by
  norm_num [p₀I, Local.q₀Rat]

private theorem finset_prod_ofReal {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, ENNReal.ofReal (f i)) = ENNReal.ofReal (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ENNReal.ofReal_mul (hf i (Finset.mem_insert_self i s))]

private theorem measure_sum_apply_set {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (m : ι → Measure α) (S : Set α) :
    (∑ i ∈ s, m i) S = ∑ i ∈ s, m i S := by
  simp

private theorem measure_map_finset_sum {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (m : ι → Measure α) {f : α → β} (hf : Measurable f) :
    (∑ i ∈ s, m i).map f = ∑ i ∈ s, (m i).map f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Measure.map_add _ _ hf, ih, Finset.sum_insert hi]

private theorem finset_sum_smul_measure {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (c : ι → ℝ≥0∞) (μ : Measure α) :
    (∑ i ∈ s, c i • μ) = (∑ i ∈ s, c i) • μ := by
  refine Measure.ext fun S _ ↦ ?_
  simp [Finset.sum_mul]

private theorem sum_restrict_eq_of_partition {α β : Type*} [MeasurableSpace α]
    (m : Measure α) (T : Finset β) (P : β → Set α)
    (hm : ∀ b ∈ T, MeasurableSet (P b))
    (hdisj : (T : Set β).PairwiseDisjoint P)
    (hcov : (⋃ b ∈ T, P b) = Set.univ) :
    ∑ b ∈ T, m.restrict (P b) = m := by
  refine Measure.ext fun S hS ↦ ?_
  rw [measure_sum_apply_set]
  have hdisjS : (T : Set β).PairwiseDisjoint fun b ↦ S ∩ P b := fun a ha b hb hab ↦
    (hdisj ha hb hab).mono Set.inter_subset_right Set.inter_subset_right
  have hmS : ∀ b ∈ T, MeasurableSet (S ∩ P b) := fun b hb ↦ hS.inter (hm b hb)
  have hcovS : (⋃ b ∈ T, S ∩ P b) = S := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨_, _, hx, _⟩; exact hx
    · intro hx
      have hxU : x ∈ ⋃ b ∈ T, P b := hcov ▸ Set.mem_univ x
      obtain ⟨b, hbT, hxb⟩ := Set.mem_iUnion₂.mp hxU
      exact ⟨b, hbT, hx, hxb⟩
  calc
    ∑ b ∈ T, m.restrict (P b) S
      = ∑ b ∈ T, m (S ∩ P b) := Finset.sum_congr rfl fun b _ ↦ Measure.restrict_apply hS
    _ = m (⋃ b ∈ T, S ∩ P b) := (measure_biUnion_finset hdisjS hmS).symm
    _ = m S := by rw [hcovS]

private theorem ae_finset_sum_measure {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (m : ι → Measure α) (p : α → Prop)
    (hp : ∀ i ∈ s, ∀ᵐ x ∂m i, p x) : ∀ᵐ x ∂(∑ i ∈ s, m i), p x := by
  simpa [ae_iff] using hp

private theorem ae_smul_measure {α : Type*} [MeasurableSpace α] (c : ℝ≥0∞) (μ : Measure α)
    {p : α → Prop} (hp : ∀ᵐ x ∂μ, p x) : ∀ᵐ x ∂(c • μ), p x := by
  rw [ae_iff, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ae_iff.mp hp, mul_zero]

private theorem ae_restrict_mem' {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {S : Set α} (hS : MeasurableSet S) : ∀ᵐ x ∂(μ.restrict S), x ∈ S := by
  rw [ae_iff]
  change (μ.restrict S) Sᶜ = 0
  rw [Measure.restrict_apply hS.compl, Set.compl_inter_self, measure_empty]

private theorem pattern_disjoint (p : unitInterval) (S : Finset Site) :
    ((S.powerset : Finset (Finset Site)) : Set (Finset Site)).PairwiseDisjoint (pattern p S) := by
  intro a ha b hb hab
  apply Set.disjoint_left.mpr
  intro u hua hub
  apply hab
  ext z
  by_cases hz : z ∈ S
  · simpa using (pattern_mem.mp hua z hz).symm.trans (pattern_mem.mp hub z hz)
  · exact iff_of_false (fun h ↦ hz (Finset.mem_powerset.mp ha h))
      (fun h ↦ hz (Finset.mem_powerset.mp hb h))

private theorem iUnion_pattern (p : unitInterval) (S : Finset Site) :
    (⋃ a ∈ S.powerset, pattern p S a) = Set.univ := by
  classical
  apply Set.eq_univ_iff_forall.mpr
  intro u
  refine Set.mem_iUnion₂.mpr ⟨S.filter fun z ↦ occupiedAt p u z = true, ?_, ?_⟩
  · exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  · exact pattern_mem.mpr fun z hz ↦ by simp [hz]

private theorem marks_pattern_eq (n : ℕ) {ξ : Finset Site} (hξ : ξ ⊆ Posterior.boxR n) :
    marks (pattern q₀I (Posterior.boxR n) ξ) =
      ENNReal.ofReal (History.prodMass (Local.q₀Rat : ℝ) (Posterior.boxR n) ξ) := by
  rw [← ENNReal.ofReal_toReal (measure_ne_top marks _), ← measureReal_def,
    pattern_mass q₀I hξ, History.prodMass_eq (Local.q₀Rat : ℝ) hξ]
  simp [q₀I]

private theorem prodMass_q₀_pos (R ξ : Finset Site) :
    0 < History.prodMass (Local.q₀Rat : ℝ) R ξ := by
  unfold History.prodMass
  refine Finset.prod_pos fun _ _ ↦ ?_
  split_ifs <;> norm_num [Local.q₀Rat]

private def layerBoxPattern (p : unitInterval) (S η : Finset LayerSite) : Set LayerRanks :=
  (S : Set LayerSite).pi fun v ↦ if v ∈ η then Set.Iic p else Set.Ioi p

private theorem layerBoxPattern_mem {p : unitInterval} {S η : Finset LayerSite} {w : LayerRanks} :
    w ∈ layerBoxPattern p S η ↔ ∀ v ∈ S, (w v ≤ p ↔ v ∈ η) := by
  simp only [layerBoxPattern, Set.mem_pi, Finset.mem_coe]
  refine forall₂_congr fun v _ ↦ ?_
  by_cases h : v ∈ η <;> simp [h, not_le]

private theorem layerBoxPattern_measurable (p : unitInterval) (S η : Finset LayerSite) :
    MeasurableSet (layerBoxPattern p S η) := by
  apply MeasurableSet.pi S.countable_toSet
  intro _ _
  split <;> measurability

private theorem layerBoxPattern_disjoint (p : unitInterval) (S : Finset LayerSite) :
    ((S.powerset : Finset (Finset LayerSite)) : Set (Finset LayerSite)).PairwiseDisjoint
      (layerBoxPattern p S) := by
  intro a ha b hb hab
  apply Set.disjoint_left.mpr
  intro w hwa hwb
  apply hab
  ext v
  by_cases hv : v ∈ S
  · exact (layerBoxPattern_mem.mp hwa v hv).symm.trans (layerBoxPattern_mem.mp hwb v hv)
  · exact iff_of_false (fun h ↦ hv (Finset.mem_powerset.mp ha h))
      (fun h ↦ hv (Finset.mem_powerset.mp hb h))

private theorem iUnion_layerBoxPattern (p : unitInterval) (S : Finset LayerSite) :
    (⋃ η ∈ S.powerset, layerBoxPattern p S η) = Set.univ := by
  classical
  apply Set.eq_univ_iff_forall.mpr
  intro w
  refine Set.mem_iUnion₂.mpr ⟨S.filter fun v ↦ w v ≤ p, ?_, ?_⟩
  · exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  · exact layerBoxPattern_mem.mpr fun v hv ↦ by simp [hv]

private noncomputable def condLayer : Measure LayerRanks :=
  (layerMarks (rootColumnOpen p₀I))⁻¹ • layerMarks.restrict (rootColumnOpen p₀I)

private theorem rootColumnOpen_measurable (p : unitInterval) :
    MeasurableSet (rootColumnOpen p) := by
  rw [rootColumnOpen_eq]
  refine MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ measurableSet_Iic

private theorem rootColumnOpen_mass_pos : 0 < layerMarks (rootColumnOpen p₀I) := by
  rw [rootColumn_mass]
  exact ENNReal.ofReal_pos.mpr (sq_pos_of_pos hp₀_pos)

private theorem condLayer_isProb : IsProbabilityMeasure condLayer := by
  refine ⟨?_⟩
  rw [condLayer, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  exact ENNReal.inv_mul_cancel rootColumnOpen_mass_pos.ne' (measure_ne_top layerMarks _)

private theorem prodMass_layer_pos (S η : Finset LayerSite) :
    0 < History.prodMass (1 - (Local.q₀Rat : ℝ)) S η := by
  unfold History.prodMass
  refine Finset.prod_pos fun _ _ ↦ ?_
  split_ifs <;> norm_num [Local.q₀Rat]

private theorem condLayer_layerBoxPattern_eq (n : ℕ) (η : Finset LayerSite) :
    condLayer (layerBoxPattern p₀I (Posterior.layerBoxR n) η) =
      ENNReal.ofReal (History.prodMass (1 - (Local.q₀Rat : ℝ)) (Posterior.layerBoxR n) η) := by
  let rootCols : Finset LayerSite := {((0, 0), 0), ((0, 0), 1)}
  have hdisj : Disjoint rootCols (Posterior.layerBoxR n) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have h0 : v.1 = (0, 0) := by
      simp only [rootCols, Finset.mem_insert, Finset.mem_singleton] at hv1
      rcases hv1 with rfl | rfl <;> rfl
    have hmem : v.1 ∈ Posterior.boxR n := (Finset.mem_product.mp hv2).1
    exact Posterior.not_origin_mem_boxR n (h0 ▸ hmem)
  have hinter :
      layerBoxPattern p₀I (Posterior.layerBoxR n) η ∩ rootColumnOpen p₀I =
        ((rootCols ∪ Posterior.layerBoxR n : Finset LayerSite) : Set LayerSite).pi fun v ↦
          if v ∈ η ∪ rootCols then Set.Iic p₀I else Set.Ioi p₀I := by
    ext w
    rw [Set.mem_inter_iff, layerBoxPattern, rootColumnOpen_eq, Finset.coe_union, Set.mem_pi,
      Set.mem_pi, Set.mem_pi]
    simp only [Set.mem_union, Finset.mem_coe]
    constructor
    · rintro ⟨h1, h2⟩ v (hv | hv)
      · have hvo : v ∈ η ∪ rootCols := Finset.mem_union_right _ hv
        simp only [hvo, ↓reduceIte]
        exact h2 v hv
      · have hnot : v ∉ rootCols := Finset.disjoint_right.mp hdisj hv
        simp only [Finset.mem_union, hnot, or_false]
        exact h1 v hv
    · intro h
      refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
      · have hnot : v ∉ rootCols := Finset.disjoint_right.mp hdisj hv
        simpa [hnot] using h v (Or.inr hv)
      · have hvo : v ∈ η ∪ rootCols := Finset.mem_union_right _ hv
        simpa [hvo] using h v (Or.inl hv)
  have hlm :
      layerMarks (layerBoxPattern p₀I (Posterior.layerBoxR n) η ∩ rootColumnOpen p₀I) =
        layerMarks (rootColumnOpen p₀I) *
          ENNReal.ofReal (History.prodMass (1 - (Local.q₀Rat : ℝ)) (Posterior.layerBoxR n) η) := by
    conv_lhs => rw [hinter, layerMarks]
    rw [Measure.infinitePi_pi]
    · rw [Finset.prod_union hdisj]
      have hprod_root :
          (∏ v ∈ rootCols, volume (if v ∈ η ∪ rootCols then Set.Iic p₀I else Set.Ioi p₀I)) =
            layerMarks (rootColumnOpen p₀I) := by
        rw [rootColumnOpen_eq, layerMarks, Measure.infinitePi_pi]
        · refine Finset.prod_congr rfl fun v hv ↦ ?_
          have hvo : v ∈ η ∪ rootCols := Finset.mem_union_right _ hv
          split_ifs
          rfl
        · intro _ _; exact measurableSet_Iic
      have hprod_layer :
          (∏ v ∈ Posterior.layerBoxR n,
              volume (if v ∈ η ∪ rootCols then Set.Iic p₀I else Set.Ioi p₀I)) =
            ENNReal.ofReal (History.prodMass (1 - (Local.q₀Rat : ℝ)) (Posterior.layerBoxR n) η) := by
        have h1 : ∀ v ∈ Posterior.layerBoxR n,
            volume (if v ∈ η ∪ rootCols then Set.Iic p₀I else Set.Ioi p₀I) =
              ENNReal.ofReal
                (if v ∈ η then 1 - (Local.q₀Rat : ℝ) else 1 - (1 - (Local.q₀Rat : ℝ))) := by
          intro v hv
          have hnot : v ∉ rootCols := Finset.disjoint_right.mp hdisj hv
          simp only [Finset.mem_union, hnot, or_false]
          by_cases hvη : v ∈ η
          · simp only [hvη, ↓reduceIte, unitInterval.volume_Iic, p₀I]
          · simp only [hvη, ↓reduceIte, unitInterval.volume_Ioi, p₀I]
        rw [Finset.prod_congr rfl h1, finset_prod_ofReal]
        · rfl
        · intro v _; split_ifs <;> norm_num [Local.q₀Rat]
      rw [hprod_root, hprod_layer]
    · intro _ _; split_ifs <;> measurability
  rw [condLayer, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply (layerBoxPattern_measurable p₀I (Posterior.layerBoxR n) η),
    hlm, ← mul_assoc, ENNReal.inv_mul_cancel rootColumnOpen_mass_pos.ne' (measure_ne_top layerMarks _),
    one_mul]

private noncomputable def μCond (n : ℕ) (ξ : Finset Site) : Measure Ranks :=
  (marks (pattern q₀I (Posterior.boxR n) ξ))⁻¹ • marks.restrict (pattern q₀I (Posterior.boxR n) ξ)

private theorem μCond_isProb (n : ℕ) {ξ : Finset Site} (hξ : ξ ⊆ Posterior.boxR n) :
    IsProbabilityMeasure (μCond n ξ) := by
  refine ⟨?_⟩
  have hpos : marks (pattern q₀I (Posterior.boxR n) ξ) ≠ 0 := by
    rw [marks_pattern_eq n hξ]
    exact (ENNReal.ofReal_pos.mpr (prodMass_q₀_pos _ _)).ne'
  rw [μCond, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  exact ENNReal.inv_mul_cancel hpos (measure_ne_top marks _)

private noncomputable def νCond (n : ℕ) (η : Finset LayerSite) : Measure LayerRanks :=
  (condLayer (layerBoxPattern p₀I (Posterior.layerBoxR n) η))⁻¹ •
    condLayer.restrict (layerBoxPattern p₀I (Posterior.layerBoxR n) η)

private theorem νCond_isProb (n : ℕ) (η : Finset LayerSite) :
    IsProbabilityMeasure (νCond n η) := by
  refine ⟨?_⟩
  have : IsProbabilityMeasure condLayer := condLayer_isProb
  have hpos : condLayer (layerBoxPattern p₀I (Posterior.layerBoxR n) η) ≠ 0 := by
    rw [condLayer_layerBoxPattern_eq n]
    exact (ENNReal.ofReal_pos.mpr (prodMass_layer_pos _ _)).ne'
  rw [νCond, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  exact ENNReal.inv_mul_cancel hpos (measure_ne_top condLayer _)

private noncomputable def cellWeight (n : ℕ) (ξ : Finset Site) (η : Finset LayerSite) : ℝ≥0∞ :=
  ENNReal.ofReal
    (History.prodMass (1 - (Local.q₀Rat : ℝ)) (Posterior.layerBoxR n) η *
      coupledWeight (rootCoupledTree n) (Posterior.boxR n) ξ η)

private noncomputable def coupledMeasure (n : ℕ) : Measure (Ranks × LayerRanks) :=
  ∑ ξ ∈ (Posterior.boxR n).powerset, ∑ η ∈ (Posterior.layerBoxR n).powerset,
    cellWeight n ξ η • ((μCond n ξ).prod (νCond n η))

private theorem coupledMeasure_fst (n : ℕ) :
    (coupledMeasure n).map Prod.fst = marks := by
  rw [coupledMeasure, measure_map_finset_sum _ _ measurable_fst]
  have hinner :
      (∑ ξ ∈ (Posterior.boxR n).powerset,
        (∑ η ∈ (Posterior.layerBoxR n).powerset,
          cellWeight n ξ η • ((μCond n ξ).prod (νCond n η))).map Prod.fst) =
        ∑ ξ ∈ (Posterior.boxR n).powerset, marks.restrict (pattern q₀I (Posterior.boxR n) ξ) := by
    refine Finset.sum_congr rfl fun ξ hξ ↦ ?_
    have hξ' : ξ ⊆ Posterior.boxR n := Finset.mem_powerset.mp hξ
    have : ∀ η, IsProbabilityMeasure (νCond n η) := fun η ↦ νCond_isProb n η
    rw [measure_map_finset_sum _ _ measurable_fst]
    have hterm :
        (∑ η ∈ (Posterior.layerBoxR n).powerset,
          (cellWeight n ξ η • ((μCond n ξ).prod (νCond n η))).map Prod.fst) =
          ∑ η ∈ (Posterior.layerBoxR n).powerset, cellWeight n ξ η • μCond n ξ := by
      refine Finset.sum_congr rfl fun η _ ↦ ?_
      rw [Measure.map_smul _ measurable_fst.aemeasurable]
      congr 1
      exact Measure.fst_prod
    rw [hterm, finset_sum_smul_measure]
    have hsum_w :
        (∑ η ∈ (Posterior.layerBoxR n).powerset, cellWeight n ξ η) =
          marks (pattern q₀I (Posterior.boxR n) ξ) := by
      simp only [cellWeight]
      rw [marks_pattern_eq n hξ', ← ENNReal.ofReal_sum_of_nonneg]
      · rw [sum_hidden_coupledWeight n hξ]
      · intro η _
        exact mul_nonneg (History.prodMass_nonneg (by norm_num [Local.q₀Rat])
          (by norm_num [Local.q₀Rat]) _ _) (coupledWeight_nonneg (dfsCoupledTree_wf n) ξ η)
    have hpos : marks (pattern q₀I (Posterior.boxR n) ξ) ≠ 0 := by
      rw [marks_pattern_eq n hξ']
      exact (ENNReal.ofReal_pos.mpr (prodMass_q₀_pos _ _)).ne'
    rw [hsum_w, μCond, smul_smul, ENNReal.mul_inv_cancel hpos (measure_ne_top marks _), one_smul]
  rw [hinner]
  exact sum_restrict_eq_of_partition marks (Posterior.boxR n).powerset (pattern q₀I (Posterior.boxR n))
    (fun ξ _ ↦ pattern_measurable q₀I _ ξ) (pattern_disjoint q₀I _) (iUnion_pattern q₀I _)

private theorem coupledMeasure_snd (n : ℕ) :
    (coupledMeasure n).map Prod.snd = condLayer := by
  rw [coupledMeasure, Finset.sum_comm, measure_map_finset_sum _ _ measurable_snd]
  have : IsProbabilityMeasure condLayer := condLayer_isProb
  have hinner :
      (∑ η ∈ (Posterior.layerBoxR n).powerset,
        (∑ ξ ∈ (Posterior.boxR n).powerset,
          cellWeight n ξ η • ((μCond n ξ).prod (νCond n η))).map Prod.snd) =
        ∑ η ∈ (Posterior.layerBoxR n).powerset,
          condLayer.restrict (layerBoxPattern p₀I (Posterior.layerBoxR n) η) := by
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    have : IsProbabilityMeasure (νCond n η) := νCond_isProb n η
    rw [measure_map_finset_sum _ _ measurable_snd]
    have hterm :
        (∑ ξ ∈ (Posterior.boxR n).powerset,
          (cellWeight n ξ η • ((μCond n ξ).prod (νCond n η))).map Prod.snd) =
          ∑ ξ ∈ (Posterior.boxR n).powerset, cellWeight n ξ η • νCond n η := by
      refine Finset.sum_congr rfl fun ξ hξ ↦ ?_
      have : IsProbabilityMeasure (μCond n ξ) := μCond_isProb n (Finset.mem_powerset.mp hξ)
      rw [Measure.map_smul _ measurable_snd.aemeasurable]
      congr 1
      exact Measure.snd_prod
    rw [hterm, finset_sum_smul_measure]
    have hsum_w :
        (∑ ξ ∈ (Posterior.boxR n).powerset, cellWeight n ξ η) =
          condLayer (layerBoxPattern p₀I (Posterior.layerBoxR n) η) := by
      simp only [cellWeight]
      rw [condLayer_layerBoxPattern_eq n, ← ENNReal.ofReal_sum_of_nonneg]
      · rw [← Finset.mul_sum, sum_comp_coupledWeight (dfsCoupledTree_wf n)
          (dfsCoupledTree_zeroCol n) η, mul_one]
      · intro ξ _
        exact mul_nonneg (History.prodMass_nonneg (by norm_num [Local.q₀Rat])
          (by norm_num [Local.q₀Rat]) _ _) (coupledWeight_nonneg (dfsCoupledTree_wf n) ξ η)
    have hpos : condLayer (layerBoxPattern p₀I (Posterior.layerBoxR n) η) ≠ 0 := by
      rw [condLayer_layerBoxPattern_eq n]
      exact (ENNReal.ofReal_pos.mpr (prodMass_layer_pos _ _)).ne'
    rw [hsum_w, νCond, smul_smul, ENNReal.mul_inv_cancel hpos (measure_ne_top condLayer _),
      one_smul]
  rw [hinner]
  exact sum_restrict_eq_of_partition condLayer (Posterior.layerBoxR n).powerset
    (layerBoxPattern p₀I (Posterior.layerBoxR n))
    (fun η _ ↦ layerBoxPattern_measurable p₀I _ η) (layerBoxPattern_disjoint p₀I _)
    (iUnion_layerBoxPattern p₀I _)

private theorem coupledMeasure_ae_cluster (n : ℕ) :
    ∀ᵐ x ∂coupledMeasure n, x.1 ∈ clusterSizeEvent q₀I n → x.2 ∈ layerClusterEvent p₀I n := by
  rw [coupledMeasure]
  refine ae_finset_sum_measure _ _ _ fun ξ hξ ↦ ae_finset_sum_measure _ _ _ fun η _ ↦ ?_
  by_cases hcw : coupledWeight (rootCoupledTree n) (Posterior.boxR n) ξ η = 0
  · have hw0 : cellWeight n ξ η = 0 := by simp [cellWeight, hcw]
    rw [hw0, zero_smul]
    simp
  · have hA : ∀ᵐ u ∂μCond n ξ, u ∈ pattern q₀I (Posterior.boxR n) ξ :=
      ae_smul_measure _ _ (ae_restrict_mem' marks (pattern_measurable q₀I (Posterior.boxR n) ξ))
    have hB : ∀ᵐ w ∂νCond n η,
        w ∈ layerBoxPattern p₀I (Posterior.layerBoxR n) η ∩ rootColumnOpen p₀I := by
      have hroot_ae : ∀ᵐ w ∂condLayer, w ∈ rootColumnOpen p₀I :=
        ae_smul_measure _ _ (ae_restrict_mem' layerMarks (rootColumnOpen_measurable p₀I))
      have hbox_ae : ∀ᵐ w ∂condLayer.restrict (layerBoxPattern p₀I (Posterior.layerBoxR n) η),
          w ∈ layerBoxPattern p₀I (Posterior.layerBoxR n) η :=
        ae_restrict_mem' condLayer (layerBoxPattern_measurable p₀I (Posterior.layerBoxR n) η)
      exact ae_smul_measure _ _ (hbox_ae.and (ae_restrict_of_ae hroot_ae))
    have hμB : IsProbabilityMeasure (μCond n ξ) := μCond_isProb n (Finset.mem_powerset.mp hξ)
    have hνB : IsProbabilityMeasure (νCond n η) := νCond_isProb n η
    have hm_prod :
        MeasurableSet {x : Ranks × LayerRanks |
          x.1 ∈ pattern q₀I (Posterior.boxR n) ξ ∧
          x.2 ∈ layerBoxPattern p₀I (Posterior.layerBoxR n) η ∩ rootColumnOpen p₀I} :=
      (pattern_measurable q₀I (Posterior.boxR n) ξ).prod
        ((layerBoxPattern_measurable p₀I (Posterior.layerBoxR n) η).inter
          (rootColumnOpen_measurable p₀I))
    have hae_prod :
        ∀ᵐ x ∂((μCond n ξ).prod (νCond n η)),
          x.1 ∈ pattern q₀I (Posterior.boxR n) ξ ∧
          x.2 ∈ layerBoxPattern p₀I (Posterior.layerBoxR n) η ∩ rootColumnOpen p₀I := by
      rw [Measure.ae_prod_iff_ae_ae hm_prod]
      filter_upwards [hA] with u hu
      filter_upwards [hB] with w hw
      exact ⟨hu, hw⟩
    have hae_smul :
        ∀ᵐ x ∂(cellWeight n ξ η • ((μCond n ξ).prod (νCond n η))),
          x.1 ∈ pattern q₀I (Posterior.boxR n) ξ ∧
          x.2 ∈ layerBoxPattern p₀I (Posterior.layerBoxR n) η ∩ rootColumnOpen p₀I :=
      ae_smul_measure _ _ hae_prod
    filter_upwards [hae_smul] with x ⟨hu, hw, hroot⟩ hclust
    let η' : Finset LayerSite := insert ((0, 0), 0) (insert ((0, 0), 1) η)
    have hne0' : coupledWeight (rootCoupledTree n) (Posterior.boxR n) ξ η' ≠ 0 := by
      rw [coupledWeight_insert_root]; exact hcw
    have hpocc : ∀ z ∈ Posterior.boxR n, occupiedAt q₀I x.1 z = true ↔ z ∈ ξ := fun z hz ↦ by
      rw [pattern_mem.mp hu z hz, decide_eq_true_eq]
    have hploc : ∀ z ∈ insert (0, 0) (Posterior.boxR n), ∀ j : Fin 2,
        x.2 (z, j) ≤ p₀I ↔ (z, j) ∈ η' := by
      intro z hz j
      rcases Finset.mem_insert.mp hz with rfl | hzB
      · have hj : x.2 ((0, 0), j) ≤ p₀I := by
          fin_cases j
          · exact hroot.1
          · exact hroot.2
        have hjη : ((0, 0), j) ∈ η' := by
          fin_cases j
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        exact iff_of_true hj hjη
      · have hz0 : z ≠ (0, 0) := fun h ↦ Posterior.not_origin_mem_boxR n (h ▸ hzB)
        have hj_box : (z, j) ∈ Posterior.layerBoxR n :=
          Finset.mem_product.mpr ⟨hzB, Finset.mem_univ j⟩
        have hjη : (z, j) ∈ η' ↔ (z, j) ∈ η := by
          simp [η', hz0]
        rw [hjη]
        exact layerBoxPattern_mem.mp hw (z, j) hj_box
    exact dfsCoupledTree_certificate n (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) hne0'
      (occupiedAt q₀I x.1) hpocc (fun v ↦ x.2 v ≤ p₀I) hploc hclust

/-- Formally verified lower bound `0.5592361 ≤ p_c`. -/
public theorem tuned_lower_bound :
    (5592361 / 10000000 : ℝ) ≤ (criticalProbability : ℝ) := by
  have hfc : FiniteConditionedCouplings q₀I p₀I := fun n ↦
    ⟨coupledMeasure n, coupledMeasure_fst n, coupledMeasure_snd n, coupledMeasure_ae_cluster n⟩
  have hle : (q₀I : ℝ) ≤ (criticalProbability : ℝ) :=
    lower_of_finite_conditioned q₀I p₀I hpq₀ hp₀_pos
      Duality.one_le_critical_add_matching_of_uniqueness hfc
  simpa [q₀I, Local.q₀Rat] using hle

end SquareSite.Comparison.DFS
