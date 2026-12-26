import SquareSite.V4.Moments

/-! Uniform control up to the endpoint at which the odd sites are deterministic.
A local set H can be screened by a set K of even sites if opening the other
sites in H cannot help the event when K is closed. -/
open SquareSite Finset
namespace V4
noncomputable section
variable {V L H K : Finset Site} {p : Site → ℝ} {F : Obs}

def Screens (F : Obs) (H K : Finset Site) : Prop :=
  ∀ S, F ((S ∪ (H ∪ K)) \ K) ≤ F (S \ H)

lemma diff_nonneg (h : Monotone F) (v : Site) (S : Finset Site) : 0 ≤ diff v F S :=
  sub_nonneg.mpr (h ((erase_subset _ _).trans (subset_insert _ _)))

lemma mass_floor (hp : Envelope p (2/5)) (hc : ∀ v ∈ K, p v ≤ 3/5)
    {R : Finset Site} (hR : R ⊆ K) :
    (2/5:ℝ)^L.card ≤ mass L p (L \ R) := by
  have h := card_sdiff_add_card_eq_card (show L \ R ⊆ L from sdiff_subset)
  unfold mass
  rw [← h,add_comm (L \ (L \ R)).card,pow_add]
  have a : (2/5:ℝ)^(L \ R).card ≤ ∏ v ∈ L \ R, p v := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => by norm_num) fun v _ => (hp v).1
  have b : (2/5:ℝ)^(L \ (L \ R)).card ≤ ∏ v ∈ L \ (L \ R), (1-p v) := by
    rw [← prod_const]
    refine prod_le_prod₀ (fun _ _ => by norm_num) fun v hv => ?_
    obtain ⟨hv₁,hv₂⟩ := mem_sdiff.mp hv
    have hv₃ : v ∈ R := by
      by_contra hn
      exact hv₂ (mem_sdiff.mpr ⟨hv₁,hn⟩)
    linarith only [hc v (hR hv₃)]
  exact mul_le_mul a b (by positivity) ((by positivity : (0:ℝ) ≤ (2/5:ℝ)^(L \ R).card).trans a)

def pivotIn (p : Site → ℝ) (L S : Finset Site) (F : Obs) (v : Site) : ℝ :=
  mean L.toList p (fun T => diff v F (S ∪ T))

theorem force_even (hp : Envelope p (2/5)) (hc : ∀ v ∈ K, p v ≤ 3/5)
    (hf : Monotone F) (S : Finset Site) {R : Finset Site} (hR : R ⊆ K)
    (v : Site) :
    (2/5:ℝ)^L.card * diff v F (S ∪ (L \ R)) ≤ pivotIn p L S F v := by
  unfold pivotIn
  rw [mean_powerset]
  refine (mul_le_mul_of_nonneg_right (mass_floor hp hc hR) (diff_nonneg hf v _)).trans ?_
  exact single_le_sum
    (f := fun T => mass L p T * diff v F (S ∪ T))
    (fun T _ => mul_nonneg (mass_nonneg _ _ (fun w => ⟨(by norm_num : (0:ℝ) ≤ 2/5).trans
      (hp w).1,(hp w).2⟩) _) (diff_nonneg hf v _))
    (mem_powerset.mpr sdiff_subset)

theorem flip_even (hp : Envelope p (2/5)) (hc : ∀ v ∈ K, p v ≤ 3/5)
    (hf : Monotone F) (S : Finset Site) (hs : Disjoint S L)
    {R : Finset Site} (hR : R ⊆ K) (hl : R ⊆ L) :
    (2/5:ℝ)^L.card * (F (S ∪ L)-F (S ∪ (L \ R))) ≤ ∑ v ∈ R, pivotIn p L S F v := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert v R hv ih =>
    obtain ⟨hvL,hRL⟩ := insert_subset_iff.mp hl
    have hRK := (insert_subset_iff.mp hR).2
    have e := force_even (L:=L) hp hc hf S hRK v
    have hin : v ∈ S ∪ (L \ R) := mem_union_right _ (mem_sdiff.mpr ⟨hvL,hv⟩)
    have he : (S ∪ (L \ R)).erase v = S ∪ (L \ insert v R) := by
      have hvS : v ∉ S := fun h => disjoint_left.mp hs h hvL
      ext w
      by_cases h : w = v <;> simp [h,hvS]
    rw [diff,insert_eq_of_mem hin,he] at e
    rw [sum_insert hv]
    linarith only [e,ih hRK hRL]

/-- Activity is paid for by pivotal probabilities of the screening sites.
The bound remains valid when arbitrary sites outside K have probability one. -/
theorem screened_activity (hp : Envelope p (2/5)) (hc : ∀ v ∈ K, p v ≤ 3/5)
    (hf : Monotone F) (guard : Screens F H K) (hl : H ∪ K ⊆ V) :
    (2/5:ℝ)^(H ∪ K).card * mean V.toList p (activity H F) ≤
      ∑ v ∈ K, mean V.toList p (diff v F) := by
  let L := H ∪ K
  rw [mean_split V L hl,← mean_scale,← mean_sum,mean_split V L hl]
  apply mean_le_on _ hp
  intro S hs
  have dis : Disjoint S L := disjoint_left.mpr (fun _ hw => (mem_sdiff.mp (hs hw)).2)
  have e : S ∪ (L \ K) = (S ∪ L) \ K := by
    ext w
    have d : w ∈ S → w ∉ K := fun hw hk => disjoint_left.mp dis hw (mem_union_right H hk)
    simp only [mem_union,mem_sdiff]
    tauto
  have hact : mean L.toList p (fun T => activity H F (S ∪ T)) ≤
      F (S ∪ L) - F (S ∪ (L \ K)) := by
    rw [← mean_const L.toList p (F (S ∪ L) - F (S ∪ (L \ K)))]
    apply mean_le_on _ hp
    intro T hT
    unfold activity
    apply sub_le_sub
    · exact hf (union_subset (union_subset_union (Subset.refl _) hT)
        ((show H ⊆ L from subset_union_left).trans subset_union_right))
    · rw [e]
      exact (guard S).trans (hf (sdiff_subset_sdiff (subset_union_left) (Subset.refl _)))
  rw [mean_sum]
  exact (mul_le_mul_of_nonneg_left hact (by positivity)).trans
    (flip_even hp hc hf S dis (Subset.refl _) subset_union_right)

end
end V4
