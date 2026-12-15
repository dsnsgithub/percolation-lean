import SquareSite.V4.Rectangle

/-! Uniform estimates for a long path starting at any of finitely many sites.
We only need upper bounds on preimages, so no measurability of the chosen
large-cluster event is required by the change of variables. -/

open SquareSite SquareSite.Comparison SquareSite.Duality MeasureTheory
open scoped unitInterval
namespace V4
noncomputable section

variable {R : Site → Site → Prop} {P Q : Site → Prop} {a b : Site}

lemma path_map {R' : Site → Site → Prop} (f : Site → Site) (h : openPath R P a b)
    (hf : ∀ x, P x → Q (f x))
    (he : ∀ x y, P x → P y → R x y → R' (f x) (f y)) :
    openPath R' Q (f a) (f b) := by
  obtain ⟨pa,h⟩ := h
  suffices P b ∧ openPath R' Q (f a) (f b) from this.2
  induction h with
  | refl => exact ⟨pa,hf a pa,.refl⟩
  | @tail u v _ huv ih =>
    exact ⟨huv.2,ih.2.1,ih.2.2.tail ⟨he u v ih.1 huv.2 huv.1,hf v huv.2⟩⟩

lemma path_levels (X : Site → ℤ) (step : ∀ u v, R u v → X v ≤ X u+1)
    (h : openPath R P a b) :
    ∀ t : ℤ, X a ≤ t → t ≤ X b → ∃ w, openPath R P a w ∧ X w = t := by
  obtain ⟨pa,h⟩ := h
  induction h with
  | refl => exact fun t h₁ h₂ => ⟨a,⟨pa,.refl⟩,le_antisymm h₁ h₂⟩
  | @tail u v h e ih =>
    intro t ha hb
    by_cases ht : t ≤ X u
    · exact ih t ha ht
    · have := step u v e.1
      exact ⟨v,⟨pa,h.tail e⟩,by omega⟩

def big (R : Site → Site → Prop) (p : unitInterval) (n : ℕ) (a : Site) : Set Ranks :=
  {u | ∃ s : Finset Site, n < s.card ∧ ∀ w ∈ s, openPath R (fun v => u v ≤ p) a w}

theorem big_of_path (X : Site → ℤ) (step : ∀ u v, R u v → X v ≤ X u+1)
    {p : unitInterval} {n : ℕ} {u : Ranks} (h : openPath R (fun v => u v ≤ p) a b)
    (hfar : X a + n ≤ X b) : u ∈ big R p n a := by
  classical
  have pick : ∀ t : ℤ, ∃ w, X a ≤ t → t ≤ X a + n → openPath R (fun v => u v ≤ p) a w ∧ X w = t := by
    intro t
    by_cases e : X a ≤ t ∧ t ≤ X a + n
    · obtain ⟨w,hw⟩ := path_levels X step h t e.1 (e.2.trans hfar)
      exact ⟨w,fun _ _ => hw⟩
    · exact ⟨a,fun s t => absurd ⟨s,t⟩ e⟩
  choose W hW using pick
  refine ⟨(Finset.Icc (X a) (X a + n)).image W,?_,?_⟩
  · rw [Finset.card_image_of_injOn,Int.card_Icc]
    · omega
    · intro s hs t ht e
      have x := Finset.mem_Icc.mp hs
      have y := Finset.mem_Icc.mp ht
      rw [← (hW s x.1 x.2).2,← (hW t y.1 y.2).2,e]
  · intro z hz
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hz
    have t' := Finset.mem_Icc.mp ht
    exact (hW t t'.1 t'.2).1

lemma preimage_bound {f : Ranks → Ranks} (h : MeasurePreserving f marks marks)
    (E : Set Ranks) : marks.real (f ⁻¹' E) ≤ marks.real E := by
  have k := Measure.le_map_apply (μ:=marks) h.measurable.aemeasurable E
  rw [h.map_eq] at k
  exact ENNReal.toReal_mono (measure_ne_top _ _) k

theorem big_square_le (p : unitInterval) (n : ℕ) (a : Site) :
    marks.real (big Adj p n a) ≤ clusterTail n p := by
  refine le_trans (measureReal_mono (s₂:=bigClusterAt p n a) ?_ (measure_ne_top _ _))
    (bigClusterAt_le p n a)
  rintro u ⟨s,k,h⟩
  refine ⟨s,k,fun v hv => ?_⟩
  obtain ⟨h₁,h₂⟩ := h v hv
  refine ⟨by simpa [occupiedAt] using h₁,?_⟩
  exact Relation.ReflTransGen.mono
    (fun _ _ e => ⟨(mem_neighbors_iff_adj _ _).mpr e.1, by simpa [occupiedAt] using e.2⟩) _ _ h₂

theorem matching_translate (t : Site) {a b : Site} (h : matchingAdjacent a b) :
    matchingAdjacent (a-t) (b-t) := by
  simp only [matchingAdjacent,Prod.fst_sub,Prod.snd_sub,ne_eq,sub_left_inj] at h ⊢
  obtain ⟨hne,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨hne,by omega,by omega,by omega,by omega⟩

theorem big_star_le (p : unitInterval) (n : ℕ) (a : Site) :
    marks.real (big matchingAdjacent p n a) ≤ Star.clusterTail n p := by
  rw [Star.clusterTail_eq_matching]
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    (preimage_bound (shift_preserving a) (matchingSizeEvent p n))
  rintro u ⟨s,k,h⟩
  refine ⟨s.image (· - a),by rwa [Finset.card_image_of_injective _ sub_left_injective],?_⟩
  intro v hv
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
  have e := path_map (Q:=fun v => u (v+a) ≤ p) (R':=matchingAdjacent)
    (fun t => t-a) (h w hw) (fun z hz => by simpa using hz)
    (fun _ _ _ _ g => matching_translate a g)
  rwa [show a - a = ((0,0):Site) from sub_self a] at e

/-- A single union bound for all four endpoint events. -/
theorem long_path_bound {E : Set Ranks} {f : Ranks → Ranks} (hf : MeasurePreserving f marks marks)
    (X : Site → ℤ) (step : ∀ u v, R u v → X v ≤ X u + 1)
    (p : unitInterval) (n : ℕ) (seeds : Finset Site) (size : seeds.card ≤ 300*n)
    {τ : ℝ} (hτ : ∀ v, marks.real (big R p n v) ≤ τ)
    (sub : ∀ u ∈ E, ∃ a ∈ seeds, ∃ b, openPath R (fun v => f u v ≤ p) a b ∧
      X a + n ≤ X b) :
    marks.real E ≤ 300*((n:ℝ)*τ) := by
  have h : E ⊆ f ⁻¹' (⋃ v ∈ seeds, big R p n v) := by
    intro u hu
    obtain ⟨a,ha,b,k,z⟩ := sub u hu
    exact Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨ha,big_of_path X step k z⟩⟩
  refine (measureReal_mono h (measure_ne_top _ _)).trans ((preimage_bound hf _).trans ?_)
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun v (_ : v ∈ seeds) => hτ v)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (measureReal_nonneg.trans (hτ (0,0)))

end
end V4
