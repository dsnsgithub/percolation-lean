import SquareSite.V4.Tails
import SquareSite.V4.Strips

/-! Endpoint events in the fixed mark space. Recenter the deterministic
board dichotomy and use even-lattice coordinates only after extracting a path. -/
open SquareSite SquareSite.Comparison SquareSite.Duality MeasureTheory
open scoped unitInterval
namespace V4
noncomputable section
variable {V : Finset Site} {i j : ℕ} {p : Site → ℝ} {u : Ranks}

def Across (i j : ℕ) (P : Site → Prop) :=
  ∃ a b : Site, a.1 = -(i:ℤ) ∧ b.1 = (i:ℤ) ∧
    openPath Adj (fun v => P v ∧ v ∈ rect i j) a b

theorem mask_across (hv : rect i j ⊆ V) :
    u ∈ maskEvent V p (Cross i j) ↔ Across i j (fun v => (u v:ℝ) ≤ p v) := by
  change Cross i j (V.filter fun v => (u v:ℝ) ≤ p v) ↔ _
  unfold Cross Across
  have e : (fun v => v ∈ (V.filter fun w => (u w:ℝ) ≤ p w) ∧ v ∈ rect i j) =
      (fun v => (u v:ℝ) ≤ p v ∧ v ∈ rect i j) := by
    funext v
    simp only [Finset.mem_filter]
    exact propext ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨hv h.2,h.1⟩,h.2⟩⟩
  rw [e]

theorem H_measure (n r s : ℕ) (h : ∀ v, p v ∈ Set.Icc (0:ℝ) 1) :
    H n p r s = marks.real (maskEvent (volume n) p (Cross (edge n r) (edge n s))) := by
  unfold H crossing
  rw [mean_maskEvent _ (Finset.nodup_toList _) _ h,Finset.toList_toFinset]

theorem H_compl (n r s : ℕ) (h : ∀ v, p v ∈ Set.Icc (0:ℝ) 1) :
    1-H n p r s = marks.real (maskEvent (volume n) p (Cross (edge n r) (edge n s)))ᶜ := by
  rw [H_measure _ _ _ h,measureReal_compl (maskEvent_measurable _ _ _),probReal_univ]

theorem dual_path {P : Site → Prop} (h : ¬Across i j P) :
    ∃ a b : Site, a ∈ rect i j ∧ a.2 = -(j:ℤ) ∧ b.2 = (j:ℤ) ∧
    openPath matchingAdjacent (fun v => ¬P v) a b := by
  classical
  let t : Site := ((i:ℤ),(j:ℤ))
  let c := fun w : Site => decide (P (w-t))
  have shift : ∀ w : Site, inBoard (2*i) (2*j) w → w-t ∈ rect i j := by
    intro w hw
    unfold inBoard at hw
    simp only [mem_rect,Prod.fst_sub,Prod.snd_sub,t]
    omega
  rcases crossing_dichotomy c (2*i) (2*j) with e|e
  · exfalso
    obtain ⟨a,b,ha,ea,pa,eb,k⟩ := e
    have z : openPath (fun x y => y ∈ neighbors x)
        (fun w => inBoard (2*i) (2*j) w ∧ c w = true) a b := ⟨⟨ha,pa⟩,k⟩
    apply h
    refine ⟨a-t,b-t,by simp [t,ea],by simp [t,eb]; omega,?_⟩
    apply path_map (fun v => v-t) z
    · intro w hw
      exact ⟨of_decide_eq_true hw.2,shift w hw.1⟩
    · exact fun _ _ _ _ e => (mem_neighbors_iff_adj _ _).mp (neighbors_shift.mp e)
  · obtain ⟨a,b,ha,ea,pa,eb,k⟩ := e
    have z : openPath matchingAdjacent
        (fun w => inBoard (2*i) (2*j) w ∧ c w = false) a b := ⟨⟨ha,pa⟩,k⟩
    refine ⟨a-t,b-t,shift a ha,by simp [t,ea],by simp [t,eb]; omega,?_⟩
    exact path_map (fun v => v-t) z (fun _ hw => of_decide_eq_false hw.2)
      (fun _ _ _ _ e => matching_translate t e)

lemma near_even {P : Site → Prop} {a b : Site} (h : openPath Adj P a b) (ne : a ≠ b) :
    ∃ x, (x.1+x.2)%2=0 ∧ x ∈ around a 1 ∧ openPath Adj P a x := by
  have mem : P a := h.1
  by_cases he : (a.1+a.2)%2=0
  · exact ⟨a,he,around_center _ _,mem,.refl⟩
  have aux : b = a ∨ ∃ x, Adj a x ∧ P x := by
    clear ne
    obtain ⟨_,path⟩ := h
    induction path with
    | refl => exact Or.inl rfl
    | @tail u v _ e ih =>
      rcases ih with rfl|y
      · exact Or.inr ⟨v,e.1,e.2⟩
      · exact Or.inr y
  obtain ⟨x,ax,px⟩ := aux.resolve_left (Ne.symm ne)
  have := neighbor_flip ax
  exact ⟨x,by omega,adj_bound ax,mem,.single ⟨ax,px⟩⟩

lemma path_chain {P : Site → Prop} {a b c : Site}
    (h : openPath Adj P a b) (k : openPath Adj P b c) : openPath Adj P a c :=
  ⟨h.1,h.2.trans k.2⟩

def leftSeeds (i j : ℕ) := (slab (-(i:ℤ)) 1 ×ˢ slab 0 (j+1)).image unembed

theorem project_lr (hi : 0 < i) (q : unitInterval)
    (h : Across i j (fun v => (u v:ℝ) ≤ rates 0 q v)) :
    ∃ x ∈ leftSeeds i j, ∃ y, openPath matchingAdjacent (fun v => evenMarks u v ≤ q) x y ∧
    (x.1-x.2)/2+i-1 ≤ (y.1-y.2)/2 := by
  obtain ⟨a,b,ea,eb,k⟩ := h
  have ne : a ≠ b := by rintro rfl; omega
  obtain ⟨v,ev,dv,av⟩ := near_even k ne
  obtain ⟨w,ew,dw,bw⟩ := near_even (path_rev k) ne.symm
  have z := path_chain (path_chain (path_rev av) k) bw
  have l := mem_rect.mp k.1.2
  have r := mem_around.mp dv
  have s := mem_around.mp dw
  refine ⟨unembed v,Finset.mem_image.mpr ⟨v,?_,rfl⟩,unembed w,?_,?_⟩
  · simp only [Finset.mem_product,mem_slab]
    omega
  · have z' : openPath Adj (fun a => (u a:ℝ) ≤ rates 0 q a)
        (embed (unembed v)) (embed (unembed w)) := by
      rw [embed_unembed ev,embed_unembed ew]
      exact path_mono z fun _ a => a.1
    have f := project_square_path z'
    have eq : (fun a => (u (embed a):ℝ) ≤ rates 0 q (embed a)) =
        (fun a => evenMarks u a ≤ q) := by
      funext a
      simp [rates,isA,evenMarks]
    rwa [eq] at f
  · simp only [unembed]
    omega

lemma even_star_adj {a b : Site} (h : matchingAdjacent a b)
    (ea : (a.1+a.2)%2=0) (eb : (b.1+b.2)%2=0) : Adj (unembed a) (unembed b) := by
  simp only [matchingAdjacent,ne_eq,Prod.ext_iff] at h
  rw [← mem_neighbors_iff_adj]
  simp only [unembed,neighbors,Finset.mem_insert,Finset.mem_singleton,Prod.ext_iff]
  omega

theorem closed_even (q : unitInterval) {v : Site} (h : ¬(u v:ℝ) ≤ rates 0 q v) :
    (v.1+v.2)%2=0 ∧ σ (evenMarks u (unembed v)) ≤ σ q := by
  have e : (v.1+v.2)%2=0 := by
    by_contra hn
    have d : (v.1+v.2)%2=1 := by omega
    exact h (by simpa [rates,isA,d] using (u v).2.2)
  refine ⟨e,?_⟩
  simp only [unitInterval.symm_le_symm,evenMarks,embed_unembed e]
  have k : ¬u v ≤ q := fun hv => h (by simpa [rates,isA,e] using (show (u v:ℝ) ≤ q from hv))
  exact le_of_not_ge k

def bottomSeeds (i j : ℕ) : Finset Site := slab 0 i ×ˢ {-(j:ℤ)}

theorem project_bt (q : unitInterval) (h : ¬Across i j (fun v => (u v:ℝ) ≤ rates 0 q v)) :
    ∃ x ∈ (bottomSeeds i j).image unembed, ∃ y,
      openPath Adj (fun v => σ (evenMarks u v) ≤ σ q) x y ∧ x.1+x.2+2*j ≤ y.1+y.2 := by
  obtain ⟨a,b,ha,ea,eb,k⟩ := dual_path h
  have fa := (closed_even q k.1).1
  have fb : (b.1+b.2)%2=0 := by
    have hj : ¬(u b:ℝ) ≤ rates 0 q b := by
      obtain ⟨pa,g⟩ := k
      clear ha ea eb fa
      induction g with
      | refl => exact pa
      | tail _ e _ => exact e.2
    exact (closed_even q hj).1
  refine ⟨unembed a,Finset.mem_image.mpr ⟨a,?_,rfl⟩,unembed b,?_,?_⟩
  · simp only [bottomSeeds,Finset.mem_product,mem_slab,Finset.mem_singleton]
    rw [mem_rect] at ha
    omega
  · exact path_map unembed k (fun _ h => (closed_even q h).2)
      (fun _ _ d e t => even_star_adj t (closed_even q d).1 (closed_even q e).1)
  · simp only [unembed]
    omega

end
end V4
