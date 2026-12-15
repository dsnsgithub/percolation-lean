import SquareSite.V4.Compare
import SquareSite.V4.Cross

/-! Bounds at both ends of the path, uniform in the moving rectangle.
The four estimates use the same full-plane independent marks as the model. -/
open SquareSite SquareSite.Comparison SquareSite.Duality MeasureTheory
open scoped unitInterval
namespace V4
noncomputable section

variable {n r s : ℕ}

lemma edge_size (hr : r < n) : 20*n ≤ edge n (r+1) ∧ edge n (r+1) ≤ 40*n := by
  unfold edge
  omega

lemma edge_volume (hr : r < n) (hs : s < n) :
    rect (edge n (r+1)) (edge n (s+1)) ⊆ volume n :=
  fun x hx => around_volume hr hs x hx (around_center x 3)

lemma left_size (_hr : r < n) (hs : s < n) :
    (leftSeeds (edge n (r+1)) (edge n (s+1))).card ≤ 300*n := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product,card_slab,card_slab]
  have := edge_size hs
  omega

lemma bottom_size (hr : r < n) (s : ℕ) :
    (bottomSeeds (edge n (r+1)) (edge n (s+1))).card ≤ 300*n := by
  rw [bottomSeeds,Finset.card_product,card_slab,Finset.card_singleton]
  have := edge_size hr
  omega

lemma rates_zero (q : unitInterval) : ∀ v, rates 0 q v ∈ Set.Icc (0:ℝ) 1 := by
  intro v
  unfold rates
  split
  · simp
  · exact q.2

theorem end_low (p : unitInterval) (hn : 0 < n) :
    av n (fun _ => (p:ℝ)) ≤ 300*((n:ℝ)*clusterTail n p) := by
  apply av_le hn
  intro r hr s hs
  rw [H_measure _ _ _ (fun _ => p.2)]
  let i := edge n (r+1)
  let j := edge n (s+1)
  let seeds : Finset Site := {-(i:ℤ)} ×ˢ slab 0 j
  have size : seeds.card ≤ 300*n := by
    rw [Finset.card_product,Finset.card_singleton,card_slab]
    have hj : j ≤ 40*n := (edge_size hs).2
    omega
  refine long_path_bound (MeasurePreserving.id marks) Prod.fst
    (fun _ _ e => (mem_around.mp (adj_bound e)).2.1) p n seeds size (big_square_le _ _) ?_
  intro u hu
  obtain ⟨a,b,ea,eb,h⟩ := (mask_across (edge_volume hr hs)).mp hu
  have ha := mem_rect.mp h.1.2
  refine ⟨a,?_,b,path_mono h (fun _ e => e.1),?_⟩
  · simp only [seeds,Finset.mem_product,Finset.mem_singleton,mem_slab,i,j]
    omega
  · have := edge_size hr
    omega

theorem end_high (p : unitInterval) (hn : 0 < n) :
    1-300*((n:ℝ)*Star.clusterTail n (σ p)) ≤ av n (fun _ => (p:ℝ)) := by
  apply le_av hn
  intro r hr s hs
  rw [sub_le_comm,H_compl _ _ _ (fun _ => p.2)]
  refine long_path_bound reflect_preserving Prod.snd
    (fun x y e => by have := e.2.2.2.2; omega) (σ p) n _ (bottom_size hr s) (big_star_le _ _) ?_
  intro u hu
  obtain ⟨a,b,ha,ea,eb,h⟩ := dual_path (mt (mask_across (edge_volume hr hs)).mpr hu)
  refine ⟨a,?_,b,?_,?_⟩
  · simp only [bottomSeeds,Finset.mem_product,Finset.mem_singleton,mem_slab]
    rw [mem_rect] at ha
    omega
  · exact path_map id h (fun v hv => unitInterval.symm_le_symm.mpr
      (le_of_not_ge (show ¬u v ≤ p from hv))) (fun _ _ _ _ e => e)
  · have := edge_size hs
    omega

theorem start_low (q : unitInterval) (hn : 0 < n) :
    av n (rates 0 q) ≤ 300*((n:ℝ)*Star.clusterTail n q) := by
  apply av_le hn
  intro r hr s hs
  rw [H_measure _ _ _ (rates_zero q)]
  refine long_path_bound evenMarks_preserving (fun v => (v.1-v.2)/2)
    (fun x y e => by obtain ⟨_,_,g,h,_⟩ := e; omega)
    q n _ (left_size hr hs) (big_star_le _ _) ?_
  intro u hu
  have hi := edge_size hr
  obtain ⟨a,ha,b,t,w⟩ := project_lr (by omega : 0 < edge n (r+1)) q
    ((mask_across (edge_volume hr hs)).mp hu)
  exact ⟨a,ha,b,t,by omega⟩

theorem start_high (q : unitInterval) (hn : 0 < n) :
    1-300*((n:ℝ)*clusterTail n (σ q)) ≤ av n (rates 0 q) := by
  apply le_av hn
  intro r hr s hs
  rw [sub_le_comm,H_compl _ _ _ (rates_zero q)]
  have size : ((bottomSeeds (edge n (r+1)) (edge n (s+1))).image unembed).card ≤ 300*n :=
    Finset.card_image_le.trans (bottom_size hr s)
  refine long_path_bound (reflect_preserving.comp evenMarks_preserving) (fun v => v.1+v.2)
    (fun x y e => by
      have g := (mem_neighbors_iff_adj _ _).mpr e
      simp only [neighbors,Finset.mem_insert,Finset.mem_singleton,Prod.ext_iff] at g
      omega)
    (σ q) n _ size (big_square_le _ _) ?_
  intro u hu
  have hj := edge_size hs
  obtain ⟨a,ha,b,t,w⟩ := project_bt q (mt (mask_across (edge_volume hr hs)).mpr hu)
  exact ⟨a,ha,b,t,by omega⟩

end
end V4
