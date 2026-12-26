import SquareSite.V4.Bundles
open SquareSite SquareSite.Comparison Finset
namespace V4.Front
open Net Planar
local notation "maskH" => V4.Net.H
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
variable {x y : Site} {d : Board} {c i j t : ℕ}

def loc (c i : ℕ) := xy (act c i)
def aim (c : ℕ) := loc c 17
def direction (u : Site) : ℕ :=
  if u=(1,0) then 0 else if u=(0,-1) then 1 else if u=(-1,0) then 2 else 3
def upright (x y : Site) (i : ℕ) := x+loc (direction (y-x)) i
def overlap (x y : Site) := window x ∩ window y

def Faces (x y : Site) (p : ℕ → Site) :=
  ∃ c<8, y=x+aim c ∧ ∀ i, Has maskH i → p i=x+loc c i

lemma at_mid (hc : c<8) : loc c 12=0 := by interval_cases c <;> decide
lemma at_nbr (hc : c<8) : aim c ∈ neighbors 0 := by interval_cases c <;> decide
lemma points (h : Adj x y) : direction (y-x)<8 ∧ aim (direction (y-x))=y-x := by
  have z : y-x ∈ neighbors 0 := by
    rw [mem_neighbors_iff_adj,← adj_plus x,add_zero,add_sub_cancel];exact h
  exact (show ∀ u ∈ neighbors 0, direction u<8 ∧ aim (direction u)=u by decide +kernel) _ z

lemma upright_ok (h : Adj x y) : Faces x y (upright x y) :=
  ⟨_,(points h).1,by rw [(points h).2,add_sub_cancel],fun _ _ => rfl⟩

lemma overlap_comm (x y : Site) : overlap x y=overlap y x := inter_comm _ _

lemma overlap_0 (hc : c<8) : (slots maskH).image (loc c) = shape ∩ window (aim c) := by
  have e : ∀ a : Fin 8, (slots maskH).image (loc a.val)=shape ∩ window (aim a.val) := by decide +kernel
  exact e ⟨c,hc⟩

lemma Faces.home {p} (h : Faces x y p) : p 12=x ∧ p 17=y := by
  obtain ⟨c,hc,rfl,f⟩ := h
  exact ⟨by rw [f _ (by decide),at_mid hc,add_zero],f _ (by decide)⟩

lemma Faces.adj {p} (h : Faces x y p) : Adj x y := by
  obtain ⟨c,hc,rfl,_⟩ := h
  simpa only [add_zero] using (adj_plus x 0 _).mpr ((mem_neighbors_iff_adj _ _).mp (at_nbr hc))

lemma Faces.patch (h : Faces x y d.pt) : d.patch maskH = overlap x y := by
  obtain ⟨c,hc,rfl,f⟩ := h
  have u := sh_inter x shape (window (aim c))
  rw [sh_shape,sh_win,← overlap_0 hc,Planar.shift,image_image] at u
  exact (image_congr (g:=fun i => x+loc c i) (fun i hi => f i (in_slots.mp hi))).trans u

lemma Faces.valid (h : Faces x y d.pt) (a : d.l∈d.ext) (b : d.r∈d.ext) : d.Valid maskH := by
  obtain ⟨c,hc,_,f⟩ := h
  let q : Board := {d with pt:=base x}
  have g : (q.under (act c)).Valid W := (iso_act hc).valid (base_valid a b rfl)
  refine ⟨a,b,fun i j hi hj e => g.inject _ _ (back_H _ hi) (back_H _ hj) ?_,?_⟩
  · rwa [f i hi,f j hj] at e
  intro i j hi hj
  rw [f i hi,f j hj]
  exact g.close _ _ (back_H _ hi) (back_H _ hj)

lemma Posed.face (h : Posed x d) : Faces x (d.pt 17) d.pt := by
  obtain ⟨c,hc,f⟩ := h
  exact ⟨c,hc,f _ (by decide),fun i hi => f _ (back_H i hi)⟩

lemma reflect_pose (hc : c<8) : ∃ b<8, aim b = -aim c ∧
    ∀ i, Has maskH i → loc c (flipX i)=aim c+loc b i := by
  have f : ∀ c : Fin 8, ∃ b : Fin 8, aim b = -aim c ∧
      ∀ i : Fin 25, Has maskH i → loc c (flipX i)=aim c+loc b i := by decide +kernel
  obtain ⟨b,u,v⟩ := f ⟨_,hc⟩
  exact ⟨b,b.2,u,fun i hi => v ⟨_,hi.1⟩ hi⟩

lemma Faces.flip {p} (h : Faces x y p) : Faces y x (fun i => p (flipX i)) := by
  obtain ⟨c,hc,rfl,f⟩ := h
  obtain ⟨b,hb,u,v⟩ := reflect_pose hc
  exact ⟨b,hb,by rw [u,add_neg_cancel_right],
    fun i hi => by dsimp only; rw [f _ (isoX.into _ hi),v i hi,add_assoc]⟩

lemma poses_equal (hc : c<8) (hj : j<8) (e : aim c=aim j) :
    (∀ i, Has maskH i → loc c i=loc j i) ∨ (∀ i, Has maskH i → loc c (flipY i)=loc j i) := by
  have f : ∀ c j : Fin 8, aim c=aim j →
    (∀ i : Fin 25, Has maskH i → loc c i=loc j i) ∨
    (∀ i : Fin 25, Has maskH i → loc c (flipY i)=loc j i) := by decide +kernel
  exact (f ⟨_,hc⟩ ⟨_,hj⟩ e).imp (fun q i hi => q ⟨_,hi.1⟩ hi) (fun q i hi => q ⟨_,hi.1⟩ hi)

lemma Faces.equal {p q} (a : Faces x y p) (b : Faces x y q) :
    (∀ i, Has maskH i → p i=q i) ∨ (∀ i, Has maskH i → p (flipY i)=q i) := by
  obtain ⟨c,hc,h,f⟩ := a
  obtain ⟨j,hj,e,g⟩ := b
  have u := (add_right_inj x).mp (h.symm.trans e)
  rcases poses_equal hc hj u with z|z
  · exact .inl (fun i hi => by rw [f i hi,g i hi,z i hi])
  exact .inr (fun i hi => by rw [f _ (isoY.into _ hi),g i hi,z i hi])

end
end V4.Front
