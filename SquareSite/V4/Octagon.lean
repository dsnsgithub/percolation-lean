import SquareSite.V4.Tiling
open SquareSite SquareSite.Comparison Finset
namespace V4.Front
open Packed Net Route Planar
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12288

def xy (i : ℕ) : Site := ((i/5:ℕ) - (2:ℤ),(i%5:ℕ) - (2:ℤ))
def base (x : Site) (i : ℕ) := x+xy i
def allPorts (x : Site) (p : Port) := x+port p
def slotP (o t : ℕ) : Port := ⟨portAt o t,port_bound _ _⟩
def face (x : Site) (o t : ℕ) := allPorts x (slotP o t)

variable {x : Site} {i j o t u : ℕ} {S : Finset Site} {d : Board}
lemma adj_plus (x y z : Site) : Adj (x+y) (x+z) ↔ Adj y z := by simp [Adj]
lemma shape_present : (slots Net.W).image xy = shape := by decide +kernel
lemma base_win (x : Site) : (slots Net.W).image (base x) = window x := by
  rw [← sh_shape,Planar.shift,← shape_present,image_image];rfl
lemma base_one (hi : Has Net.W i) : base x i ∈ window x := by
  rw [← base_win];exact mem_image_of_mem _ (in_slots.mpr hi)

lemma coord_inj (_hi : i<25) (_hj : j<25) (e : xy i=xy j) : i=j := by
  have a := congrArg Prod.fst e
  have b := congrArg Prod.snd e
  simp only [xy] at a b
  omega

theorem base_valid (ha : d.l ∈ d.ext) (hb : d.r ∈ d.ext) (hp : d.pt=base x) :
    d.Valid Net.W := by
  refine ⟨ha,hb,fun i j hi hj e => ?_,fun i j hi hj => ?_⟩
  · rw [hp,base,base,add_right_inj] at e
    exact coord_inj hi.1 hj.1 e
  have val : ∀ i j : Fin 25, (near i.val j.val = true ↔ xy j.val ∈ neighbors (xy i.val)) :=
    by decide +kernel
  rw [hp,base,base,adj_plus,← mem_neighbors_iff_adj]
  exact val ⟨_,hi.1⟩ ⟨_,hj.1⟩

lemma port_reach (ho : o<8) (p : Port) : ∃ t<16, slotP o t = p := by
  have val : ∀ o : Fin 8, ∀ p : Port, ∃ t : Fin 16, slotP o.val t.val=p := by decide +kernel
  obtain ⟨t,e⟩ := val ⟨_,ho⟩ p
  exact ⟨_,t.2,e⟩

lemma face_near (ho : o<8) (ht : t<16) (hu : u<16) (e : adjacent t u = true) :
    Adj (face x o t) (face x o u) := by
  have val : ∀ o : Fin 8, ∀ t u : Fin 16, adjacent t.val u.val = true →
      port (slotP o.val u.val) ∈ neighbors (port (slotP o.val t.val)) := by decide +kernel
  rw [face,face,allPorts,allPorts,adj_plus,← mem_neighbors_iff_adj]
  exact val ⟨_,ho⟩ ⟨_,ht⟩ ⟨_,hu⟩ e

lemma faces_into (ho : o<8) (hi : Has Net.W i) (ht : t<16) :
    Adj (base x (act o i)) (face x o t) ↔ bit (touch t) i=true := by
  have val : ∀ o : Fin 8, ∀ i : Fin 25, Has Net.W i.val → ∀ t : Fin 16,
      (port (slotP o.val t.val) ∈ neighbors (xy (act o.val i.val)) ↔ bit (touch t.val) i.val=true) :=
    by decide +kernel
  rw [face,allPorts,base,adj_plus,← mem_neighbors_iff_adj]
  exact val ⟨_,ho⟩ ⟨_,hi.1⟩ hi ⟨_,ht⟩

lemma accessible (ho : o<8) (hi : Has Net.W i) (hs : Disjoint S (window x))
    {y : Site} (hy : y∈S) (e : Near (base x (act o i)) y) :
    ∃ t<16, face x o t=y ∧ bit (touch t) i=true := by
  have f := base_one (x:=x) ((iso_act ho).into _ hi)
  have g : y∉window x := fun u => disjoint_left.mp hs hy u
  have a : Adj (base x (act o i)) y := e.resolve_left fun h => g (h ▸ f)
  have z : xy (act o i) ∈ shape := by rwa [← sh_shape,base,in_shift] at f
  have m : -x+y ∈ neighbors (xy (act o i)) := by
    rw [mem_neighbors_iff_adj,← adj_plus x,add_neg_cancel_left];exact a
  have k := touch_cover _ z m
  rw [mem_union,port_set,mem_image] at k
  obtain ⟨p,_,hp⟩ := k.resolve_left (fun b => g (by rw [← sh_shape,mem_shift];exact b))
  obtain ⟨t,ht,u⟩ := port_reach ho p
  have w : face x o t=y := by rw [face,allPorts,u,hp,add_neg_cancel_left]
  exact ⟨t,ht,w,(faces_into ho hi ht (x:=x)).mp (by rwa [w])⟩

end
end V4.Front
