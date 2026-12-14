import SquareSite.V4.Twins
open SquareSite SquareSite.Comparison Finset
namespace V4.Front
open Net Planar Packed
noncomputable section
set_option maxHeartbeats 1300000
variable {x y : Site} {d : Board} {k : Step} {t i j : ℕ} {z : ℝ}

def toward (d : Board) (t : ℕ) : Site := (rotated d t).pt 17
def prob (k : Step) (z : ℝ) : Site → ℝ := rates (k.path.time z) (k.path.rate z)
def velo (k : Step) (s : ℕ) (z : ℝ) : Site → ℝ := drive (driftSign s) (k.path.slope z)

lemma prob_eq (k : Step) (z : ℝ) (x : Site) : prob k z x = k.p z (isA x) := rfl

lemma turn_act (ht : t<4) (i : ℕ) : turn i t=act t i := by
  interval_cases t <;> rfl

lemma Posed.rotate (h : Posed x d) (ht : t<4) : Posed x (rotated d t) := by
  obtain ⟨c,hc,f⟩ := h
  have u : t<8 := by omega
  obtain ⟨b,hb,g⟩ := close_angles hc u
  refine ⟨b,hb,fun i hi => ?_⟩
  change d.pt (turn i t)=_
  rw [turn_act ht,f _ ((iso_act u).into _ hi),g i hi.1]

lemma Posed.patch (h : Posed x d) : d.patch W=window x := by
  obtain ⟨c,hc,f⟩ := h
  have g : ∀ c : Fin 8, (slots W).image (act c)=slots W := by decide +kernel
  rw [Board.patch,← base_win]
  calc
    _ = (slots W).image (base x ∘ act c) := image_congr fun i hi => f i (in_slots.mp hi)
    _ = _ := by rw [← image_image,g ⟨_,hc⟩]

lemma Posed.valid (h : Posed x d) (l : d.l∈d.ext) (r : d.r∈d.ext) : d.Valid W := by
  obtain ⟨c,hc,f⟩ := h
  let u : Board := {d with pt:=base x}
  have g : (u.under (act c)).Valid W := (iso_act hc).valid (base_valid l r rfl)
  refine ⟨l,r,fun i j hi hj e => g.inject _ _ hi hj ?_,?_⟩
  · rwa [f _ hi,f _ hj] at e
  intro i j hi hj
  rw [f _ hi,f _ hj]
  exact g.close i j hi hj

lemma Posed.directions (h : Posed x d) : (range 4).image (toward d) = neighbors x := by
  obtain ⟨c,hc,f⟩ := h
  have g : ∀ c : Fin 8, (range 4).image (fun t => loc c (turn 17 t))=neighbors 0 := by decide +kernel
  have a : (range 4).image (toward d) = Planar.shift x (neighbors 0) := by
    rw [← g ⟨_,hc⟩,Planar.shift,image_image]
    apply image_congr
    intro t ht
    have e := mem_range.mp ht
    exact f _ (by dsimp only;rw [turn_act e];exact (iso_act (by omega : t<8)).into _ (by decide))
  rw [a]
  ext w
  rw [Planar.shift,mem_image,mem_neighbors_iff_adj]
  constructor
  · rintro ⟨u,hu,rfl⟩
    simpa only [add_zero] using (adj_plus x 0 _).mpr ((mem_neighbors_iff_adj _ _).mp hu)
  intro e
  exact ⟨_,at_nbr (points e).1,by rw [(points e).2,add_sub_cancel]⟩

lemma Posed.once (h : Posed x d) : Set.InjOn (toward d) (↑(range 4)) := by
  apply card_image_iff.mp
  rw [h.directions,card_range]
  have e : neighbors x=Planar.shift x (neighbors 0) := by
    ext y
    rw [mem_neighbors_iff_adj,Planar.shift,mem_image]
    constructor
    · intro u
      exact ⟨_,at_nbr (points u).1,by rw [(points u).2,add_sub_cancel]⟩
    rintro ⟨u,hu,rfl⟩
    simpa only [add_zero] using (adj_plus x 0 _).mpr ((mem_neighbors_iff_adj _ _).mp hu)
  rw [e,Planar.shift,card_image_of_injective _ (add_right_injective _)]
  decide

lemma parity_plus (x v : Site) : isA (x+v) = if isA v then !isA x else isA x := by
  simp only [isA,Prod.fst_add,Prod.snd_add,decide_eq_true_eq]
  by_cases h : (x.1 + x.2) % 2 = 1 <;> split <;> simp [h] <;> omega

lemma loc_color {c} (hc : c<8) (hi : i<25) :
    isA (x+loc c i)=if i%2=0 then isA x else !isA x := by
  have g : ∀ c : Fin 8, ∀ i : Fin 25, isA (loc c i)=decide (i.val%2≠0) := by decide +kernel
  rw [parity_plus,g ⟨_,hc⟩ ⟨_,hi⟩]
  by_cases u : i%2=0 <;> simp [u]

lemma Posed.color (h : Posed x d) (hi : Has W i) :
    isA (d.pt i)=if i%2=0 then isA x else !isA x := by
  obtain ⟨c,hc,f⟩ := h
  rw [f _ hi]
  exact loc_color hc hi.1

lemma Faces.rates (h : Faces x y d.pt) (ha : isA x=true) (hi : Has Net.H i) :
    prob k z (d.pt i)=k.p z (decide (i%2=0)) := by
  obtain ⟨c,hc,_,f⟩ := h
  rw [prob_eq,f _ hi,loc_color hc hi.1,ha]
  by_cases u : i%2=0 <;> simp [u]

end
end V4.Front
