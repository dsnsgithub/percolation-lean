import SquareSite.V4.Headings
open SquareSite SquareSite.Comparison Finset
namespace V4.Front
open Net Planar Packed
noncomputable section
set_option maxHeartbeats 1500000
variable {x y : Site} {d : Board} {k : Step} {q i j : ℕ} {z : ℝ}

def fringe : Finset ℕ := slots W \ slots Net.H
def addBit (i : ℕ) (b : Bool) (u : Finset ℕ) := if b then insert i u else u
def selected (q : ℕ) :=
  addBit 9 (bit (q/16) 0) (addBit 5 (bit (q/8) 0) (addBit 3 (bit (q/4) 0)
    (addBit 1 (bit (q/2) 0) (addBit 2 (bit q 0) ∅))))
def augment (d : Board) (u : Finset ℕ) : Board := {d with ext:=d.ext ∪ u.image d.pt}
def choice (d : Board) (q : ℕ) := (selected q).image d.pt
lemma take_augment (d : Board) (u : Finset ℕ) (i : ℕ) (b : Bool) :
    (augment d u).take i b=augment d (addBit i b u) := by
  cases b <;> simp [Board.take,augment,Board.put,addBit,union_insert]

lemma drop_augment (d : Board) (q : ℕ) : Drop d q=augment d (selected q) := by
  simp only [selected,← take_augment]
  have e : augment d ∅=d := by simp [augment]
  rw [e]; rfl

lemma selection : (range 32).image selected = fringe.powerset := by decide +kernel
lemma chosen_sub (hq : q<32) : selected q ⊆ fringe :=
  mem_powerset.mp (selection ▸ mem_image_of_mem selected (mem_range.mpr hq))

lemma in_fringe : fringe ⊆ slots W := sdiff_subset
lemma inj_slots (h : d.Valid W) : Set.InjOn d.pt (↑(slots W)) :=
  fun _ a _ b => h.inject _ _ (in_slots.mp a) (in_slots.mp b)

lemma five_image (g : Posed x d) (h : d.Valid W) :
    fringe.image d.pt = window x \ overlap x (d.pt 17) := by
  have t : slots Net.H ⊆ slots W := fun i hi => in_slots.mpr (back_H _ (in_slots.mp hi))
  rw [fringe,image_sdiff_of_injOn (inj_slots h) t]
  exact congrArg₂ (· \ ·) g.patch g.face.patch

lemma choice_set (g : Posed x d) (h : d.Valid W) :
    (range 32).image (choice d) = (window x \ overlap x (d.pt 17)).powerset := by
  rw [← five_image g h,powerset_image,← selection,image_image];rfl

lemma choices_inj (g : Posed x d) (h : d.Valid W) : Set.InjOn (choice d) (↑(range 32)) := by
  apply card_image_iff.mp
  rw [choice_set g h,← five_image g h,card_powerset,
    card_image_iff.mpr ((inj_slots h).mono (coe_subset.mpr in_fringe))]
  decide +kernel

lemma choice_sub (g : Posed x d) (h : d.Valid W) (hq : q<32) :
    choice d q ⊆ window x \ overlap x (d.pt 17) := by
  rw [← five_image g h]
  exact image_mono _ (chosen_sub hq)

def whites (v : Finset ℕ) := (v.filter (fun i => i%2=0)).card
def blacks (v : Finset ℕ) := (v.filter (fun i => ¬i%2=0)).card

lemma select_count (hq : q<32) : whites (selected q)=bucket q/5 ∧
    blacks (selected q)=bucket q%5 ∧ whites (fringe \ selected q)=1-bucket q/5 ∧
    blacks (fringe \ selected q)=4-bucket q%5 := by
  have a : ∀ q : Fin 32, whites (selected q)=bucket q/5 ∧
      blacks (selected q)=bucket q%5 ∧ whites (fringe \ selected q)=1-bucket q/5 ∧
      blacks (fringe \ selected q)=4-bucket q%5 := by decide +kernel
  exact a ⟨_,hq⟩

lemma color_prod (g : Posed x d) (h : d.Valid W) {u : Finset ℕ} (hu : u⊆fringe)
    (k : Step) (z : ℝ) (f : ℝ → ℝ) :
    (∏ w ∈ u.image d.pt, f (prob k z w)) =
      f (k.p z (isA x)) ^ whites u * f (k.p z (!isA x)) ^ blacks u := by
  have a := hu.trans in_fringe
  rw [prod_image ((inj_slots h).mono (coe_subset.mpr a)),
    ← prod_filter_mul_prod_filter_not u (fun i => i%2=0)]
  unfold whites blacks
  rw [← prod_const,← prod_const]
  apply congrArg₂ (· * ·)
  · apply prod_congr rfl
    intro i hi
    obtain ⟨b,c⟩ := mem_filter.mp hi
    rw [prob_eq,g.color (in_slots.mp (a b)),ite_eq_left c]
  apply prod_congr rfl
  intro i hi
  obtain ⟨b,c⟩ := mem_filter.mp hi
  rw [prob_eq,g.color (in_slots.mp (a b)),ite_eq_right c]

lemma choice_mass (g : Posed x d) (h : d.Valid W) (hq : q<32) (k : Step) (z : ℝ) :
    V4.mass (window x \ overlap x (d.pt 17)) (prob k z) (choice d q) =
      weight k z (isA x) (bucket q) := by
  rw [← five_image g h,V4.mass,choice,
    ← image_sdiff_of_injOn ((inj_slots h).mono (coe_subset.mpr in_fringe)) (chosen_sub hq)]
  have a := color_prod g h (chosen_sub hq) k z (fun p => p)
  have b := color_prod g h (u:=fringe \ selected q) sdiff_subset k z (fun p => 1-p)
  obtain ⟨u,v,w,t⟩ := select_count hq
  rw [a,b,u,v,w,t,weight,Packed.mass,coin,coin]
  ring

lemma five_mean (g : Posed x d) (h : d.Valid W) (k : Step) (z : ℝ) (F : Obs) :
    mean (window x \ overlap x (d.pt 17)).toList (prob k z) F =
    ∑ q ∈ range 32, weight k z (isA x) (bucket q) * F (choice d q) := by
  rw [mean_powerset,← choice_set g h,sum_image (choices_inj g h)]
  exact sum_congr rfl fun _ hq => by rw [choice_mass g h (mem_range.mp hq)]

end
end V4.Front
