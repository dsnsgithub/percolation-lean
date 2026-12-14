import SquareSite.V4.Bridge

/-! Translations. The same origin and port order are used for both colours. -/
open SquareSite SquareSite.Comparison Finset
namespace V4.Planar
noncomputable section
variable {i j : ℕ} {S T : Finset Site} {a b x y : Site}

def shift (x : Site) (S : Finset Site) : Finset Site := S.image (x+·)

@[simp] lemma in_shift : x + a ∈ shift x S ↔ a ∈ S := by simp [shift]

lemma mem_shift : a ∈ shift x S ↔ -x+a ∈ S := by
  conv_lhs => rw [← add_neg_cancel_left x a]
  exact in_shift

lemma sh_mono (x : Site) (h : S ⊆ T) : shift x S ⊆ shift x T := image_mono _ h

@[simp] lemma sh_zero (S : Finset Site) : shift 0 S = S := by simp [shift]

lemma sh_comp (x y : Site) (S : Finset Site) : shift x (shift y S) = shift (x+y) S := by
  simp only [shift,image_image,Function.comp_def,add_assoc]

@[simp] lemma sh_neg (x : Site) (S : Finset Site) : shift (-x) (shift x S) = S := by
  rw [sh_comp,neg_add_cancel,sh_zero]

@[simp] lemma sh_pos (x : Site) (S : Finset Site) : shift x (shift (-x) S) = S := by
  rw [sh_comp,add_neg_cancel,sh_zero]

lemma sh_inj (x : Site) : Function.Injective (shift x) :=
  Function.LeftInverse.injective (g:=shift (-x)) (sh_neg x)

lemma sh_union (x : Site) (S T : Finset Site) :
    shift x (S ∪ T) = shift x S ∪ shift x T := image_union _ _

lemma sh_inter (x : Site) (S T : Finset Site) :
    shift x (S ∩ T) = shift x S ∩ shift x T := by
  ext
  simp only [mem_shift,mem_inter]

lemma sh_diff (x : Site) (S T : Finset Site) :
    shift x (S \ T) = shift x S \ shift x T := by
  ext
  simp only [mem_shift,mem_sdiff]

lemma sh_insert (x a : Site) (S : Finset Site) :
    shift x (insert a S) = insert (x+a) (shift x S) := image_insert _ _ _

lemma sh_erase (x a : Site) (S : Finset Site) :
    shift x (S.erase a) = (shift x S).erase (x+a) := by
  ext z
  rw [mem_shift,mem_erase,mem_erase,mem_shift]
  have h : -x+z = a ↔ z = x+a := by rw [← add_right_inj x,add_neg_cancel_left]
  simp only [ne_eq,h]

lemma sh_disjoint (x : Site) (h : Disjoint S T) : Disjoint (shift x S) (shift x T) := by
  apply disjoint_left.mpr
  exact fun _ a b => disjoint_left.mp h (mem_shift.mp a) (mem_shift.mp b)

lemma sh_around (x y : Site) (k : ℕ) :
    shift x (around y k) = around (x+y) k := by
  ext
  simp only [mem_shift,mem_around, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
  omega

lemma sh_win (x y : Site) :
    shift x (window y) = window (x+y) := by
  ext w
  rw [mem_shift, window,window,mem_filter,mem_filter, ← sh_around,mem_shift]
  simp [sub_eq_add_neg,add_assoc,add_comm]

lemma sh_shape (x : Site) : shift x shape = window x := by
  change shift x (window 0) = _
  rw [sh_win,add_zero]

lemma touch_small : touches ⊆ around 0 3 := by decide +kernel

theorem inner_win (h : interior i j x) : window x ⊆ rect i j :=
  (filter_subset _ _).trans ((around_mono _ (by decide : 2 ≤ 6)).trans h)

theorem inner_touch (h : interior i j x) : shift x touches ⊆ rect i j := by
  have t := sh_mono x touch_small
  rw [sh_around,add_zero] at t
  exact t.trans ((around_mono x (by decide : 3 ≤ 6)).trans h)

lemma sh_path (x : Site) (h : Path S a b) : Path (shift x S) (x+a) (x+b) := by
  obtain ⟨u,h⟩ := h
  induction h with
  | refl => exact ⟨in_shift.mpr u,.refl⟩
  | @tail a b _ e ih =>
    have d : Adj (x+a) (x+b) := by simpa [Adj] using e.1
    exact ⟨ih.1,ih.2.tail ⟨d,in_shift.mpr e.2⟩⟩

lemma sh_path_iff (x : Site) : Path S a b ↔ Path (shift x S) (x+a) (x+b) :=
  ⟨sh_path x,fun h => by simpa using sh_path (-x) h⟩

end
end V4.Planar
