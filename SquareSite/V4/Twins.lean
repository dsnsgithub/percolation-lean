import SquareSite.V4.Compass
namespace V4.Net
open Planar Finset Packed Front
noncomputable section
set_option maxHeartbeats 1000000

variable {d e : Board} {D : Sheet} {v : Vec} {r i : ℕ} {x y : SquareSite.Site}

structure SameExt (d e : Board) : Prop where
  sets : d.ext=e.ext
  left : d.l=e.l
  right : d.r=e.r

structure Twins (d e : Board) : Prop extends SameExt d e where
  sites : ∀ i, Has H i → d.pt i=e.pt i

lemma Twins.rev (h : Twins d e) : Twins d.rev e.rev :=
  ⟨⟨h.sets,h.right,h.left⟩,h.sites⟩

lemma Twins.live (h : Twins d e) : d.live H ↔ e.live H := by
  have f (x) : d.meets H x ↔ e.meets H x := by
    apply exists_congr
    intro i
    apply and_congr_right
    intro hi
    rw [Board.mark,Board.mark,h.sets,h.sites _ hi]
  rw [Board.live,Board.live,Board.final,Board.final,h.sets,h.left,h.right,f,f]

lemma Twins.key (h : Twins d e) (a : Key v r H d) : Key v r H e := by
  refine ⟨a.order,fun i hi => ?_,fun i hi => ?_,fun i hi j hj => ?_⟩
  · rw [a.left _ hi,h.live]
    exact and_congr_right fun hi => and_congr_right fun _ => by
      rw [Board.A,Board.A,Board.mark,Board.mark,h.sets,h.left,h.sites _ hi]
  · rw [a.right _ hi,h.live]
    exact and_congr_right fun hi => and_congr_right fun _ => by
      rw [Board.B,Board.B,Board.mark,Board.mark,h.sets,h.right,h.sites _ hi]
  rw [a.edge _ hi _ hj,Board.kept,Board.kept,h.live]
  refine and_congr_right fun hi => and_congr_right fun hj => ?_
  simp only [Board.edge,Board.both,Board.group,Board.A,Board.B,Board.mark,h.sets,h.left,h.right,
    h.sites i hi,h.sites j hj]

lemma Twins.pass (h : Twins d e) (a : Index D) (g : Known D d) :
    Known D e ∧ name D d = name D e := by
  obtain ⟨i,hi,t⟩ := g
  have u : Shows D.graph i H e := t.imp h.key h.rev.key
  exact ⟨⟨i,hi,u⟩,(a.found hi t).trans (a.found hi u).symm⟩

lemma Known.flip (w : Known D d) (a : Index D) (z : d.Valid H) : Known D (d.under flipX) := by
  obtain ⟨i,hi,g⟩ := w
  obtain ⟨p,h⟩ := a.mirrorX
  obtain ⟨j,hj,q,_⟩ := h.move g z isoX hi
  exact ⟨_,hj,q⟩

lemma same_name (a : Index D) (z : d.Valid H) (w : Known D d)
    (u : Faces x y d.pt) (t : Faces x y e.pt) (h : SameExt d e) :
    Known D e ∧ name D d=name D e := by
  rcases u.equal t with eq|eq
  · exact Twins.pass ⟨h,eq⟩ a w
  obtain ⟨i,hi,g⟩ := w
  obtain ⟨p,b⟩ := a.mirrorY
  obtain ⟨j,hj,q,_⟩ := b.move g z isoY hi
  have v : Twins (d.under flipY) e := ⟨⟨h.sets,h.left,h.right⟩,eq⟩
  obtain ⟨r,l⟩ := v.pass a ⟨_,hj,q⟩
  exact ⟨r,by rw [← l,a.y hi g z,a.found hi g]⟩

def distH (i : ℕ) := (i/5-2)+(2-i/5)+(i%5-2)+(2-i%5)

lemma closer (hi : Has H i) (u : i≠12) : ∃ j, Has H j ∧ near i j=true ∧ distH j<distH i := by
  have f : ∀ i : Fin 25, Has H i → i.val≠12 →
      ∃ j : Fin 25, Has H j ∧ near i j=true ∧ distH j<distH i := by decide +kernel
  obtain ⟨j,v⟩ := f ⟨_,hi.1⟩ hi u
  exact ⟨j,v⟩

lemma Board.on_board (hi : Has H i) : d.pt i ∈ d.ext ∪ d.patch H :=
  mem_union_right _ (mem_patch.mpr ⟨i,hi,rfl⟩)

lemma Board.to_center (z : d.Valid H) {i : ℕ} (hi : Has H i) :
    Link (d.ext ∪ d.patch H) (d.pt i) (d.pt 12) := by
  by_cases u : i=12
  · subst i; exact Link.refl _ _
  obtain ⟨j,hj,edge,lt⟩ := closer hi u
  have e : Link (d.ext ∪ d.patch H) (d.pt i) (d.pt j) := .inl (.inr ((z.close i j hi hj).mp edge))
  exact e.through (on_board hj) (to_center z hj)
termination_by distH i

lemma Board.all_open (z : d.Valid H) (h : d.live H) : Link (d.ext ∪ d.patch H) d.l d.r := by
  obtain ⟨_,⟨i,hi,l⟩,⟨j,hj,r⟩⟩ := h
  have left := (Link.mono l (subset_union_left (s₂:=d.patch H))).through (on_board hi) (to_center z hi)
  have right := (Link.mono r (subset_union_left (s₂:=d.patch H))).through (on_board hj) (to_center z hj)
  exact left.through (on_board (by decide)) right.symm

end
end V4.Net
