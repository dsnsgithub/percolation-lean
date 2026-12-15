import SquareSite.V4.Links
import SquareSite.V4.Sorted
open SquareSite SquareSite.Comparison Finset
namespace V4.Net
open Packed Planar
noncomputable section
set_option maxHeartbeats 500000

def Has (s i : ℕ) := i<25 ∧ bit s i = true
instance (s i : ℕ) : Decidable (Has s i) := inferInstanceAs (Decidable (_ ∧ _))
def slots (s : ℕ) : Finset ℕ := (range 25).filter fun i => bit s i = true
lemma in_slots {i s : ℕ} : i ∈ slots s ↔ Has s i := by simp [slots,Has]

structure Board where
  ext : Finset Site
  l : Site
  r : Site
  pt : ℕ → Site

namespace Board
def rev (d : Board) := {d with l:=d.r,r:=d.l}
def under (d : Board) (f : ℕ → ℕ) := {d with pt:=fun i => d.pt (f i)}
def put (d : Board) (i : ℕ) := {d with ext:=insert (d.pt i) d.ext}
def mark (d : Board) (z : Site) (i : ℕ) := Link d.ext z (d.pt i)
def A (d : Board) := d.mark d.l
def B (d : Board) := d.mark d.r
def both (d : Board) (i : ℕ) := d.A i ∧ d.B i
def group (d : Board) (i j : ℕ) := d.A i ∧ d.A j ∨ d.B i ∧ d.B j
def edge (d : Board) (i j : ℕ) := Link d.ext (d.pt i) (d.pt j)
def final (d : Board) := Link d.ext d.l d.r
def meets (d : Board) (s : ℕ) (z : Site) := ∃ i, Has s i ∧ d.mark z i
def live (d : Board) (s : ℕ) := ¬ d.final ∧ d.meets s d.l ∧ d.meets s d.r
def patch (d : Board) (s : ℕ) := (slots s).image d.pt

structure Valid (d : Board) (s : ℕ) : Prop where
  left : d.l ∈ d.ext
  right : d.r ∈ d.ext
  inject : ∀ i j, Has s i → Has s j → d.pt i = d.pt j → i=j
  close : ∀ i j, Has s i → Has s j → (near i j = true ↔ Adj (d.pt i) (d.pt j))

variable {d : Board} {s t k i j : ℕ}

@[simp] lemma rev_rev (d : Board) : d.rev.rev = d := rfl

lemma live_rev (d : Board) (s : ℕ) : d.rev.live s ↔ d.live s := by
  have e : d.rev.final ↔ d.final := ⟨Link.symm,Link.symm⟩
  rw [live,e]
  exact and_congr_right fun _ => and_comm

lemma Valid.rev (h : d.Valid s) : d.rev.Valid s :=
  ⟨h.right,h.left,h.inject,h.close⟩
lemma Valid.restrict (h : d.Valid s) (p : ∀ i, Has t i → Has s i) : d.Valid t :=
  ⟨h.left,h.right,fun i j a b => h.inject i j (p i a) (p j b),
    fun i j a b => h.close i j (p i a) (p j b)⟩
lemma Valid.put (h : d.Valid s) (k : ℕ) : (d.put k).Valid s :=
  ⟨mem_insert_of_mem h.left,mem_insert_of_mem h.right,h.inject,h.close⟩
lemma Valid.sameEdge (h : d.Valid s) (e : d.group i j) : d.edge i j := by
  rcases e with ⟨x,y⟩|⟨x,y⟩
  · exact (Link.symm x).through h.left y
  exact (Link.symm x).through h.right y

lemma final_put (d : Board) (k : ℕ) : (d.put k).final ↔ d.final ∨ d.both k := link_insert

lemma mark_put (d : Board) (x : Site) (k i : ℕ) :
    (d.put k).mark x i ↔ d.mark x i ∨ d.mark x k ∧ d.edge k i :=
  link_insert.trans (or_congr Iff.rfl (and_congr Iff.rfl ⟨Link.symm,Link.symm⟩))

lemma edge_put (d : Board) (k i j : ℕ) :
    (d.put k).edge i j ↔ d.edge i j ∨ d.edge k i ∧ d.edge k j :=
  link_insert.trans (or_congr Iff.rfl (and_congr ⟨Link.symm,Link.symm⟩ ⟨Link.symm,Link.symm⟩))

lemma both_put (h : d.both i) (k : ℕ) : (d.put k).both i :=
  ⟨(mark_put d _ k i).mpr (.inl h.1),(mark_put d _ k i).mpr (.inl h.2)⟩

lemma mem_patch {x : Site} : x ∈ d.patch s ↔ ∃ i, Has s i ∧ d.pt i=x := by
  simp [patch,in_slots]

lemma live_of_final {T : Finset Site} (ht : T ⊆ d.patch s)
    (off : ¬d.final) (on_ : Link (d.ext ∪ T) d.l d.r) : d.live s := by
  obtain ⟨x,hx,e⟩ := on_.contact off
  obtain ⟨y,hy,f⟩ := on_.symm.contact (fun h => off h.symm)
  obtain ⟨i,hi,rfl⟩ := mem_patch.mp (ht hx)
  obtain ⟨j,hj,rfl⟩ := mem_patch.mp (ht hy)
  exact ⟨off,⟨i,hi,e⟩,⟨j,hj,f⟩⟩

lemma live_mono (p : ∀ i, Has t i → Has s i) (h : d.live t) : d.live s := by
  obtain ⟨off,⟨i,hi,e⟩,⟨j,hj,f⟩⟩ := h
  exact ⟨off,⟨i,p i hi,e⟩,⟨j,p j hj,f⟩⟩

lemma live_before (hk : Has s k) (p : ∀ i, Has t i → Has s i)
    (h : (d.put k).live t) : d.live s := by
  have m (z : Site) (a : (d.put k).meets t z) : d.meets s z := by
    obtain ⟨i,hi,e⟩ := a
    rcases (mark_put _ _ _ _).mp e with g|g
    · exact ⟨i,p i hi,g⟩
    exact ⟨k,hk,g.1⟩
  exact ⟨fun g => h.1 ((final_put _ _).mpr (.inl g)),m _ h.2.1,m _ h.2.2⟩

end Board
end
end V4.Net
