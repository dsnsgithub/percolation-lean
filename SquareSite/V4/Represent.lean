import SquareSite.V4.Board

open SquareSite
namespace V4.Net
open Packed Planar
noncomputable section
set_option maxHeartbeats 900000

/-- The full relation is needed only off diagonal and at vertices that
do not already touch both distinguished components. -/
structure Rep (g : Field) (r s : ℕ) (d : Board) : Prop where
  done : g.done.testBit r = true ↔ d.final
  left : ¬d.final → ∀ i, Has s i → ((g.a i).testBit r = true ↔ d.A i)
  right : ¬d.final → ∀ i, Has s i → ((g.b i).testBit r = true ↔ d.B i)
  edge : ¬d.final → ∀ i j, Has s i → Has s j → i≠j → ¬d.both i → ¬d.both j →
    ((g.e i j).testBit r = true ↔ d.edge i j)

variable {d : Board} {g : Field} {r s t k i j n : ℕ} {u v : Vec}

def Delete (s t k : ℕ) := Has s k ∧ (∀ i, Has t i ↔ Has s i ∧ i≠k)

lemma Delete.sub (h : Delete s t k) (i : ℕ) (hi : Has t i) : Has s i := ((h.2 i).mp hi).1
lemma Delete.diff (h : Delete s t k) (hi : Has t i) : k≠i := ((h.2 i).mp hi).2.symm

lemma Rep.sub (h : Rep g r s d) (p : ∀ i, Has t i → Has s i) : Rep g r t d :=
  ⟨h.done,fun off i hi => h.left off i (p i hi),fun off i hi => h.right off i (p i hi),
   fun off i j hi hj => h.edge off i j (p i hi) (p j hj)⟩

lemma Rep.grow (h : Rep g r s d) (p : Delete s t k) : Rep (g.openAt k) r t (d.put k) := by
  have z : ¬(d.put k).final → ¬d.final ∧ ¬d.both k :=
    fun off => not_or.mp (fun e => off ((Board.final_put d k).mpr e))
  have post (v : Vec) (x : Site)
      (eq : ¬d.final → ∀ i, Has s i → ((v i).testBit r = true ↔ d.mark x i))
      (use : ∀ i, d.both i → d.mark x i)
      (off : ¬(d.put k).final) (i : ℕ) (hi : Has t i) :
      (Nat.lor (v i) (Nat.land (v k) (g.e k i))).testBit r = true ↔ (d.put k).mark x i := by
    have a := z off
    rw [Nat.lor_eq,Nat.land_eq,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,
      eq a.1 i (p.sub i hi),eq a.1 k p.1,Board.mark_put]
    by_cases e : d.both i
    · exact iff_of_true (.inl (use _ e)) (.inl (use _ e))
    rw [h.edge a.1 k i p.1 (p.sub i hi) (p.diff hi) a.2 e]
  refine ⟨?_,post g.a d.l h.left (fun _ e => e.1),post g.b d.r h.right (fun _ e => e.2),?_⟩
  · change (Nat.lor g.done (Nat.land (g.a k) (g.b k))).testBit r = true ↔ _
    rw [Nat.lor_eq,Nat.land_eq,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,
      h.done,Board.final_put]
    by_cases e : d.final
    · simp [e]
    rw [h.left e k p.1,h.right e k p.1];rfl
  intro off i j hi hj ne ai aj
  have a := z off
  have li : ¬d.both i := fun e => ai (Board.both_put e k)
  have lj : ¬d.both j := fun e => aj (Board.both_put e k)
  change (Nat.lor (g.e i j) (Nat.land (g.e k i) (g.e k j))).testBit r = true ↔ _
  rw [Nat.lor_eq,Nat.land_eq,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,
    h.edge a.1 i j (p.sub _ hi) (p.sub _ hj) ne li lj,
    h.edge a.1 k i p.1 (p.sub _ hi) (p.diff hi) a.2 li,
    h.edge a.1 k j p.1 (p.sub _ hj) (p.diff hj) a.2 lj,Board.edge_put]

lemma Rep.live (h : Rep g r s d) : (g.live s).testBit r = true ↔ d.live s := by
  have m (v : Vec) (x : Site)
      (e : ∀ i, Has s i → ((v i).testBit r = true ↔ d.mark x i)) :
      (merge (keep s v) 25).testBit r = true ↔ d.meets s x := by
    rw [merge_bit]
    constructor
    · rintro ⟨i,hi,eq⟩
      unfold getB keep at eq
      split at eq
      · rename_i y
        exact ⟨i,⟨hi,y⟩,(e _ ⟨hi,y⟩).mp eq⟩
      simp at eq
    rintro ⟨i,hi,f⟩
    exact ⟨i,hi.1,by simpa [getB,keep,hi.2] using (e _ hi).mpr f⟩
  rw [Field.live,minus_bit,Nat.land_eq,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',← Bool.not_eq_true,h.done]
  by_cases off : d.final
  · simp [off,Board.live]
  rw [m g.a d.l (h.left off),m g.b d.r (h.right off),Board.live,and_comm]

lemma Rep.group (h : Rep g r s d) (off : ¬d.final) (hi : Has s i) (hj : Has s j) :
    (g.within i j).testBit r = true ↔ d.group i j := by
  simp only [Field.within,Nat.land_eq,Nat.lor_eq,Nat.testBit_or,Nat.testBit_and,
    Bool.or_eq_true,Bool.and_eq_true,h.left off i hi,h.left off j hj,h.right off i hi,h.right off j hj]
  rfl

end
end V4.Net
