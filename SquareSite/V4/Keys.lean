import SquareSite.V4.Represent
namespace V4.Net
open Packed
noncomputable section
set_option maxHeartbeats 600000
variable {s i j r q : ℕ} {d : Board} {u v : Vec}

def Board.kept (d : Board) (s i j : ℕ) :=
  Has s i ∧ Has s j ∧ i≠j ∧ near i j ≠ true ∧ d.live s ∧ d.edge i j ∧
    ¬d.both i ∧ ¬d.both j ∧ ¬d.group i j

lemma Board.kept_rev (d : Board) (s i j : ℕ) : d.rev.kept s i j ↔ d.kept s i j := by
  have a (i : ℕ) : d.rev.both i ↔ d.both i := and_comm
  have b : d.rev.group i j ↔ d.group i j := or_comm
  rw [kept,live_rev,a,a,b]
  rfl

structure Key (v : Vec) (r s : ℕ) (d : Board) : Prop where
  order : cell v r 0 25 ≤ cell v r 25 25
  left : ∀ i<25, (v i).testBit r = true ↔ Has s i ∧ d.live s ∧ d.A i
  right : ∀ i<25, (v (25+i)).testBit r = true ↔ Has s i ∧ d.live s ∧ d.B i
  edge : ∀ i<25, ∀ j<25, (v (50+25*i+j)).testBit r = true ↔ d.kept s i j

def Shows (v : Vec) (r s : ℕ) (d : Board) := Key v r s d ∨ Key v r s d.rev

lemma shows_rev : Shows v r s d.rev ↔ Shows v r s d := by
  rw [Shows,Board.rev_rev,or_comm,Shows]

lemma meq {a b : Bool} (h : a = true ↔ b = true) : a=b := by
  cases a <;> cases b <;> simp_all

lemma Same.of_parts (l : ∀ i<25, (u i).testBit r = (v i).testBit q)
    (b : ∀ i<25, (u (25+i)).testBit r = (v (25+i)).testBit q)
    (e : ∀ i<25, ∀ j<25, (u (50+25*i+j)).testBit r = (v (50+25*i+j)).testBit q) :
    Same u r v q := by
  intro k hk
  by_cases h : k<25
  · exact l _ h
  by_cases f : k<50
  · simpa only [Nat.add_sub_of_le (show 25≤k by omega)] using b (k-25) (by omega)
  have a := e ((k-50)/25) (by omega) ((k-50)%25) (by omega)
  rwa [show 50+25*((k-50)/25)+(k-50)%25=k by omega] at a

lemma Same.symm (e : Same u r v q) : Same v q u r := fun i hi => (e i hi).symm

lemma Same.trans {w : Vec} {t : ℕ} (e : Same u r v q) (f : Same v q w t) : Same u r w t :=
  fun i hi => (e i hi).trans (f i hi)

lemma Same.key (e : Same u r v q) (h : Key u r s d) : Key v q s d := by
  refine ⟨?_,fun i hi => ?_,fun i hi => ?_,fun i hi j hj => ?_⟩
  · rw [← cell_congr (u:=u) (i:=r) (fun k hk => e k (by omega)),
      ← cell_congr (u:=u) (i:=r) (s:=25) (w:=25) (fun k hk => e k (by omega))]
    exact h.order
  · rw [← e i (by omega),h.left i hi]
  · rw [← e (25+i) (by omega),h.right i hi]
  · rw [← e _ (by omega),h.edge i hi j hj]

lemma Same.shows (e : Same u r v q) (h : Shows u r s d) : Shows v q s d :=
  h.imp e.key e.key

lemma Key.same (a : Key u r s d) (b : Key v q s d) : Same u r v q :=
  Same.of_parts (fun i hi => meq ((a.left i hi).trans (b.left i hi).symm))
    (fun i hi => meq ((a.right i hi).trans (b.right i hi).symm))
    (fun i hi j hj => meq ((a.edge i hi j hj).trans (b.edge i hi j hj).symm))

lemma Key.cross (a : Key u r s d) (b : Key v q s d.rev) : Same u r v q := by
  have l (i : ℕ) (hi : i<25) : (u i).testBit r=(v (25+i)).testBit q := by
    apply meq; rw [a.left i hi,b.right i hi,Board.live_rev];rfl
  have z (i : ℕ) (hi : i<25) : (u (25+i)).testBit r=(v i).testBit q := by
    apply meq; rw [a.right i hi,b.left i hi,Board.live_rev];rfl
  have x : cell u r 0 25 = cell v q 25 25 := num_congr (fun i hi => by rw [zero_add,l i hi])
  have y : cell u r 25 25 = cell v q 0 25 := num_congr (fun i hi => by rw [zero_add,z i hi])
  have k := a.order
  have t := b.order
  have g : cell v q 0 25 = cell v q 25 25 := by omega
  have eq (i : ℕ) (hi : i<25) : (v i).testBit q=(v (25+i)).testBit q := by
    unfold cell at g
    simpa only [zero_add] using num_inj g hi
  apply Same.of_parts (fun i hi => (l i hi).trans (eq i hi).symm)
    (fun i hi => (z i hi).trans (eq i hi))
  intro i hi j hj
  apply meq; rw [a.edge i hi j hj,b.edge i hi j hj,Board.kept_rev]

lemma Shows.same (a : Shows u r s d) (b : Shows v q s d) : Same u r v q := by
  rcases a with a|a <;> rcases b with b|b
  · exact a.same b
  · exact a.cross b
  · exact (b.cross a).symm
  exact a.same b

def Blank (v : Vec) (r : ℕ) := ∀ i<675, (v i).testBit r = false

lemma Blank.key (a : Blank v r) (h : ¬d.live s) : Key v r s d := by
  refine ⟨?_,fun i hi => ?_,fun i hi => ?_,fun i hi j hj => ?_⟩
  · rw [cell_zero (fun k hk => a _ (by omega))]; exact Nat.zero_le _
  · simp [a i (by omega),h]
  · simp [a (25+i) (by omega),h]
  simp [a (50+25*i+j) (by omega),Board.kept,h]

lemma Shows.blank (a : Shows v r s d) (h : ¬d.live s) : Blank v r := by
  let z : Vec := fun _ => 0
  have e : Blank z 0 := fun _ _ => Nat.zero_testBit _
  intro i hi
  exact (a.same (.inl (e.key h)) i hi).trans (e i hi)

end
end V4.Net
