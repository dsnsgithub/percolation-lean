import SquareSite.V4.Lowering
namespace V4.Net
open Packed Route Planar
noncomputable section
set_option maxHeartbeats 900000
variable {d : Board} {r l a b i j n : ℕ} {u v : Vec}

def middle := 135168
def mid (l : ℕ) := 12+5*l
def mate (l : ℕ) := 29-mid l
lemma mid_pair (hl : l<2) : (mid l = 12 ∧ mate l = 17) ∨ (mid l = 17 ∧ mate l = 12) := by
  interval_cases l <;> decide
lemma mid_in (hl : l<2) : Has middle (mid l) := by interval_cases l <;> decide
lemma mate_in (hl : l<2) : Has middle (mate l) := by interval_cases l <;> decide

def Board.sensitive (d : Board) (i : ℕ) := ¬d.final ∧ d.both i

lemma sensitive_closed (hi : Has middle i) : d.sensitive i ↔ d.live middle ∧ d.both i :=
  ⟨fun h => ⟨⟨h.1,⟨i,hi,h.2.1⟩,⟨i,hi,h.2.2⟩⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

def Board.conn (d : Board) := (d.A 12 ∨ d.A 17) ∧ (d.B 12 ∨ d.B 17)
lemma sensitive_open (z : d.Valid middle) (hl : l<2) :
    (d.put (mate l)).sensitive (mid l) ↔ d.live middle ∧ d.conn ∧ ¬d.both (mate l) := by
  have hm := mid_in hl
  have hn := mate_in hl
  have e : d.edge (mate l) (mid l) :=
    .inl (.inr ((z.close _ _ hn hm).mp (by interval_cases l <;> decide)))
  have m : (d.put (mate l)).both (mid l) ↔ d.conn := by
    change ((d.put (mate l)).mark d.l (mid l) ∧ (d.put (mate l)).mark d.r (mid l)) ↔ _
    rw [Board.mark_put,Board.mark_put,and_iff_left e,and_iff_left e]
    rcases mid_pair hl with ⟨x,y⟩|⟨x,y⟩
    · rw [x,y];rfl
    rw [x,y]
    exact and_congr or_comm or_comm
  rw [Board.sensitive,Board.final_put,not_or,m]
  have get (z) (x : d.mark z 12 ∨ d.mark z 17) : d.meets middle z :=
    x.elim (fun h => ⟨12,by decide,h⟩) (fun h => ⟨17,by decide,h⟩)
  exact ⟨fun h => ⟨⟨h.1.1,get _ h.2.1,get _ h.2.2⟩,h.2,h.1.2⟩,
    fun h => ⟨⟨h.1.1,h.2.2⟩,h.2.1⟩⟩

lemma Shows.single (m : Shows u r middle d) (hi : Has middle i) :
    (singlePivot u i).testBit r = true ↔ d.live middle ∧ d.both i := by
  rw [singlePivot,Nat.land_eq,Nat.testBit_and,Bool.and_eq_true]
  rcases m with m|m
  · rw [m.left _ hi.1,m.right _ hi.1,Board.both];tauto
  rw [m.left _ hi.1,m.right _ hi.1,Board.live_rev]
  change (_ ∧ _ ∧ d.B i) ∧ (_ ∧ _ ∧ d.A i) ↔ _
  rw [Board.both];tauto

lemma Shows.double (m : Shows u r middle d) :
    (doublePivot u).testBit r = true ↔ d.live middle ∧ d.conn := by
  have a : Has middle 12 := by decide
  have b : Has middle 17 := by decide
  change (Nat.land (Nat.lor (u 12) (u 17)) (Nat.lor (u (25+12)) (u (25+17)))).testBit r = true ↔ _
  rw [Nat.land_eq,Nat.lor_eq,Nat.lor_eq,Nat.testBit_and,Nat.testBit_or,Nat.testBit_or,
    Bool.and_eq_true,Bool.or_eq_true,Bool.or_eq_true]
  rcases m with m|m
  · rw [m.left 12 a.1,m.left 17 b.1,m.right 12 a.1,m.right 17 b.1,Board.conn];tauto
  rw [m.left 12 a.1,m.left 17 b.1,m.right 12 a.1,m.right 17 b.1,Board.live_rev]
  change ((_ ∧ _ ∧ d.B 12) ∨ (_ ∧ _ ∧ d.B 17)) ∧
    ((_ ∧ _ ∧ d.A 12) ∨ (_ ∧ _ ∧ d.A 17)) ↔ _
  rw [Board.conn];tauto

lemma finish_at (h : complete u v n = true) (hi : i<n) :
    v i = (if Nat.beq (i%12) 0 then lastAt u (i/12) else 0) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [complete,Bool.and_eq_true,Nat.beq_eq] at h
    by_cases e : i=n
    · subst i; exact h.1
    exact ih h.2 (by omega)

lemma last_digit (h : complete u v 1728 = true) (hi : i<144) (r : ℕ) :
    cell v r (12*i) 12 = ((lastAt u i).testBit r).toNat := by
  refine num_eq (by cases (lastAt u i).testBit r <;> decide) ?_
  intro k hk
  rw [finish_at h (by omega),show (12*i+k)%12=k by omega,show (12*i+k)/12=i by omega]
  by_cases z : k=0
  · subst k
    cases e : (lastAt u i).testBit r <;> simp [e]
  rw [ite_eq_right (by rw [Nat.beq_eq];exact z),Nat.zero_testBit]
  cases (lastAt u i).testBit r <;> simp
  rw [show (1:ℕ)=2^0 by rfl,Nat.testBit_two_pow];simp [Ne.symm z]

lemma last_bits (m : Shows u r middle d) (z : d.Valid middle)
    (hl : l<2) (ha : a<8) (hb : b<9) :
    (lastAt u (72*l+(9*a+b))).testBit r = true ↔
    (a=0 ∧ b=0 ∧ d.sensitive (mid l)) ∨ (a=0 ∧ b=1 ∧ (d.put (mate l)).sensitive (mid l)) := by
  have e : (if Nat.ble (72*l+(9*a+b)) 71 then 12 else 17) = mid l := by
    unfold mid;split
    · rename_i h;rw [Nat.ble_eq] at h;omega
    rename_i h;rw [Nat.ble_eq] at h;omega
  unfold lastAt
  rw [e,show (72*l+(9*a+b))%72=9*a+b by omega]
  dsimp only
  split
  · rename_i h;rw [Nat.beq_eq] at h
    rw [m.single (mid_in hl),← sensitive_closed (mid_in hl)]
    simp [show a=0 by omega,show b=0 by omega]
  rename_i x;rw [Nat.beq_eq] at x
  split
  · rename_i h;rw [Nat.beq_eq] at h
    change (minusBits (doublePivot u) (singlePivot u (mate l))).testBit r = true ↔ _
    rw [minus_bit,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,m.double,
      m.single (mate_in hl),sensitive_open z hl]
    simp only [show a=0 by omega,show b=1 by omega]
    tauto
  rename_i y;rw [Nat.beq_eq] at y
  simp only [Nat.zero_testBit,Bool.false_eq_true,false_iff]
  rintro (⟨a,b,_⟩|⟨a,b,_⟩) <;> omega

end
end V4.Net
