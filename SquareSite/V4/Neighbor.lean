import SquareSite.V4.Frontier
import SquareSite.V4.Sorted

namespace V4.Front
open Packed Net Route
variable {good need left change n i : ℕ}

lemma positive (h : Nat.beq (minusBits need good) 0 = true) (h₁ : need.testBit i = true) :
    good.testBit i = true := by
  rw [Nat.beq_eq] at h
  have e := congrArg (fun x : ℕ => x.testBit i) h
  simpa only [minus_bit,h₁,Bool.true_and,Nat.zero_testBit,Bool.not_eq_false'] using e

lemma cover_hit (h : cover need good left change = true)
    (nb : ∀ i, need.testBit i = true → i<n)
    (gb : ∀ i, good.testBit i = true → i<n)
    (P : ℕ → Prop) (chain : ∀ j, change.testBit (j+1) = false → (P j ↔ P (j+1)))
    (pi : P i) (ni : need.testBit i = true) : ∃ j, j<n ∧ P j ∧ good.testBit j = true := by
  let miss := minusBits need good
  let lo := Nat.land miss left
  let hi := minusBits miss left
  let Found := ∃ j, j<n ∧ P j ∧ good.testBit j = true
  unfold cover at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  have L (i : ℕ) (p : P i) (m : lo.testBit i=true) : Found := by
    induction i with
    | zero =>
      have z := positive h.1 m
      rw [minus_bit,Nat.shiftLeft_eq',Nat.testBit_shiftLeft] at z
      simp at z
    | succ i ih =>
      have z := positive h.1 m
      rw [minus_bit,Bool.and_eq_true,Nat.shiftLeft_eq',Nat.testBit_shiftLeft,Nat.lor_eq,
        Nat.testBit_or,decide_eq_true (show i+1≥1 by omega),Bool.true_and,Nat.add_sub_cancel,
        Bool.or_eq_true,Bool.not_eq_true'] at z
      have t := (chain i z.2).mpr p
      rcases z.1 with e|e
      · exact ⟨i,gb _ e,t,e⟩
      exact ih t e
  have R (k : ℕ) (i : ℕ) (r : n-i=k) (p : P i) (m : hi.testBit i=true) : Found := by
    induction k generalizing i with
    | zero =>
      rw [show hi = minusBits (minusBits need good) left from rfl,minus_bit,minus_bit,
        Bool.and_eq_true,Bool.and_eq_true] at m
      have := nb i m.1.1
      omega
    | succ k ih =>
      have z := positive h.2 m
      rw [Nat.shiftRight_eq',Nat.testBit_shiftRight,minus_bit,Nat.lor_eq,Nat.testBit_or,
        Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',add_comm 1 i] at z
      have t := (chain i z.2).mp p
      rcases z.1 with e|e
      · exact ⟨_,gb _ e,t,e⟩
      exact ih (i+1) (by omega) t e
  cases q : good.testBit i
  · have u : miss.testBit i = true := by simp [miss,minus_bit,ni,q]
    cases e : left.testBit i
    · exact R (n-i) i rfl pi (by simp [hi,minus_bit,u,e])
    exact L i pi (by simp [lo,u,e])
  exact ⟨i,gb _ q,pi,q⟩

lemma any_bit (x : Vec) (n i : ℕ) :
    (merge x n).testBit i = true ↔ ∃ j<n, (x j).testBit i = true := merge_bit _ _ _

lemma none_bit (x : Vec) (n i : ℕ) :
    (merge x n).testBit i = false ↔ ∀ j<n, (x j).testBit i = false := by
  simp only [← Bool.not_eq_true,any_bit,not_exists,not_and]

lemma beside_ok (x i : ℕ) : (beside x).testBit (i+1) = false ↔ x.testBit i=x.testBit (i+1) := by
  rw [beside,Nat.xor_eq,Nat.testBit_xor,Nat.shiftLeft_eq',Nat.testBit_shiftLeft,
    decide_eq_true (show i+1≥1 by omega),Bool.true_and,Nat.add_sub_cancel]
  cases x.testBit i <;> cases x.testBit (i+1) <;> simp

lemma sameOn (d : ListDB) (k i : ℕ) (h : (d.breaks k).testBit (i+1) = false) :
    ∀ j<k, (d.A j).testBit i = (d.A j).testBit (i+1) ∧
      (d.B j).testBit i = (d.B j).testBit (i+1) ∧
      ∀ l<k, (d.E j l).testBit i = (d.E j l).testBit (i+1) := by
  rw [ListDB.breaks,none_bit] at h
  intro j hj
  have f := h j hj
  simp only [Nat.lor_eq,Nat.testBit_or,Bool.or_eq_false_iff,beside_ok,none_bit] at f
  exact ⟨f.1.1,f.1.2,f.2⟩

end V4.Front
