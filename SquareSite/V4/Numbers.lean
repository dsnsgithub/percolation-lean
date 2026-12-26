import SquareSite.V4.Spread
import SquareSite.V4.Routing
import SquareSite.V4.GeometryLit

namespace V4.Route
open Packed
variable {i j r k b w s h : ℕ} {u v : Vec} {a : Info}

theorem Checked.hit (e : Checked a u v w) (hi : a.need.testBit i = true) :
    ∃ j, j < a.n ∧ a.source.testBit j = true ∧
      ∀ k < w, (u k).testBit j = (v k).testBit i := by
  obtain ⟨j,b,t,z⟩ := Route.hit e.1 hi
  refine ⟨j,b,t,?_⟩
  intro k hk
  have x := e.2 k (Nat.zero_le _) (by omega)
  simp only [quick,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq] at x
  rcases x with ⟨x,y⟩|x
  · rw [x,y,Nat.zero_testBit,Nat.zero_testBit]
  exact z _ _ x

lemma mask_bit (n j : ℕ) : (mask n).testBit j = decide (j<n) := by
  rw [mask_eq,Nat.testBit_two_pow_sub_one]

lemma Checked.fullHit {p : Plan} {n m : ℕ} (e : Checked (Net.full p n m) u v w) (hi : i<m) :
    ∃ j, j<n ∧ ∀ k < w, (u k).testBit j = (v k).testBit i := by
  obtain ⟨j,b,_,z⟩ := e.hit (show (mask m).testBit i = true by rw [mask_bit,decide_eq_true hi])
  exact ⟨j,b,z⟩
end V4.Route

namespace V4.Net
open Packed

/-- Unsigned value of a consecutive group of columns, low bit first. -/
def num (x : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | w+1 => num x w + (if x w then 2^w else 0)
def cell (v : Vec) (r s w : ℕ) := num (fun k => (v (s+k)).testBit r) w

variable {i j r k b w s h x : ℕ} {u v : Vec} {p q : ℕ → Bool}

lemma num_lt (p : ℕ → Bool) (w : ℕ) : num p w < 2^w := by
  induction w with
  | zero => simp [num]
  | succ w ih => rw [num,pow_succ];split <;> omega

lemma num_eq (hx : x<2^w) (e : ∀ k<w, p k=x.testBit k) : num p w=x := by
  induction w generalizing x with
  | zero => simp [num];omega
  | succ w ih =>
    have t : num p w = x%2^w := by
      refine ih (Nat.mod_lt _ (Nat.two_pow_pos _)) fun k hk => ?_
      rw [Nat.testBit_mod_two_pow,decide_eq_true hk,Bool.true_and,e k (by omega)]
    rw [num,t,e w (by omega),Nat.testBit_eq_decide_div_mod_eq]
    have y := Nat.mod_add_div x (2^w)
    rw [pow_succ] at hx
    have z : x/2^w < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by omega)
    have ll := Nat.zero_le (x/2^w)
    rcases (show x/2^w=0 ∨ x/2^w=1 by omega) with g|g <;> simp [g] at y ⊢ <;> omega

lemma num_congr (e : ∀ k<w, p k=q k) : num p w = num q w := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [num,num,e w (by omega),ih (fun i hi => e i (by omega))]

lemma cell_congr (e : ∀ k < s+w, (u k).testBit i=(v k).testBit j) :
    cell u i s w = cell v j s w :=
  num_congr fun k hk => e (s+k) (by omega)

lemma cell_zero (e : ∀ k<w, (u (s+k)).testBit i = false) :
    cell u i s w = 0 :=
  num_eq (Nat.two_pow_pos _) fun k hk => by rw [e k hk,Nat.zero_testBit]

end V4.Net
