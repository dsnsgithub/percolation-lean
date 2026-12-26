import SquareSite.V4.EdgeValue
namespace V4.Packed
open Finset
noncomputable section
set_option maxHeartbeats 600000
variable {b : Book} {k : Step} {r s g i : ℕ} {a : Bool} {t : Tags} {z : ℝ}

lemma split_sum (n l : ℕ) (x : ℕ → ℝ) :
    ∑ i ∈ range (n*l), x i = ∑ g ∈ range n, ∑ j ∈ range l, x (g*l+j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

lemma ctrl_eq (hi : i<5) :
    colW b t r (ord s a) (g*5+i) =
      ∑ j ∈ range (sizes.atN g), ctrl b s a (tag t r g j) i := by
  rw [colW,show (g*5+i)/5=g by omega]
  have e : location (ord s a) (g*5+i) = 2*(s*5+i)+(if a then 0 else 1) := by
    unfold location ord
    cases a <;> simp only [Bool.false_eq_true,ite_true,ite_false] <;> omega
  rw [e]
  rfl

lemma low_eq (k : Step) (b : Book) (t : Tags) (s r : ℕ) (a : Bool) (z : ℝ) :
    mix (colW b t r (ord s a)) (loBasis k z a) 50 =
      ∑ g ∈ range 10, weight k z a g *
        ∑ j ∈ range (sizes.atN g), mix (ctrl b s a (tag t r g j)) (bar z) 5 := by
  rw [mix,show (50:ℕ)=10*5 from rfl,split_sum]
  refine sum_congr rfl fun g _ => ?_
  simp only [mix]
  conv_rhs => rw [sum_comm,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [ctrl_eq (mem_range.mp hi),Nat.cast_sum,loBasis,show (g*5+i)/5=g by
    have := mem_range.mp hi;omega,show (g*5+i)%5=i by have := mem_range.mp hi;omega,
    sum_mul,mul_sum]
  exact sum_congr rfl fun j _ => by ring

def winPays (k : Step) (s : ℕ) (z : ℝ) (b : Book) (t : Tags) (r : ℕ) (a : Bool) :=
  0 ≤ ∑ g ∈ range 10, weight k z a g *
    ∑ j ∈ range (sizes.atN g), fee b s z a (tag t r g j)

lemma by_unit (n : ℕ) (f : ℕ → ℝ) (d : ℝ) :
    ∑ j ∈ range n, f j / d = (∑ j ∈ range n, f j)/d := by
  simp [div_eq_mul_inv,sum_mul]

theorem paid_nonneg {f : ℕ → Program} {m : ℕ → Mat}
    (hb : Capped b) (hf : ∀ i, f i = evalM (m i)) (ht : Paid b f t)
    (hk : k.Valid) (hs : s<58) (h : checkW k a (m (ord s a)) = true)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (hr : r<256) : winPays k s z b t r a := by
  have e : ord s a < 116 := by unfold ord; split <;> omega
  have v := weighted hk h hz ((ht.scalar hb hf hr).2 _ e)
  rw [low_eq,mix] at v
  unfold winPays
  simp only [fee,by_unit,sum_sub_distrib,← mul_div_assoc,mul_sub]
  refine div_nonneg (sub_nonneg.mpr (le_trans ?_ v)) (by norm_num)
  exact le_of_eq (sum_congr rfl fun g _ => by rw [biasW,amount,Nat.cast_sum,mul_comm]; rfl)

end
end V4.Packed
#print axioms V4.Packed.paid_nonneg
#print axioms V4.Packed.secured_pays
