import SquareSite.V4.ArcWeights

namespace V4.Packed
noncomputable section
set_option maxHeartbeats 900000
variable {k : Step} {i n j m : ℕ}

def coin (p : ℝ) (n i : ℕ) := p^i*(1-p)^(n-i)
def mass (k : Step) (z : ℝ) (a : Bool) (n m i j : ℕ) :=
  coin (k.p z a) n i * coin (k.p z (!a)) m j
def bar (z : ℝ) (l : ℕ) := factor l * basis z 4 l
def weight (k : Step) (z : ℝ) (a : Bool) (g : ℕ) := mass k z a 1 4 (g/5) (g%5)
def capacity (k : Step) (z : ℝ) (a : Bool) (i : ℕ) :=
  mass k z a 7 8 (i/9) (i%9) * (if a then 1 else k.path.slope z)

lemma one_spec (h : k.Valid) (z : ℝ) (a op : Bool) :
    Spec z (deg a) ((if a then k.A else k.B) op)
      ((k.u:ℝ)^(deg a)*selectP (k.p z a) op) := by
  cases a
  · exact h.specB z _
  · simpa [deg] using h.specA z op

lemma state_spec (h : k.Valid) (z : ℝ) (a : Bool) (hi : i≤n) :
    Spec z (deg a*n) (state k a n i) ((k.u:ℝ)^(deg a*n)*coin (k.p z a) n i) := by
  have e := ((one_spec h z a true).pow i).mul ((one_spec h z a false).pow (n-i))
  have d := congrArg (deg a * ·) (show i+(n-i)=n by omega)
  rw [mul_add] at d
  rw [d] at e
  refine e.value ?_
  rw [← d,pow_add,coin,mul_pow,mul_pow,selectP,selectP]
  simp only [Bool.false_eq_true,ite_false,ite_true]
  ring

lemma prob_spec (h : k.Valid) (z : ℝ) (a : Bool) (hi : i≤n) (hj : j≤m) :
    Spec z (deg a*n+deg (!a)*m) (prob k a n m i j)
      ((k.u:ℝ)^(deg a*n+deg (!a)*m)*mass k z a n m i j) := by
  refine ((state_spec h z a hi).mul (state_spec h z (!a) hj)).value ?_
  rw [mass,pow_add]
  ring

lemma base_spec (h : k.Valid) (z : ℝ) (a : Bool) (hi : i<10) :
    Spec z (pd a) (baseW k a i) ((k.u:ℝ)^(pd a)*weight k z a i) := by
  have eq : pd a = deg a*1+deg (!a)*4 := by cases a <;> rfl
  rw [eq]
  exact prob_spec h z a (show i/5≤1 by omega) (show i%5≤4 by omega)

lemma lo_spec (h : k.Valid) (z : ℝ) (a : Bool) (hj : j<50) :
    Spec z (wd a) (lowW k a j) ((k.u:ℝ)^(pd a)*(weight k z a (j/5)*bar z (j%5))) := by
  have e := ((base_spec h z a (show j/5<10 by omega)).mul
    (mono_spec (show j%5≤4 by omega) (factor (j%5)) z)).mul (elevate_spec z (wd a-pd a-4))
  rw [show pd a+4+(wd a-pd a-4)=wd a by cases a <;> rfl] at e
  refine e.value ?_
  rw [bar,mul_one,mul_assoc]

lemma hi_spec (h : k.Valid) (z : ℝ) (a : Bool) (hi : i<10) :
    Spec z (wd a) (highW k a i) ((k.u:ℝ)^(pd a)*weight k z a i) := by
  have e := (base_spec h z a hi).mul (elevate_spec z (wd a-pd a))
  rw [show pd a+(wd a-pd a)=wd a by cases a <;> rfl,mul_one] at e
  exact e

lemma edge_spec (h : k.Valid) (z : ℝ) (a : Bool) (hj : j<72) :
    Spec z 23 (edgeProb k a j) ((k.u:ℝ)^23*capacity k z a j) := by
  have e := prob_spec h z a (show j/9 ≤ 7 by omega) (show j%9 ≤ 8 by omega)
  cases a
  · refine (e.mul (h.velocity z)).value ?_
    simp only [capacity,deg,Bool.false_eq_true,ite_false,Bool.not_false,ite_true]
    norm_num
    ring
  · refine (e.mul (fixed_spec 1 z)).value ?_
    norm_num [capacity,deg]

lemma elev_spec (z : ℝ) (hi : i<5) :
    Spec z 23 (elev i) (bar z i) := by
  have a := (mono_spec (show i≤4 by omega) (factor i) z).mul (elevate_spec z 19)
  rw [mul_one] at a
  exact a

lemma bar_sum (z : ℝ) : ∑ i ∈ Finset.range 5, bar z i = 1 := by
  norm_num [Finset.sum_range_succ,bar,basis,factor]
  ring

end
end V4.Packed
