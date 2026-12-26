import SquareSite.V4.Lanes
import SquareSite.V4.CheckWeights
import SquareSite.V4.Curve
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

/-! A homogeneous polynomial with natural coefficients. Expanded monomials
exist only in this proof. A single large-base evaluation recovers the
coefficients used by the executable checker. -/
namespace V4.Packed
open Finset
noncomputable section
set_option exponentiation.threshold 3000
def basis (z : ℝ) (d i : ℕ) := z^i*(1-z)^(d-i)
def Spec (z : ℝ) (d : ℕ) (f : Vec) (x : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a w : ι → ℕ),
    (∀ i, a i ≤ d) ∧ (∀ k, f k = ∑ i, w i * k ^ a i) ∧
    x = ∑ i, (w i : ℝ) * basis z d (a i)

variable {z x y : ℝ} {d e i j n k : ℕ} {f g : Vec}

lemma basis_nonneg (hz : z ∈ Set.Icc (0:ℝ) 1) (d i : ℕ) : 0 ≤ basis z d i :=
  mul_nonneg (pow_nonneg hz.1 _) (pow_nonneg (sub_nonneg.mpr hz.2) _)

lemma basis_mul (hi : i ≤ d) (hj : j ≤ e) (z : ℝ) :
    basis z (d+e) (i+j) = basis z d i * basis z e j := by
  unfold basis
  rw [show d+e-(i+j)=d-i+(e-j) by omega,pow_add,pow_add]
  ring

lemma mono_spec (hi : i ≤ d) (n : ℕ) (z : ℝ) :
    Spec z d (fun k => n*k^i) (n * basis z d i) := by
  refine ⟨Unit,inferInstance,fun _ => i,fun _ => n,fun _ => hi,?_,?_⟩ <;> simp

lemma fixed_spec (n : ℕ) (z : ℝ) : Spec z 0 (fun _ => n) n := by
  simpa [basis] using mono_spec (by decide : 0≤0) n z

lemma Spec.add (a : Spec z d f x) (b : Spec z d g y) : Spec z d (fun k => f k+g k) (x+y) := by
  obtain ⟨ι,I,p,q,h₁,h₂,h₃⟩ := a
  obtain ⟨κ,J,r,s,g₁,g₂,g₃⟩ := b
  let _ : Fintype ι := I
  let _ : Fintype κ := J
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim p r,Sum.elim q s,?_,?_,?_⟩
  · exact fun t => by cases t with
    | inl i => exact h₁ i
    | inr j => exact g₁ j
  · intro k
    simp [Fintype.sum_sum_type,h₂,g₂]
  · simp [Fintype.sum_sum_type,h₃,g₃]

lemma Spec.mul (a : Spec z d f x) (b : Spec z e g y) : Spec z (d+e) (fun k => f k*g k) (x*y) := by
  obtain ⟨ι,I,p,q,h₁,h₂,h₃⟩ := a
  obtain ⟨κ,J,r,s,g₁,g₂,g₃⟩ := b
  let _ : Fintype ι := I
  let _ : Fintype κ := J
  refine ⟨ι × κ,inferInstance,fun t => p t.1+r t.2,fun t => q t.1*s t.2,
    fun t => Nat.add_le_add (h₁ _) (g₁ _),?_,?_⟩
  · intro k
    change f k*g k = _
    rw [h₂,g₂,Fintype.sum_prod_type,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [pow_add]; ring
  · rw [h₃,g₃,Fintype.sum_prod_type,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [Nat.cast_mul,basis_mul (h₁ i) (g₁ j)]; ring

lemma Spec.pow (a : Spec z d f x) (n : ℕ) : Spec z (d*n) (fun k => f k ^ n) (x^n) := by
  induction n with
  | zero => simpa using fixed_spec 1 z
  | succ n ih => simpa only [pow_succ,Nat.mul_succ] using ih.mul a

lemma Spec.expansion (a : Spec z d f x) (h : little f = true) :
    x = ∑ j ∈ range (d+1), (coeff f j:ℝ)*basis z d j := by
  obtain ⟨ι,I,p,q,h₁,h₂,h₃⟩ := a
  let _ : Fintype ι := I
  let w (j : ℕ) := ∑ i, if p i=j then q i else 0
  have small (j : ℕ) (_ : j<d+1) : w j < 2^2688 := by
    rw [little,Nat.ble_eq,mask_eq] at h
    have l : w j ≤ f 1 := by
      rw [h₂]
      exact sum_le_sum fun i _ => by simp; split <;> simp
    have a : 0 < (2:ℕ)^2688 := Nat.two_pow_pos _
    omega
  have value : f radix = pack 2688 (d+1) w := by
    rw [h₂,pack]
    simp only [w,sum_mul]
    rw [sum_comm (s:=range (d+1))]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single_of_mem (p i) (mem_range.mpr (Nat.lt_succ_of_le (h₁ i)))]
    · simp only [ite_true,radix,Nat.shiftLeft_eq',Nat.shiftLeft_eq,one_mul]
    · exact fun j _ e => by simp [Ne.symm e]
  have qeq (j : ℕ) (hj : j ∈ range (d+1)) : coeff f j = w j := by
    rw [coeff,value,word_pack small (mem_range.mp hj)]
  rw [h₃]
  refine Eq.trans (b:=∑ j ∈ range (d+1), (w j : ℝ)*basis z d j) ?_
    (sum_congr rfl fun j hj => by rw [qeq j hj])
  simp only [w,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,sum_mul]
  rw [sum_comm (s:=range (d+1))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem (p i) (mem_range.mpr (Nat.lt_succ_of_le (h₁ i)))]
  · simp
  · exact fun j _ e => by simp [Ne.symm e]

end
end V4.Packed
