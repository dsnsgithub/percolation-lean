import SquareSite.V4.RowCert
namespace V4.Packed
open Finset
noncomputable section
set_option maxHeartbeats 700000
variable {i j r s t : ℕ} {a : Bool} {m : Mat} {k : Step} {z : ℝ}

def wp (m : Mat) (j i : ℕ) := word 72 j (leftPivot (m.getD i 0))
def wq (m : Mat) (j i : ℕ) := word 72 j (rightPivot (m.getD i 0))
def wc (m : Mat) (j i : ℕ) := word 72 j (cost (m.getD i 0))

lemma hplus (hk : k.Valid) (h : checkH k a m = true) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hj : j<72) :
    poly 23 z (fun i => wp m j i*k.u^23) ≤ ((k.u:ℝ)^23*capacity k z a j)*scale56 := by
  rw [checkH,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at h
  have f := for_all h.1.1.2 hj
  rw [Bool.and_eq_true] at f
  rw [← scaled (edge_spec hk z a hj) f.1]
  apply poly_mono hz
  intro i hi
  have g := for_all h.2 hi
  rw [Bool.and_eq_true,Bool.and_eq_true] at g
  have e := for_all g.1.1 hj
  exact Nat.le_of_ble_eq_true e

lemma hminus (hk : k.Valid) (h : checkH k a m = true) (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hj : j<72) :
    ((k.u:ℝ)^23*capacity k z (!a) j)*scale56 ≤ poly 23 z (fun i => wq m j i*k.u^23) := by
  rw [checkH,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at h
  have f := for_all h.1.1.2 hj
  rw [Bool.and_eq_true] at f
  rw [← scaled (edge_spec hk z (!a) hj) f.2]
  apply poly_mono hz
  intro i hi
  have g := for_all h.2 hi
  rw [Bool.and_eq_true,Bool.and_eq_true] at g
  have e := for_all g.1.2 hj
  exact Nat.le_of_ble_eq_true e

lemma hcst (h : checkH k a m = true) (z : ℝ) (hj : j<5) :
    poly 23 z (wc m j) = bar z j * 2^18 := by
  rw [checkH,Bool.and_eq_true,Bool.and_eq_true] at h
  have f := for_all h.1.2 hj
  have eq := scaled (elev_spec z hj) f (2^18)
  rw [Nat.cast_pow,Nat.cast_ofNat] at eq
  refine Eq.trans ?_ eq
  refine sum_congr rfl fun i hi => ?_
  have g := for_all h.2 (mem_range.mp hi)
  rw [Bool.and_eq_true] at g
  have v := for_all g.2 hj
  rw [Bool.and_eq_true,Nat.beq_eq] at v
  rw [wc,v.1]

lemma thin_at (h : checkH k a m = true) (hi : i<24) : Thin (m.getD i 0) := by
  rw [checkH,Bool.and_eq_true] at h
  have g := for_all h.2 hi
  rw [Bool.and_eq_true] at g
  intro j hj
  have v := for_all g.2 hj
  rw [Bool.and_eq_true,Nat.ble_eq] at v
  exact v.2

lemma summatrix (v : Vec) (g : ℕ → Vec) (n : ℕ) (z : ℝ) :
    mix v (fun j => poly 23 z (g j)) n =
    poly 23 z (fun i => ∑ j ∈ range n, g j i*v j) := by
  simpa using mix_matrix v g (fun _ => 1) n 23 z

lemma raw_edge (h : checkH k a m = true) (hz : z ∈ Set.Icc (0:ℝ) 1)
    {p q x d : Vec}
    (g : ∀ c ∈ m, Thin c → dot 72 (rightPivot c) 72 q + dot 72 (cost c) 5 x ≤
      dot 72 (leftPivot c) 72 p + dot 72 (cost c) 5 d) :
    mix q (fun j => poly 23 z (wq m j)) 72 + mix x (fun j => poly 23 z (wc m j)) 5 ≤
    mix p (fun j => poly 23 z (wp m j)) 72 + mix d (fun j => poly 23 z (wc m j)) 5 := by
  rw [summatrix q (wq m),summatrix x (wc m),summatrix p (wp m),summatrix d (wc m)]
  unfold poly
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have u := thin_at h (mem_range.mp hi)
  rw [checkH,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Nat.beq_eq] at h
  have e : i<m.length := by rw [h.1.1.1]; exact mem_range.mp hi
  rw [← add_mul,← add_mul,← Nat.cast_add,← Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (g _ (by simp [List.getD,e]) u))
    (basis_nonneg hz _ _)

lemma pcst (h : checkH k a m = true) (z : ℝ) (x : Vec) :
    mix x (fun j => poly 23 z (wc m j)) 5 = mix x (bar z) 5 * 2^18 := by
  rw [← mix_mul]
  exact sum_congr rfl fun j hj => congrArg ((x j:ℝ) * ·) (hcst h z (mem_range.mp hj))

lemma poly_scale (w : Vec) (n d : ℕ) (z : ℝ) :
    poly d z (fun i => w i * n) = poly d z w * n := by
  rw [poly,poly,sum_mul]
  exact sum_congr rfl fun i _ => by rw [Nat.cast_mul]; ring

theorem edge_cost (hk : k.Valid) (h : checkH k a m = true) (hz : z ∈ Set.Icc (0:ℝ) 1)
    {p q x d : Vec}
    (g : ∀ c ∈ m, Thin c → dot 72 (rightPivot c) 72 q + dot 72 (cost c) 5 x ≤
      dot 72 (leftPivot c) 72 p + dot 72 (cost c) 5 d) :
    (mix x (bar z) 5 - mix d (bar z) 5)/2^38 ≤
      mix p (capacity k z a) 72 - mix q (capacity k z (!a)) 72 := by
  have hu : 0 < (k.u:ℝ)^23 := pow_pos (Nat.cast_pos.mpr hk.1) _
  have pn (j : ℕ) (hj : j<72) : poly 23 z (wp m j) ≤ capacity k z a j*scale56 := by
    have v := hplus hk h hz hj
    rw [poly_scale,Nat.cast_pow,mul_comm _ ((k.u:ℝ)^23),mul_assoc] at v
    exact le_of_mul_le_mul_left v hu
  have qn (j : ℕ) (hj : j<72) : capacity k z (!a) j*scale56 ≤ poly 23 z (wq m j) := by
    have v := hminus hk h hz hj
    rw [poly_scale,Nat.cast_pow,mul_comm _ ((k.u:ℝ)^23),mul_assoc] at v
    exact le_of_mul_le_mul_left v hu
  have v := raw_edge h hz g
  rw [pcst h,pcst h] at v
  have w := mix_mono pn p
  have y := mix_mono qn q
  rw [mix_mul] at w y
  norm_num [scale56] at w y ⊢
  linarith only [w,y,v]

end
end V4.Packed
