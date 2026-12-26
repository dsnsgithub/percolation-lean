import SquareSite.V4.Flutter
import SquareSite.V4.Scatter

namespace V4.Packed.Small
def stage (d r c z : ℕ) :=
  ((r/d*d+c%d)*512 + (c/d*d+r%d))*1+z

variable {d r c z : ℕ}
lemma pair_bit (hd : 0<d) (dvd : d*2∣512) (hc : c < 512) (hz : z<1) (r : ℕ) :
    let p := stage (d*2) r c z
    p/(1*d)/512%2=c/d%2 ∧ p/(1*d)%2=r/d%2 := by
  let x := coord (d*2) r c
  let y := coord (d*2) c r
  have hy : y < 512 := coord_lt (by omega) dvd hc r
  change ((x*512+y)*1+z)/(1*d)/512%2 = _ ∧ ((x*512+y)*1+z)/(1*d)%2 = _
  rw [add_comm _ z,← Nat.div_div_eq_div_mul,Nat.add_mul_div_right _ _ (by decide),
    Nat.div_eq_of_lt hz,zero_add]
  constructor
  · rw [Nat.div_div_eq_div_mul,mul_comm d 512,← Nat.div_div_eq_div_mul,add_comm,
      Nat.add_mul_div_right _ _ (by decide),Nat.div_eq_of_lt hy,zero_add]
    exact coord_bit hd _ _
  · rw [← Nat.mod_mul_right_div_self]
    have he : (x*512+y)%(d*2)=y%(d*2) := by
      obtain ⟨n,h⟩ := dvd
      rw [add_comm,h,← mul_assoc,mul_comm x, mul_assoc,Nat.add_mul_mod_self_left]
    rw [he,Nat.mod_mul_right_div_self]
    exact coord_bit hd _ _

theorem stage_exchange (hd : 0<d) (dvd : d*2∣512) (hc : c < 512) (hz : z<1) (r : ℕ) :
    exchanges (1*d) (512*(1*d)) (stage (d*2) r c z) (stage d r c z) := by
  have ha : 0 < 1*d := by omega
  obtain ⟨h₁,h₂⟩ := pair_bit hd dvd hc hz r
  unfold exchanges
  rw [direct ha,indirect ha,h₁,h₂]
  have hr := coord_step d r c
  have hs := coord_step d c r
  have step : stage (d*2) r c z + (512*1*d)* (r/d%2) + 1*d*(c/d%2)
    = stage d r c z + (512*1*d)*(c/d%2)+1*d*(r/d%2) := by
    unfold coord at hr hs
    unfold stage
    rw [mul_assoc _ d (r/d%2),mul_assoc _ d (c/d%2),
        mul_assoc _ d (c/d%2),mul_assoc _ d (r/d%2)]
    omega
  rcases (show r/d%2=0 ∨ r/d%2=1 by omega) with h|h <;>
    rcases (show c/d%2=0 ∨ c/d%2=1 by omega) with k|k <;>
    norm_num [h,k] at step ⊢ <;> omega

theorem trans_bit (i r c z : ℕ) (hi : i ≤ 8) (hr : r < 256) (hc : c < 512) (hz : z < 1) (x : ℕ) :
    (transpose 512 256 1 x i).testBit (stage (2^i) r c z) =
      x.testBit ((r*512+c)*1+z) := by
  induction i with
  | zero => simp [transpose,stage,Nat.mod_one]
  | succ i ih =>
    rw [transpose,pow_succ]
    have dvd : 2^i*2∣512 := by
      rw [← pow_succ]
      exact Nat.pow_dvd_pow 2 (show i+1 ≤ 9 by omega)
    have e := Nat.two_pow_pos i
    have h₁ : 0 < 1*2^i := by omega
    have h₂ : 0 < 512*(1*2^i) := by omega
    have bound : stage (2^i*2) r c z < 512*256*1 := by
      have a : 2^i*2 ∣ 256 := by
        rw [← pow_succ]
        exact Nat.pow_dvd_pow 2 hi
      have b : coord (2^i*2) r c < 256 := by
        obtain ⟨s,hs⟩ := a
        have g := Nat.mod_lt c (by omega : 0 < 2^i*2)
        have f : r/(2^i*2)<s := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm,← hs]; exact hr)
        have l := Nat.mul_le_mul_right (2^i*2) f
        rw [Nat.succ_mul,mul_comm s _,← hs] at l
        unfold coord
        omega
      have u := coord_lt (by omega) dvd hc r
      unfold coord at b u
      unfold stage
      omega
    have hi' : i ≤ 7 := by omega
    have d₁ : 1*2^i*2 ∣ 512*256*1 := by interval_cases i <;> decide
    have d₂ : 512*(1*2^i)*2 ∣ 512*256*1 := by interval_cases i <;> decide
    exact (exchange_ok 512 256 1 i _ _ _ bound h₁ h₂ d₁ d₂ (stage_exchange e dvd hc hz r)).trans
      (ih (by omega))

end V4.Packed.Small
