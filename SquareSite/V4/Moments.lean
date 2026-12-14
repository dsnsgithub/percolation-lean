import SquareSite.V4.Product

/-! The fourth-moment estimate used to discard a boundary strip.
All calculations are with finite product means. No lower bound on a
closing probability is used for the fourth moment. -/

open SquareSite Finset
namespace V4
noncomputable section
variable {V U : Finset Site} {p : Site → ℝ} {v : Site}

def noise (p : Site → ℝ) (U : Finset Site) : Obs :=
  fun S => ∑ v ∈ U, (if v ∈ S then 1 else (0:ℝ)) - ∑ v ∈ U, p v

theorem mean_one (hv : v ∈ V) (p : Site → ℝ) (F : Obs) :
    mean V.toList p F =
      mean (V \ {v}).toList p (fun S => (1-p v)*F S + p v * F (insert v S)) := by
  rw [mean_split V {v} (singleton_subset_iff.mpr hv)]
  apply mean_congr
  intro S _
  simp [mean]

theorem mean_le_on (V : Finset Site) (hp : Envelope p (2/5)) {F G : Obs}
    (h : ∀ S ⊆ V, F S ≤ G S) : mean V.toList p F ≤ mean V.toList p G := by
  have e := mean_nonneg_on V.toList p hp (fun S => G S-F S)
    (by rw [toList_toFinset]; exact fun S hs => sub_nonneg.mpr (h S hs))
  rwa [mean_sub,sub_nonneg] at e

theorem mean_step (hp : Envelope p (2/5)) (hv : v ∈ V) {F G : Obs}
    (h : ∀ S : Finset Site, v ∉ S →
       (1-p v)*F S + p v*F (insert v S) ≤ (1-p v)*G S + p v*G (insert v S)) :
    mean V.toList p F ≤ mean V.toList p G := by
  rw [mean_one hv p F,mean_one hv p G]
  exact mean_le_on _ hp fun S hs => h S (fun e =>
    (mem_sdiff.mp (hs e)).2 (mem_singleton_self v))

private theorem quad (x b : ℝ) :
    (1-b)*(x-b)^2 + b*(x+(1-b))^2 ≤ x^2+1 := by
  nlinarith [sq_nonneg (b-1/2)]

private theorem fourth (x y : ℝ) (hl : -1 ≤ y) (hu : y ≤ 1) :
    (x+y)^4 ≤ x^4+4*x^3*y+8*x^2+3 := by
  have h : y^2 ≤ 1 := by nlinarith
  have h' : y^4 ≤ 1 := by nlinarith [sq_nonneg y]
  have h'' := mul_le_mul_of_nonneg_left h (sq_nonneg x)
  linarith only [h', h'', sq_nonneg (x*y-y^2)]

private theorem quart (x b : ℝ) (hl : 0 ≤ b) (hu : b ≤ 1) :
    (1-b)*(x-b)^4 + b*(x+(1-b))^4 ≤ x^4+8*x^2+3 := by
  have h := mul_le_mul_of_nonneg_left (fourth x (-b) (by linarith) (by linarith))
    (sub_nonneg.mpr hu)
  have g := mul_le_mul_of_nonneg_left (fourth x (1-b) (by linarith) (by linarith)) hl
  linarith only [h,g]

private theorem noise_skip (h : v ∉ U) (p : Site → ℝ) (S : Finset Site) :
    noise p U (insert v S) = noise p U S := by
  unfold noise
  congr 1
  refine sum_congr rfl fun w hw => ?_
  have e : w ≠ v := fun eq => h (eq ▸ hw)
  simp [e]

private theorem noise_step (h : v ∉ U) (p : Site → ℝ) (S : Finset Site) (hv : v ∉ S) :
    noise p (insert v U) S = noise p U S - p v ∧
    noise p (insert v U) (insert v S) = noise p U S + (1-p v) := by
  have e : ∀ T, noise p (insert v U) T =
      noise p U T + ((if v ∈ T then 1 else (0:ℝ)) - p v) := by
    intro T
    simp only [noise,sum_insert h]
    ring
  rw [e,e,noise_skip h]
  simp [hv,sub_eq_add_neg]

theorem noise_moments (hp : Envelope p (2/5)) (h : U ⊆ V) :
    mean V.toList p (fun S => (noise p U S)^2) ≤ (U.card:ℝ) ∧
    mean V.toList p (fun S => (noise p U S)^4) ≤ 4*(U.card:ℝ)^2 := by
  induction U using Finset.induction_on with
  | empty => simp [noise,mean_const]
  | @insert v U hv ih =>
    have hb : 0 ≤ p v := (by norm_num : (0:ℝ) ≤ 2/5).trans (hp v).1
    have hv' := h (mem_insert_self v U)
    obtain ⟨q,r⟩ := ih ((subset_insert v U).trans h)
    rw [card_insert_of_notMem hv,Nat.cast_add,Nat.cast_one]
    constructor
    · calc
        _ ≤ mean V.toList p (fun S => (noise p U S)^2+1) := by
          apply mean_step hp hv'
          intro S hs
          obtain ⟨e,f⟩ := noise_step hv p S hs
          rw [e,f,noise_skip hv]
          linarith only [quad (noise p U S) (p v)]
        _ ≤ _ := by rw [mean_add,mean_const]; exact add_le_add_left q _
    · calc
        _ ≤ mean V.toList p (fun S => (noise p U S)^4+8*(noise p U S)^2+3) := by
          apply mean_step hp hv'
          intro S hs
          obtain ⟨e,f⟩ := noise_step hv p S hs
          rw [e,f,noise_skip hv]
          linarith only [quart (noise p U S) (p v) hb (hp v).2]
        _ ≤ _ := by
          rw [mean_add,mean_add,mean_scale,mean_const]
          linarith only [q,r]

/-- Covariance identity at one site. The second function ignores the site. -/
theorem one_cov (hv : v ∈ V) (F G : Obs) (hG : ∀ S, G (insert v S) = G S) :
    mean V.toList p (fun S => (F S-G S)*((if v ∈ S then 1 else (0:ℝ))-p v)) =
      p v*(1-p v)*mean V.toList p (diff v F) := by
  rw [mean_one hv,mean_one hv,← mean_scale]
  apply mean_congr
  rw [toList_toFinset]
  intro S h
  have e : v ∉ S := fun hvS => (mem_sdiff.mp (h hvS)).2 (mem_singleton_self v)
  simp [e,diff,hG,erase_eq_of_notMem]
  ring

theorem strip_cov (h : U ⊆ V) (F G : Obs)
    (hG : ∀ v ∈ U, ∀ S, G (insert v S) = G S) :
    mean V.toList p (fun S => (F S-G S)*noise p U S) =
      ∑ v ∈ U, p v*(1-p v)*mean V.toList p (diff v F) := by
  unfold noise
  simp only [← sum_sub_distrib,mul_sum]
  rw [mean_sum]
  exact sum_congr rfl fun v hv => one_cov (h hv) F G (hG v hv)

private theorem truncate (x y t : ℝ) (hx : |x| ≤ 1) (ht : 0 ≤ t) :
    t^3 * (x*y) ≤ t^4*|x|+y^4 := by
  calc
    _ ≤ t^3 * (|x| * |y|) := mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans_eq (abs_mul x y)) (by positivity)
    _ ≤ _ := by
      rcases le_total |y| t with h|h
      · have a := mul_le_mul_of_nonneg_left h (show 0 ≤ t^3*|x| by positivity)
        linarith only [a,show 0 ≤ y^4 by positivity]
      · have a := mul_le_mul_of_nonneg_left hx (show 0 ≤ t^3*|y| by positivity)
        have b := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht h 3) (abs_nonneg y)
        rw [← pow_succ,Even.pow_abs (show Even 4 from ⟨2,rfl⟩)] at b
        linarith only [a,b,show 0 ≤ t^4*|x| by positivity]

/-- Finite boundary estimate before the telescoping average over side lengths. -/
theorem strip_bound (hp : Envelope p (2/5)) (h : U ⊆ V) (F G : Obs)
    (hG : ∀ v ∈ U, ∀ S, G (insert v S) = G S) (hFG : ∀ S, |F S-G S| ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    t^3 * (∑ v ∈ U, p v*(1-p v)*mean V.toList p (diff v F)) ≤
      t^4 * mean V.toList p (fun S => |F S-G S|) + 4*(U.card:ℝ)^2 := by
  rw [← strip_cov h F G hG,← mean_scale,← mean_scale]
  refine le_trans (b := mean V.toList p (fun S =>
    t^4*|F S-G S| + (noise p U S)^4)) ?_ ?_
  · exact mean_le_on V hp fun S _ => truncate _ _ _ (hFG S) ht
  · rw [mean_add]
    exact add_le_add (le_refl _) (noise_moments hp h).2

end
end V4
