import SquareSite.V4.Average
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Differentiate the actual averaged crossing probability and telescope
over the physical path. Auxiliary weights can jump at a knot. -/
open SquareSite Finset
namespace V4
noncomputable section

def Arc.p (a : Arc) (z : ℝ) := rates (a.time z) (a.rate z)

theorem Arc.site_der (a : Arc) (z : ℝ) (v : Site) :
    HasDerivAt (fun t => a.p t v)
      (a.d * (if isA v then -1 else a.slope z)) z := by
  by_cases h : isA v = true
  · simpa [Arc.p,rates,h] using (a.time_der z).const_sub (1:ℝ)
  · simpa [Arc.p,rates,h] using a.rate_der z

theorem signed_der (n r s : ℕ) (a : Arc) (m z : ℝ) :
    HasDerivAt (fun t => m * H n (a.p t) r s)
      (a.d * drift (volume n) (a.p z) (drive m (a.slope z)) (edge n r) (edge n s)) z := by
  have e := (russo _ (nodup_toList (volume n)) a.p _ _ (a.site_der z)
    (crossing (edge n r) (edge n s))).const_mul m
  rw [toList_toFinset] at e
  convert e using 1
  · rfl
  unfold drift
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  unfold drive
  split <;> ring

def corrected (M : ℕ) (m s b : ℝ) : ℝ :=
  m*av (M^4) (rates s b) + (allowance/(M:ℝ))*s

theorem corrected_der (M : ℕ) (a : Arc) (m z : ℝ) :
    let n := M^4
    HasDerivAt (fun t => corrected M m (a.time t) (a.rate t))
      (a.d * (sumDrift n (a.p z) (drive m (a.slope z)) / (n:ℝ)^2 + allowance/(M:ℝ))) z := by
  let n := M^4
  have e : HasDerivAt (fun t => ∑ r ∈ range n, ∑ s ∈ range n, m * H n (a.p t) (r+1) (s+1))
      (∑ r ∈ range n, ∑ s ∈ range n, a.d *
        drift (volume n) (a.p z) (drive m (a.slope z)) (edge n (r+1)) (edge n (s+1))) z := by
    exact HasDerivAt.fun_sum fun r _ => HasDerivAt.fun_sum fun s _ =>
      signed_der n (r+1) (s+1) a m z
  simp only [← mul_sum] at e
  have u := (e.div_const ((n:ℝ)^2)).fun_add ((a.time_der z).const_mul (allowance/(M:ℝ)))
  convert u using 1
  · funext t
    unfold corrected av total Arc.p
    rw [mul_div_assoc]
  · unfold sumDrift total
    ring

def Pass (m : ℝ) (a : Arc) : Prop :=
  ∀ z ∈ Set.Icc (0:ℝ) 1, ∀ i j : ℕ, 20 ≤ i → 20 ≤ j →
    LocalTest i j (a.p z) (drive m (a.slope z))

def Track.pass (p : Track) (m : ℝ) : Prop :=
  links (fun x y => Pass m (arc p.unit x y)) p.first p.middle p.last

variable {m : ℝ} {M u : ℕ} {x y : Node}

set_option maxHeartbeats 750000 in
theorem segment_compare (hm : m = -1 ∨ m = 1) (hM : 0 < M)
    (hu : 0 < u) (h : joined u x y) (ok : Pass m (arc u x y)) :
    corrected M m (x.time u) (x.rate u) ≤ corrected M m (y.time u) (y.rate u) := by
  let a := arc u x y
  let f := fun z => corrected M m (a.time z) (a.rate z)
  have hder : ∀ z ∈ Set.Icc (0:ℝ) 1, 0 ≤ deriv f z := by
    intro z hz
    obtain ⟨hs,hb,hc⟩ := joined.range hu h hz
    rw [(corrected_der M a m z).deriv]
    apply mul_nonneg (h.length_pos hu).le
    have reg : Regular (a.p z) := rates_regular hs hb
    have low : ∀ v, -2 ≤ drive m (a.slope z) v := drive_bound hm hc
    have b := av_drift reg low hM (fun r _ s _ =>
      ok z hz (edge (M^4) (r+1)) (edge (M^4) (s+1))
        (by unfold edge; omega) (by unfold edge; omega))
    linarith only [b]
  have mon : MonotoneOn f (Set.Icc (0:ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun z _ => (corrected_der M a m z).continuousAt.continuousWithinAt
    · exact fun z _ => (corrected_der M a m z).differentiableAt.differentiableWithinAt
    · exact fun z hz => hder z (interior_subset hz)
  have t := mon (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have h0 : a.time 0 = x.time u := by simp [a,arc,Arc.time]
  have b0 : a.rate 0 = x.rate u := by simp [a,arc,Arc.rate]
  change corrected M m (a.time 0) (a.rate 0) ≤ corrected M m (a.time 1) (a.rate 1) at t
  rw [h0,b0,show a.time 1 = y.time u from (h.end_eq hu).1,
      show a.rate 1 = y.rate u from (h.end_eq hu).2.1] at t
  exact t

theorem chain_compare (hm : m = -1 ∨ m = 1) (hM : 0 < M)
    (hu : 0 < u) {xs : List Node} (h : links (joined u) x xs y)
    (ok : links (fun a b => Pass m (arc u a b)) x xs y) :
    corrected M m (x.time u) (x.rate u) ≤ corrected M m (y.time u) (y.rate u) := by
  induction xs generalizing x with
  | nil => exact segment_compare hm hM hu h ok
  | cons z zs ih =>
    rw [links] at h ok
    exact (segment_compare hm hM hu h.1 ok.1).trans (ih h.2 ok.2)

theorem path_compare {p : Track} (hm : m = -1 ∨ m = 1) (hM : 0 < M)
    (h : p.ok) (ok : p.pass m) :
    m * av (M^4) (rates 0 p.q) ≤
      m * av (M^4) (fun _ => p.t) + (allowance/(M:ℝ))*p.q := by
  have a := chain_compare hm hM h.1 ((test_iff _ _ _ _).mp h.2.2.2.2.2.2) ok
  have t₀ : p.first.time p.unit = 0 := by simp [Node.time,h.2.1]
  have t₁ : p.last.time p.unit = p.q := by rw [Node.time,Track.q,Node.rate,h.2.2.1]
  have eq : rates p.q (p.last.rate p.unit) = fun _ => p.t := by
    funext v
    change (if isA v then 1 - p.q else p.t) = p.t
    rw [show 1-p.q = p.t by linarith only [Track.complement h],ite_self]
  rw [corrected,corrected,t₀,t₁,eq,mul_zero,add_zero] at a
  exact a

end
end V4
