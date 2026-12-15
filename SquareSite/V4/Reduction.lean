import SquareSite.V4.Endpoints
import SquareSite.V4.Tracks

/-! End-to-end analytical reduction for the original critical probability.
The local tests below are hypotheses, not new postulates. -/

open SquareSite SquareSite.Comparison SquareSite.Duality Filter
open scoped Topology unitInterval
namespace V4
noncomputable section

lemma small_errors {a b : ℕ → ℝ} (q : ℝ)
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) :
    ∃ M : ℕ, 0 < M ∧ 300*a (M^4) + 300*b (M^4) + allowance/(M:ℝ)*q < 1 := by
  have e := ha.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/1000))
  have f := hb.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/1000))
  obtain ⟨n,hn⟩ := eventually_atTop.1 (e.and f)
  obtain ⟨k,hk⟩ := exists_nat_gt (3*allowance*q)
  let M := n+k+1
  have hm : 0 < M := by unfold M; omega
  have h₁ : n ≤ M^4 := (show n ≤ M by unfold M; omega).trans (Nat.le_self_pow (by decide : 4 ≠ 0) M)
  have h₂ : (k:ℝ) < M := by exact_mod_cast (show k < M by unfold M; omega)
  have h₃ : allowance/(M:ℝ)*q < 1/3 := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith only [hk,h₂]
  obtain ⟨x,y⟩ := hn (M^4) h₁
  exact ⟨M,hm,by linarith only [x,y,h₃]⟩

theorem Track.target_mem {p : Track} (h : p.ok) : p.t ∈ Set.Icc (0:ℝ) 1 ∧ p.q ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨x,y⟩ := (Node.bounds h.1 h.2.2.2.2.2.1).2.1
  obtain ⟨u,v⟩ := (Node.bounds h.1 h.2.2.2.2.1).2.1
  unfold t q
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem lower_of_local {p : Track} (h : p.ok) (ok : p.pass (-1)) :
    p.t ≤ (criticalProbability:ℝ) := by
  by_contra! hbad
  let t : unitInterval := ⟨p.t,(Track.target_mem h).1⟩
  let q : unitInterval := ⟨p.q,(Track.target_mem h).2⟩
  have e := Track.complement h
  have l : q < matchingCritical := by
    change p.q < (matchingCritical:ℝ)
    linarith only [e,critical_sum,hbad]
  have r : σ t < matchingCritical := by
    change 1-p.t < (matchingCritical:ℝ)
    linarith only [critical_sum,hbad]
  obtain ⟨M,hM,he⟩ := small_errors p.q (Star.subcritical_scaled_tail q l)
    (Star.subcritical_scaled_tail (σ t) r)
  have f : av (M^4) (rates 0 p.q) ≤ 300*(((M^4:ℕ):ℝ)*Star.clusterTail (M^4) q) :=
    start_low q (pow_pos hM _)
  have g : 1-300*(((M^4:ℕ):ℝ)*Star.clusterTail (M^4) (σ t)) ≤ av (M^4) (fun _ => p.t) :=
    end_high t (pow_pos hM _)
  have a := path_compare (Or.inl rfl) hM h ok
  linarith only [f,g,a,he]

theorem upper_of_local {p : Track} (h : p.ok) (ok : p.pass 1) :
    (criticalProbability:ℝ) ≤ p.t := by
  by_contra! hbad
  let t : unitInterval := ⟨p.t,(Track.target_mem h).1⟩
  let q : unitInterval := ⟨p.q,(Track.target_mem h).2⟩
  have l : σ q < criticalProbability := by
    change 1-p.q < (criticalProbability:ℝ)
    linarith only [Track.complement h,hbad]
  have r : t < criticalProbability := hbad
  obtain ⟨M,hM,he⟩ := small_errors p.q (subcritical_scaled_tail (σ q) l)
    (subcritical_scaled_tail t r)
  have f : 1-300*(((M^4:ℕ):ℝ)*clusterTail (M^4) (σ q)) ≤ av (M^4) (rates 0 p.q) :=
    start_high q (pow_pos hM _)
  have g : av (M^4) (fun _ => p.t) ≤ 300*(((M^4:ℕ):ℝ)*clusterTail (M^4) t) :=
    end_low t (pow_pos hM _)
  have a := path_compare (Or.inr rfl) hM h ok
  linarith only [f,g,a,he]

theorem bounds_of_local (lo : l4s.pass (-1)) (hi : u4s.pass 1) :
    1603822590943/2708087545455 ≤ (criticalProbability:ℝ) ∧
    (criticalProbability:ℝ) ≤ 17698637349997/29834498999995 := by
  rw [← l4s_target,← u4s_target]
  exact ⟨lower_of_local l4s_ok lo,upper_of_local u4s_ok hi⟩

theorem strict_of_local (lo : l4s.pass (-1)) (hi : u4s.pass 1) :
    1764204850037/2978896300000 < (criticalProbability:ℝ) ∧
    (criticalProbability:ℝ) < 353972747/596689980 := by
  rw [← l4_target,← u4_target]
  exact ⟨lt_of_lt_of_le strict_gap.2.1 (lower_of_local l4s_ok lo),
    lt_of_le_of_lt (upper_of_local u4s_ok hi) strict_gap.2.2.2.1⟩

theorem decimal_of_local (lo : l4s.pass (-1)) (hi : u4s.pass 1) :
    592234395684/10^12 < (criticalProbability:ℝ) ∧
    (criticalProbability:ℝ) < 593227235021/10^12 := by
  exact ⟨lt_of_lt_of_le (strict_gap.1.trans strict_gap.2.1) (lower_of_local l4s_ok lo),
    lt_of_le_of_lt (upper_of_local u4s_ok hi) (strict_gap.2.2.2.1.trans strict_gap.2.2.2.2)⟩

end
end V4

#print axioms V4.lower_of_local
#print axioms V4.upper_of_local
#print axioms V4.strict_of_local
#print axioms V4.bounds_of_local
#print axioms V4.decimal_of_local
