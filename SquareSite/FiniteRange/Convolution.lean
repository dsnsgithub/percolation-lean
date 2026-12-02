module

public import SquareSite.Core.Bernoulli
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Scalar estimates for exit decompositions and cluster-size tails. -/

public section

open Set Filter
open scoped Topology

namespace SquareSite

theorem translated_sum_bound (τ : Site → ℝ) (hτ : ∀ z, τ z ≤ 1)
    (d : Finset Site) (keys : Finset (Finset Site)) (E : Finset Site → Finset Site)
    (w : Finset Site → ℝ) (nonneg : ∀ k, 0 ≤ w k) (φ : ℝ)
    (cost : φ = ∑ k ∈ keys, (E k).card * w k) (hcost : φ < 1)
    (recurrence : ∀ z, τ z ≤ (if z ∈ d then 1 else 0) + ∑ k ∈ keys, ∑ x ∈ E k, w k * τ (z-x))
    (s : Finset Site) : ∑ z ∈ s, τ z ≤ d.card / (1-φ) := by
  classical
  let mass := fun v : Site ↦ ∑ z ∈ s, τ (z-v)
  let M := ⨆ v, mass v
  have bdd : BddAbove (range mass) := by
    refine ⟨(s.card : ℝ), ?_⟩
    rintro _ ⟨v, rfl⟩
    calc
      mass v ≤ ∑ _z ∈ s, (1:ℝ) := Finset.sum_le_sum fun _ _ ↦ hτ _
      _ = _ := by simp
  have leM (v) : mass v ≤ M := le_ciSup bdd v
  have est (v : Site) : mass v ≤ d.card + φ*M := by
    have inside : (∑ z ∈ s, if z-v ∈ d then (1:ℝ) else 0) ≤ d.card := by
      let t := s.filter fun z ↦ z-v ∈ d
      have sub : t.image (fun z ↦ z-v) ⊆ d := by
        intro y hy
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
        exact (Finset.mem_filter.mp hz).2
      have inj : Function.Injective (fun z : Site ↦ z-v) := fun _ _ h ↦ sub_left_inj.mp h
      have hc := Finset.card_le_card sub
      rw [Finset.card_image_of_injective _ inj] at hc
      rw [← Finset.sum_filter]; simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hc
    have reorganize :
        (∑ z ∈ s, ∑ k ∈ keys, ∑ x ∈ E k, w k * τ (z-v-x)) =
        ∑ k ∈ keys, ∑ x ∈ E k, w k * mass (v+x) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      simp only [mass, Finset.mul_sum, sub_sub]
    have inequality := Finset.sum_le_sum (s := s) (fun z _ ↦ recurrence (z-v))
    change mass v ≤ ∑ z ∈ s, ((if z-v ∈ d then (1:ℝ) else 0) +
      ∑ k ∈ keys, ∑ x ∈ E k, w k * τ (z-v-x)) at inequality
    rw [Finset.sum_add_distrib, reorganize] at inequality
    apply inequality.trans (add_le_add inside ?_)
    calc
      _ ≤ ∑ k ∈ keys, ∑ _x ∈ E k, w k*M :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_left (leM (v+x)) (nonneg k)
      _ = φ*M := by
        rw [cost, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k _
        simp [mul_assoc]
  have bound : M ≤ d.card + φ*M := ciSup_le est
  have hM : M ≤ d.card / (1-φ) := by
    apply (le_div_iff₀ (sub_pos.mpr hcost)).mpr
    linarith only [bound]
  simpa [mass] using (leM 0).trans hM

theorem scaled_tail_of_summable {T : ℕ → ℝ} (pos : ∀ n, 0 ≤ T n) (dec : Antitone T)
    (sum : Summable T) : Tendsto (fun n : ℕ ↦ (n : ℝ)*T n) atTop (𝓝 0) := by
  let S := fun n ↦ ∑ j ∈ Finset.range n, T j
  have lim : Tendsto S atTop (𝓝 (∑' j, T j)) := sum.hasSum.tendsto_sum_nat
  have half : Tendsto (fun n : ℕ ↦ n/2) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ (eventually_ge_atTop (2*b)).mono (fun n hn ↦ by omega)
  have upper (n : ℕ) : (n : ℝ)*T n ≤ 2*(S n - S (n/2)) := by
    let k := n/2
    have klen : k + (n-k) = n := by dsimp [k]; omega
    have block : ((n-k : ℕ) : ℝ)*T n ≤ ∑ j ∈ Finset.range (n-k), T (k+j) := by
      calc
        _ = ∑ _j ∈ Finset.range (n-k), T n := by simp
        _ ≤ _ := Finset.sum_le_sum fun j hj ↦ dec (by have := Finset.mem_range.mp hj; omega)
    have identity : S k + (∑ j ∈ Finset.range (n-k), T (k+j)) = S n := by
      simpa only [S, klen] using (Finset.sum_range_add T k (n-k)).symm
    have hlen : (n : ℝ) ≤ 2*((n-k : ℕ) : ℝ) := by exact_mod_cast (show n ≤ 2*(n-k) by dsimp [k]; omega)
    change _ ≤ 2*(S n-S k)
    linarith only [mul_le_mul_of_nonneg_right hlen (pos n), block, identity]
  apply squeeze_zero (fun n ↦ mul_nonneg (Nat.cast_nonneg n) (pos n)) upper
  simpa only [Function.comp_def, sub_self, mul_zero] using (lim.sub (lim.comp half)).const_mul 2

end SquareSite
