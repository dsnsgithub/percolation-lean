module

public import SquareSite.Upper.DiffSub.SwitchModel
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Tile-level Hasse-DAG flow certificates and unnormalized Bernstein polynomials

This module provides the abstract certification machinery for the overlapping-tile differential
substitution method:

1. **Hasse-DAG flow lemma** (`sum_mul_nonpos_of_flow`): given a monotone nonnegative function
   `g : Fin M → ℝ` with respect to a relation `le : Fin M → Fin M → Prop`, and a list of
   nonnegative directed flows `(u, v, c)` along valid edges `le u v`, if `d i ≤ out(i) - in(i)`
   for every `i : Fin M`, then `∑ i, d i * g i ≤ 0`.
2. **Unnormalized Bernstein basis** (`evalU`): polynomials of degree `d` written as
   `∑ m = 0..d, c[m] * t^m * (1 - t)^(d - m)`. Multiplication is exact Cauchy convolution, and
   each basis function is nonnegative on `[0, 1]`.
3. **Interval and multi-interval chaining** (`switchMean_le_of_intervals`): chains any finite
   sequence of certified intervals `[t_k, t_{k+1}]` from `(1/2, 1/2)` to `(p_final, 0)`.
-/

@[expose] public section

namespace SquareSite.Upper.DiffSub

/-! ### 1. Hasse-DAG flow inequality -/

section HasseFlow

/-- Net outflow minus inflow at vertex `i` for a list of directed weighted edges `(u, v, c)`. -/
def netFlow {M : ℕ} (edges : List (Fin M × Fin M × ℚ)) (i : Fin M) : ℚ :=
  (edges.map fun e ↦ (if e.1 = i then e.2.2 else 0) - (if e.2.1 = i then e.2.2 else 0)).sum

theorem sum_netFlow_mul {M : ℕ} (edges : List (Fin M × Fin M × ℚ)) (g : Fin M → ℝ) :
    ∑ i : Fin M, (netFlow edges i : ℝ) * g i =
      (edges.map fun e ↦ (e.2.2 : ℝ) * (g e.1 - g e.2.1)).sum := by
  induction edges with
  | nil => simp [netFlow]
  | cons e es ih =>
    rcases e with ⟨u, v, c⟩
    simp only [netFlow, List.map_cons, List.sum_cons, Rat.cast_add,
      add_mul, Finset.sum_add_distrib]
    change ∑ i : Fin M, (((if u = i then c else 0) - (if v = i then c else 0) : ℚ) : ℝ) * g i +
        ∑ i : Fin M, (netFlow es i : ℝ) * g i = _
    rw [ih]
    congr 1
    simp only [Rat.cast_sub, sub_mul, Finset.sum_sub_distrib]
    have h1 : ∑ i : Fin M, ((if u = i then c else 0 : ℚ) : ℝ) * g i = (c : ℝ) * g u := by
      rw [Finset.sum_eq_single u]
      · simp
      · intro i _ hi; simp [hi.symm]
      · intro hu; exact absurd (Finset.mem_univ u) hu
    have h2 : ∑ i : Fin M, ((if v = i then c else 0 : ℚ) : ℝ) * g i = (c : ℝ) * g v := by
      rw [Finset.sum_eq_single v]
      · simp
      · intro i _ hi; simp [hi.symm]
      · intro hv; exact absurd (Finset.mem_univ v) hv
    rw [h1, h2]; ring

/-- **Hasse-DAG flow lemma**: if every edge `(u, v, c)` satisfies `le u v` and `0 ≤ c`,
`g` is nonnegative and monotone with respect to `le`, and `d i ≤ netFlow edges i` for every `i`,
then `∑ i, (d i : ℝ) * g i ≤ 0`. -/
theorem sum_mul_nonpos_of_flow {M : ℕ} {le : Fin M → Fin M → Prop}
    {g : Fin M → ℝ} (hg0 : ∀ i, 0 ≤ g i) (hgmono : ∀ u v, le u v → g u ≤ g v)
    (d : Fin M → ℚ) (edges : List (Fin M × Fin M × ℚ))
    (hedges : ∀ e ∈ edges, le e.1 e.2.1 ∧ 0 ≤ e.2.2)
    (hdom : ∀ i, d i ≤ netFlow edges i) :
    ∑ i : Fin M, (d i : ℝ) * g i ≤ 0 := by
  calc ∑ i : Fin M, (d i : ℝ) * g i
      ≤ ∑ i : Fin M, (netFlow edges i : ℝ) * g i := by
        apply Finset.sum_le_sum; intro i _
        exact mul_le_mul_of_nonneg_right (Rat.cast_le.mpr (hdom i)) (hg0 i)
    _ = (edges.map fun e ↦ (e.2.2 : ℝ) * (g e.1 - g e.2.1)).sum := sum_netFlow_mul edges g
    _ ≤ 0 := by
        have hle : ∀ x ∈ edges.map (fun e ↦ (e.2.2 : ℝ) * (g e.1 - g e.2.1)), x ≤ 0 := by
          intro x hx
          obtain ⟨⟨u, v, c⟩, he, rfl⟩ := List.mem_map.mp hx
          obtain ⟨huv, hc⟩ := hedges (u, v, c) he
          have hc' : (0 : ℝ) ≤ (c : ℝ) := Rat.cast_nonneg.mpr hc
          have hguv : g u - g v ≤ 0 := sub_nonpos.mpr (hgmono u v huv)
          exact mul_nonpos_of_nonneg_of_nonpos hc' hguv
        have hsum_nonpos : ∀ (l : List ℝ), (∀ x ∈ l, x ≤ 0) → l.sum ≤ 0 := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons y ys ihl =>
            intro hy
            simp only [List.sum_cons]
            have h1 := hy y (by simp)
            have h2 := ihl (fun z hz ↦ hy z (by simp [hz]))
            linarith
        exact hsum_nonpos _ hle

end HasseFlow

/-! ### 2. Unnormalized Bernstein basis over `ℚ` -/

section UnnormalizedBernstein

/-- Evaluate a coefficient list `c` of length `d + 1` in the unnormalized Bernstein basis
`u_{d, m}(t) = t^m * (1 - t)^(d - m)`. -/
def evalU (c : List ℚ) (t : ℝ) : ℝ :=
  let d := c.length - 1
  ∑ m : Fin c.length, (c[m] : ℝ) * t ^ m.val * (1 - t) ^ (d - m.val)

/-- Cauchy convolution of two coefficient lists, representing exact multiplication in the
unnormalized Bernstein basis. -/
def convU (a b : List ℚ) : List ℚ :=
  if a.isEmpty ∨ b.isEmpty then []
  else
    List.ofFn fun (k : Fin (a.length + b.length - 1)) ↦
      ∑ i : Fin a.length, ∑ j : Fin b.length,
        if i.val + j.val = k.val then a[i] * b[j] else 0

theorem convU_length {a b : List ℚ} (ha : a ≠ []) (hb : b ≠ []) :
    (convU a b).length = a.length + b.length - 1 := by
  have ha' : a.isEmpty = false := by cases a <;> simp_all
  have hb' : b.isEmpty = false := by cases b <;> simp_all
  simp [convU, ha', hb']

theorem evalU_convU {a b : List ℚ} (ha : a ≠ []) (hb : b ≠ []) (t : ℝ) :
    evalU (convU a b) t = evalU a t * evalU b t := by
  have ha_pos : 0 < a.length := List.length_pos_of_ne_nil ha
  have hb_pos : 0 < b.length := List.length_pos_of_ne_nil hb
  have ha' : a.isEmpty = false := by cases a <;> simp_all
  have hb' : b.isEmpty = false := by cases b <;> simp_all
  unfold evalU
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hlen : (convU a b).length = a.length + b.length - 1 := convU_length ha hb
  -- Rewrite LHS using convU definition
  have hlhs : ∑ m : Fin (convU a b).length,
      ((convU a b)[m] : ℝ) * t ^ m.val * (1 - t) ^ ((convU a b).length - 1 - m.val) =
      ∑ k : Fin (a.length + b.length - 1),
        (∑ i : Fin a.length, ∑ j : Fin b.length,
          if i.val + j.val = k.val then (a[i] : ℝ) * (b[j] : ℝ) else 0) *
          t ^ k.val * (1 - t) ^ (a.length + b.length - 2 - k.val) := by
    refine Finset.sum_bij (fun m _ ↦ ⟨m.val, hlen ▸ m.isLt⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro m₁ _ m₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro k _; exact ⟨⟨k.val, hlen.symm ▸ k.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro m _
      have hdeg : (convU a b).length - 1 - m.val = a.length + b.length - 2 - m.val := by omega
      rw [hdeg]
      congr 2
      have hget : (convU a b)[m] =
          ∑ i : Fin a.length, ∑ j : Fin b.length,
            if i.val + j.val = m.val then a[i] * b[j] else 0 := by
        change (convU a b)[m.val]'(m.isLt) = _
        simp [convU, ha', hb']
      rw [hget]
      push_cast
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      split_ifs <;> simp
  rw [hlhs]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  have hlt : i.val + j.val < a.length + b.length - 1 := by omega
  let k0 : Fin (a.length + b.length - 1) := ⟨i.val + j.val, hlt⟩
  rw [Finset.sum_eq_single k0]
  · simp only [k0, ↓reduceIte]
    have hexp : a.length + b.length - 2 - (i.val + j.val) =
        (a.length - 1 - i.val) + (b.length - 1 - j.val) := by omega
    rw [hexp, pow_add, pow_add]
    ring
  · intro k _ hk
    have hne : i.val + j.val ≠ k.val := fun h ↦ hk (Fin.ext h.symm)
    simp [hne]
  · intro hk0; exact absurd (Finset.mem_univ k0) hk0

/-- Power of an unnormalized Bernstein polynomial by repeated convolution. -/
def powU (a : List ℚ) : ℕ → List ℚ
  | 0 => [1]
  | n + 1 => convU a (powU a n)

theorem powU_ne_nil {a : List ℚ} (ha : a ≠ []) (n : ℕ) : powU a n ≠ [] := by
  induction n with
  | zero => simp [powU]
  | succ n ih =>
    intro h
    have hlen := convU_length ha ih
    rw [powU] at h
    rw [h] at hlen
    have ha_pos : 0 < a.length := List.length_pos_of_ne_nil ha
    have ih_pos : 0 < (powU a n).length := List.length_pos_of_ne_nil ih
    simp at hlen
    omega

theorem powU_length {a : List ℚ} (ha : a ≠ []) (n : ℕ) :
    (powU a n).length = n * (a.length - 1) + 1 := by
  induction n with
  | zero => simp [powU]
  | succ n ih =>
    rw [powU, convU_length ha (powU_ne_nil ha n), ih]
    have ha_pos : 0 < a.length := List.length_pos_of_ne_nil ha
    rw [Nat.succ_mul]
    omega

theorem evalU_powU {a : List ℚ} (ha : a ≠ []) (n : ℕ) (t : ℝ) :
    evalU (powU a n) t = (evalU a t) ^ n := by
  induction n with
  | zero => simp [powU, evalU]; rfl
  | succ n ih =>
    rw [powU, evalU_convU ha (powU_ne_nil ha n), ih, pow_succ']

/-- Linear interpolation `a * (1 - t) + b * t` as a degree-1 unnormalized Bernstein list. -/
def linU (a b : ℚ) : List ℚ := [a, b]

theorem evalU_linU (a b : ℚ) (t : ℝ) :
    evalU (linU a b) t = (a : ℝ) * (1 - t) + (b : ℝ) * t := by
  change ∑ m : Fin 2, (([a, b] : List ℚ)[m] : ℝ) * t ^ m.val * (1 - t) ^ (1 - m.val) = _
  rw [Fin.sum_univ_two]
  simp

/-- Monomial product `p(t)^k * (1 - p(t))^(nv - k) * s(t)^r * (1 - s(t))^(nq - r)` in the
unnormalized Bernstein basis, for linear `p(t) = linU p0 p1` and `s(t) = linU s0 s1`. -/
def monoU (p0 p1 s0 s1 : ℚ) (nv nq k r : ℕ) : List ℚ :=
  convU
    (convU (powU (linU p0 p1) k) (powU (linU (1 - p0) (1 - p1)) (nv - k)))
    (convU (powU (linU s0 s1) r) (powU (linU (1 - s0) (1 - s1)) (nq - r)))

theorem monoU_length (p0 p1 s0 s1 : ℚ) (nv nq k r : ℕ) (hk : k ≤ nv) (hr : r ≤ nq) :
    (monoU p0 p1 s0 s1 nv nq k r).length = nv + nq + 1 := by
  have h1 : linU p0 p1 ≠ [] := by simp [linU]
  have h2 : linU (1 - p0) (1 - p1) ≠ [] := by simp [linU]
  have h3 : linU s0 s1 ≠ [] := by simp [linU]
  have h4 : linU (1 - s0) (1 - s1) ≠ [] := by simp [linU]
  have hp1 := powU_ne_nil h1 k
  have hp2 := powU_ne_nil h2 (nv - k)
  have hp3 := powU_ne_nil h3 r
  have hp4 := powU_ne_nil h4 (nq - r)
  have hc1 : convU (powU (linU p0 p1) k) (powU (linU (1 - p0) (1 - p1)) (nv - k)) ≠ [] := by
    intro h
    have hl := convU_length hp1 hp2
    rw [h, powU_length h1, powU_length h2] at hl
    simp [linU] at hl; omega
  have hc2 : convU (powU (linU s0 s1) r) (powU (linU (1 - s0) (1 - s1)) (nq - r)) ≠ [] := by
    intro h
    have hl := convU_length hp3 hp4
    rw [h, powU_length h3, powU_length h4] at hl
    simp [linU] at hl; omega
  unfold monoU
  rw [convU_length hc1 hc2, convU_length hp1 hp2, convU_length hp3 hp4,
    powU_length h1, powU_length h2, powU_length h3, powU_length h4]
  simp only [linU, List.length_cons, List.length_nil]
  omega

theorem evalU_monoU (p0 p1 s0 s1 : ℚ) (nv nq k r : ℕ) (t : ℝ) :
    evalU (monoU p0 p1 s0 s1 nv nq k r) t =
      ((p0 : ℝ) * (1 - t) + (p1 : ℝ) * t) ^ k *
      (1 - ((p0 : ℝ) * (1 - t) + (p1 : ℝ) * t)) ^ (nv - k) *
      (((s0 : ℝ) * (1 - t) + (s1 : ℝ) * t) ^ r *
      (1 - ((s0 : ℝ) * (1 - t) + (s1 : ℝ) * t)) ^ (nq - r)) := by
  have h1 : linU p0 p1 ≠ [] := by simp [linU]
  have h2 : linU (1 - p0) (1 - p1) ≠ [] := by simp [linU]
  have h3 : linU s0 s1 ≠ [] := by simp [linU]
  have h4 : linU (1 - s0) (1 - s1) ≠ [] := by simp [linU]
  have hp1 := powU_ne_nil h1 k
  have hp2 := powU_ne_nil h2 (nv - k)
  have hp3 := powU_ne_nil h3 r
  have hp4 := powU_ne_nil h4 (nq - r)
  have hc1 : convU (powU (linU p0 p1) k) (powU (linU (1 - p0) (1 - p1)) (nv - k)) ≠ [] := by
    intro h
    have hl := convU_length hp1 hp2
    rw [h, powU_length h1, powU_length h2] at hl
    simp [linU] at hl; omega
  have hc2 : convU (powU (linU s0 s1) r) (powU (linU (1 - s0) (1 - s1)) (nq - r)) ≠ [] := by
    intro h
    have hl := convU_length hp3 hp4
    rw [h, powU_length h3, powU_length h4] at hl
    simp [linU] at hl; omega
  unfold monoU
  rw [evalU_convU hc1 hc2, evalU_convU hp1 hp2, evalU_convU hp3 hp4,
    evalU_powU h1, evalU_powU h2, evalU_powU h3, evalU_powU h4,
    evalU_linU, evalU_linU, evalU_linU, evalU_linU]
  have e1 : ((1 - p0 : ℚ) : ℝ) * (1 - t) + ((1 - p1 : ℚ) : ℝ) * t =
      1 - ((p0 : ℝ) * (1 - t) + (p1 : ℝ) * t) := by push_cast; ring
  have e2 : ((1 - s0 : ℚ) : ℝ) * (1 - t) + ((1 - s1 : ℚ) : ℝ) * t =
      1 - ((s0 : ℝ) * (1 - t) + (s1 : ℝ) * t) := by push_cast; ring
  rw [e1, e2]

/-- If every unnormalized Bernstein mode `m ∈ Fin (D + 1)` has `∑ i, (c i m : ℝ) * g i ≤ 0`,
then for every `t ∈ [0, 1]`, the weighted sum of `evalU` polynomials is `≤ 0`. -/
theorem sum_evalU_nonpos {M D : ℕ} (c : Fin M → Fin (D + 1) → ℚ) (g : Fin M → ℝ)
    (hmodes : ∀ m : Fin (D + 1), ∑ i : Fin M, (c i m : ℝ) * g i ≤ 0)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∑ i : Fin M, (∑ m : Fin (D + 1), (c i m : ℝ) * t ^ m.val * (1 - t) ^ (D - m.val)) * g i ≤ 0 := by
  have hre : ∑ i : Fin M, (∑ m : Fin (D + 1), (c i m : ℝ) * t ^ m.val * (1 - t) ^ (D - m.val)) * g i =
      ∑ m : Fin (D + 1), (t ^ m.val * (1 - t) ^ (D - m.val)) * (∑ i : Fin M, (c i m : ℝ) * g i) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro m _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    ring
  rw [hre]
  apply Finset.sum_nonpos
  intro m _
  apply mul_nonpos_of_nonneg_of_nonpos
  · exact mul_nonneg (pow_nonneg ht0 _) (pow_nonneg (by linarith) _)
  · exact hmodes m

end UnnormalizedBernstein

/-! ### 3. Multi-interval chaining -/

section Chaining

/-- Chain `F (p_k, s_k) ≥ F (p_{k+1}, s_{k+1})` across a list of intervals. -/
theorem chain_antitone {F : ℝ → ℝ → ℝ} :
    ∀ (pts : List (ℝ × ℝ)),
      (∀ i (hi : i + 1 < pts.length),
        F (pts[i + 1].1) (pts[i + 1].2) ≤ F (pts[i].1) (pts[i].2)) →
      ∀ (h0 : 0 < pts.length),
        F (pts[pts.length - 1].1) (pts[pts.length - 1].2) ≤ F (pts[0].1) (pts[0].2)
  | [], _, h0 => by simp at h0
  | [_], _, _ => le_rfl
  | a :: b :: rest, hstep, _ => by
    have h1 : F b.1 b.2 ≤ F a.1 a.2 := hstep 0 (by simp)
    have hrest : F ((b :: rest)[(b :: rest).length - 1].1) ((b :: rest)[(b :: rest).length - 1].2) ≤
        F b.1 b.2 :=
      chain_antitone (b :: rest) (fun i hi ↦ hstep (i + 1) (by simpa using hi)) (by simp)
    simpa using le_trans hrest h1

end Chaining

end SquareSite.Upper.DiffSub

/-! ### 4. Fast `Int`-scaled Hasse-DAG flow verification via binary trie -/

namespace SquareSite.Upper.DiffSub

/-- Fixed-depth binary trie of `Int`s for `O(d)` pure-kernel lookup and update (no `Array` copying). -/
inductive IntTrie : ℕ → Type
  | leaf : ℤ → IntTrie 0
  | node : ∀ {d}, IntTrie d → IntTrie d → IntTrie (d + 1)

def IntTrie.zero : (d : ℕ) → IntTrie d
  | 0 => .leaf 0
  | d + 1 => .node (IntTrie.zero d) (IntTrie.zero d)

def IntTrie.get : {d : ℕ} → IntTrie d → ℕ → ℤ
  | 0, .leaf v, _ => v
  | _ + 1, .node l r, i => if i &&& 1 == 0 then l.get (i >>> 1) else r.get (i >>> 1)

def IntTrie.addAt : {d : ℕ} → IntTrie d → ℕ → ℤ → IntTrie d
  | 0, .leaf v, _, δ => .leaf (v + δ)
  | _ + 1, .node l r, i, δ =>
    if i &&& 1 == 0 then .node (l.addAt (i >>> 1) δ) r
    else .node l (r.addAt (i >>> 1) δ)

theorem IntTrie.get_zero (d i : ℕ) : (IntTrie.zero d).get i = 0 := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    simp only [IntTrie.zero, IntTrie.get]
    split_ifs <;> exact ih _

theorem IntTrie.get_addAt {d : ℕ} (t : IntTrie d) (i j : ℕ) (δ : ℤ)
    (hi : i < 2 ^ d) (hj : j < 2 ^ d) :
    (t.addAt i δ).get j = t.get j + if i = j then δ else 0 := by
  induction d generalizing i j with
  | zero =>
    cases t with
    | leaf v =>
      have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      subst hi0; subst hj0; simp [IntTrie.addAt, IntTrie.get]
  | succ d ih =>
    cases t with
    | node l r =>
      have hi' : i >>> 1 < 2 ^ d := by
        rw [Nat.shiftRight_eq_div_pow]; simp only [pow_one]
        have : 2 ^ (d + 1) = 2 ^ d * 2 := by ring
        omega
      have hj' : j >>> 1 < 2 ^ d := by
        rw [Nat.shiftRight_eq_div_pow]; simp only [pow_one]
        have : 2 ^ (d + 1) = 2 ^ d * 2 := by ring
        omega
      have hbi : i &&& 1 = i % 2 := Nat.and_one_is_mod i
      have hbj : j &&& 1 = j % 2 := Nat.and_one_is_mod j
      have hsi : i >>> 1 = i / 2 := by rw [Nat.shiftRight_eq_div_pow, pow_one]
      have hsj : j >>> 1 = j / 2 := by rw [Nat.shiftRight_eq_div_pow, pow_one]
      simp only [IntTrie.addAt]
      by_cases h1 : (i &&& 1 == 0) = true
      · simp only [h1, ↓reduceIte, IntTrie.get]
        by_cases h2 : (j &&& 1 == 0) = true
        · simp only [h2, ↓reduceIte]
          rw [ih l (i >>> 1) (j >>> 1) hi' hj']
          congr 1; congr 1; apply propext
          simp only [beq_iff_eq] at h1 h2
          omega
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          have hne : i ≠ j := by simp only [beq_iff_eq] at h1 h2; omega
          simp [hne]
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, IntTrie.get]
        by_cases h2 : (j &&& 1 == 0) = true
        · simp only [h2, ↓reduceIte]
          have hne : i ≠ j := by simp only [beq_iff_eq] at h1 h2; omega
          simp [hne]
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          rw [ih r (i >>> 1) (j >>> 1) hi' hj']
          congr 1; congr 1; apply propext
          simp only [beq_iff_eq] at h1 h2
          omega

/-- Accumulate `out(i) - in(i)` for all edges `(u, v, c)` into a binary trie in `O(E * d)` steps. -/
def buildNetFlowTrie (d : ℕ) (edges : List (ℕ × ℕ × ℤ)) : IntTrie d :=
  edges.foldl (fun t e ↦ (t.addAt e.1 e.2.2).addAt e.2.1 (-e.2.2)) (IntTrie.zero d)

theorem get_buildNetFlowTrie_aux {d : ℕ} (t : IntTrie d) (edges : List (ℕ × ℕ × ℤ))
    (hbound : ∀ e ∈ edges, e.1 < 2 ^ d ∧ e.2.1 < 2 ^ d) {i : ℕ} (hi : i < 2 ^ d) :
    (edges.foldl (fun t e ↦ (t.addAt e.1 e.2.2).addAt e.2.1 (-e.2.2)) t).get i =
      t.get i + (edges.map fun e ↦ (if e.1 = i then e.2.2 else 0) - (if e.2.1 = i then e.2.2 else 0)).sum := by
  induction edges generalizing t with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have he := hbound e (by simp)
    rw [ih _ (fun x hx ↦ hbound x (by simp [hx]))]
    rw [IntTrie.get_addAt _ e.2.1 i (-e.2.2) he.2 hi,
        IntTrie.get_addAt t e.1 i e.2.2 he.1 hi]
    split_ifs <;> omega

theorem get_buildNetFlowTrie {d : ℕ} (edges : List (ℕ × ℕ × ℤ))
    (hbound : ∀ e ∈ edges, e.1 < 2 ^ d ∧ e.2.1 < 2 ^ d) {i : ℕ} (hi : i < 2 ^ d) :
    (buildNetFlowTrie d edges).get i =
      (edges.map fun e ↦ (if e.1 = i then e.2.2 else 0) - (if e.2.1 = i then e.2.2 else 0)).sum := by
  unfold buildNetFlowTrie
  rw [get_buildNetFlowTrie_aux _ edges hbound hi, IntTrie.get_zero, zero_add]

/-- Pure-`Int` Hasse-DAG flow lemma using `buildNetFlowTrie`:
if every edge `(u, v, c)` satisfies `u < M`, `v < M`, `le u v`, `0 ≤ c`, and for every `i < M`
`d i ≤ (buildNetFlowTrie depth edges).get i`, then `∑ i : Fin M, (d i : ℝ) * g i ≤ 0`. -/
theorem sum_mul_nonpos_of_int_trie {M depth : ℕ} (hM : M ≤ 2 ^ depth)
    {le : Fin M → Fin M → Prop} {g : Fin M → ℝ}
    (hg0 : ∀ i, 0 ≤ g i) (hgmono : ∀ u v, le u v → g u ≤ g v)
    (d : Fin M → ℤ) (edges : List (ℕ × ℕ × ℤ))
    (hedges : ∀ e ∈ edges, ∃ (hu : e.1 < M) (hv : e.2.1 < M),
      le ⟨e.1, hu⟩ ⟨e.2.1, hv⟩ ∧ 0 ≤ e.2.2)
    (hdom : ∀ i : Fin M, d i ≤ (buildNetFlowTrie depth edges).get i.val) :
    ∑ i : Fin M, (d i : ℝ) * g i ≤ 0 := by
  by_cases hM0 : M = 0
  · subst hM0; simp
  have hMpos : 0 < M := Nat.pos_of_ne_zero hM0
  have hbound : ∀ e ∈ edges, e.1 < 2 ^ depth ∧ e.2.1 < 2 ^ depth := fun e he ↦ by
    obtain ⟨hu, hv, -, -⟩ := hedges e he
    exact ⟨lt_of_lt_of_le hu hM, lt_of_lt_of_le hv hM⟩
  let toQ : ℕ × ℕ × ℤ → Fin M × Fin M × ℚ := fun e ↦
    (⟨e.1 % M, Nat.mod_lt _ hMpos⟩, ⟨e.2.1 % M, Nat.mod_lt _ hMpos⟩, (e.2.2 : ℚ))
  let qedges : List (Fin M × Fin M × ℚ) := edges.map toQ
  have hqedges : ∀ e ∈ qedges, le e.1 e.2.1 ∧ 0 ≤ e.2.2 := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    obtain ⟨hu, hv, hle, hc⟩ := hedges x hx
    have h1 : (⟨x.1 % M, Nat.mod_lt _ hMpos⟩ : Fin M) = ⟨x.1, hu⟩ := by
      ext; exact Nat.mod_eq_of_lt hu
    have h2 : (⟨x.2.1 % M, Nat.mod_lt _ hMpos⟩ : Fin M) = ⟨x.2.1, hv⟩ := by
      ext; exact Nat.mod_eq_of_lt hv
    refine ⟨?_, by dsimp [toQ]; exact_mod_cast hc⟩
    dsimp [toQ]; rw [h1, h2]; exact hle
  have hqdom : ∀ i : Fin M, (d i : ℚ) ≤ netFlow qedges i := by
    intro i
    have h1 := hdom i
    rw [get_buildNetFlowTrie edges hbound (lt_of_lt_of_le i.isLt hM)] at h1
    have hnet : netFlow qedges i =
        (((edges.map fun e ↦ (if e.1 = i.val then e.2.2 else 0) -
          (if e.2.1 = i.val then e.2.2 else 0)).sum : ℤ) : ℚ) := by
      unfold netFlow qedges
      rw [List.map_map]
      clear h1 hdom hbound hqedges
      induction edges with
      | nil => simp
      | cons e es ih =>
        obtain ⟨hu, hv, -, -⟩ := hedges e (by simp)
        simp only [List.map_cons, List.sum_cons, Int.cast_add]
        rw [ih (fun x hx ↦ hedges x (by simp [hx]))]
        congr 1
        simp only [Function.comp, toQ, Fin.ext_iff, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv,
          Int.cast_sub]
        split_ifs <;> simp
    rw [hnet]
    exact_mod_cast h1
  have hres := sum_mul_nonpos_of_flow hg0 hgmono (fun i ↦ (d i : ℚ)) qedges hqedges hqdom
  simpa using hres

end SquareSite.Upper.DiffSub
