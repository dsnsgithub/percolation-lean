module

public import Statements
public import SquareSite.Upper.Susceptibility
public import SquareSite.Duality.SubcriticalCrossing
import SquareSite.Core.Bernoulli
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Purely analytical Fresh-A-Site exploration upper bound `p_c(S) ≤ 6232267 / 10000000`

Implements the exact closed-form 19-edge mirror-symmetric Hasse-diagram polynomial flow on
`{0, 1}^5`, the Fresh-A-Site Exploration Lemma on the checkerboard-matching isomorphism `S* ≅ B`,
finite-set `maskMean` induction, and the planar duality contradiction establishing
`(criticalProbability : ℝ) ≤ 6232267 / 10000000`.
-/

@[expose] public section

open BigOperators MeasureTheory Filter Set
open scoped Topology unitInterval

namespace SquareSite.Upper.FreshAExploration

open SquareSite.Duality SquareSite.Comparison

/-! ### Part 1: Closed-form 19-edge Hasse-diagram flow on `{0, 1}^5` -/

/-- Bit `j` of a 5-bit mask `m : Fin 32`, indexing `(NN, NE, EE, SE, SS)`. -/
def bit5 (m : Fin 32) (j : Fin 5) : Bool :=
  (m.val / 2 ^ j.val) % 2 == 1

/-- Bit `i` of a 3-bit mask `mA : Fin 8`, indexing `(N, E, S)`. -/
def bit3 (mA : Fin 8) (i : Fin 3) : Bool :=
  (mA.val / 2 ^ i.val) % 2 == 1

/-- Bitwise subset order `x ≤ y` on `Fin 32`. -/
def maskLe (x y : Fin 32) : Bool :=
  (!bit5 x 0 || bit5 y 0) && (!bit5 x 1 || bit5 y 1) && (!bit5 x 2 || bit5 y 2) &&
  (!bit5 x 3 || bit5 y 3) && (!bit5 x 4 || bit5 y 4)

/-- Mirror symmetry `0 ↔ 4, 1 ↔ 3` on `{0, 1}^5`. -/
def rev5 (m : Fin 32) : Fin 32 :=
  ⟨(if bit5 m 0 then 16 else 0) + (if bit5 m 1 then 8 else 0) +
   (if bit5 m 2 then 4 else 0) + (if bit5 m 3 then 2 else 0) +
   (if bit5 m 4 then 1 else 0), by
     split_ifs <;> omega⟩

/-- Popcount of a 5-bit mask. -/
def pop5 (m : Fin 32) : ℕ :=
  (bit5 m 0).toNat + (bit5 m 1).toNat + (bit5 m 2).toNat + (bit5 m 3).toNat + (bit5 m 4).toNat

/-- Popcount of a 3-bit mask. -/
def pop3 (mA : Fin 8) : ℕ :=
  (bit3 mA 0).toNat + (bit3 mA 1).toNat + (bit3 mA 2).toNat

/-- Availability mask on `{0, 1}^5` induced by a 3-bit `A`-mask `mA : Fin 8` for `(N, E, S)`. -/
def avail5 (mA : Fin 8) : Fin 32 :=
  let n := bit3 mA 0
  let e := bit3 mA 1
  let s := bit3 mA 2
  ⟨(if n then 1 else 0) + (if n || e then 2 else 0) + (if e then 4 else 0) +
   (if e || s then 8 else 0) + (if s then 16 else 0), by
     split_ifs <;> omega⟩

/-- Target product measure `Q_u(y) = (1 - u)^|y| * u^(5 - |y|)`. -/
noncomputable def targetQ (u : ℝ) (y : Fin 32) : ℝ :=
  (1 - u) ^ (pop5 y) * u ^ (5 - pop5 y)

/-- Exact reachability probability `P_u(x)` of mask `x : Fin 32` under `(N,E,S) ~ Bern(u)^3`
and `(B_1..B_5) ~ Bern(u)^5`. -/
noncomputable def reachP (u : ℝ) (x : Fin 32) : ℝ :=
  ∑ mA : Fin 8,
    if maskLe x (avail5 mA) then
      u ^ (pop3 mA) * (1 - u) ^ (3 - pop3 mA) *
        u ^ (pop5 x) * (1 - u) ^ (pop5 (avail5 mA) - pop5 x)
    else 0

/-- The 19 closed-form polynomial edge flows on mirror-symmetric orbits of the Hasse diagram
of `{0, 1}^5`. -/
noncomputable def orbitFlow (u : ℝ) (i : Fin 19) : ℝ :=
  match i.val with
  | 0  => (u^8 + u^5 - 5*u^4 + 10*u^3 - 10*u^2 + 5*u - 1) / 2
  | 1  => -u*(u - 1)*(u^6 + u^5 + u^3 - 3*u^2 + 3*u - 1)
  | 2  => -(u^8 - 2*u^7 + u^5 - 3*u^4 + 2*u^3 + 2*u^2 - 3*u + 1) / 2
  | 3  => -u^2*(u - 1)^2*(u + 2)*(u^3 + u - 1) / 2
  | 4  => -u*(u - 1)*(u^2 + 1)*(u^2 + u - 1) / 2
  | 5  => u^2*(u - 1)*(u^2 + u - 1)*(2*u^3 - 2*u^2 + 3*u - 2) / 2
  | 6  => -u^3*(u - 1)*(u^2 + u - 1) / 2
  | 7  => u*(u - 1)^2*(3*u^5 + 4*u^4 - 7*u^3 + 2*u^2 + 2*u - 1) / 2
  | 8  => -u^2*(u - 1)*(u^5 - u^4 - 6*u^3 + 8*u^2 + 4*u - 4) / 2
  | 9  => -(2*u^7 - 2*u^5 - 2*u^4 + 6*u^3 - 5*u^2 + 3*u - 1) / 2
  | 10 => (u^2 + u - 1) / 2
  | 11 => u^2*(u - 1)^2*(u^4 + 2*u^3 + u^2 + u - 1) / 2
  | 12 => u^3*(u - 1)^2*(u^3 - u + 1) / 2
  | 13 => (u^2 + u - 1)*(u^4 - u^3 + 2*u^2 - 2*u + 1) / 2
  | 14 => -u^4*(u - 1)^3*(u + 2)
  | 15 => -u^2*(u - 1)*(u^5 - u^4 - 2*u^3 + 3*u^2 + u - 1) / 2
  | 16 => (u^8 - 6*u^6 + 8*u^5 - u^4 - 5*u^3 + 5*u^2 - 1) / 2
  | 17 => -u^2*(u - 1)*(u^5 - 5*u^3 + 5*u^2 + 2*u - 2)
  | 18 => (u^8 - 2*u^7 - 4*u^6 + 14*u^5 - 7*u^4 - 7*u^3 + 7*u^2 - 1) / 2
  | _  => 0

/-- Representative directed Hasse edges `(x, y)` for each of the 19 mirror-symmetric orbits. -/
def orbitEdge (i : Fin 19) : Fin 32 × Fin 32 :=
  match i.val with
  | 0  => (⟨31, by omega⟩, ⟨29, by omega⟩)
  | 1  => (⟨15, by omega⟩, ⟨13, by omega⟩)
  | 2  => (⟨23, by omega⟩, ⟨21, by omega⟩)
  | 3  => (⟨27, by omega⟩, ⟨25, by omega⟩)
  | 4  => (⟨27, by omega⟩, ⟨26, by omega⟩)
  | 5  => (⟨7,  by omega⟩, ⟨5,  by omega⟩)
  | 6  => (⟨7,  by omega⟩, ⟨6,  by omega⟩)
  | 7  => (⟨11, by omega⟩, ⟨9,  by omega⟩)
  | 8  => (⟨11, by omega⟩, ⟨10, by omega⟩)
  | 9  => (⟨13, by omega⟩, ⟨5,  by omega⟩)
  | 10 => (⟨13, by omega⟩, ⟨9,  by omega⟩)
  | 11 => (⟨14, by omega⟩, ⟨12, by omega⟩)
  | 12 => (⟨19, by omega⟩, ⟨17, by omega⟩)
  | 13 => (⟨21, by omega⟩, ⟨20, by omega⟩)
  | 14 => (⟨3,  by omega⟩, ⟨1,  by omega⟩)
  | 15 => (⟨6,  by omega⟩, ⟨4,  by omega⟩)
  | 16 => (⟨9,  by omega⟩, ⟨1,  by omega⟩)
  | 17 => (⟨10, by omega⟩, ⟨8,  by omega⟩)
  | 18 => (⟨1,  by omega⟩, ⟨0,  by omega⟩)
  | _  => (⟨0,  by omega⟩, ⟨0,  by omega⟩)

/-- Mirror-symmetric Hasse-diagram flow value on directed edge `(x, y)`. -/
noncomputable def hasseFlow (u : ℝ) (x y : Fin 32) : ℝ :=
  ∑ i : Fin 19,
    ((if x = (orbitEdge i).1 ∧ y = (orbitEdge i).2 then orbitFlow u i else 0) +
     (if x = rev5 (orbitEdge i).1 ∧ y = rev5 (orbitEdge i).2 then orbitFlow u i else 0))

/-- Exact rational certificate parameter `u₀ = 6232267 / 10000000 = 0.6232267`. -/
noncomputable def u0 : ℝ := 6232267 / 10000000

noncomputable def u0I : unitInterval := ⟨6232267 / 10000000, by norm_num, by norm_num⟩

/-- Every active Hasse-diagram edge flow is strictly positive at `u₀ = 6232267 / 10000000`. -/
theorem orbitFlow_pos_u0 (i : Fin 19) : 0 < orbitFlow u0 i := by
  fin_cases i <;> norm_num [orbitFlow, u0]

/-- Nonnegativity of `hasseFlow u0 x y` for all pairs `(x, y)`. -/
theorem hasseFlow_nonneg_u0 (x y : Fin 32) : 0 ≤ hasseFlow u0 x y := by
  unfold hasseFlow
  apply Finset.sum_nonneg
  intro i _
  have hi := le_of_lt (orbitFlow_pos_u0 i)
  apply add_nonneg <;> split_ifs <;> linarith

/-- Every active Hasse edge satisfies `maskLe y x = true`. -/
private theorem orbitEdge_le (i : Fin 19) :
    maskLe (orbitEdge i).2 (orbitEdge i).1 = true ∧
    maskLe (rev5 (orbitEdge i).2) (rev5 (orbitEdge i).1) = true := by
  fin_cases i <;> decide

theorem hasseFlow_eq_zero_of_not_le (u : ℝ) {x y : Fin 32} (h : maskLe y x ≠ true) :
    hasseFlow u x y = 0 := by
  unfold hasseFlow
  apply Finset.sum_eq_zero
  intro i _
  have hle := orbitEdge_le i
  have h1 : ¬ (x = (orbitEdge i).1 ∧ y = (orbitEdge i).2) := by
    rintro ⟨rfl, rfl⟩; exact h hle.1
  have h2 : ¬ (x = rev5 (orbitEdge i).1 ∧ y = rev5 (orbitEdge i).2) := by
    rintro ⟨rfl, rfl⟩; exact h hle.2
  simp [h1, h2]

private theorem sum_hasseFlow_out (u : ℝ) (x : Fin 32) :
    ∑ y : Fin 32, hasseFlow u x y =
      ∑ i : Fin 19,
        ((if x = (orbitEdge i).1 then orbitFlow u i else 0) +
         (if x = rev5 (orbitEdge i).1 then orbitFlow u i else 0)) := by
  unfold hasseFlow
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_add_distrib]
  congr 1
  · by_cases hx : x = (orbitEdge i).1 <;> simp [hx]
  · by_cases hx : x = rev5 (orbitEdge i).1 <;> simp [hx]

private theorem sum_hasseFlow_in (u : ℝ) (x : Fin 32) :
    ∑ z : Fin 32, hasseFlow u z x =
      ∑ i : Fin 19,
        ((if x = (orbitEdge i).2 then orbitFlow u i else 0) +
         (if x = rev5 (orbitEdge i).2 then orbitFlow u i else 0)) := by
  unfold hasseFlow
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_add_distrib]
  congr 1
  · by_cases hx : x = (orbitEdge i).2 <;> simp [hx]
  · by_cases hx : x = rev5 (orbitEdge i).2 <;> simp [hx]

set_option maxHeartbeats 800000 in
/-- Exact symbolic flow conservation at all 32 vertices of `{0, 1}^5` for EVERY `u : ℝ`. -/
theorem hasseFlow_conservation (u : ℝ) (x : Fin 32) :
    reachP u x - targetQ u x = (∑ y : Fin 32, hasseFlow u x y) - (∑ z : Fin 32, hasseFlow u z x) := by
  rw [sum_hasseFlow_out, sum_hasseFlow_in]
  fin_cases x <;>
    (simp only [reachP, targetQ, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero];
     simp (config := { decide := true }) only [ite_true, ite_false, add_zero, zero_add];
     norm_num [pop5, pop3, avail5, bit5, bit3];
     simp only [orbitFlow, Fin.val_zero, Fin.val_one];
     norm_num;
     ring)

/-- **Telescoping Domination Lemma**: for any monotone `h : Fin 32 → ℝ`,
`∑ y, Q_{u₀}(y) h(y) ≤ ∑ x, P_{u₀}(x) h(x)`. -/
theorem reachP_dominates_targetQ (h : Fin 32 → ℝ)
    (hmono : ∀ x y : Fin 32, maskLe y x = true → h y ≤ h x) :
    ∑ y : Fin 32, targetQ u0 y * h y ≤ ∑ x : Fin 32, reachP u0 x * h x := by
  suffices hdiff : 0 ≤ ∑ x : Fin 32, (reachP u0 x - targetQ u0 x) * h x by
    have heq : ∑ x : Fin 32, (reachP u0 x - targetQ u0 x) * h x =
        (∑ x : Fin 32, reachP u0 x * h x) - (∑ y : Fin 32, targetQ u0 y * h y) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    linarith
  have htelesc : ∑ x : Fin 32, (reachP u0 x - targetQ u0 x) * h x =
      ∑ x : Fin 32, ∑ y : Fin 32, hasseFlow u0 x y * (h x - h y) := by
    have h1 : ∀ x : Fin 32, (reachP u0 x - targetQ u0 x) * h x =
        (∑ y : Fin 32, hasseFlow u0 x y * h x) - (∑ z : Fin 32, hasseFlow u0 z x * h x) := by
      intro x
      rw [hasseFlow_conservation u0 x, sub_mul, Finset.sum_mul, Finset.sum_mul]
    simp_rw [h1, Finset.sum_sub_distrib]
    have hswap : ∑ x : Fin 32, ∑ z : Fin 32, hasseFlow u0 z x * h x =
        ∑ x : Fin 32, ∑ y : Fin 32, hasseFlow u0 x y * h y := by
      rw [Finset.sum_comm]
    rw [hswap, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _
    ring
  rw [htelesc]
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro y _
  by_cases hle : maskLe y x = true
  · exact mul_nonneg (hasseFlow_nonneg_u0 x y) (sub_nonneg.mpr (hmono x y hle))
  · rw [hasseFlow_eq_zero_of_not_le u0 hle, zero_mul]

/-! ### Part 2: Finite Bernoulli `maskMean` utilities and 5-site encoding -/

theorem maskMean_union {d₁ d₂ : Finset Site} (hd : Disjoint d₁ d₂) (p : ℝ)
    (f : Finset Site → ℝ) :
    maskMean (d₁ ∪ d₂) p f = maskMean d₁ p (fun a₁ ↦ maskMean d₂ p (fun a₂ ↦ f (a₁ ∪ a₂))) := by
  induction d₁ using Finset.induction_on generalizing f with
  | empty => simp
  | insert z s hz ih =>
    have hd' : Disjoint s d₂ := (Finset.disjoint_insert_left.mp hd).2
    have hzd : z ∉ d₂ := (Finset.disjoint_insert_left.mp hd).1
    have hzu : z ∉ s ∪ d₂ := by simp [hz, hzd]
    rw [Finset.insert_union, maskMean_insert hzu, maskMean_insert hz]
    rw [ih hd' f, ih hd' (fun a ↦ f (insert z a))]
    congr 2
    · apply maskMean_congr; intro a₁ _
      apply maskMean_congr; intro a₂ _
      rw [Finset.insert_union]

theorem maskMean_mono_param (d : Finset Site) {q p : ℝ} (hq0 : 0 ≤ q) (hqp : q ≤ p) (hp1 : p ≤ 1)
    {f : Finset Site → ℝ} (hmono : ∀ a b, a ⊆ b → b ⊆ d → f a ≤ f b) :
    maskMean d q f ≤ maskMean d p f := by
  induction d using Finset.induction_on generalizing f with
  | empty => simp
  | insert z s hz ih =>
    rw [maskMean_insert hz, maskMean_insert hz]
    have hmono0 : ∀ a b, a ⊆ b → b ⊆ s → f a ≤ f b :=
      fun a b hab hbs ↦ hmono a b hab (hbs.trans (Finset.subset_insert z s))
    have hmono1 : ∀ a b, a ⊆ b → b ⊆ s → f (insert z a) ≤ f (insert z b) :=
      fun a b hab hbs ↦ hmono (insert z a) (insert z b) (Finset.insert_subset_insert z hab)
        (Finset.insert_subset_insert z hbs)
    have hstep0 := ih hmono0
    have hstep1 := ih hmono1
    have hle : maskMean s q f ≤ maskMean s q (fun a ↦ f (insert z a)) := by
      have hqI : q ∈ unitInterval := ⟨hq0, hqp.trans hp1⟩
      exact maskMean_mono s ⟨q, hqI⟩ (fun a ha ↦
        hmono a (insert z a) (Finset.subset_insert z a) (Finset.insert_subset_insert z ha))
    have hle' : maskMean s p f ≤ maskMean s p (fun a ↦ f (insert z a)) := by
      have hpI : p ∈ unitInterval := ⟨hq0.trans hqp, hp1⟩
      exact maskMean_mono s ⟨p, hpI⟩ (fun a ha ↦
        hmono a (insert z a) (Finset.subset_insert z a) (Finset.insert_subset_insert z ha))
    nlinarith

theorem maskMean_image_inj {d : Finset Site} {φ : Site → Site} (hφ : Function.Injective φ)
    (p : ℝ) (f : Finset Site → ℝ) :
    maskMean (d.image φ) p f = maskMean d p (fun a ↦ f (a.image φ)) := by
  induction d using Finset.induction_on generalizing f with
  | empty => simp
  | insert z s hz ih =>
    have hzi : φ z ∉ s.image φ := by
      intro h; obtain ⟨w, hw, hweq⟩ := Finset.mem_image.mp h; exact hz (hφ hweq ▸ hw)
    rw [Finset.image_insert, maskMean_insert hzi, maskMean_insert hz, ih f]
    congr 1
    rw [ih (fun a ↦ f (insert (φ z) a))]
    congr 1
    apply maskMean_congr
    intro a _
    rw [Finset.image_insert]

/-- Decode a 5-bit mask `m : Fin 32` into a subset of `univ.image s`. -/
def decode5 (s : Fin 5 → Site) (m : Fin 32) : Finset Site :=
  (Finset.univ.filter (fun j : Fin 5 ↦ bit5 m j = true)).image s

/-- Decode a 3-bit mask `mA : Fin 8` into a subset of `univ.image sA`. -/
def decode3 (sA : Fin 3 → Site) (mA : Fin 8) : Finset Site :=
  (Finset.univ.filter (fun i : Fin 3 ↦ bit3 mA i = true)).image sA

/-- Encode a subset `a` of `univ.image s` into `Fin 32`. -/
def encode5 (s : Fin 5 → Site) (a : Finset Site) : Fin 32 :=
  ⟨(if s 0 ∈ a then 1 else 0) + (if s 1 ∈ a then 2 else 0) +
   (if s 2 ∈ a then 4 else 0) + (if s 3 ∈ a then 8 else 0) +
   (if s 4 ∈ a then 16 else 0), by split_ifs <;> omega⟩

/-- Encode a subset `aA` of `univ.image sA` into `Fin 8`. -/
def encode3 (sA : Fin 3 → Site) (aA : Finset Site) : Fin 8 :=
  ⟨(if sA 0 ∈ aA then 1 else 0) + (if sA 1 ∈ aA then 2 else 0) +
   (if sA 2 ∈ aA then 4 else 0), by split_ifs <;> omega⟩

private theorem bit5_encode5 (s : Fin 5 → Site) (a : Finset Site) (j : Fin 5) :
    bit5 (encode5 s a) j = decide (s j ∈ a) := by
  fin_cases j <;> simp only [bit5, encode5] <;>
    split_ifs <;> simp_all

private theorem bit3_encode3 (sA : Fin 3 → Site) (aA : Finset Site) (i : Fin 3) :
    bit3 (encode3 sA aA) i = decide (sA i ∈ aA) := by
  fin_cases i <;> simp only [bit3, encode3] <;>
    split_ifs <;> simp_all

private theorem decode5_encode5 {s : Fin 5 → Site} {a : Finset Site}
    (ha : a ⊆ Finset.univ.image s) : decode5 s (encode5 s a) = a := by
  ext z
  simp only [decode5, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    bit5_encode5, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact hj
  · intro hz
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (ha hz)
    exact ⟨j, hz, rfl⟩

private theorem encode5_decode5 {s : Fin 5 → Site} (hs : Function.Injective s) (m : Fin 32) :
    encode5 s (decode5 s m) = m := by
  have hmem : ∀ j : Fin 5, s j ∈ decode5 s m ↔ bit5 m j = true := by
    intro j
    simp only [decode5, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, hkj⟩; rwa [← hs hkj]
    · intro hj; exact ⟨j, hj, rfl⟩
  ext
  simp only [encode5, hmem]
  fin_cases m <;> decide

private theorem decode3_encode3 {sA : Fin 3 → Site} {aA : Finset Site}
    (ha : aA ⊆ Finset.univ.image sA) : decode3 sA (encode3 sA aA) = aA := by
  ext z
  simp only [decode3, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    bit3_encode3, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (ha hz)
    exact ⟨i, hz, rfl⟩

private theorem encode3_decode3 {sA : Fin 3 → Site} (hsA : Function.Injective sA) (mA : Fin 8) :
    encode3 sA (decode3 sA mA) = mA := by
  have hmem : ∀ i : Fin 3, sA i ∈ decode3 sA mA ↔ bit3 mA i = true := by
    intro i
    simp only [decode3, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk, hki⟩; rwa [← hsA hki]
    · intro hi; exact ⟨i, hi, rfl⟩
  ext
  simp only [encode3, hmem]
  fin_cases mA <;> decide

private theorem card_decode5 {s : Fin 5 → Site} (hs : Function.Injective s) (m : Fin 32) :
    (decode5 s m).card = pop5 m := by
  unfold decode5
  rw [Finset.card_image_of_injective _ hs]
  fin_cases m <;> decide

private theorem card_decode3 {sA : Fin 3 → Site} (hsA : Function.Injective sA) (mA : Fin 8) :
    (decode3 sA mA).card = pop3 mA := by
  unfold decode3
  rw [Finset.card_image_of_injective _ hsA]
  fin_cases mA <;> decide

private theorem decode5_subset_iff {s : Fin 5 → Site} (hs : Function.Injective s)
    (x y : Fin 32) : decode5 s x ⊆ decode5 s y ↔ maskLe x y = true := by
  have h1 : decode5 s x ⊆ decode5 s y ↔ ∀ j : Fin 5, bit5 x j = true → bit5 y j = true := by
    simp only [decode5, Finset.subset_iff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro h j hj
      obtain ⟨k, hk, hkj⟩ := h ⟨j, hj, rfl⟩
      rwa [← hs hkj]
    · rintro h _ ⟨j, hj, rfl⟩
      exact ⟨j, h j hj, rfl⟩
  rw [h1]
  fin_cases x <;> fin_cases y <;> decide

theorem maskMean_fin5_eq_sum {s : Fin 5 → Site} (hs : Function.Injective s) (p : ℝ)
    (g : Finset Site → ℝ) :
    maskMean (Finset.univ.image s) p g =
      ∑ m : Fin 32, (p ^ pop5 m * (1 - p) ^ (5 - pop5 m)) * g (decode5 s m) := by
  unfold maskMean
  refine Finset.sum_bij (fun a _ ↦ encode5 s a) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro a₁ ha₁ a₂ ha₂ heq
    have h1 := decode5_encode5 (Finset.mem_powerset.mp ha₁)
    have h2 := decode5_encode5 (Finset.mem_powerset.mp ha₂)
    rw [← h1, ← h2, heq]
  · intro m _
    refine ⟨decode5 s m, Finset.mem_powerset.mpr ?_, encode5_decode5 hs m⟩
    exact Finset.image_subset_image (Finset.filter_subset _ _)
  · intro a ha
    have ha' := Finset.mem_powerset.mp ha
    have hdec := decode5_encode5 ha'
    have hcard : a.card = pop5 (encode5 s a) := by
      calc a.card = (decode5 s (encode5 s a)).card := congrArg Finset.card hdec.symm
        _ = pop5 (encode5 s a) := card_decode5 hs _
    have hdiff : (Finset.univ.image s \ a).card = 5 - pop5 (encode5 s a) := by
      rw [Finset.card_sdiff_of_subset ha', Finset.card_image_of_injective _ hs, Finset.card_fin, hcard]
    rw [hdec, hcard, hdiff]

theorem maskMean_fin3_eq_sum {sA : Fin 3 → Site} (hsA : Function.Injective sA) (p : ℝ)
    (g : Finset Site → ℝ) :
    maskMean (Finset.univ.image sA) p g =
      ∑ mA : Fin 8, (p ^ pop3 mA * (1 - p) ^ (3 - pop3 mA)) * g (decode3 sA mA) := by
  unfold maskMean
  refine Finset.sum_bij (fun a _ ↦ encode3 sA a) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro a₁ ha₁ a₂ ha₂ heq
    have h1 := decode3_encode3 (Finset.mem_powerset.mp ha₁)
    have h2 := decode3_encode3 (Finset.mem_powerset.mp ha₂)
    rw [← h1, ← h2, heq]
  · intro mA _
    refine ⟨decode3 sA mA, Finset.mem_powerset.mpr ?_, encode3_decode3 hsA mA⟩
    exact Finset.image_subset_image (Finset.filter_subset _ _)
  · intro a ha
    have ha' := Finset.mem_powerset.mp ha
    have hdec := decode3_encode3 ha'
    have hcard : a.card = pop3 (encode3 sA a) := by
      calc a.card = (decode3 sA (encode3 sA a)).card := congrArg Finset.card hdec.symm
        _ = pop3 (encode3 sA a) := card_decode3 hsA _
    have hdiff : (Finset.univ.image sA \ a).card = 3 - pop3 (encode3 sA a) := by
      rw [Finset.card_sdiff_of_subset ha', Finset.card_image_of_injective _ hsA, Finset.card_fin, hcard]
    rw [hdec, hcard, hdiff]

theorem maskMean_fin5_targetQ {s : Fin 5 → Site} (hs : Function.Injective s) (u : ℝ)
    (g : Finset Site → ℝ) :
    maskMean (Finset.univ.image s) (1 - u) g =
      ∑ y : Fin 32, targetQ u y * g (decode5 s y) := by
  rw [maskMean_fin5_eq_sum hs (1 - u) g]
  apply Finset.sum_congr rfl
  intro y _
  unfold targetQ
  ring

theorem maskMean_fin5_reachP {sA : Fin 3 → Site} {sB : Fin 5 → Site}
    (hsA : Function.Injective sA) (hsB : Function.Injective sB) (u : ℝ)
    (g : Finset Site → ℝ) :
    maskMean (Finset.univ.image sA) u
      (fun aA ↦ maskMean (Finset.univ.image sB) u
        (fun aB ↦ g (aB ∩ decode5 sB (avail5 (encode3 sA aA))))) =
    ∑ x : Fin 32, reachP u x * g (decode5 sB x) := by
  rw [maskMean_fin3_eq_sum hsA u]
  have hinner : ∀ mA : Fin 8,
      maskMean (Finset.univ.image sB) u
        (fun aB ↦ g (aB ∩ decode5 sB (avail5 (encode3 sA (decode3 sA mA))))) =
      ∑ x : Fin 32,
        (if maskLe x (avail5 mA) then
          u ^ pop5 x * (1 - u) ^ (pop5 (avail5 mA) - pop5 x) else 0) * g (decode5 sB x) := by
    intro mA
    rw [encode3_decode3 hsA mA]
    set av := decode5 sB (avail5 mA)
    have hav_sub : av ⊆ Finset.univ.image sB :=
      Finset.image_subset_image (Finset.filter_subset _ _)
    have hsplit : Finset.univ.image sB = av ∪ (Finset.univ.image sB \ av) :=
      (Finset.union_sdiff_of_subset hav_sub).symm
    rw [hsplit, maskMean_union Finset.disjoint_sdiff]
    have hconst : ∀ a₁ ⊆ av,
        maskMean (Finset.univ.image sB \ av) u (fun a₂ ↦ g ((a₁ ∪ a₂) ∩ av)) = g a₁ := by
      intro a₁ ha₁
      have hcongr : ∀ a₂ ⊆ Finset.univ.image sB \ av, g ((a₁ ∪ a₂) ∩ av) = g a₁ := by
        intro a₂ ha₂
        congr 1
        ext z
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hz | hz, hza⟩
          · exact hz
          · exact False.elim ((Finset.mem_sdiff.mp (ha₂ hz)).2 hza)
        · intro hz; exact ⟨Or.inl hz, ha₁ hz⟩
      rw [maskMean_congr hcongr, maskMean_const]
    rw [maskMean_congr hconst]
    unfold maskMean
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter (p := fun x : Fin 32 ↦ maskLe x (avail5 mA) = true)]
    refine Finset.sum_bij (fun a _ ↦ encode5 sB a) ?_ ?_ ?_ ?_
    · intro a ha
      have ha' := Finset.mem_powerset.mp ha
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← decode5_subset_iff hsB, decode5_encode5 (ha'.trans hav_sub)]
      exact ha'
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1 := decode5_encode5 ((Finset.mem_powerset.mp ha₁).trans hav_sub)
      have h2 := decode5_encode5 ((Finset.mem_powerset.mp ha₂).trans hav_sub)
      rw [← h1, ← h2, heq]
    · intro x hx
      rw [Finset.mem_filter] at hx
      have hsub : decode5 sB x ⊆ av := (decode5_subset_iff hsB x (avail5 mA)).mpr hx.2
      exact ⟨decode5 sB x, Finset.mem_powerset.mpr hsub, encode5_decode5 hsB x⟩
    · intro a ha
      have ha' := Finset.mem_powerset.mp ha
      have hdec := decode5_encode5 (ha'.trans hav_sub)
      have hcard : a.card = pop5 (encode5 sB a) := by
        calc a.card = (decode5 sB (encode5 sB a)).card := congrArg Finset.card hdec.symm
          _ = pop5 (encode5 sB a) := card_decode5 hsB _
      have hdiff : (av \ a).card = pop5 (avail5 mA) - pop5 (encode5 sB a) := by
        rw [Finset.card_sdiff_of_subset ha', card_decode5 hsB, hcard]
      rw [hdec, hcard, hdiff]
  simp_rw [hinner, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  unfold reachP
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro mA _
  split_ifs <;> ring

/-! ### Part 3: Checkerboard–matching geometry and the Fresh-A-Site Lemma -/

theorem neighbors_symm' {a b : Site} : b ∈ neighbors a ↔ a ∈ neighbors b := by
  obtain ⟨x, y⟩ := a; obtain ⟨z, w⟩ := b
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

/-- Checkerboard-to-matching bijection `ψ(i, j) = (i - j, i + j)` onto even sites `B`. -/
def psi (z : Site) : Site := (z.1 - z.2, z.1 + z.2)

theorem psi_inj : Function.Injective psi := by
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  simp only [psi, Prod.mk.injEq] at h
  ext <;> omega

/-- The 8 matching-lattice neighbors of a site `b ∈ B`, expressed as `B`-sites sharing an `A`-neighbor. -/
def starNbrs (b : Site) : Finset Site :=
  (neighbors b).biUnion (fun a ↦ (neighbors a).erase b)

theorem mem_starNbrs_iff {b b' : Site} :
    b' ∈ starNbrs b ↔ b' ≠ b ∧ ∃ a ∈ neighbors b, b' ∈ neighbors a := by
  simp only [starNbrs, Finset.mem_biUnion, Finset.mem_erase, ne_eq]
  tauto

theorem starNbrs_symm {b b' : Site} (h : b' ∈ starNbrs b) : b ∈ starNbrs b' := by
  rw [mem_starNbrs_iff] at h ⊢
  obtain ⟨hne, a, ha, hb'⟩ := h
  exact ⟨hne.symm, a, neighbors_symm'.mp hb', neighbors_symm'.mp ha⟩

theorem psi_matchingAdjacent {u v : Site} :
    matchingAdjacent u v ↔ psi v ∈ starNbrs (psi u) := by
  obtain ⟨i₁, j₁⟩ := u; obtain ⟨i₂, j₂⟩ := v
  rw [mem_starNbrs_iff]
  unfold matchingAdjacent psi
  constructor
  · rintro ⟨hne, h1a, h1b, h2a, h2b⟩
    simp only [Prod.mk.injEq, ne_eq] at hne
    refine ⟨by simp only [ne_eq, Prod.mk.injEq]; omega, ?_⟩
    have hcases : (i₂ = i₁ + 1 ∧ j₂ = j₁ + 1) ∨ (i₂ = i₁ + 1 ∧ j₂ = j₁) ∨
                  (i₂ = i₁ + 1 ∧ j₂ = j₁ - 1) ∨ (i₂ = i₁ ∧ j₂ = j₁ + 1) ∨
                  (i₂ = i₁ ∧ j₂ = j₁ - 1) ∨ (i₂ = i₁ - 1 ∧ j₂ = j₁ + 1) ∨
                  (i₂ = i₁ - 1 ∧ j₂ = j₁) ∨ (i₂ = i₁ - 1 ∧ j₂ = j₁ - 1) := by omega
    rcases hcases with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ |
                        ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
    · exact ⟨(i₁ - j₁, i₁ + j₁ + 1), by simp [neighbors], by simp [neighbors]; omega⟩
    · exact ⟨(i₁ - j₁ + 1, i₁ + j₁), by simp [neighbors], by simp [neighbors]; omega⟩
    · exact ⟨(i₁ - j₁ + 1, i₁ + j₁), by simp [neighbors], by simp [neighbors]; omega⟩
    · exact ⟨(i₁ - j₁ - 1, i₁ + j₁), by simp [neighbors], by simp [neighbors]; omega⟩
    · exact ⟨(i₁ - j₁ + 1, i₁ + j₁), by simp [neighbors], by simp [neighbors]; omega⟩
    · exact ⟨(i₁ - j₁ - 1, i₁ + j₁), by simp [neighbors], by simp [neighbors]; omega⟩
    · exact ⟨(i₁ - j₁ - 1, i₁ + j₁), by simp [neighbors], by simp [neighbors]; omega⟩
    · exact ⟨(i₁ - j₁, i₁ + j₁ - 1), by simp [neighbors], by simp [neighbors]; omega⟩
  · rintro ⟨hne, ⟨ax, ay⟩, ha, hb⟩
    simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, ne_eq] at hne ha hb ⊢
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩ <;>
    · rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hb with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega

/-- **Fresh-A-Site Lemma**: any `A`-neighbor of `b` adjacent to a fresh `S*`-neighbor `b' ∈ F`
cannot be adjacent to any previously expanded `w ∈ U`. -/
theorem freshA_disjoint {W_B U V A_insp : Finset Site} {b : Site}
    (hUV : U ⊆ V)
    (hV : ∀ w ∈ U, starNbrs w ∩ W_B ⊆ V)
    (hA : A_insp ⊆ U.biUnion neighbors) :
    let F := (starNbrs b ∩ W_B) \ V
    let A_used := (neighbors b).filter (fun a ↦ ∃ b' ∈ F, a ∈ neighbors b')
    Disjoint A_used A_insp := by
  intro F A_used
  rw [Finset.disjoint_left]
  intro a ha_used ha_insp
  obtain ⟨_, b', hb'F, hab'⟩ := Finset.mem_filter.mp ha_used
  obtain ⟨w, hwU, haw⟩ := Finset.mem_biUnion.mp (hA ha_insp)
  have hb'W : b' ∈ W_B := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hb'F).1).2
  have hb'nV : b' ∉ V := (Finset.mem_sdiff.mp hb'F).2
  have hne : b' ≠ w := fun h ↦ hb'nV (h ▸ hUV hwU)
  have hb'star : b' ∈ starNbrs w := by
    rw [mem_starNbrs_iff]
    exact ⟨hne, a, haw, neighbors_symm'.mp hab'⟩
  exact hb'nV (hV w hwU (Finset.mem_inter.mpr ⟨hb'star, hb'W⟩))

/-- `90°` counter-clockwise rotation of a lattice offset. -/
def rot90 (k : Fin 4) (z : Site) : Site :=
  match k.val with
  | 0 => (z.1, z.2)
  | 1 => (-z.2, z.1)
  | 2 => (-z.1, -z.2)
  | _ => (z.2, -z.1)

/-- The 5 canonical `S*`-neighbor offsets `(NN, NE, EE, SE, SS)` rotated by `k` and shifted by `b`. -/
def S5_rot (b : Site) (k : Fin 4) (j : Fin 5) : Site :=
  let off : Site := match j.val with
    | 0 => (0, 2)
    | 1 => (1, 1)
    | 2 => (2, 0)
    | 3 => (1, -1)
    | _ => (0, -2)
  let r := rot90 k off
  (b.1 + r.1, b.2 + r.2)

/-- The 3 canonical `A`-neighbor offsets `(N, E, S)` rotated by `k` and shifted by `b`. -/
def A3_rot (b : Site) (k : Fin 4) (i : Fin 3) : Site :=
  let off : Site := match i.val with
    | 0 => (0, 1)
    | 1 => (1, 0)
    | _ => (0, -1)
  let r := rot90 k off
  (b.1 + r.1, b.2 + r.2)

theorem S5_rot_inj (b : Site) (k : Fin 4) : Function.Injective (S5_rot b k) := by
  intro i j h
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [S5_rot, rot90, Prod.mk.injEq] at h ⊢

theorem A3_rot_inj (b : Site) (k : Fin 4) : Function.Injective (A3_rot b k) := by
  intro i j h
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [A3_rot, rot90, Prod.mk.injEq] at h ⊢

theorem A3_rot_mem_neighbors (b : Site) (k : Fin 4) (i : Fin 3) :
    A3_rot b k i ∈ neighbors b := by
  fin_cases k <;> fin_cases i <;>
    simp [A3_rot, rot90, neighbors, Prod.mk.injEq] <;> omega

/-- Every `A`-neighbor of `b` shared with any site in `S5_rot b k` lies in `A3_rot b k`. -/
theorem S5_rot_nbr_in_A3 (b : Site) (k : Fin 4) (j : Fin 5) {a : Site}
    (ha1 : a ∈ neighbors b) (ha2 : a ∈ neighbors (S5_rot b k j)) :
    a ∈ Finset.univ.image (A3_rot b k) := by
  obtain ⟨bx, by_⟩ := b; obtain ⟨ax, ay⟩ := a
  fin_cases k <;> fin_cases j <;>
    (simp only [S5_rot, rot90, neighbors, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq] at ha1 ha2;
     rw [Finset.mem_image];
     rcases ha1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
     rcases ha2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
     first
     | omega
     | exact ⟨0, Finset.mem_univ _, by simp [A3_rot, rot90]; omega⟩
     | exact ⟨1, Finset.mem_univ _, by simp [A3_rot, rot90]; omega⟩
     | exact ⟨2, Finset.mem_univ _, by simp [A3_rot, rot90]; omega⟩)

/-- Exact correspondence between `avail5 mA` and having an open `A`-neighbor in `decode3 (A3_rot b k) mA`. -/
theorem bit5_avail5_iff (b : Site) (k : Fin 4) (mA : Fin 8) (j : Fin 5) :
    bit5 (avail5 mA) j = true ↔
      ∃ a ∈ decode3 (A3_rot b k) mA, a ∈ neighbors (S5_rot b k j) := by
  have h1 : (∃ a ∈ decode3 (A3_rot b k) mA, a ∈ neighbors (S5_rot b k j)) ↔
      ∃ i : Fin 3, bit3 mA i = true ∧ A3_rot b k i ∈ neighbors (S5_rot b k j) := by
    simp only [decode3, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, hnbr⟩; exact ⟨i, hi, hnbr⟩
    · rintro ⟨i, hi, hnbr⟩; exact ⟨A3_rot b k i, ⟨i, hi, rfl⟩, hnbr⟩
  rw [h1]
  have hnbr : ∀ i : Fin 3, A3_rot b k i ∈ neighbors (S5_rot b k j) ↔
      A3_rot (0, 0) k i ∈ neighbors (S5_rot (0, 0) k j) := by
    intro i
    obtain ⟨bx, by_⟩ := b
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [A3_rot, S5_rot, rot90, neighbors, Prod.mk.injEq] <;> omega
  simp_rw [hnbr]
  fin_cases k <;> fin_cases mA <;> fin_cases j <;> decide

private theorem starNbrs_shift (b z : Site) :
    starNbrs (b + z) = (starNbrs z).image (b + ·) := by
  obtain ⟨bx, by_⟩ := b; obtain ⟨zx, zy⟩ := z
  ext ⟨yx, yy⟩
  rw [Finset.mem_image, mem_starNbrs_iff]
  constructor
  · rintro ⟨hne, ⟨ax, ay⟩, ha, hy⟩
    refine ⟨(yx - bx, yy - by_), ?_, by ext <;> simp⟩
    rw [mem_starNbrs_iff]
    simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Prod.mk_add_mk,
      ne_eq] at hne ha hy
    refine ⟨by simp only [ne_eq, Prod.mk.injEq]; omega, (ax - bx, ay - by_), ?_, ?_⟩ <;>
      simp [neighbors] <;> omega
  · rintro ⟨⟨wx, wy⟩, hw, hweq⟩
    rw [mem_starNbrs_iff] at hw
    obtain ⟨hne, ⟨ax, ay⟩, ha, hw'⟩ := hw
    simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Prod.mk_add_mk,
      ne_eq] at hne ha hw' hweq
    refine ⟨by simp only [ne_eq, Prod.mk.injEq, Prod.mk_add_mk]; omega, (bx + ax, by_ + ay), ?_, ?_⟩ <;>
      simp [neighbors] <;> omega

private theorem freshF_subset_S5_origin :
    ∀ w ∈ starNbrs (0, 0),
      ∃ k : Fin 4, starNbrs (0, 0) \ insert w (starNbrs w) ⊆ Finset.univ.image (S5_rot (0, 0) k) := by
  decide

/-- **5-Site Containment Lemma**: if `w ∈ starNbrs b`, then every remaining `S*`-neighbor of `b`
outside `{w} ∪ starNbrs w` lies in a `90°`-rotated copy of `S_5`. -/
theorem freshF_subset_S5 {b w : Site} (hw : w ∈ starNbrs b) :
    ∃ k : Fin 4, starNbrs b \ insert w (starNbrs w) ⊆ Finset.univ.image (S5_rot b k) := by
  have hw0 : w - b ∈ starNbrs (0, 0) := by
    have h := starNbrs_shift b (0, 0)
    have hb0 : b + (0, 0) = b := by ext <;> simp
    rw [hb0] at h
    rw [h, Finset.mem_image] at hw
    obtain ⟨w0, hw0, rfl⟩ := hw
    convert hw0 using 1
    ext <;> simp
  obtain ⟨k, hk⟩ := freshF_subset_S5_origin (w - b) hw0
  refine ⟨k, fun z hz ↦ ?_⟩
  have h1 := (Finset.mem_sdiff.mp hz).1
  have h2 := (Finset.mem_sdiff.mp hz).2
  have hz0 : z - b ∈ starNbrs (0, 0) \ insert (w - b) (starNbrs (w - b)) := by
    rw [Finset.mem_sdiff]
    constructor
    · have h := starNbrs_shift b (0, 0)
      have hb0 : b + (0, 0) = b := by ext <;> simp
      rw [hb0] at h
      rw [h, Finset.mem_image] at h1
      obtain ⟨z0, hz0, rfl⟩ := h1
      convert hz0 using 1
      ext <;> simp
    · intro hmem
      apply h2
      rcases Finset.mem_insert.mp hmem with heq | hst
      · have : z = w := by
          obtain ⟨bx, by_⟩ := b; obtain ⟨wx, wy⟩ := w; obtain ⟨zx, zy⟩ := z
          simp only [Prod.mk_sub_mk, Prod.mk.injEq] at heq
          ext <;> omega
        rw [this]; exact Finset.mem_insert_self w _
      · apply Finset.mem_insert_of_mem
        have h := starNbrs_shift b (w - b)
        have hbw : b + (w - b) = w := add_sub_cancel b w
        rw [hbw] at h
        rw [h, Finset.mem_image]
        exact ⟨z - b, hst, add_sub_cancel b z⟩
  have hmem := hk hz0
  rw [Finset.mem_image] at hmem ⊢
  obtain ⟨j, _, hj⟩ := hmem
  refine ⟨j, Finset.mem_univ _, ?_⟩
  simp only [S5_rot] at hj ⊢
  obtain ⟨bx, by_⟩ := b; obtain ⟨zx, zy⟩ := z
  simp only [Prod.mk_sub_mk, Prod.mk.injEq, zero_add] at hj ⊢
  omega

/-- **Subset Step Domination**: for any `F ⊆ S5_rot b k`, `A_used` its `A`-neighbors in `neighbors b`,
and any monotone `g : Finset Site → ℝ`, the `S(u₀)` reachability distribution on `F` dominates
`Bern(1 - u₀)` on `F`. -/
theorem step_domination (b : Site) (k : Fin 4) (F : Finset Site)
    (hF : F ⊆ Finset.univ.image (S5_rot b k))
    (g : Finset Site → ℝ) (hg : ∀ a₁ a₂, a₁ ⊆ a₂ → g a₁ ≤ g a₂) :
    let A_used := (neighbors b).filter (fun a ↦ ∃ b' ∈ F, a ∈ neighbors b')
    maskMean F (1 - u0) g ≤
      maskMean A_used u0 (fun aA ↦ maskMean F u0 (fun aF ↦
        g (F.filter (fun b' ↦ b' ∈ aF ∧ ∃ a ∈ A_used, a ∈ aA ∧ a ∈ neighbors b')))) := by
  intro A_used
  set S5 := Finset.univ.image (S5_rot b k)
  set A3 := Finset.univ.image (A3_rot b k)
  have hA_sub : A_used ⊆ A3 := by
    intro a ha
    obtain ⟨hab, b', hb'F, hab'⟩ := Finset.mem_filter.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hF hb'F)
    exact S5_rot_nbr_in_A3 b k j hab hab'
  -- Pad F up to S5 on the LHS
  have hLHS : maskMean F (1 - u0) g = maskMean S5 (1 - u0) (fun aB ↦ g (aB ∩ F)) := by
    have hs : S5 = F ∪ (S5 \ F) := (Finset.union_sdiff_of_subset hF).symm
    rw [hs, maskMean_union Finset.disjoint_sdiff]
    apply maskMean_congr
    intro a₁ ha₁
    have hc : ∀ a₂ ⊆ S5 \ F, g ((a₁ ∪ a₂) ∩ F) = g a₁ := by
      intro a₂ ha₂; congr 1; ext z
      simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h, hz⟩ ↦ h.elim id (fun h2 ↦ False.elim ((Finset.mem_sdiff.mp (ha₂ h2)).2 hz)),
             fun hz ↦ ⟨Or.inl hz, ha₁ hz⟩⟩
    rw [maskMean_congr hc, maskMean_const]
  -- Pad A_used up to A3 and F up to S5 on the RHS
  have hRHS :
      maskMean A_used u0 (fun aA ↦ maskMean F u0 (fun aF ↦
        g (F.filter (fun b' ↦ b' ∈ aF ∧ ∃ a ∈ A_used, a ∈ aA ∧ a ∈ neighbors b')))) =
      maskMean A3 u0 (fun aA ↦ maskMean S5 u0 (fun aB ↦
        g ((aB ∩ decode5 (S5_rot b k) (avail5 (encode3 (A3_rot b k) aA))) ∩ F))) := by
    have hsA : A3 = A_used ∪ (A3 \ A_used) := (Finset.union_sdiff_of_subset hA_sub).symm
    have hsB : S5 = F ∪ (S5 \ F) := (Finset.union_sdiff_of_subset hF).symm
    rw [hsA, maskMean_union Finset.disjoint_sdiff]
    apply maskMean_congr
    intro aA₁ haA₁
    have hinner : ∀ aA₂ ⊆ A3 \ A_used,
        maskMean S5 u0 (fun aB ↦
          g ((aB ∩ decode5 (S5_rot b k) (avail5 (encode3 (A3_rot b k) (aA₁ ∪ aA₂)))) ∩ F)) =
        maskMean F u0 (fun aF ↦
          g (F.filter (fun b' ↦ b' ∈ aF ∧ ∃ a ∈ A_used, a ∈ aA₁ ∧ a ∈ neighbors b'))) := by
      intro aA₂ haA₂
      rw [hsB, maskMean_union Finset.disjoint_sdiff]
      apply maskMean_congr
      intro aF₁ haF₁
      have hc : ∀ aF₂ ⊆ S5 \ F,
          g (((aF₁ ∪ aF₂) ∩ decode5 (S5_rot b k) (avail5 (encode3 (A3_rot b k) (aA₁ ∪ aA₂)))) ∩ F) =
          g (F.filter (fun b' ↦ b' ∈ aF₁ ∧ ∃ a ∈ A_used, a ∈ aA₁ ∧ a ∈ neighbors b')) := by
        intro aF₂ haF₂
        congr 1
        ext b'
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hb' | hb', hav⟩, hb'F⟩
          · refine ⟨hb'F, hb', ?_⟩
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hav
            rw [Finset.mem_filter] at hj
            have hiff := (bit5_avail5_iff b k (encode3 (A3_rot b k) (aA₁ ∪ aA₂)) j).mp hj.2
            obtain ⟨a, ha_dec, ha_nbr⟩ := hiff
            rw [decode3_encode3 (Finset.union_subset (haA₁.trans hA_sub) (haA₂.trans Finset.sdiff_subset))] at ha_dec
            have ha_nb : a ∈ neighbors b := by
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ((Finset.union_subset (haA₁.trans hA_sub) (haA₂.trans Finset.sdiff_subset)) ha_dec)
              exact A3_rot_mem_neighbors b k i
            have ha_used : a ∈ A_used := Finset.mem_filter.mpr ⟨ha_nb, _, hb'F, ha_nbr⟩
            rcases Finset.mem_union.mp ha_dec with ha1 | ha2
            · exact ⟨a, ha_used, ha1, ha_nbr⟩
            · exact False.elim ((Finset.mem_sdiff.mp (haA₂ ha2)).2 ha_used)
          · exact False.elim ((Finset.mem_sdiff.mp (haF₂ hb')).2 hb'F)
        · rintro ⟨hb'F, hb'aF, a, ha_used, ha1, ha_nbr⟩
          refine ⟨⟨Or.inl hb'aF, ?_⟩, hb'F⟩
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hF hb'F)
          rw [decode5, Finset.mem_image]
          refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          rw [bit5_avail5_iff b k (encode3 (A3_rot b k) (aA₁ ∪ aA₂)) j]
          rw [decode3_encode3 (Finset.union_subset (haA₁.trans hA_sub) (haA₂.trans Finset.sdiff_subset))]
          exact ⟨a, Finset.mem_union_left _ ha1, ha_nbr⟩
      rw [maskMean_congr hc, maskMean_const]
    rw [maskMean_congr hinner, maskMean_const]
  rw [hLHS, hRHS]
  rw [maskMean_fin5_targetQ (S5_rot_inj b k) u0 (fun s ↦ g (s ∩ F))]
  rw [maskMean_fin5_reachP (A3_rot_inj b k) (S5_rot_inj b k) u0 (fun s ↦ g (s ∩ F))]
  apply reachP_dominates_targetQ
  intro x y hle
  apply hg
  exact Finset.inter_subset_inter_right ((decode5_subset_iff (S5_rot_inj b k) y x).mpr hle)

/-! ### Part 4: Finite-set exploration induction (`starReachProb ≤ siteReachProb`) -/

/-- `O` reaches `T` via `starNbrs`-steps staying inside `S`. -/
def starConnected (S O T : Finset Site) : Prop :=
  ∃ o ∈ O, ∃ t ∈ T, Relation.ReflTransGen (fun x y ↦ y ∈ starNbrs x ∧ y ∈ S) o t

/-- `O` reaches `T` via nearest-neighbor `neighbors`-steps staying inside `S`. -/
def siteConnected (S O T : Finset Site) : Prop :=
  ∃ o ∈ O, ∃ t ∈ T, Relation.ReflTransGen (fun x y ↦ y ∈ neighbors x ∧ y ∈ S) o t

theorem starConnected_mono {S₁ S₂ O₁ O₂ T : Finset Site} (hS : S₁ ⊆ S₂) (hO : O₁ ⊆ O₂)
    (h : starConnected S₁ O₁ T) : starConnected S₂ O₂ T := by
  obtain ⟨o, ho, t, ht, hp⟩ := h
  exact ⟨o, hO ho, t, ht, Relation.ReflTransGen.mono (fun _ _ hs ↦ ⟨hs.1, hS hs.2⟩) _ _ hp⟩

theorem siteConnected_mono {S₁ S₂ O₁ O₂ T : Finset Site} (hS : S₁ ⊆ S₂) (hO : O₁ ⊆ O₂)
    (h : siteConnected S₁ O₁ T) : siteConnected S₂ O₂ T := by
  obtain ⟨o, ho, t, ht, hp⟩ := h
  exact ⟨o, hO ho, t, ht, Relation.ReflTransGen.mono (fun _ _ hs ↦ ⟨hs.1, hS hs.2⟩) _ _ hp⟩

section Exploration
open Classical

/-- Finite-box matching-lattice reachability probability from open set `O` to target `T`,
exposing untested `B`-sites `W_B \ V` at density `q`. -/
noncomputable def starReachProb (W_B : Finset Site) (q : ℝ) (V O T : Finset Site) : ℝ :=
  maskMean (W_B \ V) q (fun aB ↦ if starConnected (O ∪ aB) O T then 1 else 0)

/-- Finite-box square-lattice reachability probability from open set `O` to target `T`,
exposing untested `B`-sites `W_B \ V` and untested `A`-sites `W_A \ A_insp` at density `u`. -/
noncomputable def siteReachProb (W_B W_A : Finset Site) (u : ℝ) (V O A_insp T : Finset Site) : ℝ :=
  maskMean (W_A \ A_insp) u (fun aA ↦
    maskMean (W_B \ V) u (fun aB ↦ if siteConnected (O ∪ aB ∪ aA) O T then 1 else 0))

theorem starReachProb_mono_O {W_B V T : Finset Site} {q : unitInterval} {O₁ O₂ : Finset Site}
    (hO : O₁ ⊆ O₂) : starReachProb W_B q V O₁ T ≤ starReachProb W_B q V O₂ T := by
  apply maskMean_mono
  intro aB _
  by_cases h1 : starConnected (O₁ ∪ aB) O₁ T
  · have h2 := starConnected_mono (Finset.union_subset_union_left hO) hO h1
    simp [h1, h2]
  · by_cases h2 : starConnected (O₂ ∪ aB) O₂ T <;> simp [h1, h2]

theorem siteReachProb_nonneg (W_B W_A V O A_insp T : Finset Site) (u : unitInterval) :
    0 ≤ siteReachProb W_B W_A u V O A_insp T := by
  have h0 : (0 : ℝ) = maskMean (W_A \ A_insp) u (fun _ ↦ maskMean (W_B \ V) u (fun _ ↦ 0)) := by
    simp
  rw [h0]
  apply maskMean_mono
  intro aA _
  apply maskMean_mono
  intro aB _
  split_ifs <;> norm_num

/-- **Core Exploration Induction**: for any valid exploration state `(U, V, O, A_insp)` with
every unexpanded frontier site `b ∈ O \ U` adjacent in `S*` to some `w ∈ U`,
`starReachProb W_B (1 - u₀) V O T ≤ siteReachProb W_B W_A u₀ V O A_insp T`. -/
theorem starReachProb_le_siteReachProb (W_B W_A T : Finset Site)
    (hWA : ∀ b ∈ W_B, neighbors b ⊆ W_A) :
    ∀ k : ℕ, ∀ U V O A_insp : Finset Site,
      (W_B \ U).card ≤ k →
      U ⊆ O → O ⊆ V → V ⊆ W_B →
      (∀ w ∈ U, starNbrs w ∩ W_B ⊆ V) →
      A_insp ⊆ U.biUnion neighbors →
      (∀ b ∈ O \ U, ∃ w ∈ U, w ∈ starNbrs b) →
      starReachProb W_B (1 - u0) V O T ≤ siteReachProb W_B W_A u0 V O A_insp T := by
  intro k
  induction k with
  | zero =>
    intro U V O A_insp hk hUO hOV hVW hV hA hpar
    have hWU : W_B \ U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    have hOU : O \ U = ∅ := by
      ext z; simp only [Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and, not_not]
      intro hzO
      by_contra hzU
      have : z ∈ W_B \ U := Finset.mem_sdiff.mpr ⟨hVW (hOV hzO), hzU⟩
      rw [hWU] at this; exact Finset.notMem_empty z this
    have hOeqU : O = U := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hOU) hUO
    have hWV : W_B \ V = ∅ := by
      ext z; simp only [Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and, not_not]
      intro hzW; by_contra hzV
      have : z ∈ W_B \ U := Finset.mem_sdiff.mpr ⟨hzW, fun h ↦ hzV (hOV (hUO h))⟩
      rw [hWU] at this; exact Finset.notMem_empty z this
    by_cases hOT : (O ∩ T).Nonempty
    · obtain ⟨z, hz⟩ := hOT
      have hzO := (Finset.mem_inter.mp hz).1
      have hzT := (Finset.mem_inter.mp hz).2
      have hL : starReachProb W_B (1 - u0) V O T = 1 := by
        unfold starReachProb
        have hc : ∀ aB ⊆ W_B \ V, (if starConnected (O ∪ aB) O T then (1 : ℝ) else 0) = 1 := by
          intro aB _; exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨z, hzO, z, hzT, .refl⟩ h
        rw [maskMean_congr hc, maskMean_const]
      have hR : siteReachProb W_B W_A u0 V O A_insp T = 1 := by
        unfold siteReachProb
        have hc : ∀ aA ⊆ W_A \ A_insp,
            maskMean (W_B \ V) u0 (fun aB ↦ if siteConnected (O ∪ aB ∪ aA) O T then (1 : ℝ) else 0) = 1 := by
          intro aA _
          have hc2 : ∀ aB ⊆ W_B \ V, (if siteConnected (O ∪ aB ∪ aA) O T then (1 : ℝ) else 0) = 1 := by
            intro aB _; exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨z, hzO, z, hzT, .refl⟩ h
          rw [maskMean_congr hc2, maskMean_const]
        rw [maskMean_congr hc, maskMean_const]
      rw [hL, hR]
    · have hL : starReachProb W_B (1 - u0) V O T = 0 := by
        unfold starReachProb
        rw [hWV, maskMean_empty]
        apply ite_eq_right_iff.mpr; intro h; exfalso; revert h
        rintro ⟨o, ho, t, ht, hp⟩
        have hstay : ∀ {x y : Site}, Relation.ReflTransGen (fun a b ↦ b ∈ starNbrs a ∧ b ∈ O ∪ ∅) x y →
            x ∈ O → y ∈ O := by
          intro x y hpath
          induction hpath with
          | refl => exact id
          | tail _ hst ih => intro hx; exact by simpa using hst.2
        exact hOT ⟨t, Finset.mem_inter.mpr ⟨hstay hp ho, ht⟩⟩
      rw [hL]
      exact siteReachProb_nonneg W_B W_A V O A_insp T u0I
  | succ k ih =>
    intro U V O A_insp hk hUO hOV hVW hV hA hpar
    by_cases hOU : (O \ U).Nonempty
    · obtain ⟨b, hbOU⟩ := hOU
      have hbO : b ∈ O := (Finset.mem_sdiff.mp hbOU).1
      have hbnU : b ∉ U := (Finset.mem_sdiff.mp hbOU).2
      have hbW : b ∈ W_B := hVW (hOV hbO)
      obtain ⟨w, hwU, hwb⟩ := hpar b hbOU
      set F := (starNbrs b ∩ W_B) \ V
      set A_used := (neighbors b).filter (fun a ↦ ∃ b' ∈ F, a ∈ neighbors b')
      set U' := insert b U
      set V' := V ∪ F
      set A_insp' := A_insp ∪ A_used
      -- 1. Check structural invariants for (U', V', O ∪ X, A_insp')
      have hF_sub : F ⊆ W_B \ V := by
        intro z hz
        exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hz).1).2,
          (Finset.mem_sdiff.mp hz).2⟩
      have hWV_split : W_B \ V = F ∪ (W_B \ V') := by
        ext z; simp only [Finset.mem_union, Finset.mem_sdiff, F, V', Finset.mem_inter]; tauto
      have hWV_disj : Disjoint F (W_B \ V') := by
        rw [Finset.disjoint_left]; intro z hzF hzR
        exact (Finset.mem_sdiff.mp hzR).2 (Finset.mem_union_right V hzF)
      have hA_disj : Disjoint A_used A_insp :=
        freshA_disjoint (hUO.trans hOV) hV hA
      have hA_sub : A_used ⊆ W_A \ A_insp := by
        intro a ha
        refine Finset.mem_sdiff.mpr ⟨hWA b hbW (Finset.mem_filter.mp ha).1, ?_⟩
        exact Finset.disjoint_left.mp hA_disj ha
      have hWA_split : W_A \ A_insp = A_used ∪ (W_A \ A_insp') := by
        ext a; simp only [Finset.mem_union, Finset.mem_sdiff, A_insp']
        constructor
        · rintro ⟨haW, hanA⟩
          by_cases h : a ∈ A_used
          · exact Or.inl h
          · exact Or.inr ⟨haW, by simp [hanA, h]⟩
        · rintro (haU | ⟨haW, han⟩)
          · exact ⟨hWA b hbW (Finset.mem_filter.mp haU).1, Finset.disjoint_left.mp hA_disj haU⟩
          · exact ⟨haW, fun h ↦ han (Or.inl h)⟩
      have hWA_disj : Disjoint A_used (W_A \ A_insp') := by
        rw [Finset.disjoint_left]; intro a haU haR
        exact (Finset.mem_sdiff.mp haR).2 (Finset.mem_union_right A_insp haU)
      -- 2. Rewrite LHS by splitting W_B \ V = F ∪ (W_B \ V')
      have hLHS : starReachProb W_B (1 - u0) V O T =
          maskMean F (1 - u0) (fun aF ↦ starReachProb W_B (1 - u0) V' (O ∪ aF) T) := by
        unfold starReachProb
        rw [hWV_split, maskMean_union hWV_disj]
        apply maskMean_congr
        intro aF haF
        apply maskMean_congr
        intro aR _
        have hiff : starConnected (O ∪ (aF ∪ aR)) O T ↔ starConnected ((O ∪ aF) ∪ aR) (O ∪ aF) T := by
          rw [Finset.union_assoc]
          constructor
          · exact starConnected_mono (Finset.Subset.refl _) Finset.subset_union_left
          · rintro ⟨o, ho, t, ht, hp⟩
            rcases Finset.mem_union.mp ho with hoO | hoaF
            · exact ⟨o, hoO, t, ht, hp⟩
            · have hob : o ∈ starNbrs b := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (haF hoaF)).1).1
              have hoS : o ∈ O ∪ (aF ∪ aR) := Finset.mem_union_right _ (Finset.mem_union_left _ hoaF)
              exact ⟨b, hbO, t, ht, Relation.ReflTransGen.head ⟨hob, hoS⟩ hp⟩
        simp [hiff]
      -- 3. Lower-bound RHS by splitting W_A \ A_insp and W_B \ V
      have hRHS_ge :
          maskMean A_used u0 (fun aA ↦ maskMean F u0 (fun aF ↦
            siteReachProb W_B W_A u0 V'
              (O ∪ F.filter (fun b' ↦ b' ∈ aF ∧ ∃ a ∈ A_used, a ∈ aA ∧ a ∈ neighbors b'))
              A_insp' T)) ≤
          siteReachProb W_B W_A u0 V O A_insp T := by
        unfold siteReachProb
        rw [hWA_split, maskMean_union hWA_disj]
        apply maskMean_mono (p := u0I)
        intro aA haA
        -- Swap maskMean (W_A \ A_insp') and maskMean F
        have hswap :
            maskMean (W_A \ A_insp') u0 (fun aAR ↦
              maskMean (W_B \ V) u0 (fun aB ↦
                if siteConnected (O ∪ aB ∪ (aA ∪ aAR)) O T then (1 : ℝ) else 0)) =
            maskMean F u0 (fun aF ↦
              maskMean (W_A \ A_insp') u0 (fun aAR ↦
                maskMean (W_B \ V') u0 (fun aBR ↦
                  if siteConnected (O ∪ (aF ∪ aBR) ∪ (aA ∪ aAR)) O T then (1 : ℝ) else 0))) := by
          have h1 : ∀ aAR ⊆ W_A \ A_insp',
              maskMean (W_B \ V) u0 (fun aB ↦
                if siteConnected (O ∪ aB ∪ (aA ∪ aAR)) O T then (1 : ℝ) else 0) =
              maskMean F u0 (fun aF ↦ maskMean (W_B \ V') u0 (fun aBR ↦
                if siteConnected (O ∪ (aF ∪ aBR) ∪ (aA ∪ aAR)) O T then (1 : ℝ) else 0)) := by
            intro aAR _
            rw [hWV_split, maskMean_union hWV_disj]
          rw [maskMean_congr h1]
          -- Swap two finite maskMeans via Finset.sum_comm
          set g : Finset Site → Finset Site → ℝ := fun aAR aF ↦
            maskMean (W_B \ V') u0 (fun aBR ↦
              if siteConnected (O ∪ (aF ∪ aBR) ∪ (aA ∪ aAR)) O T then (1 : ℝ) else 0)
          change maskMean (W_A \ A_insp') u0 (fun aAR ↦ maskMean F u0 (fun aF ↦ g aAR aF)) =
            maskMean F u0 (fun aF ↦ maskMean (W_A \ A_insp') u0 (fun aAR ↦ g aAR aF))
          unfold maskMean
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro aF _
          apply Finset.sum_congr rfl; intro aAR _
          ring
        rw [hswap]
        apply maskMean_mono (p := u0I)
        intro aF haF
        apply maskMean_mono (p := u0I)
        intro aAR _
        apply maskMean_mono (p := u0I)
        intro aBR _
        set X := F.filter (fun b' ↦ b' ∈ aF ∧ ∃ a ∈ A_used, a ∈ aA ∧ a ∈ neighbors b')
        have himp : siteConnected (O ∪ X ∪ aBR ∪ aAR) (O ∪ X) T →
            siteConnected (O ∪ (aF ∪ aBR) ∪ (aA ∪ aAR)) O T := by
          rintro ⟨o, ho, t, ht, hp⟩
          have hS : O ∪ X ∪ aBR ∪ aAR ⊆ O ∪ (aF ∪ aBR) ∪ (aA ∪ aAR) := by
            intro z hz
            simp only [Finset.mem_union] at hz ⊢
            rcases hz with ((hzO | hzX) | hzBR) | hzAR
            · exact Or.inl (Or.inl hzO)
            · exact Or.inl (Or.inr (Or.inl (Finset.mem_filter.mp hzX).2.1))
            · exact Or.inl (Or.inr (Or.inr hzBR))
            · exact Or.inr (Or.inr hzAR)
          have hp' : Relation.ReflTransGen (fun x y ↦ y ∈ neighbors x ∧ y ∈ O ∪ (aF ∪ aBR) ∪ (aA ∪ aAR)) o t :=
            Relation.ReflTransGen.mono (fun _ _ hs ↦ ⟨hs.1, hS hs.2⟩) _ _ hp
          rcases Finset.mem_union.mp ho with hoO | hoX
          · exact ⟨o, hoO, t, ht, hp'⟩
          · obtain ⟨_, hoaF, a, ha_used, ha_aA, ha_nbr⟩ := Finset.mem_filter.mp hoX
            have ha_b : a ∈ neighbors b := (Finset.mem_filter.mp ha_used).1
            have ha_S : a ∈ O ∪ (aF ∪ aBR) ∪ (aA ∪ aAR) :=
              Finset.mem_union_right _ (Finset.mem_union_left _ ha_aA)
            have ho_S : o ∈ O ∪ (aF ∪ aBR) ∪ (aA ∪ aAR) :=
              Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_union_left _ hoaF))
            exact ⟨b, hbO, t, ht, Relation.ReflTransGen.head ⟨ha_b, ha_S⟩
              (Relation.ReflTransGen.head ⟨neighbors_symm'.mp ha_nbr, ho_S⟩ hp')⟩
        split_ifs with h1 h2
        · exact le_refl _
        · exact False.elim (h2 (himp h1))
        · norm_num
        · exact le_refl _
      -- 4. Apply step_domination + IH!
      obtain ⟨rot, hrot⟩ := freshF_subset_S5 hwb
      have hF_rot : F ⊆ Finset.univ.image (S5_rot b rot) := by
        intro z hz
        apply hrot
        rw [Finset.mem_sdiff]
        refine ⟨(Finset.mem_inter.mp (Finset.mem_sdiff.mp hz).1).1, ?_⟩
        intro hmem
        have hzV := (Finset.mem_sdiff.mp hz).2
        rcases Finset.mem_insert.mp hmem with rfl | hst
        · exact hzV (hOV (hUO hwU))
        · exact hzV (hV w hwU (Finset.mem_inter.mpr ⟨hst, (Finset.mem_inter.mp (Finset.mem_sdiff.mp hz).1).2⟩))
      have hdom := step_domination b rot F hF_rot
        (fun X ↦ starReachProb W_B (1 - u0) V' (O ∪ X) T)
        (fun X₁ X₂ hX ↦ starReachProb_mono_O (q := σ u0I) (Finset.union_subset_union_right hX))
      have hIH_step : ∀ aA ⊆ A_used, ∀ aF ⊆ F,
          starReachProb W_B (1 - u0) V'
            (O ∪ F.filter (fun b' ↦ b' ∈ aF ∧ ∃ a ∈ A_used, a ∈ aA ∧ a ∈ neighbors b')) T ≤
          siteReachProb W_B W_A u0 V'
            (O ∪ F.filter (fun b' ↦ b' ∈ aF ∧ ∃ a ∈ A_used, a ∈ aA ∧ a ∈ neighbors b'))
            A_insp' T := by
        intro aA _ aF _
        set X := F.filter (fun b' ↦ b' ∈ aF ∧ ∃ a ∈ A_used, a ∈ aA ∧ a ∈ neighbors b')
        have hcard : (W_B \ U').card ≤ k := by
          have hbWU : b ∈ W_B \ U := Finset.mem_sdiff.mpr ⟨hbW, hbnU⟩
          have heq : W_B \ U' = (W_B \ U).erase b := by
            ext z; simp [U', Finset.mem_sdiff, Finset.mem_erase]; tauto
          rw [heq, Finset.card_erase_of_mem hbWU]
          omega
        apply ih U' V' (O ∪ X) A_insp' hcard
        · exact Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left _ hbO, hUO.trans Finset.subset_union_left⟩
        · exact Finset.union_subset (hOV.trans Finset.subset_union_left)
            ((Finset.filter_subset _ F).trans Finset.subset_union_right)
        · exact Finset.union_subset hVW (hF_sub.trans Finset.sdiff_subset)
        · intro w' hw'
          rcases Finset.mem_insert.mp hw' with rfl | hw'U
          · intro z hz
            by_cases hzV : z ∈ V
            · exact Finset.mem_union_left _ hzV
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hz, hzV⟩)
          · exact (hV w' hw'U).trans Finset.subset_union_left
        · refine Finset.union_subset ?_ ?_
          · exact hA.trans (Finset.biUnion_subset_biUnion_of_subset_left neighbors (Finset.subset_insert b U))
          · intro a ha
            exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_insert_self b U, (Finset.mem_filter.mp ha).1⟩
        · intro z hz
          obtain ⟨hzOX, hznU'⟩ := Finset.mem_sdiff.mp hz
          rcases Finset.mem_union.mp hzOX with hzO | hzX
          · have hznU : z ∉ U := fun h ↦ hznU' (Finset.mem_insert_of_mem h)
            obtain ⟨w', hw'U, hw'z⟩ := hpar z (Finset.mem_sdiff.mpr ⟨hzO, hznU⟩)
            exact ⟨w', Finset.mem_insert_of_mem hw'U, hw'z⟩
          · have hzF : z ∈ F := Finset.filter_subset _ F hzX
            exact ⟨b, Finset.mem_insert_self b U, starNbrs_symm (Finset.mem_inter.mp (Finset.mem_sdiff.mp hzF).1).1⟩
      calc starReachProb W_B (1 - u0) V O T
          = maskMean F (1 - u0) (fun aF ↦ starReachProb W_B (1 - u0) V' (O ∪ aF) T) := hLHS
        _ ≤ maskMean A_used u0 (fun aA ↦ maskMean F u0 (fun aF ↦
              starReachProb W_B (1 - u0) V'
                (O ∪ F.filter (fun b' ↦ b' ∈ aF ∧ ∃ a ∈ A_used, a ∈ aA ∧ a ∈ neighbors b')) T)) := hdom
        _ ≤ maskMean A_used u0 (fun aA ↦ maskMean F u0 (fun aF ↦
              siteReachProb W_B W_A u0 V'
                (O ∪ F.filter (fun b' ↦ b' ∈ aF ∧ ∃ a ∈ A_used, a ∈ aA ∧ a ∈ neighbors b'))
                A_insp' T)) := by
            apply maskMean_mono (p := u0I); intro aA haA
            apply maskMean_mono (p := u0I); intro aF haF
            exact hIH_step aA haA aF haF
        _ ≤ siteReachProb W_B W_A u0 V O A_insp T := hRHS_ge
    · -- Base case: O \ U = ∅
      have hOsubU : O ⊆ U := Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hOU)
      by_cases hOT : (O ∩ T).Nonempty
      · obtain ⟨z, hz⟩ := hOT
        have hzO := (Finset.mem_inter.mp hz).1
        have hzT := (Finset.mem_inter.mp hz).2
        have hL : starReachProb W_B (1 - u0) V O T = 1 := by
          unfold starReachProb
          have hc : ∀ aB ⊆ W_B \ V, (if starConnected (O ∪ aB) O T then (1 : ℝ) else 0) = 1 := by
            intro aB _; exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨z, hzO, z, hzT, .refl⟩ h
          rw [maskMean_congr hc, maskMean_const]
        have hR : siteReachProb W_B W_A u0 V O A_insp T = 1 := by
          unfold siteReachProb
          have hc : ∀ aA ⊆ W_A \ A_insp,
              maskMean (W_B \ V) u0 (fun aB ↦ if siteConnected (O ∪ aB ∪ aA) O T then (1 : ℝ) else 0) = 1 := by
            intro aA _
            have hc2 : ∀ aB ⊆ W_B \ V, (if siteConnected (O ∪ aB ∪ aA) O T then (1 : ℝ) else 0) = 1 := by
              intro aB _; exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨z, hzO, z, hzT, .refl⟩ h
            rw [maskMean_congr hc2, maskMean_const]
          rw [maskMean_congr hc, maskMean_const]
        rw [hL, hR]
      · have hL : starReachProb W_B (1 - u0) V O T = 0 := by
          unfold starReachProb
          have hc : ∀ aB ⊆ W_B \ V, (if starConnected (O ∪ aB) O T then (1 : ℝ) else 0) = 0 := by
            intro aB haB
            apply ite_eq_right_iff.mpr; intro h; exfalso; revert h
            rintro ⟨o, ho, t, ht, hp⟩
            have hstay : ∀ {x y : Site},
                Relation.ReflTransGen (fun a b ↦ b ∈ starNbrs a ∧ b ∈ O ∪ aB) x y →
                x ∈ O → y ∈ O := by
              intro x y hpath
              induction hpath with
              | refl => exact id
              | tail _ hst ih =>
                intro hx
                have hxu : _ ∈ U := hOsubU (ih hx)
                rcases Finset.mem_union.mp hst.2 with hO' | haB'
                · exact hO'
                · exfalso
                  have hW := (Finset.mem_sdiff.mp (haB haB')).1
                  have hnV := (Finset.mem_sdiff.mp (haB haB')).2
                  exact hnV (hV _ hxu (Finset.mem_inter.mpr ⟨hst.1, hW⟩))
            exact hOT ⟨t, Finset.mem_inter.mpr ⟨hstay hp ho, ht⟩⟩
          rw [maskMean_congr hc, maskMean_const]
        rw [hL]
        exact siteReachProb_nonneg W_B W_A V O A_insp T u0I

/-! ### Part 5: Root step, `bigClusterAt` comparison, and duality contradiction -/

/-- A nearest-neighbor path visits every diagonal `z.2 - z.1` between its endpoints. -/
private theorem path_diags {R : Site → Site → Prop} (hR : ∀ u v, R u v → v ∈ neighbors u)
    {a b : Site} (h : Relation.ReflTransGen R a b) :
    ∀ d : ℤ, a.2 - a.1 ≤ d → d ≤ b.2 - b.1 →
      ∃ w, Relation.ReflTransGen R a w ∧ w.2 - w.1 = d := by
  induction h with
  | refl => exact fun d h1 h2 ↦ ⟨a, .refl, le_antisymm h1 h2⟩
  | @tail u v hau huv ih =>
    intro d h1 h2
    by_cases hd : d ≤ u.2 - u.1
    · exact ih d h1 hd
    · refine ⟨v, hau.tail huv, ?_⟩
      have hn := hR u v huv
      obtain ⟨p, q⟩ := u; obtain ⟨r, s⟩ := v
      simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hn
      simp only at hd h2 ⊢
      omega

/-- Disjointness of `W_B = image psi` and `W_A = W_B.biUnion neighbors` by coordinate parity. -/
private theorem disjoint_psi_neighbors (B0 : Finset Site) :
    Disjoint (B0.image psi) ((B0.image psi).biUnion neighbors) := by
  rw [Finset.disjoint_left]
  intro z hzB hzA
  obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hzB
  obtain ⟨w, hwB, hzw⟩ := Finset.mem_biUnion.mp hzA
  obtain ⟨⟨i', j'⟩, _, rfl⟩ := Finset.mem_image.mp hwB
  simp only [psi, neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hzw
  omega

set_option maxHeartbeats 800000 in
/-- Root step + exploration bound for a single bottom-edge site `(x, 0)` on `[0, n]²`. -/
private theorem starReachFrom_le_clusterTail (n : ℕ) (x : ℤ) (hx : x ∈ Finset.Icc (0 : ℤ) n) :
    let W_B := (boardFS n n).image psi
    let b0 := psi (x, 0)
    let T := (Finset.Icc (0 : ℤ) n).image (fun i ↦ psi (i, n))
    maskMean W_B (1 - u0) (fun a ↦ if b0 ∈ a ∧ starConnected a {b0} T then 1 else 0) ≤
      ((1 - u0) / u0 ^ 5) * clusterTail n u0I := by
  intro W_B b0 T
  set W_A := W_B.biUnion neighbors
  have hb0_mem : b0 ∈ W_B :=
    Finset.mem_image.mpr ⟨(x, 0), mem_boardFS.mpr ⟨(Finset.mem_Icc.mp hx).1,
      (Finset.mem_Icc.mp hx).2, le_refl 0, Int.natCast_nonneg n⟩, rfl⟩
  have hWA : ∀ b ∈ W_B, neighbors b ⊆ W_A := fun b hb z hz ↦ Finset.mem_biUnion.mpr ⟨b, hb, hz⟩
  set F0 := (starNbrs b0 ∩ W_B) \ {b0}
  set V1 := insert b0 F0
  set A1 := neighbors b0
  -- 1. Peel off b0 (factor 1 - u0) and F0 on the LHS
  have hL1 :
      maskMean W_B (1 - u0) (fun a ↦ if b0 ∈ a ∧ starConnected a {b0} T then (1 : ℝ) else 0) =
      (1 - u0) * maskMean F0 (1 - u0) (fun aF ↦ starReachProb W_B (1 - u0) V1 (insert b0 aF) T) := by
    have hsplit0 : W_B = insert b0 (W_B.erase b0) := (Finset.insert_erase hb0_mem).symm
    conv_lhs => rw [hsplit0, maskMean_insert (Finset.notMem_erase b0 W_B)]
    have hzero : maskMean (W_B.erase b0) (1 - u0)
        (fun a ↦ if b0 ∈ a ∧ starConnected a {b0} T then (1 : ℝ) else 0) = 0 := by
      have hc : ∀ a ⊆ W_B.erase b0,
          (if b0 ∈ a ∧ starConnected a {b0} T then (1 : ℝ) else 0) = 0 := by
        intro a ha; exact ite_eq_right_iff.mpr fun ⟨hb, _⟩ ↦ absurd (ha hb) (Finset.notMem_erase b0 W_B)
      rw [maskMean_congr hc, maskMean_const]
    rw [hzero, mul_zero, zero_add]
    congr 1
    have hF0_sub : F0 ⊆ W_B.erase b0 := by
      intro z hz
      exact Finset.mem_erase.mpr ⟨by simpa using (Finset.mem_sdiff.mp hz).2,
        (Finset.mem_inter.mp (Finset.mem_sdiff.mp hz).1).2⟩
    have hsplit1 : W_B.erase b0 = F0 ∪ (W_B \ V1) := by
      ext z; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
        F0, V1, Finset.mem_inter, Finset.mem_singleton]
      tauto
    have hdisj1 : Disjoint F0 (W_B \ V1) := by
      rw [Finset.disjoint_left]; intro z hzF hzR
      exact (Finset.mem_sdiff.mp hzR).2 (Finset.mem_insert_of_mem hzF)
    conv_lhs => rw [hsplit1, maskMean_union hdisj1]
    apply maskMean_congr
    intro aF haF
    unfold starReachProb
    apply maskMean_congr
    intro aR _
    have hiff : (b0 ∈ insert b0 (aF ∪ aR) ∧ starConnected (insert b0 (aF ∪ aR)) {b0} T) ↔
        starConnected (insert b0 aF ∪ aR) (insert b0 aF) T := by
      have hun : insert b0 (aF ∪ aR) = insert b0 aF ∪ aR := by
        ext z; simp [Finset.mem_insert, Finset.mem_union]
      rw [hun]
      constructor
      · rintro ⟨_, h⟩
        exact starConnected_mono (Finset.Subset.refl _) (by intro z hz; simp at hz; simp [hz]) h
      · intro h
        refine ⟨by simp, ?_⟩
        obtain ⟨o, ho, t, ht, hp⟩ := h
        rcases Finset.mem_insert.mp ho with rfl | hoaF
        · exact ⟨b0, Finset.mem_singleton_self b0, t, ht, hp⟩
        · have hob : o ∈ starNbrs b0 := (Finset.mem_inter.mp (Finset.mem_sdiff.mp (haF hoaF)).1).1
          have hoS : o ∈ insert b0 aF ∪ aR := Finset.mem_union_left _ (Finset.mem_insert_of_mem hoaF)
          exact ⟨b0, Finset.mem_singleton_self b0, t, ht, Relation.ReflTransGen.head ⟨hob, hoS⟩ hp⟩
    exact if_congr hiff rfl rfl
  -- 2. Apply maskMean_mono_param (1 - u0 ≤ u0) + starReachProb_le_siteReachProb
  have h1mu_le_u0 : 1 - u0 ≤ u0 := by unfold u0; norm_num
  have h1mu_nn : 0 ≤ 1 - u0 := by unfold u0; norm_num
  have hu0_le1 : u0 ≤ 1 := by unfold u0; norm_num
  have hL2 :
      maskMean F0 (1 - u0) (fun aF ↦ starReachProb W_B (1 - u0) V1 (insert b0 aF) T) ≤
      maskMean F0 u0 (fun aF ↦ siteReachProb W_B W_A u0 V1 (insert b0 aF) A1 T) := by
    calc maskMean F0 (1 - u0) (fun aF ↦ starReachProb W_B (1 - u0) V1 (insert b0 aF) T)
        ≤ maskMean F0 u0 (fun aF ↦ starReachProb W_B (1 - u0) V1 (insert b0 aF) T) := by
          apply maskMean_mono_param F0 h1mu_nn h1mu_le_u0 hu0_le1
          intro a₁ a₂ ha₁₂ _
          exact starReachProb_mono_O (q := σ u0I) (Finset.insert_subset_insert b0 ha₁₂)
      _ ≤ maskMean F0 u0 (fun aF ↦ siteReachProb W_B W_A u0 V1 (insert b0 aF) A1 T) := by
          apply maskMean_mono (p := u0I)
          intro aF haF
          apply starReachProb_le_siteReachProb W_B W_A T hWA (W_B \ {b0}).card {b0} V1
            (insert b0 aF) A1 (le_refl _)
          · exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self b0 aF)
          · exact Finset.insert_subset_insert b0 haF
          · exact Finset.insert_subset_iff.mpr ⟨hb0_mem, fun z hz ↦ (Finset.mem_inter.mp (Finset.mem_sdiff.mp hz).1).2⟩
          · intro w hw
            rw [Finset.mem_singleton] at hw; subst hw
            intro z hz
            by_cases hzb : z = b0
            · subst hzb; exact Finset.mem_insert_self b0 F0
            · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hz, by simpa using hzb⟩)
          · intro a ha; exact Finset.mem_biUnion.mpr ⟨b0, Finset.mem_singleton_self b0, ha⟩
          · intro z hz
            have hz1 := (Finset.mem_sdiff.mp hz).1
            have hz2 := (Finset.mem_sdiff.mp hz).2
            rcases Finset.mem_insert.mp hz1 with rfl | hzaF
            · exact False.elim (hz2 (Finset.mem_singleton_self _))
            · exact ⟨b0, Finset.mem_singleton_self b0,
                starNbrs_symm (Finset.mem_inter.mp (Finset.mem_sdiff.mp (haF hzaF)).1).1⟩
  -- 3. Multiply by u0^5 and bound by maskMean (W_B ∪ W_A) u0 of bigClusterAt
  have hA1_card : A1.card = 4 := by
    obtain ⟨bx, by_⟩ := b0
    simp only [A1, neighbors]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [Prod.mk.injEq] <;> omega
  have hu05_pos : (0 : ℝ) < u0 ^ 5 := by unfold u0; norm_num
  have hR_bound :
      u0 ^ 5 * maskMean F0 u0 (fun aF ↦ siteReachProb W_B W_A u0 V1 (insert b0 aF) A1 T) ≤
      maskMean (W_B ∪ W_A) u0 (fun a ↦ if b0 ∈ a ∧ siteConnected a {b0} T then 1 else 0) := by
    have hdisjBA : Disjoint W_B W_A := disjoint_psi_neighbors (boardFS n n)
    rw [maskMean_union hdisjBA]
    -- Split W_B = insert b0 (F0 ∪ (W_B \ V1)) and W_A = A1 ∪ (W_A \ A1)
    have hWB_sp : W_B = insert b0 (W_B.erase b0) := (Finset.insert_erase hb0_mem).symm
    have hWA_sp : W_A = A1 ∪ (W_A \ A1) := (Finset.union_sdiff_of_subset (hWA b0 hb0_mem)).symm
    have hF0_sp : W_B.erase b0 = F0 ∪ (W_B \ V1) := by
      ext z; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert,
        F0, V1, Finset.mem_inter, Finset.mem_singleton]; tauto
    have hF0_dj : Disjoint F0 (W_B \ V1) := by
      rw [Finset.disjoint_left]; intro z hzF hzR
      exact (Finset.mem_sdiff.mp hzR).2 (Finset.mem_insert_of_mem hzF)
    conv_rhs => rw [hWB_sp, maskMean_insert (Finset.notMem_erase b0 W_B)]
    have hnonneg0 : 0 ≤ (1 - u0) * maskMean (W_B.erase b0) u0
        (fun a₁ ↦ maskMean W_A u0 (fun a₂ ↦ if b0 ∈ a₁ ∪ a₂ ∧ siteConnected (a₁ ∪ a₂) {b0} T then (1 : ℝ) else 0)) := by
      apply mul_nonneg h1mu_nn
      have h0 : (0 : ℝ) = maskMean (W_B.erase b0) u0 (fun _ ↦ maskMean W_A u0 (fun _ ↦ 0)) := by simp
      rw [h0]; apply maskMean_mono (p := u0I); intro _ _
      apply maskMean_mono (p := u0I); intro _ _; split_ifs <;> norm_num
    refine le_trans ?_ (le_add_of_nonneg_left hnonneg0)
    -- Now compare u0^5 * (...) with u0 * maskMean (W_B.erase b0) u0 (maskMean W_A u0 (...))
    have hstepA : ∀ aB ⊆ W_B.erase b0,
        u0 ^ 4 * maskMean (W_A \ A1) u0 (fun aAR ↦
          if b0 ∈ insert b0 aB ∪ (A1 ∪ aAR) ∧ siteConnected (insert b0 aB ∪ (A1 ∪ aAR)) {b0} T then (1 : ℝ) else 0) ≤
        maskMean W_A u0 (fun aA ↦
          if b0 ∈ insert b0 aB ∪ aA ∧ siteConnected (insert b0 aB ∪ aA) {b0} T then (1 : ℝ) else 0) := by
      intro aB _
      conv_rhs => rw [hWA_sp, maskMean_union Finset.disjoint_sdiff]
      set g : Finset Site → ℝ := fun a₁ ↦ maskMean (W_A \ A1) u0 (fun aAR ↦
        if b0 ∈ insert b0 aB ∪ (a₁ ∪ aAR) ∧ siteConnected (insert b0 aB ∪ (a₁ ∪ aAR)) {b0} T then (1 : ℝ) else 0)
      change u0 ^ 4 * g A1 ≤ maskMean A1 u0 g
      rw [maskMean]
      have hmem : A1 ∈ A1.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl A1)
      have hterm : u0 ^ 4 * g A1 = u0 ^ A1.card * (1 - u0) ^ (A1 \ A1).card * g A1 := by
        rw [hA1_card, Finset.sdiff_self, Finset.card_empty, pow_zero, mul_one]
      rw [hterm]
      have hu0_nn : (0 : ℝ) ≤ u0 := by unfold u0; norm_num
      refine Finset.single_le_sum (f := fun a ↦ u0 ^ a.card * (1 - u0) ^ (A1 \ a).card * g a)
        (fun a _ ↦ mul_nonneg (mul_nonneg (pow_nonneg hu0_nn _) (pow_nonneg h1mu_nn _)) ?_) hmem
      have h0 : (0 : ℝ) = maskMean (W_A \ A1) u0 (fun _ ↦ 0) := by simp
      rw [h0]; apply maskMean_mono (p := u0I); intro _ _; split_ifs <;> norm_num
    have hpull : u0 ^ 5 * maskMean F0 u0 (fun aF ↦ siteReachProb W_B W_A u0 V1 (insert b0 aF) A1 T) =
        u0 * maskMean (W_B.erase b0) u0 (fun aB ↦
          u0 ^ 4 * maskMean (W_A \ A1) u0 (fun aAR ↦
            if siteConnected ((insert b0 (aB ∩ F0)) ∪ (aB \ F0) ∪ aAR) (insert b0 (aB ∩ F0)) T then (1 : ℝ) else 0)) := by
      have h5 : u0 ^ 5 = u0 * u0 ^ 4 := by ring
      rw [h5, mul_assoc]; congr 1
      rw [hF0_sp, maskMean_union hF0_dj]
      have hmul_out : ∀ (d : Finset Site) (c : ℝ) (f : Finset Site → ℝ),
          c * maskMean d u0 f = maskMean d u0 (fun a ↦ c * f a) := by
        intro d c f; unfold maskMean; rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _; ring
      rw [hmul_out]
      apply maskMean_congr
      intro aF haF
      unfold siteReachProb
      -- Swap maskMean (W_A \ A1) and maskMean (W_B \ V1)
      have hswap2 :
          maskMean (W_A \ A1) u0 (fun aAR ↦ maskMean (W_B \ V1) u0 (fun aBR ↦
            if siteConnected (insert b0 aF ∪ aBR ∪ aAR) (insert b0 aF) T then (1 : ℝ) else 0)) =
          maskMean (W_B \ V1) u0 (fun aBR ↦ maskMean (W_A \ A1) u0 (fun aAR ↦
            if siteConnected (insert b0 aF ∪ aBR ∪ aAR) (insert b0 aF) T then (1 : ℝ) else 0)) := by
        unfold maskMean; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro _ _; apply Finset.sum_congr rfl; intro _ _; ring
      rw [hswap2, hmul_out]
      apply maskMean_congr
      intro aBR haBR
      have hcap : (aF ∪ aBR) ∩ F0 = aF := by
        ext z; simp only [Finset.mem_inter, Finset.mem_union]
        exact ⟨fun ⟨h, hz⟩ ↦ h.elim id (fun h2 ↦ False.elim (Finset.disjoint_left.mp hF0_dj hz (haBR h2))),
               fun hz ↦ ⟨Or.inl hz, haF hz⟩⟩
      have hsdf : (aF ∪ aBR) \ F0 = aBR := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_union]
        exact ⟨fun ⟨h, hz⟩ ↦ h.elim (fun h1 ↦ False.elim (hz (haF h1))) id,
               fun hz ↦ ⟨Or.inr hz, fun hF ↦ Finset.disjoint_left.mp hF0_dj hF (haBR hz)⟩⟩
      rw [hcap, hsdf]
    rw [hpull]
    apply mul_le_mul_of_nonneg_left _ (by unfold u0; norm_num)
    apply maskMean_mono (p := u0I)
    intro aB haB
    refine le_trans ?_ (hstepA aB haB)
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by unfold u0; norm_num) 4)
    apply maskMean_mono (p := u0I)
    intro aAR _
    have himp : siteConnected (insert b0 (aB ∩ F0) ∪ (aB \ F0) ∪ aAR) (insert b0 (aB ∩ F0)) T →
        b0 ∈ insert b0 aB ∪ (A1 ∪ aAR) ∧ siteConnected (insert b0 aB ∪ (A1 ∪ aAR)) {b0} T := by
      rintro ⟨o, ho, t, ht, hp⟩
      refine ⟨by simp, ?_⟩
      have hS : insert b0 (aB ∩ F0) ∪ (aB \ F0) ∪ aAR ⊆ insert b0 aB ∪ (A1 ∪ aAR) := by
        intro z hz; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_inter, Finset.mem_sdiff] at hz ⊢
        tauto
      have hp' : Relation.ReflTransGen (fun x y ↦ y ∈ neighbors x ∧ y ∈ insert b0 aB ∪ (A1 ∪ aAR)) o t :=
        Relation.ReflTransGen.mono (fun _ _ hs ↦ ⟨hs.1, hS hs.2⟩) _ _ hp
      rcases Finset.mem_insert.mp ho with rfl | hoF
      · exact ⟨b0, Finset.mem_singleton_self b0, t, ht, hp'⟩
      · have hoaB : o ∈ aB := (Finset.mem_inter.mp hoF).1
        have hoF0 : o ∈ F0 := (Finset.mem_inter.mp hoF).2
        have hostar : o ∈ starNbrs b0 := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hoF0).1).1
        obtain ⟨_, a, hab0, hoa⟩ := mem_starNbrs_iff.mp hostar
        have haS : a ∈ insert b0 aB ∪ (A1 ∪ aAR) := Finset.mem_union_right _ (Finset.mem_union_left _ hab0)
        have hoS : o ∈ insert b0 aB ∪ (A1 ∪ aAR) := Finset.mem_union_left _ (Finset.mem_insert_of_mem hoaB)
        exact ⟨b0, Finset.mem_singleton_self b0, t, ht,
          Relation.ReflTransGen.head ⟨hab0, haS⟩ (Relation.ReflTransGen.head ⟨hoa, hoS⟩ hp')⟩
    split_ifs with h1 h2
    · exact le_refl _
    · exact False.elim (h2 (himp h1))
    · norm_num
    · exact le_refl _
  -- 4. Connect maskMean (W_B ∪ W_A) u0 to bigClusterAt u0I n b0 ≤ clusterTail n u0I
  have hcluster :
      maskMean (W_B ∪ W_A) u0 (fun a ↦ if b0 ∈ a ∧ siteConnected a {b0} T then 1 else 0) ≤
      clusterTail n u0I := by
    have hme := maskMean_event (W_B ∪ W_A) u0I (fun a ↦ b0 ∈ a ∧ siteConnected a {b0} T)
    change maskMean (W_B ∪ W_A) (u0I : ℝ) _ = _ at hme
    have hu0_eq : (u0I : ℝ) = u0 := rfl
    rw [← hu0_eq, hme]
    refine le_trans ?_ (bigClusterAt_le u0I n b0)
    apply measureReal_mono _ (measure_ne_top _ _)
    rintro r ⟨hb0r, o, ho, t, ht, hp⟩
    rw [Finset.mem_singleton] at ho; subst ho
    have hb0_occ : occupiedAt u0I r b0 = true := (Finset.mem_filter.mp hb0r).2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    have hpath_occ : Relation.ReflTransGen (fun a b ↦ b ∈ neighbors a ∧ occupiedAt u0I r b = true)
        b0 (psi (i, n)) :=
      Relation.ReflTransGen.mono (fun _ _ hs ↦ ⟨hs.1, (Finset.mem_filter.mp hs.2).2⟩) _ _ hp
    have hdiags := path_diags (fun _ _ hs ↦ hs.1) hpath_occ
    have hb0_d : b0.2 - b0.1 = 0 := by simp [b0, psi]
    have ht_d : (psi (i, n)).2 - (psi (i, n)).1 = 2 * (n : ℤ) := by simp [psi]; ring
    have pick : ∀ d : ℤ, ∃ w, (0 ≤ d → d ≤ n →
        Relation.ReflTransGen (fun a b ↦ b ∈ neighbors a ∧ occupiedAt u0I r b = true) b0 w ∧
        w.2 - w.1 = d) := fun d ↦
      if h : 0 ≤ d ∧ d ≤ n then
        (hdiags d (by omega) (by omega)).imp fun _ hw _ _ ↦ hw
      else ⟨b0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
    choose W hW using pick
    refine ⟨(Finset.Icc (0 : ℤ) n).image W, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn, Int.card_Icc]
      · omega
      · intro d₁ hd₁ d₂ hd₂ heq
        simp only [Finset.coe_Icc, mem_Icc] at hd₁ hd₂
        rw [← (hW d₁ hd₁.1 hd₁.2).2, ← (hW d₂ hd₂.1 hd₂.2).2, heq]
    · intro z hz
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hz
      simp only [Finset.mem_Icc] at hd
      exact ⟨hb0_occ, (hW d hd.1 hd.2).1⟩
  -- 5. Assemble
  rw [hL1]
  have hcomb : (1 - u0) * maskMean F0 (1 - u0) (fun aF ↦ starReachProb W_B (1 - u0) V1 (insert b0 aF) T) ≤
      (1 - u0) * (clusterTail n u0I / u0 ^ 5) := by
    apply mul_le_mul_of_nonneg_left _ h1mu_nn
    rw [le_div_iff₀ hu05_pos, mul_comm]
    exact (mul_le_mul_of_nonneg_left hL2 (le_of_lt hu05_pos)).trans (hR_bound.trans hcluster)
  linarith [show (1 - u0) * (clusterTail n u0I / u0 ^ 5) = ((1 - u0) / u0 ^ 5) * clusterTail n u0I by ring]

/-- Union bound over the `n + 1` bottom-edge sites of `[0, n]²`:
`starCrossProb (σ u₀) n ≤ (n + 1) * ((1 - u₀) / u₀^5) * clusterTail n u₀`. -/
theorem starCrossProb_le_scaled_tail (n : ℕ) :
    starCrossProb (σ u0I) n ≤ (n + 1 : ℝ) * ((1 - u0) / u0 ^ 5) * clusterTail n u0I := by
  let W_B := (boardFS n n).image psi
  let T := (Finset.Icc (0 : ℤ) n).image (fun i ↦ psi (i, n))
  have hsub : {u : Ranks | closedStarCrossingBT (fun z ↦ !decide (u z ≤ σ u0I)) n n} ⊆
      ⋃ x ∈ Finset.Icc (0 : ℤ) n,
        {u : Ranks | psi (x, 0) ∈ ((boardFS n n).filter (fun z ↦ occupiedAt (σ u0I) u z = true)).image psi ∧
          starConnected (((boardFS n n).filter (fun z ↦ occupiedAt (σ u0I) u z = true)).image psi)
            {psi (x, 0)} T} := by
    rintro r ⟨a, b, ha, ha0, hac, hb, hab⟩
    obtain ⟨ax, ay⟩ := a; simp only at ha0; subst ha0
    simp only [mem_iUnion, Finset.mem_Icc]
    have ha_occ : occupiedAt (σ u0I) r (ax, 0) = true := by
      simp only [occupiedAt]; simp only [Bool.not_eq_false'] at hac; exact hac
    refine ⟨ax, ⟨ha.1, ha.2.1⟩, Finset.mem_image.mpr ⟨(ax, 0), Finset.mem_filter.mpr ⟨mem_boardFS.mpr ha, ha_occ⟩, rfl⟩, ?_⟩
    have hb_in : inBoard n n b := by
      cases hab with
      | refl => exact ha
      | tail _ hst => exact hst.2.1
    obtain ⟨bx, by_⟩ := b; simp only at hb; subst hb
    refine ⟨psi (ax, 0), Finset.mem_singleton_self _, psi (bx, n),
      Finset.mem_image.mpr ⟨bx, Finset.mem_Icc.mpr ⟨hb_in.1, hb_in.2.1⟩, rfl⟩, ?_⟩
    exact Relation.ReflTransGen.lift psi
      (fun u v hst ↦ ⟨psi_matchingAdjacent.mp hst.1,
        Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨mem_boardFS.mpr hst.2.1, by
          have h22 := hst.2.2; simp only [occupiedAt]; simp only [Bool.not_eq_false'] at h22; exact h22⟩, rfl⟩⟩)
      (ax, 0) (bx, n) hab
  calc starCrossProb (σ u0I) n
      ≤ marks.real (⋃ x ∈ Finset.Icc (0 : ℤ) n,
          {u : Ranks | psi (x, 0) ∈ ((boardFS n n).filter (fun z ↦ occupiedAt (σ u0I) u z = true)).image psi ∧
            starConnected (((boardFS n n).filter (fun z ↦ occupiedAt (σ u0I) u z = true)).image psi)
              {psi (x, 0)} T}) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ x ∈ Finset.Icc (0 : ℤ) n,
          marks.real {u : Ranks | psi (x, 0) ∈ ((boardFS n n).filter (fun z ↦ occupiedAt (σ u0I) u z = true)).image psi ∧
            starConnected (((boardFS n n).filter (fun z ↦ occupiedAt (σ u0I) u z = true)).image psi)
              {psi (x, 0)} T} := measureReal_biUnion_finset_le _ _
    _ = ∑ x ∈ Finset.Icc (0 : ℤ) n,
          maskMean W_B (1 - u0) (fun a ↦ if psi (x, 0) ∈ a ∧ starConnected a {psi (x, 0)} T then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        have hme := maskMean_event (boardFS n n) (σ u0I)
          (fun a ↦ psi (x, 0) ∈ a.image psi ∧ starConnected (a.image psi) {psi (x, 0)} T)
        rw [← hme]
        have hsig : ((σ u0I : unitInterval) : ℝ) = 1 - u0 := rfl
        rw [hsig, maskMean_image_inj psi_inj]
    _ ≤ ∑ _x ∈ Finset.Icc (0 : ℤ) n, ((1 - u0) / u0 ^ 5) * clusterTail n u0I :=
        Finset.sum_le_sum fun x hx ↦ starReachFrom_le_clusterTail n x hx
    _ = (n + 1 : ℝ) * ((1 - u0) / u0 ^ 5) * clusterTail n u0I := by
        rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_assoc]
        congr 1
        push_cast [show ((n : ℤ) + 1 - 0).toNat = n + 1 by omega]
        ring

/-- **Purely analytical Fresh-A-Site exploration upper bound**:
`p_c(S) ≤ 6232267 / 10000000 = 0.6232267`. -/
theorem threshold_upper_freshA :
    (criticalProbability : ℝ) ≤ 6232267 / 10000000 := by
  by_contra hlt
  push Not at hlt
  have hu0_lt : u0I < criticalProbability := hlt
  have hcross0 : Tendsto (crossProb u0I) atTop (𝓝 0) :=
    crossProb_tendsto_zero subcritical_scaled_tail u0I hu0_lt
  have hstar1 : Tendsto (starCrossProb (σ u0I)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n ↦ (1 : ℝ) - crossProb u0I n) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hcross0
    rw [sub_zero] at h1
    refine h1.congr fun n ↦ ?_
    linarith [crossProb_add_starCrossProb u0I n]
  have htail0 : Tendsto (fun n : ℕ ↦ (n : ℝ) * clusterTail n u0I) atTop (𝓝 0) :=
    subcritical_scaled_tail u0I hu0_lt
  have hupper0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * ((1 - u0) / u0 ^ 5) * clusterTail n u0I)
      atTop (𝓝 0) := by
    have h2 : Tendsto (fun n : ℕ ↦ (2 * ((1 - u0) / u0 ^ 5)) * ((n : ℝ) * clusterTail n u0I))
        atTop (𝓝 0) := by
      simpa using htail0.const_mul (2 * ((1 - u0) / u0 ^ 5))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
    · filter_upwards with n
      have hct : 0 ≤ clusterTail n u0I := by rw [clusterTail_eq_measure]; exact measureReal_nonneg
      have hc : 0 ≤ (1 - u0) / u0 ^ 5 := by unfold u0; norm_num
      positivity
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hct : 0 ≤ clusterTail n u0I := by rw [clusterTail_eq_measure]; exact measureReal_nonneg
      have hc : 0 ≤ (1 - u0) / u0 ^ 5 := by unfold u0; norm_num
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hmul : 0 ≤ ((1 - u0) / u0 ^ 5) * clusterTail n u0I := mul_nonneg hc hct
      nlinarith
  have hle : (1 : ℝ) ≤ 0 :=
    le_of_tendsto_of_tendsto hstar1 hupper0 (Eventually.of_forall starCrossProb_le_scaled_tail)
  linarith

end Exploration

end SquareSite.Upper.FreshAExploration
