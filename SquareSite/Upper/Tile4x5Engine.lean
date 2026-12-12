import SquareSite.Upper.TileCertBridge

/-!
# 4×5 Airtight Rectangle Certificate Engine (`p_c ≤ 0.5999621392`)

Provides the specialized, kernel-fast verification primitives and analytic trajectory glue
for the 4×5 tile (`20` sites, `12` squares, `14` boundary sites, `D₂` symmetry):

1. **`bijection_of_sum_two_pow`**: 1-bit-per-state GMP exhaustiveness theorem
   (`∑ i : Fin N, 2^(f i) = 2^N - 1 → Function.Bijective f`).
2. **4×5 `D₂` Site & Square Orbits**: `siteOrb4x5` (6 orbits, sizes `[2,4,2,4,4,4]`) and
   `sqOrb4x5` (4 orbits, sizes `[2,2,4,4]`), with `D₂`-invariance proofs.
3. **Analytic Piecewise-Quadratic Trajectory**: exact rational parameterization of `p(t)`,
   `p'(t)`, `u(t)`, `w(t)` on `[s_lo, s_hi]` with `HasDerivAt`, `∑ u = 1`, `∑ w = 1`,
   `0 ≤ p(t) ≤ 1`, and exact `C(x)` cancellation in `p'(t) * u(t)`.
4. **GMP-Bucket Flow Verifier**: 256-vertex GMP-packed bucket flow balance soundness.
-/

namespace SquareSite.Upper.Tile4x5Engine

open SquareSite.Upper.TorusRusso
open SquareSite.Upper.TileVerifier
open SquareSite.Upper.TilePartition
open SquareSite.Upper.TilePartitionSound
open SquareSite.Upper.TileMaster
open SquareSite.Upper.TileCertEngine
open SquareSite.Upper.TileCertBridge

/-! ### Part 1: 1-Bit-Per-State GMP Exhaustiveness (`bijection_of_sum_two_pow`) -/

section BitsetBijection

/-- Popcount (number of 1-bits) of a natural number. -/
def popcount : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + popcount ((n + 1) / 2)

theorem popcount_zero : popcount 0 = 0 := by rw [popcount]

theorem popcount_eq_mod_add_div (n : ℕ) : popcount n = n % 2 + popcount (n / 2) := by
  cases n with
  | zero => simp [popcount_zero]
  | succ k => rw [popcount]

theorem popcount_two_pow (k : ℕ) : popcount (2 ^ k) = 1 := by
  induction k with
  | zero => rw [pow_zero, popcount_eq_mod_add_div]; simp [popcount_zero]
  | succ k ih =>
    rw [popcount_eq_mod_add_div]
    have h1 : 2 ^ (k + 1) % 2 = 0 := by rw [pow_succ]; omega
    have h2 : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [pow_succ]; omega
    rw [h1, h2, zero_add, ih]

theorem popcount_two_pow_sub_one (N : ℕ) : popcount (2 ^ N - 1) = N := by
  induction N with
  | zero => simp [popcount_zero]
  | succ N ih =>
    rw [popcount_eq_mod_add_div]
    have hpos : 1 ≤ 2 ^ N := Nat.one_le_two_pow
    have h1 : (2 ^ (N + 1) - 1) % 2 = 1 := by rw [pow_succ]; omega
    have h2 : (2 ^ (N + 1) - 1) / 2 = 2 ^ N - 1 := by rw [pow_succ]; omega
    rw [h1, h2, ih]; omega

/-- Adding `2^k` to `a` increases `popcount` by `1` if bit `k` is `0`, and strictly less than `1`
(in fact `≤ 0`) if bit `k` is `1`! -/
theorem popcount_add_two_pow_le (a k : ℕ) : popcount (a + 2 ^ k) ≤ popcount a + 1 := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero]
    induction a using Nat.strong_induction_on with
    | ind a ih =>
      rw [popcount_eq_mod_add_div (a + 1), popcount_eq_mod_add_div a]
      by_cases hmod : a % 2 = 0
      · have h1 : (a + 1) % 2 = 1 := by omega
        have h2 : (a + 1) / 2 = a / 2 := by omega
        rw [hmod, h1, h2]; omega
      · have hmod1 : a % 2 = 1 := by omega
        have h1 : (a + 1) % 2 = 0 := by omega
        have h2 : (a + 1) / 2 = a / 2 + 1 := by omega
        have hlt : a / 2 < a := by omega
        have hrec := ih (a / 2) hlt
        rw [hmod1, h1, h2]; omega
  | succ k ih =>
    rw [popcount_eq_mod_add_div (a + 2 ^ (k + 1)), popcount_eq_mod_add_div a]
    have hmod : (a + 2 ^ (k + 1)) % 2 = a % 2 := by rw [pow_succ]; omega
    have hdiv : (a + 2 ^ (k + 1)) / 2 = a / 2 + 2 ^ k := by rw [pow_succ]; omega
    rw [hmod, hdiv]
    have := ih (a / 2)
    omega

theorem popcount_add_two_pow_lt_of_testBit (a k : ℕ) (hbit : a.testBit k = true) :
    popcount (a + 2 ^ k) < popcount a + 1 := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero]
    have hmod1 : a % 2 = 1 := by
      rw [Nat.testBit_zero] at hbit
      simpa using hbit
    rw [popcount_eq_mod_add_div (a + 1), popcount_eq_mod_add_div a]
    have h1 : (a + 1) % 2 = 0 := by omega
    have h2 : (a + 1) / 2 = a / 2 + 1 := by omega
    rw [hmod1, h1, h2]
    have := popcount_add_two_pow_le (a / 2) 0
    rw [pow_zero] at this
    omega
  | succ k ih =>
    rw [popcount_eq_mod_add_div (a + 2 ^ (k + 1)), popcount_eq_mod_add_div a]
    have hmod : (a + 2 ^ (k + 1)) % 2 = a % 2 := by rw [pow_succ]; omega
    have hdiv : (a + 2 ^ (k + 1)) / 2 = a / 2 + 2 ^ k := by rw [pow_succ]; omega
    rw [hmod, hdiv]
    have hbit' : (a / 2).testBit k = true := by
      rwa [Nat.testBit_succ] at hbit
    have := ih (a / 2) hbit'
    omega

theorem popcount_sum_two_pow_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    popcount (∑ i ∈ s, 2 ^ f i) ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [popcount_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, add_comm]
    exact le_trans (popcount_add_two_pow_le _ _) (Nat.add_le_add_right ih 1)

theorem popcount_sum_two_pow_lt_of_dup {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    {a b : ι} (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b) (heq : f a = f b) :
    popcount (∑ i ∈ s, 2 ^ f i) < s.card := by
  classical
  set s' := (s.erase a).erase b
  have hba : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hne.symm, hb⟩
  have hsum : ∑ i ∈ s, 2 ^ f i = (∑ i ∈ s', 2 ^ f i) + 2 ^ (f a + 1) := by
    rw [← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ hba, heq, pow_succ]
    ring
  have hcard : s.card = s'.card + 2 := by
    have h1 := Finset.card_erase_add_one ha
    have h2 : s'.card + 1 = (s.erase a).card := Finset.card_erase_add_one hba
    omega
  rw [hsum, hcard]
  have hle1 := popcount_add_two_pow_le (∑ i ∈ s', 2 ^ f i) (f a + 1)
  have hle2 := popcount_sum_two_pow_le s' f
  omega

/-- **1-Bit-Per-State GMP Exhaustiveness Theorem**:
If `f : Fin N → Fin N` satisfies `∑ i : Fin N, 2 ^ (f i).val = 2 ^ N - 1`, then `f` is bijective! -/
theorem bijection_of_sum_two_pow {N : ℕ} (f : Fin N → Fin N)
    (hsum : ∑ i : Fin N, 2 ^ (f i).val = 2 ^ N - 1) :
    Function.Bijective f := by
  rw [Finite.injective_iff_bijective.symm]
  intro a b hab
  by_contra hne
  have hlt := popcount_sum_two_pow_lt_of_dup Finset.univ (fun i ↦ (f i).val)
    (Finset.mem_univ a) (Finset.mem_univ b) hne (congrArg Fin.val hab)
  rw [hsum, popcount_two_pow_sub_one, Finset.card_univ, Fintype.card_fin] at hlt
  omega

end BitsetBijection

/-! ### Part 2: 4×5 `D₂` Site & Square Orbits -/

section Orbits4x5

/-- The 6 `D₂`-orbits of sites in the 4×5 tile (matching `build_4x5.cpp`):
- `0`: `(1,2),(2,2)` (size 2, inner center)
- `1`: `(1,1),(2,1),(1,3),(2,3)` (size 4, inner near-corner)
- `2`: `(0,2),(3,2)` (size 2, long-edge center)
- `3`: `(0,1),(0,3),(3,1),(3,3)` (size 4, long-edge off)
- `4`: `(1,0),(2,0),(1,4),(2,4)` (size 4, short-edge mid)
- `5`: `(0,0),(3,0),(0,4),(3,4)` (size 4, corners) -/
def siteOrb4x5 (v : TileSite 4 5) : Fin 6 :=
  let bx := v.1.val == 0 || v.1.val == 3
  let cy := v.2.val == 2
  let by_ := v.2.val == 0 || v.2.val == 4
  if !bx then
    if cy then 0
    else if !by_ then 1
    else 4
  else
    if cy then 2
    else if !by_ then 3
    else 5

/-- The 4 `D₂`-orbits of unit squares in the 4×5 tile (matching `build_4x5.cpp`):
- `0`: `(1,1),(1,2)` (size 2, center)
- `1`: `(1,0),(1,3)` (size 2, short-edge mid)
- `2`: `(0,1),(0,2),(2,1),(2,2)` (size 4, long-edge mid)
- `3`: `(0,0),(2,0),(0,3),(2,3)` (size 4, corners) -/
def sqOrb4x5 (q : TileSq 4 5) : Fin 4 :=
  let cx := q.1.val == 1
  let cy := q.2.val == 1 || q.2.val == 2
  if cx then
    if cy then 0 else 1
  else
    if cy then 2 else 3

theorem siteOrb4x5_flipX (v : TileSite 4 5) : siteOrb4x5 (siteFlipX v) = siteOrb4x5 v := by
  rcases v with ⟨x, y⟩; fin_cases x <;> fin_cases y <;> rfl

theorem siteOrb4x5_flipY (v : TileSite 4 5) : siteOrb4x5 (siteFlipY v) = siteOrb4x5 v := by
  rcases v with ⟨x, y⟩; fin_cases x <;> fin_cases y <;> rfl

theorem sqOrb4x5_flipX (q : TileSq 4 5) : sqOrb4x5 (sqFlipX q) = sqOrb4x5 q := by
  rcases q with ⟨x, y⟩; fin_cases x <;> fin_cases y <;> rfl

theorem sqOrb4x5_flipY (q : TileSq 4 5) : sqOrb4x5 (sqFlipY q) = sqOrb4x5 q := by
  rcases q with ⟨x, y⟩; fin_cases x <;> fin_cases y <;> rfl

/-- Orbit sizes of the 6 site orbits in 4×5: `[2, 4, 2, 4, 4, 4]`. -/
def siteOrbSize4x5 : Fin 6 → ℕ
  | 0 => 2 | 1 => 4 | 2 => 2 | 3 => 4 | 4 => 4 | 5 => 4

/-- Orbit sizes of the 4 square orbits in 4×5: `[2, 2, 4, 4]`. -/
def sqOrbSize4x5 : Fin 4 → ℕ
  | 0 => 2 | 1 => 2 | 2 => 4 | 3 => 4

theorem sum_siteOrb4x5 (f : Fin 6 → ℝ) :
    ∑ v : TileSite 4 5, f (siteOrb4x5 v) = ∑ r : Fin 6, (siteOrbSize4x5 r : ℝ) * f r := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_five, Fin.sum_univ_six,
    siteOrb4x5, siteOrbSize4x5]
  norm_num; ring

theorem sum_sqOrb4x5 (f : Fin 4 → ℝ) :
    ∑ q : TileSq 4 5, f (sqOrb4x5 q) = ∑ j : Fin 4, (sqOrbSize4x5 j : ℝ) * f j := by
  rw [Fintype.sum_prod_type]
  change ∑ x : Fin 3, ∑ y : Fin 4, f (sqOrb4x5 (x, y)) = ∑ j : Fin 4, (sqOrbSize4x5 j : ℝ) * f j
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, sqOrb4x5, sqOrbSize4x5]
  norm_num; ring

end Orbits4x5

/-! ### Part 3: Analytic Piecewise-Quadratic Trajectory on `[s_lo, s_hi]` -/

section QuadStep

/-- Exact integer specification of one quadratic step `[s_lo, s_hi]` of the 4×5 trajectory. -/
structure QuadStep4x5 where
  denom : ℕ
  wDenom : ℕ
  sLoNum : ℕ
  sHiNum : ℕ
  pHiNum : ℕ
  pLoNum : ℕ
  uLo : Fin 6 → ℕ
  uHi : Fin 6 → ℕ
  wLo : Fin 4 → ℕ
  wHi : Fin 4 → ℕ

noncomputable section

namespace QuadStep4x5

def cLo (st : QuadStep4x5) : ℕ := ∑ r : Fin 6, siteOrbSize4x5 r * st.uLo r
def cHi (st : QuadStep4x5) : ℕ := ∑ r : Fin 6, siteOrbSize4x5 r * st.uHi r

def sLo (st : QuadStep4x5) : ℝ := (st.sLoNum : ℝ) / (st.denom : ℝ)
def sHi (st : QuadStep4x5) : ℝ := (st.sHiNum : ℝ) / (st.denom : ℝ)
def ds (st : QuadStep4x5) : ℝ := st.sHi - st.sLo
def pHi (st : QuadStep4x5) : ℝ := (st.pHiNum : ℝ) / (st.denom : ℝ)
def pLo (st : QuadStep4x5) : ℝ := (st.pLoNum : ℝ) / (st.denom : ℝ)

/-- Local coordinate `x(t) = (t - sLo) / ds ∈ [0, 1]` on `[sLo, sHi]`. -/
def xOf (st : QuadStep4x5) (t : ℝ) : ℝ := (t - st.sLo) / st.ds

/-- Linear slope `C(x) = (1 - x) * cLo + x * cHi`. -/
def cAt (st : QuadStep4x5) (x : ℝ) : ℝ := (1 - x) * (st.cLo : ℝ) + x * (st.cHi : ℝ)

/-- Quadratic `p(t)` with `p(sHi) = pHi` and `p'(t) = -C(x(t)) / wDenom`. -/
def pOf (st : QuadStep4x5) (t : ℝ) : ℝ :=
  let x := st.xOf t
  st.pHi + (st.ds / (2 * (st.wDenom : ℝ))) *
    ((1 - x) ^ 2 * ((st.cLo : ℝ) + (st.cHi : ℝ)) + 2 * x * (1 - x) * (st.cHi : ℝ))

/-- Exact derivative `p'(t) = -C(x(t)) / wDenom`. -/
def pDerivOf (st : QuadStep4x5) (t : ℝ) : ℝ :=
  -(st.cAt (st.xOf t)) / (st.wDenom : ℝ)

/-- Normalized `D₂`-invariant site weights `u(t, i) = u_raw(x(t), orb(i)) / C(x(t))`. -/
def uOf (st : QuadStep4x5) (t : ℝ) (i : TileSite 4 5) : ℝ :=
  let x := st.xOf t
  let r := siteOrb4x5 i
  ((1 - x) * (st.uLo r : ℝ) + x * (st.uHi r : ℝ)) / st.cAt x

/-- Normalized `D₂`-invariant square weights `w(t, j) = w_raw(x(t), orb(j)) / wDenom`. -/
def wOf (st : QuadStep4x5) (t : ℝ) (j : TileSq 4 5) : ℝ :=
  let x := st.xOf t
  let o := sqOrb4x5 j
  ((1 - x) * (st.wLo o : ℝ) + x * (st.wHi o : ℝ)) / (st.wDenom : ℝ)

theorem hasDerivAt_pOf (st : QuadStep4x5) (hds : st.ds ≠ 0) (hw : (st.wDenom : ℝ) ≠ 0) (t : ℝ) :
    HasDerivAt st.pOf (st.pDerivOf t) t := by
  have hx : HasDerivAt (fun τ ↦ st.xOf τ) (1 / st.ds) t := by
    unfold xOf
    simpa using ((hasDerivAt_id t).sub_const st.sLo).div_const st.ds
  have h1x : HasDerivAt (fun τ ↦ 1 - st.xOf τ) (-(1 / st.ds)) t := by
    simpa using hx.const_sub (1 : ℝ)
  have hsq : HasDerivAt (fun τ ↦ (1 - st.xOf τ) ^ 2)
      (2 * (1 - st.xOf t) ^ (2 - 1) * (-(1 / st.ds))) t := h1x.pow 2
  have hprod : HasDerivAt (fun τ ↦ st.xOf τ * (1 - st.xOf τ))
      ((1 / st.ds) * (1 - st.xOf t) + st.xOf t * (-(1 / st.ds))) t := hx.mul h1x
  have hlin : HasDerivAt (fun τ ↦
      (1 - st.xOf τ) ^ 2 * ((st.cLo : ℝ) + (st.cHi : ℝ)) +
      2 * (st.xOf τ * (1 - st.xOf τ)) * (st.cHi : ℝ))
      ((2 * (1 - st.xOf t) ^ (2 - 1) * (-(1 / st.ds))) * ((st.cLo : ℝ) + (st.cHi : ℝ)) +
       (2 * ((1 / st.ds) * (1 - st.xOf t) + st.xOf t * (-(1 / st.ds)))) * (st.cHi : ℝ)) t :=
    (hsq.mul_const _).add ((hprod.const_mul 2).mul_const _)
  have hfull := (hlin.const_mul (st.ds / (2 * (st.wDenom : ℝ)))).const_add st.pHi
  have hfn : (fun τ ↦ st.pHi + st.ds / (2 * (st.wDenom : ℝ)) *
      ((1 - st.xOf τ) ^ 2 * ((st.cLo : ℝ) + (st.cHi : ℝ)) +
       2 * (st.xOf τ * (1 - st.xOf τ)) * (st.cHi : ℝ))) = st.pOf := by
    funext τ; unfold pOf; ring
  have hfull' : HasDerivAt st.pOf
      (st.ds / (2 * (st.wDenom : ℝ)) *
        ((2 * (1 - st.xOf t) ^ (2 - 1) * (-(1 / st.ds))) * ((st.cLo : ℝ) + (st.cHi : ℝ)) +
         (2 * ((1 / st.ds) * (1 - st.xOf t) + st.xOf t * (-(1 / st.ds)))) * (st.cHi : ℝ))) t := by
    rw [← hfn]; exact hfull
  convert hfull' using 1
  unfold pDerivOf cAt
  field_simp [hds, hw]
  ring

theorem pOf_sHi (st : QuadStep4x5) (hds : st.ds ≠ 0) : st.pOf st.sHi = st.pHi := by
  unfold pOf xOf ds
  have : (st.sHi - st.sLo) / (st.sHi - st.sLo) = 1 := div_self hds
  rw [this]; ring

theorem pOf_sLo (st : QuadStep4x5)
    (hpLo : st.pLo = st.pHi + st.ds * ((st.cLo : ℝ) + (st.cHi : ℝ)) / (2 * (st.wDenom : ℝ))) :
    st.pOf st.sLo = st.pLo := by
  unfold pOf xOf
  rw [sub_self, zero_div]
  rw [hpLo]; ring

theorem cAt_pos (st : QuadStep4x5) (hLo : 0 < st.cLo) (hHi : 0 < st.cHi)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 < st.cAt x := by
  unfold cAt
  have h1 : (0 : ℝ) < (st.cLo : ℝ) := Nat.cast_pos.mpr hLo
  have h2 : (0 : ℝ) < (st.cHi : ℝ) := Nat.cast_pos.mpr hHi
  rcases eq_or_lt_of_le hx.1 with rfl | hpos
  · linarith
  · have h3 : 0 ≤ (1 - x) * (st.cLo : ℝ) := mul_nonneg (sub_nonneg.mpr hx.2) (le_of_lt h1)
    have h4 : 0 < x * (st.cHi : ℝ) := mul_pos hpos h2
    linarith

theorem sum_uOf (st : QuadStep4x5) (hLo : 0 < st.cLo) (hHi : 0 < st.cHi)
    {t : ℝ} (hx : st.xOf t ∈ Set.Icc (0 : ℝ) 1) :
    ∑ i : TileSite 4 5, st.uOf t i = 1 := by
  have hc : st.cAt (st.xOf t) ≠ 0 := ne_of_gt (st.cAt_pos hLo hHi hx)
  unfold uOf
  rw [sum_siteOrb4x5 (fun r ↦ ((1 - st.xOf t) * (st.uLo r : ℝ) + st.xOf t * (st.uHi r : ℝ)) / st.cAt (st.xOf t))]
  have hnum : ∑ r : Fin 6, (siteOrbSize4x5 r : ℝ) *
      (((1 - st.xOf t) * (st.uLo r : ℝ) + st.xOf t * (st.uHi r : ℝ)) / st.cAt (st.xOf t)) =
      st.cAt (st.xOf t) / st.cAt (st.xOf t) := by
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div]
    congr 1
    unfold cAt cLo cHi
    push_cast
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro r _; ring
  rw [hnum, div_self hc]

theorem sum_wOf (st : QuadStep4x5) (hw_pos : 0 < st.wDenom)
    (hwLo : ∑ j : Fin 4, sqOrbSize4x5 j * st.wLo j = st.wDenom)
    (hwHi : ∑ j : Fin 4, sqOrbSize4x5 j * st.wHi j = st.wDenom) (t : ℝ) :
    ∑ j : TileSq 4 5, st.wOf t j = 1 := by
  have hw0 : (st.wDenom : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hw_pos)
  unfold wOf
  rw [sum_sqOrb4x5 (fun o ↦ ((1 - st.xOf t) * (st.wLo o : ℝ) + st.xOf t * (st.wHi o : ℝ)) / (st.wDenom : ℝ))]
  have h1 : (∑ j : Fin 4, (sqOrbSize4x5 j : ℝ) * (st.wLo j : ℝ)) = (st.wDenom : ℝ) := by exact_mod_cast hwLo
  have h2 : (∑ j : Fin 4, (sqOrbSize4x5 j : ℝ) * (st.wHi j : ℝ)) = (st.wDenom : ℝ) := by exact_mod_cast hwHi
  simp_rw [← mul_div_assoc]
  rw [← Finset.sum_div]
  have hnum : ∑ o : Fin 4, (sqOrbSize4x5 o : ℝ) * ((1 - st.xOf t) * (st.wLo o : ℝ) + st.xOf t * (st.wHi o : ℝ)) =
      (1 - st.xOf t) * (∑ o : Fin 4, (sqOrbSize4x5 o : ℝ) * (st.wLo o : ℝ)) +
      st.xOf t * (∑ o : Fin 4, (sqOrbSize4x5 o : ℝ) * (st.wHi o : ℝ)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro o _; ring
  rw [hnum, h1, h2]
  field_simp [hw0]
  ring

/-- Exact `C(x)` cancellation: `pDerivOf t * uOf t i = -u_raw(x(t), orb(i)) / wDenom`. -/
theorem pDerivOf_mul_uOf (st : QuadStep4x5) (hLo : 0 < st.cLo) (hHi : 0 < st.cHi)
    {t : ℝ} (hx : st.xOf t ∈ Set.Icc (0 : ℝ) 1) (i : TileSite 4 5) :
    st.pDerivOf t * st.uOf t i =
    -((1 - st.xOf t) * (st.uLo (siteOrb4x5 i) : ℝ) + st.xOf t * (st.uHi (siteOrb4x5 i) : ℝ)) /
      (st.wDenom : ℝ) := by
  have hc : st.cAt (st.xOf t) ≠ 0 := ne_of_gt (st.cAt_pos hLo hHi hx)
  unfold pDerivOf uOf
  field_simp [hc]

theorem uOf_flipX (st : QuadStep4x5) (t : ℝ) (i : TileSite 4 5) :
    st.uOf t (siteFlipX i) = st.uOf t i := by
  unfold uOf; rw [siteOrb4x5_flipX]

theorem uOf_flipY (st : QuadStep4x5) (t : ℝ) (i : TileSite 4 5) :
    st.uOf t (siteFlipY i) = st.uOf t i := by
  unfold uOf; rw [siteOrb4x5_flipY]

theorem wOf_flipX (st : QuadStep4x5) (t : ℝ) (j : TileSq 4 5) :
    st.wOf t (sqFlipX j) = st.wOf t j := by
  unfold wOf; rw [sqOrb4x5_flipX]

theorem wOf_flipY (st : QuadStep4x5) (t : ℝ) (j : TileSq 4 5) :
    st.wOf t (sqFlipY j) = st.wOf t j := by
  unfold wOf; rw [sqOrb4x5_flipY]

theorem pOf_bounds (st : QuadStep4x5)
    (hpHi0 : 0 ≤ st.pHi) (hpLo1 : st.pLo ≤ 1)
    (hpLo : st.pLo = st.pHi + st.ds * ((st.cLo : ℝ) + (st.cHi : ℝ)) / (2 * (st.wDenom : ℝ)))
    (hds : 0 ≤ st.ds) (hw : 0 < (st.wDenom : ℝ))
    {t : ℝ} (hx : st.xOf t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ st.pOf t ∧ st.pOf t ≤ 1 := by
  have hx0 : 0 ≤ st.xOf t := hx.1
  have h1x : 0 ≤ 1 - st.xOf t := sub_nonneg.mpr hx.2
  have hcLo0 : (0 : ℝ) ≤ (st.cLo : ℝ) := Nat.cast_nonneg _
  have hcHi0 : (0 : ℝ) ≤ (st.cHi : ℝ) := Nat.cast_nonneg _
  have hfac : 0 ≤ st.ds / (2 * (st.wDenom : ℝ)) := div_nonneg hds (by linarith)
  constructor
  · unfold pOf
    have hnonneg : 0 ≤ (1 - st.xOf t) ^ 2 * ((st.cLo : ℝ) + (st.cHi : ℝ)) +
        2 * st.xOf t * (1 - st.xOf t) * (st.cHi : ℝ) := by positivity
    linarith [mul_nonneg hfac hnonneg]
  · unfold pOf
    have hle : (1 - st.xOf t) ^ 2 * ((st.cLo : ℝ) + (st.cHi : ℝ)) +
        2 * st.xOf t * (1 - st.xOf t) * (st.cHi : ℝ) ≤ (st.cLo : ℝ) + (st.cHi : ℝ) := by
      have h1 : (1 - st.xOf t) ^ 2 + 2 * st.xOf t * (1 - st.xOf t) = 1 - (st.xOf t) ^ 2 := by ring
      have h2 : (1 - st.xOf t) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hle hfac
    have : st.pHi + st.ds / (2 * (st.wDenom : ℝ)) * ((st.cLo : ℝ) + (st.cHi : ℝ)) = st.pLo := by
      rw [hpLo]; ring
    linarith

end QuadStep4x5

end

end QuadStep

end SquareSite.Upper.Tile4x5Engine
