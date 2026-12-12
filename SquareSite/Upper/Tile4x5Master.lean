import SquareSite.Upper.Tile4x5Witness
import SquareSite.Upper.Tile4x5Basis

/-!
# 4×5 Master Certificate Verifier & Soundness Theorem (`p_c ≤ 0.5999621392`)

Connects all verified 4×5 components into a single end-to-end kernel-checked theorem:
1. **Exact Step Weight Reduction** (`local_tile_eq_canon_sum_wordEval`): converts the
   4×5 local tile derivative sum for a `QuadStep4x5` into the canonical `wordEval4x5` sum.
2. **Tree-B & Run-List Bridge** (`sumBTree_tB_eq_allRuns`): combines the 693 active leaves
   and 331 `padLeaf4x5` leaves of `tB` into a single flat list of packed runs.
3. **96-Bit Packed Lane Arithmetic & Basis Table Verifier** (`checkStepBasisHalf4x5`):
   verifies lower/upper rounded basis tables against exact degree-52 `tpLoPoly`/`tpHiPoly`/
   `tsLoPoly`/`tsHiPoly` polynomials.
4. **Histogram-to-Bucket-Flow Accumulator** (`checkStepHistHalf4x5`): accumulates all runs
   per orbit in 96-bit GMP lanes and verifies `Δ[oid, m] ≤ (dPlus - dMinus) * Qs[m]` in
   3 GMP operations per orbit.
5. **Active Poset Edge Verifier** (`checkFlowEdges4x5`) & **Master Theorem**
   (`critical_le_of_4x5_cert`): composes 10 verified steps via `critical_le_of_piecewise_tile`.
-/

namespace SquareSite.Upper.Tile4x5Master

open SquareSite.Upper.TorusRusso
open SquareSite.Upper.TileVerifier
open SquareSite.Upper.TilePartition
open SquareSite.Upper.TilePartitionSound
open SquareSite.Upper.TileMaster
open SquareSite.Upper.TileCertEngine
open SquareSite.Upper.TileCertBridge
open SquareSite.Upper.Tile4x5Engine
open SquareSite.Upper.Tile4x5Flow
open SquareSite.Upper.Tile4x5Basis
open SquareSite.Upper.Tile4x5Benes
open SquareSite.Upper.Tile4x5Geom
open SquareSite.Upper.Tile4x5Canon
open SquareSite.Upper.Tile4x5Witness

/-! ### Part 1: Exact Step Weight Reduction to `wordEval4x5` -/

/-- Exact degree-52 site-orbit-independent (`Φm`) weight for `QuadStep4x5` at `x ∈ [0, 1]`. -/
def stepΦm (st : QuadStep4x5) (x : ℝ) (n1 at_ dt : ℕ) : ℝ :=
  if n1 ≤ 19 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
    (st.cLo : ℝ) * evalHomog (tpLoPoly st n1 at_ dt) x +
    (st.cHi : ℝ) * evalHomog (tpHiPoly st n1 at_ dt) x
  else 0

/-- Exact degree-52 site-orbit (`Φc r`) weight for `QuadStep4x5` at `x ∈ [0, 1]` (nonpositive). -/
def stepΦc (st : QuadStep4x5) (x : ℝ) (n1 at_ dt : ℕ) (r : Fin 6) : ℝ :=
  -(if 1 ≤ n1 ∧ n1 ≤ 20 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
      (st.uLo r : ℝ) * evalHomog (tpLoPoly st (n1 - 1) at_ dt) x +
      (st.uHi r : ℝ) * evalHomog (tpHiPoly st (n1 - 1) at_ dt) x
    else 0) -
  (if n1 ≤ 19 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
      (st.uLo r : ℝ) * evalHomog (tpLoPoly st n1 at_ dt) x +
      (st.uHi r : ℝ) * evalHomog (tpHiPoly st n1 at_ dt) x
    else 0)

/-- Exact degree-52 active-square-orbit (`Φa j`) weight for `QuadStep4x5` at `x ∈ [0, 1]` (nonpositive). -/
def stepΦa (st : QuadStep4x5) (x : ℝ) (n1 at_ dt : ℕ) (j : Fin 4) : ℝ :=
  -(if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ dt < at_ then
      (st.wLo j : ℝ) * evalHomog (tsLoPoly st n1 at_ dt) x +
      (st.wHi j : ℝ) * evalHomog (tsHiPoly st n1 at_ dt) x
    else 0)

/-- Exact degree-52 open-square-orbit (`Φd j`) weight for `QuadStep4x5` at `x ∈ [0, 1]` (nonnegative). -/
def stepΦd (st : QuadStep4x5) (x : ℝ) (n1 at_ dt : ℕ) (j : Fin 4) : ℝ :=
  (if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ 1 ≤ dt ∧ dt ≤ at_ then
      (st.wLo j : ℝ) * evalHomog (tsLoPoly st n1 at_ (dt - 1)) x +
      (st.wHi j : ℝ) * evalHomog (tsHiPoly st n1 at_ (dt - 1)) x
    else 0) +
  (if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ dt < at_ then
      (st.wLo j : ℝ) * evalHomog (tsLoPoly st n1 at_ dt) x +
      (st.wHi j : ℝ) * evalHomog (tsHiPoly st n1 at_ dt) x
    else 0)


/-! ### Helper Bit/Power Lemmas -/

private theorem testBit_add_mul_two_pow_of_lt {a b n k : ℕ} (ha : a < 2 ^ n) :
    (a + b * 2 ^ n).testBit k = if k < n then a.testBit k else b.testBit (k - n) := by
  by_cases hk : k < n
  · rw [if_pos hk, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hk)]
    rw [hpow, mul_left_comm, Nat.add_mul_div_left _ _ (by positivity)]
    have hdvd : 2 ∣ b * 2 ^ (n - k) := by
      have h1 : 1 ≤ n - k := by omega
      have : 2 ^ (n - k) = 2 * 2 ^ (n - k - 1) := by rw [← pow_succ', Nat.sub_add_cancel h1]
      rw [this]; exact ⟨b * 2 ^ (n - k - 1), by ring⟩
    rcases hdvd with ⟨c, hc⟩
    rw [hc]; simp [Nat.add_mul_mod_self_left]
  · rw [if_neg hk, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hge : n ≤ k := Nat.le_of_not_lt hk
    have hpow : 2 ^ k = 2 ^ n * 2 ^ (k - n) := by rw [← pow_add, Nat.add_sub_cancel' hge]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt ha, zero_add]

private theorem testBit_add_two_pow_of_lt {a n k : ℕ} (ha : a < 2 ^ n) :
    (a + 2 ^ n).testBit k = if k < n then a.testBit k else (1 : ℕ).testBit (k - n) := by
  simpa using testBit_add_mul_two_pow_of_lt (b := 1) ha

private theorem mod_pow_add (x a b : ℕ) :
    x % 2 ^ (a + b) = x % 2 ^ a + ((x / 2 ^ a) % 2 ^ b) * 2 ^ a := by
  rw [pow_add, Nat.mod_mul]; ring

private theorem add_div_of_mod_lt {a b c : ℕ} (hc : 0 < c) (h : a % c + b % c < c) :
    (a + b) / c = a / c + b / c := by
  have ha := (Nat.div_add_mod a c).symm
  have hb := (Nat.div_add_mod b c).symm
  have hab : a + b = c * (a / c + b / c) + (a % c + b % c) := by linarith
  rw [hab, Nat.mul_add_div hc, Nat.div_eq_of_lt h, add_zero]

private theorem sum_pow_bool_lt (f : ℕ → Bool) (n : ℕ) :
    (∑ i ∈ Finset.range n, if f i then 2 ^ i else 0) < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    split_ifs <;> omega

private theorem testBit_sum_pow_bool (f : ℕ → Bool) (n k : ℕ) (hk : k < n) :
    (∑ i ∈ Finset.range n, if f i then 2 ^ i else 0).testBit k = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hlt := sum_pow_bool_lt f n
    by_cases hkn : k < n
    · split_ifs with hf
      · rw [testBit_add_two_pow_of_lt hlt, if_pos hkn, ih hkn]
      · rw [add_zero, ih hkn]
    · have hkeq : k = n := by omega
      subst hkeq
      split_ifs with hf
      · rw [testBit_add_two_pow_of_lt hlt, if_neg (lt_irrefl _), Nat.sub_self, Nat.testBit_zero]
        exact hf.symm
      · rw [add_zero, Nat.testBit_lt_two_pow hlt]
        exact (Bool.eq_false_iff.mpr hf).symm

private theorem sum_pow_testBit_eq_mod (x n : ℕ) :
    (∑ i ∈ Finset.range n, if x.testBit i then 2 ^ i else 0) = x % 2 ^ n := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_mod_two_pow]
  by_cases hk : k < n
  · rw [testBit_sum_pow_bool _ n k hk]; simp [hk]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (sum_pow_bool_lt _ n) (Nat.pow_le_pow_right (by omega) (by omega)))]
    simp [hk]

private theorem sum_site_pow_eq (f : TileSite 4 5 → Bool) :
    (∑ v : TileSite 4 5, if f v then 2 ^ siteIdx v else 0) =
    ∑ i ∈ Finset.range 20, if f (⟨i % 4, Nat.mod_lt _ (by decide)⟩, ⟨(i % 20) / 4, by omega⟩) then 2 ^ i else 0 := by
  refine Finset.sum_bij (fun v _ => siteIdx v)
    (fun v _ => Finset.mem_range.mpr (by unfold siteIdx; have := v.1.isLt; have := v.2.isLt; omega))
    (fun v₁ _ v₂ _ h => by unfold siteIdx at h; have := v₁.1.isLt; have := v₂.1.isLt; ext <;> omega)
    (fun i hi => by
      rw [Finset.mem_range] at hi
      exact ⟨(⟨i % 4, Nat.mod_lt _ (by decide)⟩, ⟨(i % 20) / 4, by omega⟩), Finset.mem_univ _, by unfold siteIdx; simp [Nat.mod_eq_of_lt hi]; omega⟩)
    (fun v _ => by
      have hv : (⟨siteIdx v % 4, Nat.mod_lt _ (by decide)⟩, ⟨(siteIdx v % 20) / 4, by omega⟩) = v := by
        have hlt : siteIdx v < 20 := by unfold siteIdx; have := v.1.isLt; have := v.2.isLt; omega
        ext <;> simp [Nat.mod_eq_of_lt hlt, siteIdx] <;> (have := v.1.isLt; have := v.2.isLt; omega)
      rw [hv])

private theorem sum_sq_pow_eq (f : TileSq 4 5 → Bool) :
    (∑ q : TileSq 4 5, if f q then 2 ^ sqIdx q else 0) =
    ∑ i ∈ Finset.range 12, if f (⟨i % 3, Nat.mod_lt _ (by decide)⟩, ⟨(i % 12) / 3, by omega⟩) then 2 ^ i else 0 := by
  refine Finset.sum_bij (fun q _ => sqIdx q)
    (fun q _ => Finset.mem_range.mpr (by unfold sqIdx; have := q.1.isLt; have := q.2.isLt; omega))
    (fun q₁ _ q₂ _ h => by unfold sqIdx at h; have := q₁.1.isLt; have := q₂.1.isLt; ext <;> omega)
    (fun i hi => by
      rw [Finset.mem_range] at hi
      exact ⟨(⟨i % 3, Nat.mod_lt _ (by decide)⟩, ⟨(i % 12) / 3, by omega⟩), Finset.mem_univ _, by unfold sqIdx; simp [Nat.mod_eq_of_lt hi]; omega⟩)
    (fun q _ => by
      have hq : (⟨sqIdx q % 3, Nat.mod_lt _ (by decide)⟩, ⟨(sqIdx q % 12) / 3, by omega⟩) = q := by
        have hlt : sqIdx q < 12 := by unfold sqIdx; have := q.1.isLt; have := q.2.isLt; omega
        ext <;> simp [Nat.mod_eq_of_lt hlt, sqIdx] <;> (have := q.1.isLt; have := q.2.isLt; omega)
      rw [hq])

/-- Bijection between `TileSite 4 5 → Bool` and `Fin (2 ^ 20)` via `siteOfMask 4 5`. -/
private def siteMaskEquiv4x5 : Fin (2 ^ 20) ≃ (TileSite 4 5 → Bool) where
  toFun sm := siteOfMask 4 5 sm.val
  invFun s := ⟨∑ v : TileSite 4 5, if s v then 2 ^ siteIdx v else 0, by
    rw [sum_site_pow_eq]; exact sum_pow_bool_lt _ 20⟩
  left_inv sm := by
    ext; dsimp only
    rw [sum_site_pow_eq]
    have hcongr : (∑ i ∈ Finset.range 20,
        if siteOfMask 4 5 sm.val (⟨i % 4, Nat.mod_lt _ (by decide)⟩, ⟨(i % 20) / 4, by omega⟩) then 2 ^ i else 0) =
        ∑ i ∈ Finset.range 20, if sm.val.testBit i then 2 ^ i else 0 := by
      apply Finset.sum_congr rfl; intro i hi
      rw [Finset.mem_range] at hi
      have hidx : siteIdx (Lx := 4) (Ly := 5) (⟨i % 4, Nat.mod_lt _ (by decide)⟩, ⟨(i % 20) / 4, by omega⟩) = i := by
        unfold siteIdx; simp [Nat.mod_eq_of_lt hi]; omega
      simp [siteOfMask, hidx]
    rw [hcongr, sum_pow_testBit_eq_mod, Nat.mod_eq_of_lt sm.isLt]
  right_inv s := by
    funext v; dsimp only; unfold siteOfMask
    rw [sum_site_pow_eq]
    have hvlt : siteIdx v < 20 := by unfold siteIdx; have := v.1.isLt; have := v.2.isLt; omega
    rw [testBit_sum_pow_bool _ 20 (siteIdx v) hvlt]
    have hv : (⟨siteIdx v % 4, Nat.mod_lt _ (by decide)⟩, ⟨(siteIdx v % 20) / 4, by omega⟩) = v := by
      ext <;> simp [Nat.mod_eq_of_lt hvlt, siteIdx] <;> (have := v.1.isLt; have := v.2.isLt; omega)
    rw [hv]

/-- Sum over active-square assignments equals sum over submasks `am ⊆ activeMask4x5 sm`. -/
private theorem sum_activeSq_eq_submasks (sm : ℕ)
    (F : ({q : TileSq 4 5 // isActiveSq (siteOfMask 4 5 sm) q = true} → Bool) → ℝ) :
    (∑ a : {q : TileSq 4 5 // isActiveSq (siteOfMask 4 5 sm) q = true} → Bool, F a) =
    ∑ am : Fin (2 ^ 12),
      if (am.val &&& activeMask4x5 sm) = am.val then
        F (fun q => am.val.testBit (sqIdx q.val))
      else 0 := by
  rw [← Finset.sum_filter]
  let enc (a : {q : TileSq 4 5 // isActiveSq (siteOfMask 4 5 sm) q = true} → Bool) : TileSq 4 5 → Bool :=
    fun q => if hq : isActiveSq (siteOfMask 4 5 sm) q = true then a ⟨q, hq⟩ else false
  have henc_bit : ∀ a (q : TileSq 4 5),
      (∑ q' : TileSq 4 5, if enc a q' then 2 ^ sqIdx q' else 0).testBit (sqIdx q) = enc a q := by
    intro a q
    rw [sum_sq_pow_eq, testBit_sum_pow_bool _ 12 (sqIdx q) (by unfold sqIdx; have := q.1.isLt; have := q.2.isLt; omega)]
    have hq : (⟨sqIdx q % 3, Nat.mod_lt _ (by decide)⟩, ⟨(sqIdx q % 12) / 3, by omega⟩) = q := by
      have hlt : sqIdx q < 12 := by unfold sqIdx; have := q.1.isLt; have := q.2.isLt; omega
      ext <;> simp [Nat.mod_eq_of_lt hlt, sqIdx] <;> (have := q.1.isLt; have := q.2.isLt; omega)
    rw [hq]
  refine Finset.sum_bij
    (fun a _ => ⟨∑ q : TileSq 4 5, if enc a q then 2 ^ sqIdx q else 0, by rw [sum_sq_pow_eq]; exact sum_pow_bool_lt _ 12⟩)
    ?_ ?_ ?_ ?_
  · intro a _
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and]
    by_cases hk : k < 12
    · let q : TileSq 4 5 := (⟨k % 3, Nat.mod_lt _ (by decide)⟩, ⟨k / 3, by omega⟩)
      have hqidx : sqIdx q = k := by unfold sqIdx q; simp; omega
      rw [← hqidx, henc_bit a q, testBit_activeMask4x5]
      dsimp only [enc]
      split_ifs with hq <;> simp [hq]
    · have hlt : (∑ q : TileSq 4 5, if enc a q then 2 ^ sqIdx q else 0) < 2 ^ 12 := by
        rw [sum_sq_pow_eq]; exact sum_pow_bool_lt _ 12
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))]
      simp
  · intro a₁ _ a₂ _ h
    funext ⟨q, hq⟩
    have h1 := congrArg (fun z : Fin (2 ^ 12) => z.val.testBit (sqIdx q)) h
    dsimp only at h1
    rw [henc_bit a₁ q, henc_bit a₂ q] at h1
    simpa [enc, hq] using h1
  · intro am ham
    rw [Finset.mem_filter] at ham
    refine ⟨fun q => am.val.testBit (sqIdx q.val), Finset.mem_univ _, ?_⟩
    ext; dsimp only
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 12
    · let q : TileSq 4 5 := (⟨k % 3, Nat.mod_lt _ (by decide)⟩, ⟨k / 3, by omega⟩)
      have hqidx : sqIdx q = k := by unfold sqIdx q; simp; omega
      rw [← hqidx, henc_bit (fun q => am.val.testBit (sqIdx q.val)) q]
      dsimp only [enc]
      have hsub := congrArg (fun z => z.testBit k) ham.2
      rw [Nat.testBit_and, ← hqidx, testBit_activeMask4x5] at hsub
      split_ifs with hq
      · rfl
      · have hqF : isActiveSq (siteOfMask 4 5 sm) q = false := by cases h : isActiveSq (siteOfMask 4 5 sm) q <;> simp_all
        simp [hqF] at hsub; exact hsub.symm
    · have hlt : (∑ q : TileSq 4 5, if enc (fun q => am.val.testBit (sqIdx q.val)) q then 2 ^ sqIdx q else 0) < 2 ^ 12 := by
        rw [sum_sq_pow_eq]; exact sum_pow_bool_lt _ 12
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le am.isLt (Nat.pow_le_pow_right (by omega) (by omega)))]
  · intro a _
    congr 1; funext ⟨q, hq⟩
    rw [henc_bit a q]; simp [enc, hq]

set_option maxHeartbeats 800000 in
/-- **Per-state exact weight identity**: for any `sm < 2^20`, `am < 2^12` with `am ⊆ activeMask4x5 sm`,
the scaled local tile derivative weight equals the linear combination of `stepΦm/c/a/d`. -/
theorem step_state_weight_eq
    (st : QuadStep4x5) (hstd : IsStdGrid st)
    (hcLo : 0 < st.cLo) (hcHi : 0 < st.cHi) (hwPos : 0 < st.wDenom)
    {t : ℝ} (ht : t ∈ Set.Icc st.sLo st.sHi)
    (sm : ℕ) (am : ℕ) (hsub : (am &&& activeMask4x5 sm) = am) :
    let s := siteOfMask 4 5 sm
    let a : {q : TileSq 4 5 // isActiveSq s q = true} → Bool := fun q => am.testBit (sqIdx q.val)
    let x := st.xOf t
    let n1  := ∑ v : TileSite 4 5, if s v then (1 : ℕ) else 0
    let at_ := ∑ q : TileSq 4 5, if isActiveSq s q then (1 : ℕ) else 0
    let dt  := ∑ q : TileSq 4 5, if am.testBit (sqIdx q) then (1 : ℕ) else 0
    (st.wDenom : ℝ) * polyScaleConst *
      (st.pDerivOf t * (∑ i : TileSite 4 5, st.uOf t i * activeDWeightSite (st.pOf t) t i s a) +
       (1 : ℝ) * (∑ j : TileSq 4 5, st.wOf t j * activeDWeightSq (st.pOf t) t j s a)) =
    stepΦm st x n1 at_ dt +
      ∑ r : Fin 6, ((∑ v : TileSite 4 5, if siteOrb4x5 v = r ∧ s v then (1 : ℕ) else 0) : ℝ) * stepΦc st x n1 at_ dt r +
      ∑ j : Fin 4, ((∑ q : TileSq 4 5, if sqOrb4x5 q = j ∧ isActiveSq s q then (1 : ℕ) else 0) : ℝ) * stepΦa st x n1 at_ dt j +
      ∑ j : Fin 4, ((∑ q : TileSq 4 5, if sqOrb4x5 q = j ∧ am.testBit (sqIdx q) then (1 : ℕ) else 0) : ℝ) * stepΦd st x n1 at_ dt j := by
  intro s a x n1 at_ dt
  have hds : st.ds = 1 / 20 := by
    unfold QuadStep4x5.ds QuadStep4x5.sHi QuadStep4x5.sLo
    rw [hstd.1, hstd.2.2.2.1]; push_cast; ring
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := by
    unfold x QuadStep4x5.xOf
    have hds_pos : (0 : ℝ) < st.ds := by rw [hds]; norm_num
    constructor
    · exact div_nonneg (sub_nonneg.mpr ht.1) (le_of_lt hds_pos)
    · rw [div_le_one hds_pos]; unfold QuadStep4x5.ds; linarith [ht.2]
  have hw0 : (st.wDenom : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hwPos)
  -- Relate filter cardinalities to `n1`, `at_`, `dt`
  have hn1_card : (Finset.univ.filter (fun u : TileSite 4 5 => s u = true)).card = n1 := by
    rw [Finset.card_filter]
  have hn1_le : n1 ≤ 20 := by
    rw [← hn1_card]
    calc (Finset.univ.filter (fun u : TileSite 4 5 => s u = true)).card
        ≤ (Finset.univ : Finset (TileSite 4 5)).card := Finset.card_filter_le _ _
      _ = 20 := by decide
  have hn0_card : (Finset.univ.filter (fun u : TileSite 4 5 => s u = false)).card = 20 - n1 := by
    have hcomp : (Finset.univ.filter (fun u : TileSite 4 5 => s u = true)).card +
        (Finset.univ.filter (fun u : TileSite 4 5 => s u = false)).card =
        (Finset.univ : Finset (TileSite 4 5)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext u; simp
      · rw [Finset.disjoint_filter]; intro u _ h1 h2; rw [h1] at h2; cases h2
    have h20 : (Finset.univ : Finset (TileSite 4 5)).card = 20 := by decide
    omega
  have hat_card : (Finset.univ : Finset {q : TileSq 4 5 // isActiveSq s q = true}).card = at_ := by
    change Fintype.card _ = at_; rw [Fintype.card_subtype, Finset.card_filter]
  have hat_le : at_ ≤ 12 := by
    have h1 : at_ = (Finset.univ.filter (fun q : TileSq 4 5 => isActiveSq s q = true)).card := by rw [Finset.card_filter]
    rw [h1]
    calc _ ≤ (Finset.univ : Finset (TileSq 4 5)).card := Finset.card_filter_le _ _
      _ = 12 := by decide
  have ham_imp_act : ∀ q : TileSq 4 5, am.testBit (sqIdx q) = true → isActiveSq s q = true := by
    intro q hq
    have hbit := congrArg (fun z => z.testBit (sqIdx q)) hsub
    rw [Nat.testBit_and, hq, Bool.true_and, testBit_activeMask4x5] at hbit
    exact hbit
  have hdt_card : (Finset.univ.filter (fun q : {q : TileSq 4 5 // isActiveSq s q = true} => a q = true)).card = dt := by
    rw [Finset.card_filter]
    dsimp only [dt]
    rw [← Finset.sum_filter]
    symm; rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun q hq => ⟨q, ham_imp_act q (Finset.mem_filter.mp hq).2⟩)
      (fun q hq => by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩)
      (fun q₁ _ q₂ _ h => by injection h)
      (fun ⟨q, hqa⟩ hq => ⟨q, by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, rfl⟩)
      (fun _ _ => rfl)
  have hdt_le : dt ≤ at_ := by
    rw [← hdt_card, ← hat_card]; exact Finset.card_filter_le _ _
  have ha0_card : (Finset.univ.filter (fun q : {q : TileSq 4 5 // isActiveSq s q = true} => a q = false)).card = at_ - dt := by
    have hcomp : (Finset.univ.filter (fun q : {q : TileSq 4 5 // isActiveSq s q = true} => a q = true)).card +
        (Finset.univ.filter (fun q : {q : TileSq 4 5 // isActiveSq s q = true} => a q = false)).card =
        (Finset.univ : Finset {q : TileSq 4 5 // isActiveSq s q = true}).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext q; simp
      · rw [Finset.disjoint_filter]; intro q _ h1 h2; rw [h1] at h2; cases h2
    omega
  -- Split LHS into site sum + square sum
  rw [mul_add]
  have hSite : (st.wDenom : ℝ) * polyScaleConst *
      (st.pDerivOf t * ∑ i : TileSite 4 5, st.uOf t i * activeDWeightSite (st.pOf t) t i s a) =
      stepΦm st x n1 at_ dt +
      ∑ r : Fin 6, ((∑ v : TileSite 4 5, if siteOrb4x5 v = r ∧ s v then (1 : ℕ) else 0) : ℝ) * stepΦc st x n1 at_ dt r := by
    rw [Finset.mul_sum, Finset.mul_sum]
    have hterm : ∀ i : TileSite 4 5,
        (st.wDenom : ℝ) * polyScaleConst * (st.pDerivOf t * (st.uOf t i * activeDWeightSite (st.pOf t) t i s a)) =
        if s i = true then
          -((st.uLo (siteOrb4x5 i) : ℝ) * evalHomog (tpLoPoly st (n1 - 1) at_ dt) x +
            (st.uHi (siteOrb4x5 i) : ℝ) * evalHomog (tpHiPoly st (n1 - 1) at_ dt) x)
        else
          (st.uLo (siteOrb4x5 i) : ℝ) * evalHomog (tpLoPoly st n1 at_ dt) x +
          (st.uHi (siteOrb4x5 i) : ℝ) * evalHomog (tpHiPoly st n1 at_ dt) x := by
      intro i
      have hpu := st.pDerivOf_mul_uOf hcLo hcHi hx i
      have h1 : (st.wDenom : ℝ) * polyScaleConst * (st.pDerivOf t * (st.uOf t i * activeDWeightSite (st.pOf t) t i s a)) =
          -((1 - x) * (st.uLo (siteOrb4x5 i) : ℝ) + x * (st.uHi (siteOrb4x5 i) : ℝ)) *
            (polyScaleConst * activeDWeightSite (st.pOf t) t i s a) := by
        have hstep : st.pDerivOf t * (st.uOf t i * activeDWeightSite (st.pOf t) t i s a) =
            (st.pDerivOf t * st.uOf t i) * activeDWeightSite (st.pOf t) t i s a := by ring
        rw [hstep, hpu]; field_simp [hw0]; ring
      rw [h1, activeDWeightSite_eq_pow]
      dsimp only; rw [hn1_card, hn0_card, hdt_card, ha0_card]
      by_cases hsi : s i = true
      · rw [if_pos hsi, if_pos hsi]
        have hn1_pos : 1 ≤ n1 := by
          rw [← hn1_card]; exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsi⟩⟩
        have heq19 : 19 - (n1 - 1) = 20 - n1 := by omega
        have hlo := evalHomog_tpLoPoly hstd (n1 := n1 - 1) (at_ := at_) (dt := dt) (by omega) hat_le hdt_le t
        have hhi := evalHomog_tpHiPoly hstd (n1 := n1 - 1) (at_ := at_) (dt := dt) (by omega) hat_le hdt_le t
        rw [heq19] at hlo hhi
        dsimp only [x]
        rw [hlo, hhi]; ring
      · rw [if_neg hsi, if_neg hsi]
        have hn1_lt : n1 ≤ 19 := by
          have h0pos : 1 ≤ 20 - n1 := by
            rw [← hn0_card]; refine Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            cases h : s i <;> simp_all
          omega
        have heq19 : 20 - n1 - 1 = 19 - n1 := by omega
        have hlo := evalHomog_tpLoPoly hstd (n1 := n1) (at_ := at_) (dt := dt) hn1_lt hat_le hdt_le t
        have hhi := evalHomog_tpHiPoly hstd (n1 := n1) (at_ := at_) (dt := dt) hn1_lt hat_le hdt_le t
        rw [heq19]
        dsimp only [x]
        rw [hlo, hhi]; ring
    simp_rw [hterm]
    -- Group by site orbit `r : Fin 6`
    have hgroup : ∀ (f : TileSite 4 5 → ℝ), ∑ i : TileSite 4 5, f i =
        ∑ r : Fin 6, ∑ i ∈ Finset.univ.filter (fun v : TileSite 4 5 => siteOrb4x5 v = r), f i := by
      intro f; rw [← Finset.sum_fiberwise_of_maps_to (g := siteOrb4x5) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [hgroup]
    have hA : ∀ r : Fin 6,
        (∑ i ∈ Finset.univ.filter (fun v : TileSite 4 5 => siteOrb4x5 v = r),
          if s i = true then
            -((st.uLo (siteOrb4x5 i) : ℝ) * evalHomog (tpLoPoly st (n1 - 1) at_ dt) x +
              (st.uHi (siteOrb4x5 i) : ℝ) * evalHomog (tpHiPoly st (n1 - 1) at_ dt) x)
          else
            (st.uLo (siteOrb4x5 i) : ℝ) * evalHomog (tpLoPoly st n1 at_ dt) x +
            (st.uHi (siteOrb4x5 i) : ℝ) * evalHomog (tpHiPoly st n1 at_ dt) x) =
        ((siteOrbSize4x5 r : ℝ) *
          (if n1 ≤ 19 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
            (st.uLo r : ℝ) * evalHomog (tpLoPoly st n1 at_ dt) x +
            (st.uHi r : ℝ) * evalHomog (tpHiPoly st n1 at_ dt) x
          else 0)) +
        ((∑ v : TileSite 4 5, if siteOrb4x5 v = r ∧ s v then (1 : ℕ) else 0) : ℝ) * stepΦc st x n1 at_ dt r := by
      intro r
      have hcard_r : (Finset.univ.filter (fun v : TileSite 4 5 => siteOrb4x5 v = r)).card = siteOrbSize4x5 r := by
        revert r; decide
      have hc_eq : ((∑ v : TileSite 4 5, if siteOrb4x5 v = r ∧ s v then (1 : ℕ) else 0) : ℝ) =
          ((Finset.univ.filter (fun v : TileSite 4 5 => siteOrb4x5 v = r)).filter (fun v => s v = true)).card := by
        rw [Finset.filter_filter, Finset.card_filter]; simp
      have hsplit : ∀ (v : TileSite 4 5), v ∈ Finset.univ.filter (fun u => siteOrb4x5 u = r) →
          (if s v = true then
            -((st.uLo (siteOrb4x5 v) : ℝ) * evalHomog (tpLoPoly st (n1 - 1) at_ dt) x +
              (st.uHi (siteOrb4x5 v) : ℝ) * evalHomog (tpHiPoly st (n1 - 1) at_ dt) x)
          else
            (st.uLo (siteOrb4x5 v) : ℝ) * evalHomog (tpLoPoly st n1 at_ dt) x +
            (st.uHi (siteOrb4x5 v) : ℝ) * evalHomog (tpHiPoly st n1 at_ dt) x) =
          (if s v = true then
            -(if 1 ≤ n1 ∧ n1 ≤ 20 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
                (st.uLo r : ℝ) * evalHomog (tpLoPoly st (n1 - 1) at_ dt) x +
                (st.uHi r : ℝ) * evalHomog (tpHiPoly st (n1 - 1) at_ dt) x else 0)
          else
            (if n1 ≤ 19 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
                (st.uLo r : ℝ) * evalHomog (tpLoPoly st n1 at_ dt) x +
                (st.uHi r : ℝ) * evalHomog (tpHiPoly st n1 at_ dt) x else 0)) := by
        intro v hv
        have hr := (Finset.mem_filter.mp hv).2
        rw [hr]
        by_cases hsv : s v = true
        · rw [if_pos hsv, if_pos hsv]
          have hn1_pos : 1 ≤ n1 := by
            rw [← hn1_card]; exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsv⟩⟩
          rw [if_pos ⟨hn1_pos, hn1_le, hat_le, hdt_le⟩]
        · rw [if_neg hsv, if_neg hsv]
          have hn1_lt : n1 ≤ 19 := by
            have h0pos : 1 ≤ 20 - n1 := by
              rw [← hn0_card]; refine Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
              cases h : s v <;> simp_all
            omega
          rw [if_pos ⟨hn1_lt, hat_le, hdt_le⟩]
      rw [Finset.sum_congr rfl hsplit]
      set B1 : ℝ := if 1 ≤ n1 ∧ n1 ≤ 20 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
          (st.uLo r : ℝ) * evalHomog (tpLoPoly st (n1 - 1) at_ dt) x +
          (st.uHi r : ℝ) * evalHomog (tpHiPoly st (n1 - 1) at_ dt) x else 0
      set B2 : ℝ := if n1 ≤ 19 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
          (st.uLo r : ℝ) * evalHomog (tpLoPoly st n1 at_ dt) x +
          (st.uHi r : ℝ) * evalHomog (tpHiPoly st n1 at_ dt) x else 0
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hnot : ((Finset.univ.filter (fun v : TileSite 4 5 => siteOrb4x5 v = r)).filter (fun v => ¬s v = true)).card +
          ((Finset.univ.filter (fun v : TileSite 4 5 => siteOrb4x5 v = r)).filter (fun v => s v = true)).card =
          siteOrbSize4x5 r := by
        rw [add_comm, Finset.card_filter_add_card_filter_not, hcard_r]
      have hnotR : (((Finset.univ.filter (fun v : TileSite 4 5 => siteOrb4x5 v = r)).filter (fun v => ¬s v = true)).card : ℝ) =
          (siteOrbSize4x5 r : ℝ) - (((Finset.univ.filter (fun v : TileSite 4 5 => siteOrb4x5 v = r)).filter (fun v => s v = true)).card : ℝ) := by
        have : (((Finset.univ.filter (fun v : TileSite 4 5 => siteOrb4x5 v = r)).filter (fun v => ¬s v = true)).card : ℝ) +
            (((Finset.univ.filter (fun v : TileSite 4 5 => siteOrb4x5 v = r)).filter (fun v => s v = true)).card : ℝ) =
            (siteOrbSize4x5 r : ℝ) := by exact_mod_cast hnot
        linarith
      rw [hnotR, hc_eq]
      have hΦc : stepΦc st x n1 at_ dt r = -B1 - B2 := by unfold stepΦc; rfl
      rw [hΦc]
      have hlin : ∀ a s b1 b2 : ℝ, a * -b1 + (s - a) * b2 = s * b2 + a * (-b1 - b2) := fun _ _ _ _ => by ring
      exact hlin _ _ B1 B2
    simp_rw [hA, Finset.sum_add_distrib]
    refine congrArg (· + _) ?_
    unfold stepΦm
    split_ifs with hc
    · unfold QuadStep4x5.cLo QuadStep4x5.cHi
      push_cast
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro r _; ring
    · simp
  have hSq : (st.wDenom : ℝ) * polyScaleConst *
      ((1 : ℝ) * ∑ j : TileSq 4 5, st.wOf t j * activeDWeightSq (st.pOf t) t j s a) =
      ∑ j : Fin 4, ((∑ q : TileSq 4 5, if sqOrb4x5 q = j ∧ isActiveSq s q then (1 : ℕ) else 0) : ℝ) * stepΦa st x n1 at_ dt j +
      ∑ j : Fin 4, ((∑ q : TileSq 4 5, if sqOrb4x5 q = j ∧ am.testBit (sqIdx q) then (1 : ℕ) else 0) : ℝ) * stepΦd st x n1 at_ dt j := by
    rw [one_mul, Finset.mul_sum]
    have hterm : ∀ q : TileSq 4 5,
        (st.wDenom : ℝ) * polyScaleConst * (st.wOf t q * activeDWeightSq (st.pOf t) t q s a) =
        if isActiveSq s q = true then
          if am.testBit (sqIdx q) = true then
            (st.wLo (sqOrb4x5 q) : ℝ) * evalHomog (tsLoPoly st n1 at_ (dt - 1)) x +
            (st.wHi (sqOrb4x5 q) : ℝ) * evalHomog (tsHiPoly st n1 at_ (dt - 1)) x
          else
            -((st.wLo (sqOrb4x5 q) : ℝ) * evalHomog (tsLoPoly st n1 at_ dt) x +
              (st.wHi (sqOrb4x5 q) : ℝ) * evalHomog (tsHiPoly st n1 at_ dt) x)
        else 0 := by
      intro q
      have hwq : (st.wDenom : ℝ) * st.wOf t q =
          (1 - x) * (st.wLo (sqOrb4x5 q) : ℝ) + x * (st.wHi (sqOrb4x5 q) : ℝ) := by
        unfold QuadStep4x5.wOf; dsimp only [x]; field_simp [hw0]
      have h1 : (st.wDenom : ℝ) * polyScaleConst * (st.wOf t q * activeDWeightSq (st.pOf t) t q s a) =
          ((1 - x) * (st.wLo (sqOrb4x5 q) : ℝ) + x * (st.wHi (sqOrb4x5 q) : ℝ)) *
            (polyScaleConst * activeDWeightSq (st.pOf t) t q s a) := by
        rw [← hwq]; ring
      rw [h1, activeDWeightSq_eq_pow]
      dsimp only; rw [hn1_card, hn0_card, hdt_card, ha0_card]
      by_cases hqa : isActiveSq s q = true
      · rw [dif_pos hqa, if_pos hqa]
        have hat_pos : 1 ≤ at_ := by
          rw [← hat_card]; exact Finset.card_pos.mpr ⟨⟨q, hqa⟩, Finset.mem_univ _⟩
        dsimp only [a]
        by_cases hqm : am.testBit (sqIdx q) = true
        · rw [if_pos hqm, if_pos hqm]
          have hdt_pos : 1 ≤ dt := by
            rw [← hdt_card]; exact Finset.card_pos.mpr ⟨⟨q, hqa⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqm⟩⟩
          have heq : at_ - 1 - (dt - 1) = at_ - dt := by omega
          have hlo := evalHomog_tsLoPoly hstd (n1 := n1) (at_ := at_) (dt := dt - 1) hn1_le hat_pos hat_le (by omega) t
          have hhi := evalHomog_tsHiPoly hstd (n1 := n1) (at_ := at_) (dt := dt - 1) hn1_le hat_pos hat_le (by omega) t
          rw [heq] at hlo hhi
          dsimp only [x]; rw [hlo, hhi]; ring
        · rw [if_neg hqm, if_neg hqm]
          have hdt_lt : dt ≤ at_ - 1 := by
            have ha0_pos : 1 ≤ at_ - dt := by
              rw [← ha0_card]; refine Finset.card_pos.mpr ⟨⟨q, hqa⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
              dsimp only [a]; cases h : am.testBit (sqIdx q) <;> simp_all
            omega
          have heq : at_ - dt - 1 = at_ - 1 - dt := by omega
          have hlo := evalHomog_tsLoPoly hstd (n1 := n1) (at_ := at_) (dt := dt) hn1_le hat_pos hat_le hdt_lt t
          have hhi := evalHomog_tsHiPoly hstd (n1 := n1) (at_ := at_) (dt := dt) hn1_le hat_pos hat_le hdt_lt t
          rw [heq]; dsimp only [x]; rw [hlo, hhi]; ring
      · rw [dif_neg hqa, if_neg hqa]; ring
    simp_rw [hterm]
    have hgroup : ∀ (f : TileSq 4 5 → ℝ), ∑ q : TileSq 4 5, f q =
        ∑ j : Fin 4, ∑ q ∈ Finset.univ.filter (fun u : TileSq 4 5 => sqOrb4x5 u = j), f q := by
      intro f; rw [← Finset.sum_fiberwise_of_maps_to (g := sqOrb4x5) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [hgroup, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [← Finset.sum_filter, Finset.filter_filter]
    set S_j := Finset.univ.filter (fun q : TileSq 4 5 => sqOrb4x5 q = j ∧ isActiveSq s q = true)
    have hsplit : ∀ q ∈ S_j,
        (if am.testBit (sqIdx q) = true then
          (st.wLo (sqOrb4x5 q) : ℝ) * evalHomog (tsLoPoly st n1 at_ (dt - 1)) x +
          (st.wHi (sqOrb4x5 q) : ℝ) * evalHomog (tsHiPoly st n1 at_ (dt - 1)) x
        else
          -((st.wLo (sqOrb4x5 q) : ℝ) * evalHomog (tsLoPoly st n1 at_ dt) x +
            (st.wHi (sqOrb4x5 q) : ℝ) * evalHomog (tsHiPoly st n1 at_ dt) x)) =
        if am.testBit (sqIdx q) = true then
          (if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ 1 ≤ dt ∧ dt ≤ at_ then
            (st.wLo j : ℝ) * evalHomog (tsLoPoly st n1 at_ (dt - 1)) x +
            (st.wHi j : ℝ) * evalHomog (tsHiPoly st n1 at_ (dt - 1)) x else 0)
        else
          -(if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ dt < at_ then
            (st.wLo j : ℝ) * evalHomog (tsLoPoly st n1 at_ dt) x +
            (st.wHi j : ℝ) * evalHomog (tsHiPoly st n1 at_ dt) x else 0) := by
      intro q hq
      have hqj := (Finset.mem_filter.mp hq).2
      rw [hqj.1]
      have hat_pos : 1 ≤ at_ := by
        rw [← hat_card]; exact Finset.card_pos.mpr ⟨⟨q, hqj.2⟩, Finset.mem_univ _⟩
      by_cases hqm : am.testBit (sqIdx q) = true
      · rw [if_pos hqm, if_pos hqm]
        have hdt_pos : 1 ≤ dt := by
          rw [← hdt_card]; exact Finset.card_pos.mpr ⟨⟨q, hqj.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqm⟩⟩
        rw [if_pos ⟨hn1_le, hat_pos, hat_le, hdt_pos, hdt_le⟩]
      · rw [if_neg hqm, if_neg hqm]
        have hdt_lt : dt < at_ := by
          have ha0_pos : 1 ≤ at_ - dt := by
            rw [← ha0_card]; refine Finset.card_pos.mpr ⟨⟨q, hqj.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            dsimp only [a]; cases h : am.testBit (sqIdx q) <;> simp_all
          omega
        rw [if_pos ⟨hn1_le, hat_pos, hat_le, hdt_lt⟩]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have ha_card : ((∑ q : TileSq 4 5, if sqOrb4x5 q = j ∧ isActiveSq s q then (1 : ℕ) else 0) : ℝ) = (S_j.card : ℝ) := by
      dsimp only [S_j]; rw [Finset.card_filter]; simp
    have hd_card : ((∑ q : TileSq 4 5, if sqOrb4x5 q = j ∧ am.testBit (sqIdx q) then (1 : ℕ) else 0) : ℝ) =
        ((S_j.filter (fun q => am.testBit (sqIdx q) = true)).card : ℝ) := by
      dsimp only [S_j]; rw [Finset.filter_filter, Finset.card_filter]; simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      apply Finset.sum_congr rfl; intro q _
      by_cases h1 : sqOrb4x5 q = j <;> by_cases h2 : am.testBit (sqIdx q) = true
      · simp [h1, h2, ham_imp_act q h2]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    have hnot : (S_j.filter (fun q => ¬am.testBit (sqIdx q) = true)).card +
        (S_j.filter (fun q => am.testBit (sqIdx q) = true)).card = S_j.card := by
      rw [add_comm, Finset.card_filter_add_card_filter_not]
    have hnotR : ((S_j.filter (fun q => ¬am.testBit (sqIdx q) = true)).card : ℝ) =
        (S_j.card : ℝ) - ((S_j.filter (fun q => am.testBit (sqIdx q) = true)).card : ℝ) := by
      have : ((S_j.filter (fun q => ¬am.testBit (sqIdx q) = true)).card : ℝ) +
          ((S_j.filter (fun q => am.testBit (sqIdx q) = true)).card : ℝ) = (S_j.card : ℝ) := by exact_mod_cast hnot
      linarith
    set A1 : ℝ := if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ 1 ≤ dt ∧ dt ≤ at_ then
        (st.wLo j : ℝ) * evalHomog (tsLoPoly st n1 at_ (dt - 1)) x +
        (st.wHi j : ℝ) * evalHomog (tsHiPoly st n1 at_ (dt - 1)) x else 0
    set A2 : ℝ := if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ dt < at_ then
        (st.wLo j : ℝ) * evalHomog (tsLoPoly st n1 at_ dt) x +
        (st.wHi j : ℝ) * evalHomog (tsHiPoly st n1 at_ dt) x else 0
    rw [hnotR, ha_card, hd_card]
    have hΦa : stepΦa st x n1 at_ dt j = -A2 := rfl
    have hΦd : stepΦd st x n1 at_ dt j = A1 + A2 := rfl
    rw [hΦa, hΦd]
    have hlin : ∀ d a b1 b2 : ℝ, d * b1 + (a - d) * -b2 = a * -b2 + d * (b1 + b2) := fun _ _ _ _ => by ring
    exact hlin _ _ A1 A2
  rw [hSite, hSq]; ring

set_option maxHeartbeats 800000 in
/-- **Exact Local Tile Reduction to Canonical `wordEval4x5` Sum**:
Reduces the 4×5 local tile derivative sum for any `D₂`-invariant monotone `g` to the
canonical `(sm, am)` sum of `wordEval4x5`. -/
theorem local_tile_eq_canon_sum_wordEval
    (st : QuadStep4x5) (hstd : IsStdGrid st)
    (hcLo : 0 < st.cLo) (hcHi : 0 < st.cHi) (hwPos : 0 < st.wDenom)
    {t : ℝ} (ht : t ∈ Set.Icc st.sLo st.sHi)
    (g : TileCfg 4 5 → ℝ)
    (hg_mono : ∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂)
    (hgX : ∀ τ, g (tileFlipX τ) = g τ)
    (hgY : ∀ τ, g (tileFlipY τ) = g τ) :
    (st.wDenom : ℝ) * polyScaleConst *
      (∑ τ : TileCfg 4 5, g τ *
        (st.pDerivOf t * (∑ i : TileSite 4 5, st.uOf t i * tileDWeightSite 4 5 (st.pOf t) t i τ) +
         (1 : ℝ) * (∑ j : TileSq 4 5, st.wOf t j * tileDWeightSq 4 5 (st.pOf t) t j τ))) =
    ∑ sm : Fin (2 ^ 20),
      if isCanon4x5 sm.val then
        ∑ am : Fin (2 ^ 12),
          if (am.val &&& activeMask4x5 sm.val) = am.val then
            wordEval4x5 g (stepΦm st (st.xOf t)) (stepΦc st (st.xOf t))
              (stepΦa st (st.xOf t)) (stepΦd st (st.xOf t)) (sm.val + am.val * 2 ^ 20)
          else 0
      else 0 := by
  rw [sum_tileDWeight_marginalize _ _ _ _ _ _ g hg_mono]
  rw [← Equiv.sum_comp siteMaskEquiv4x5]
  rw [Finset.mul_sum]
  let F : Fin (2 ^ 20) → ℝ := fun sm =>
    (st.wDenom : ℝ) * polyScaleConst *
      ∑ a : {q : TileSq 4 5 // isActiveSq (siteOfMask 4 5 sm.val) q = true} → Bool,
        g (extendActive (siteOfMask 4 5 sm.val) a) *
          (st.pDerivOf t * (∑ i : TileSite 4 5, st.uOf t i * activeDWeightSite (st.pOf t) t i (siteOfMask 4 5 sm.val) a) +
           (1 : ℝ) * (∑ j : TileSq 4 5, st.wOf t j * activeDWeightSq (st.pOf t) t j (siteOfMask 4 5 sm.val) a))
  change ∑ sm : Fin (2 ^ 20), F sm = _
  -- `F` is `D₂`-invariant under `flipX4x5` and `flipY4x5`!
  have hFX : ∀ sm : Fin (2 ^ 20), F ⟨flipX4x5 sm.val, flipX4x5_lt sm.val⟩ = F sm := by
    intro sm; dsimp only [F]; congr 1
    have hsmX : siteOfMask 4 5 (flipX4x5 sm.val) = fun v => siteOfMask 4 5 sm.val (siteFlipX v) := by
      funext v; unfold siteOfMask; exact testBit_flipX4x5 sm.val v
    have hactX : ∀ q : TileSq 4 5,
        isActiveSq (siteOfMask 4 5 (flipX4x5 sm.val)) q = isActiveSq (siteOfMask 4 5 sm.val) (sqFlipX q) := by
      intro q; rw [hsmX]; exact isActiveSq_flipX (siteOfMask 4 5 sm.val) q
    let eX : ({q : TileSq 4 5 // isActiveSq (siteOfMask 4 5 (flipX4x5 sm.val)) q = true} → Bool) ≃
             ({q : TileSq 4 5 // isActiveSq (siteOfMask 4 5 sm.val) q = true} → Bool) :=
      { toFun := fun a q => a ⟨sqFlipX q.val, by rw [hactX, sqFlipX_invol]; exact q.2⟩
        invFun := fun b q => b ⟨sqFlipX q.val, by rw [← hactX]; exact q.2⟩
        left_inv := fun a => by funext q; simp [sqFlipX_invol]
        right_inv := fun b => by funext q; simp [sqFlipX_invol] }
    refine Fintype.sum_equiv eX _ _ fun a => ?_
    have hcfg : extendActive (siteOfMask 4 5 (flipX4x5 sm.val)) a =
        tileFlipX (extendActive (siteOfMask 4 5 sm.val) (eX a)) := by
      ext v
      · simp [extendActive, tileFlipX, hsmX]
      · simp only [extendActive, tileFlipX]
        by_cases hq : isActiveSq (siteOfMask 4 5 (flipX4x5 sm.val)) v = true
        · have hq' : isActiveSq (siteOfMask 4 5 sm.val) (sqFlipX v) = true := by rwa [← hactX]
          simp [eX, hq, hq', sqFlipX_invol]
        · have hq' : ¬isActiveSq (siteOfMask 4 5 sm.val) (sqFlipX v) = true := by rwa [← hactX]
          simp [hq, hq']
    rw [hcfg, hgX]
    refine congrArg (_ * ·) (congrArg₂ (· + ·) ?_ ?_)
    · congr 1
      refine Fintype.sum_bijective siteFlipX (Function.Involutive.bijective siteFlipX_invol) _ _ fun i => ?_
      rw [st.uOf_flipX t i]; congr 1
      unfold activeDWeightSite; congr 1
      · simp only [hsmX, siteFlipX_invol]
        congr 1
        refine Finset.prod_bij (fun u _ => siteFlipX u)
          (fun u hu => by simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hu ⊢; exact fun h => hu (siteFlipX_invol u ▸ siteFlipX_invol i ▸ congrArg siteFlipX h))
          (fun u₁ _ u₂ _ h => by simpa [siteFlipX_invol] using congrArg siteFlipX h)
          (fun u hu => ⟨siteFlipX u, by simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hu ⊢; exact fun h => hu (by rw [← h, siteFlipX_invol]), siteFlipX_invol u⟩)
          (fun _ _ => by simp [siteFlipX_invol])
      · let eqX : {q : TileSq 4 5 // isActiveSq (siteOfMask 4 5 (flipX4x5 sm.val)) q = true} ≃
                    {q : TileSq 4 5 // isActiveSq (siteOfMask 4 5 sm.val) q = true} :=
          { toFun := fun q => ⟨sqFlipX q.val, by rw [← hactX]; exact q.2⟩
            invFun := fun q => ⟨sqFlipX q.val, by rw [hactX, sqFlipX_invol]; exact q.2⟩
            left_inv := fun q => Subtype.ext (sqFlipX_invol q.val)
            right_inv := fun q => Subtype.ext (sqFlipX_invol q.val) }
        exact Fintype.prod_equiv eqX _ _ fun q => by simp [eqX, eX, sqFlipX_invol]
    · congr 1
      refine Fintype.sum_bijective sqFlipX (Function.Involutive.bijective sqFlipX_invol) _ _ fun j => ?_
      rw [st.wOf_flipX t j]; congr 1
      unfold activeDWeightSq
      by_cases hj : isActiveSq (siteOfMask 4 5 (flipX4x5 sm.val)) j = true
      · have hj' : isActiveSq (siteOfMask 4 5 sm.val) (sqFlipX j) = true := by rwa [← hactX]
        rw [dif_pos hj, dif_pos hj']; congr 1
        · refine Fintype.prod_bijective siteFlipX (Function.Involutive.bijective siteFlipX_invol) _ _ fun u => by simp [hsmX, siteFlipX_invol]
        · congr 1
          · simp [eX, sqFlipX_invol]
          · refine Finset.prod_bij
              (fun q _ => ⟨sqFlipX q.val, by rw [← hactX]; exact q.2⟩)
              (fun q hq => by
                simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hq ⊢
                intro h; apply hq; apply Subtype.ext; have := congrArg Subtype.val h; dsimp at this
                rw [← sqFlipX_invol q.val, this, sqFlipX_invol])
              (fun q₁ _ q₂ _ h => by apply Subtype.ext; have := congrArg Subtype.val h; dsimp at this; simpa [sqFlipX_invol] using congrArg sqFlipX this)
              (fun q hq => ⟨⟨sqFlipX q.val, by rw [hactX, sqFlipX_invol]; exact q.2⟩,
                by simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hq ⊢; intro h; apply hq; apply Subtype.ext; have := congrArg Subtype.val h; dsimp at this ⊢; rw [← this, sqFlipX_invol],
                by apply Subtype.ext; simp [sqFlipX_invol]⟩)
              (fun q _ => by simp [eX, sqFlipX_invol])
      · have hj' : ¬isActiveSq (siteOfMask 4 5 sm.val) (sqFlipX j) = true := by rwa [← hactX]
        rw [dif_neg hj, dif_neg hj']
  have hFY : ∀ sm : Fin (2 ^ 20), F ⟨flipY4x5 sm.val, flipY4x5_lt sm.val⟩ = F sm := by
    intro sm; dsimp only [F]; congr 1
    have hsmY : siteOfMask 4 5 (flipY4x5 sm.val) = fun v => siteOfMask 4 5 sm.val (siteFlipY v) := by
      funext v; unfold siteOfMask; exact testBit_flipY4x5 sm.val v
    have hactY : ∀ q : TileSq 4 5,
        isActiveSq (siteOfMask 4 5 (flipY4x5 sm.val)) q = isActiveSq (siteOfMask 4 5 sm.val) (sqFlipY q) := by
      intro q; rw [hsmY]; exact isActiveSq_flipY (siteOfMask 4 5 sm.val) q
    let eY : ({q : TileSq 4 5 // isActiveSq (siteOfMask 4 5 (flipY4x5 sm.val)) q = true} → Bool) ≃
             ({q : TileSq 4 5 // isActiveSq (siteOfMask 4 5 sm.val) q = true} → Bool) :=
      { toFun := fun a q => a ⟨sqFlipY q.val, by rw [hactY, sqFlipY_invol]; exact q.2⟩
        invFun := fun b q => b ⟨sqFlipY q.val, by rw [← hactY]; exact q.2⟩
        left_inv := fun a => by funext q; simp [sqFlipY_invol]
        right_inv := fun b => by funext q; simp [sqFlipY_invol] }
    refine Fintype.sum_equiv eY _ _ fun a => ?_
    have hcfg : extendActive (siteOfMask 4 5 (flipY4x5 sm.val)) a =
        tileFlipY (extendActive (siteOfMask 4 5 sm.val) (eY a)) := by
      ext v
      · simp [extendActive, tileFlipY, hsmY]
      · simp only [extendActive, tileFlipY]
        by_cases hq : isActiveSq (siteOfMask 4 5 (flipY4x5 sm.val)) v = true
        · have hq' : isActiveSq (siteOfMask 4 5 sm.val) (sqFlipY v) = true := by rwa [← hactY]
          simp [eY, hq, hq', sqFlipY_invol]
        · have hq' : ¬isActiveSq (siteOfMask 4 5 sm.val) (sqFlipY v) = true := by rwa [← hactY]
          simp [hq, hq']
    rw [hcfg, hgY]
    refine congrArg (_ * ·) (congrArg₂ (· + ·) ?_ ?_)
    · congr 1
      refine Fintype.sum_bijective siteFlipY (Function.Involutive.bijective siteFlipY_invol) _ _ fun i => ?_
      rw [st.uOf_flipY t i]; congr 1
      unfold activeDWeightSite; congr 1
      · simp only [hsmY, siteFlipY_invol]
        congr 1
        refine Finset.prod_bij (fun u _ => siteFlipY u)
          (fun u hu => by simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hu ⊢; exact fun h => hu (siteFlipY_invol u ▸ siteFlipY_invol i ▸ congrArg siteFlipY h))
          (fun u₁ _ u₂ _ h => by simpa [siteFlipY_invol] using congrArg siteFlipY h)
          (fun u hu => ⟨siteFlipY u, by simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hu ⊢; exact fun h => hu (by rw [← h, siteFlipY_invol]), siteFlipY_invol u⟩)
          (fun _ _ => by simp [siteFlipY_invol])
      · let eqY : {q : TileSq 4 5 // isActiveSq (siteOfMask 4 5 (flipY4x5 sm.val)) q = true} ≃
                    {q : TileSq 4 5 // isActiveSq (siteOfMask 4 5 sm.val) q = true} :=
          { toFun := fun q => ⟨sqFlipY q.val, by rw [← hactY]; exact q.2⟩
            invFun := fun q => ⟨sqFlipY q.val, by rw [hactY, sqFlipY_invol]; exact q.2⟩
            left_inv := fun q => Subtype.ext (sqFlipY_invol q.val)
            right_inv := fun q => Subtype.ext (sqFlipY_invol q.val) }
        exact Fintype.prod_equiv eqY _ _ fun q => by simp [eqY, eY, sqFlipY_invol]
    · congr 1
      refine Fintype.sum_bijective sqFlipY (Function.Involutive.bijective sqFlipY_invol) _ _ fun j => ?_
      rw [st.wOf_flipY t j]; congr 1
      unfold activeDWeightSq
      by_cases hj : isActiveSq (siteOfMask 4 5 (flipY4x5 sm.val)) j = true
      · have hj' : isActiveSq (siteOfMask 4 5 sm.val) (sqFlipY j) = true := by rwa [← hactY]
        rw [dif_pos hj, dif_pos hj']; congr 1
        · refine Fintype.prod_bijective siteFlipY (Function.Involutive.bijective siteFlipY_invol) _ _ fun u => by simp [hsmY, siteFlipY_invol]
        · congr 1
          · simp [eY, sqFlipY_invol]
          · refine Finset.prod_bij
              (fun q _ => ⟨sqFlipY q.val, by rw [← hactY]; exact q.2⟩)
              (fun q hq => by
                simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hq ⊢
                intro h; apply hq; apply Subtype.ext; have := congrArg Subtype.val h; dsimp at this
                rw [← sqFlipY_invol q.val, this, sqFlipY_invol])
              (fun q₁ _ q₂ _ h => by apply Subtype.ext; have := congrArg Subtype.val h; dsimp at this; simpa [sqFlipY_invol] using congrArg sqFlipY this)
              (fun q hq => ⟨⟨sqFlipY q.val, by rw [hactY, sqFlipY_invol]; exact q.2⟩,
                by simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hq ⊢; intro h; apply hq; apply Subtype.ext; have := congrArg Subtype.val h; dsimp at this ⊢; rw [← this, sqFlipY_invol],
                by apply Subtype.ext; simp [sqFlipY_invol]⟩)
              (fun q _ => by simp [eY, sqFlipY_invol])
      · have hj' : ¬isActiveSq (siteOfMask 4 5 sm.val) (sqFlipY j) = true := by rwa [← hactY]
        rw [dif_neg hj, dif_neg hj']
  rw [sum_siteMask_D2_reduced F hFX hFY]
  apply Finset.sum_congr rfl; intro sm _
  split_ifs with hcan
  · dsimp only [F]
    rw [sum_activeSq_eq_submasks sm.val, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro am _
    split_ifs with hsub
    · have hne_pad : sm.val + am.val * 2 ^ 20 ≠ padWord4x5 := by
        intro heq
        have hsm0 : sm.val = 0 := by
          have := congrArg (· % 2 ^ 20) heq
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt sm.isLt] at this
          exact this
        have ham1 : am.val = 1 := by
          have := congrArg (· / 2 ^ 20) heq
          rw [hsm0, zero_add, Nat.mul_div_cancel _ (by positivity)] at this
          exact this
        rw [hsm0, ham1] at hsub
        exact absurd hsub (by decide)
      have hlo : (sm.val + am.val * 2 ^ 20) &&& 0xFFFFF = sm.val := by
        rw [show (0xFFFFF : ℕ) = 2 ^ 20 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt sm.isLt]
      have hhi : ((sm.val + am.val * 2 ^ 20) >>> 20) &&& 0xFFF = am.val := by
        rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (by positivity),
            Nat.div_eq_of_lt sm.isLt, zero_add, show (0xFFF : ℕ) = 2 ^ 12 - 1 from rfl,
            Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt am.isLt]
      have hcfg_eq : extendActive (siteOfMask 4 5 sm.val) (fun q => am.val.testBit (sqIdx q.val)) =
          cfgOfMasks 4 5 sm.val am.val := by
        ext v
        · rfl
        · unfold extendActive cfgOfMasks; dsimp only
          by_cases hact : isActiveSq (siteOfMask 4 5 sm.val) v = true
          · simp [hact]
          · simp only [dif_neg hact]
            have hbit := congrArg (fun z => z.testBit (sqIdx v)) hsub
            rw [Nat.testBit_and, testBit_activeMask4x5] at hbit
            have hactF : isActiveSq (siteOfMask 4 5 sm.val) v = false := by
              cases h : isActiveSq (siteOfMask 4 5 sm.val) v <;> simp_all
            rw [hactF, Bool.and_false] at hbit; exact hbit
      unfold wordEval4x5; dsimp only
      rw [if_neg hne_pad, hlo, hhi, hcfg_eq]
      have hw := step_state_weight_eq st hstd hcLo hcHi hwPos ht sm.val am.val hsub
      dsimp only at hw
      have hmul : (mult4x5 sm.val : ℝ) * ((st.wDenom : ℝ) * polyScaleConst *
          (g (cfgOfMasks 4 5 sm.val am.val) *
            (st.pDerivOf t * (∑ i : TileSite 4 5, st.uOf t i * activeDWeightSite (st.pOf t) t i (siteOfMask 4 5 sm.val) (fun q => am.val.testBit (sqIdx q.val))) +
             1 * (∑ j : TileSq 4 5, st.wOf t j * activeDWeightSq (st.pOf t) t j (siteOfMask 4 5 sm.val) (fun q => am.val.testBit (sqIdx q.val)))))) =
          g (cfgOfMasks 4 5 sm.val am.val) * ((mult4x5 sm.val : ℝ) *
            ((st.wDenom : ℝ) * polyScaleConst *
              (st.pDerivOf t * (∑ i : TileSite 4 5, st.uOf t i * activeDWeightSite (st.pOf t) t i (siteOfMask 4 5 sm.val) (fun q => am.val.testBit (sqIdx q.val))) +
               1 * (∑ j : TileSq 4 5, st.wOf t j * activeDWeightSq (st.pOf t) t j (siteOfMask 4 5 sm.val) (fun q => am.val.testBit (sqIdx q.val)))))) := by ring
      rw [hmul, hw]
      simp only [mul_add, Finset.mul_sum]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_) ?_
      · apply Finset.sum_congr rfl; intro i _; refine congrArg (_ * ·) ?_; rw [← mul_assoc, Finset.mul_sum]
      · apply Finset.sum_congr rfl; intro i _; refine congrArg (_ * ·) ?_; rw [← mul_assoc, Finset.mul_sum]
      · apply Finset.sum_congr rfl; intro i _; refine congrArg (_ * ·) ?_; rw [← mul_assoc, Finset.mul_sum]
    · simp
  · rfl

/-! ### Part 2: `sumBTree` Leaf Indexing & Tree-B to Flat Run-List Bridge -/

theorem sumBTree_eq_sum_get (d W K : ℕ) (F : ℕ → ℝ) (t : BTree ℕ) (ht : t.WellFormed d) :
    sumBTree W K F t = ∑ idx ∈ Finset.range (2 ^ d), ∑ k ∈ Finset.range K, F (lane W k (BTree.get d t idx)) := by
  induction d generalizing t with
  | zero =>
    cases t with
    | leaf x => simp only [sumBTree, BTree.get, pow_zero, Finset.range_one, Finset.sum_singleton]; exact Fin.sum_univ_eq_sum_range (fun k => F (lane W k x)) K
    | node _ _ => cases ht
  | succ d ih =>
    cases t with
    | leaf _ => cases ht
    | node l r =>
      rcases ht with ⟨hl, hr⟩
      simp only [sumBTree, ih l hl, ih r hr]
      have hsplit : ∀ (f : ℕ → ℝ) (n : ℕ),
          ∑ i ∈ Finset.range (2 * n), f i = (∑ j ∈ Finset.range n, f (2 * j)) + (∑ j ∈ Finset.range n, f (2 * j + 1)) := by
        intro f n; induction n with
        | zero => simp
        | succ n ihn =>
          rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
              ihn, Finset.sum_range_succ, Finset.sum_range_succ]; ring
      rw [pow_succ', hsplit]
      congr 1
      · apply Finset.sum_congr rfl; intro j _
        have h0 : (2 * j &&& 1) = 0 := by
          rw [show (1 : ℕ) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
        have h1 : (2 * j) >>> 1 = j := by rw [Nat.shiftRight_eq_div_pow]; omega
        simp [BTree.get, h0, h1]
      · apply Finset.sum_congr rfl; intro j _
        have h0 : ((2 * j + 1) &&& 1) = 1 := by
          rw [show (1 : ℕ) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
        have h1 : (2 * j + 1) >>> 1 = j := by rw [Nat.shiftRight_eq_div_pow]; omega
        simp [BTree.get, h0, h1]

/-- **Tree-B to All-Runs Bridge**:
If `tB` is well-formed at depth 10, every active leaf `idx < nAct` (`nAct ≤ 1024`) passes
`checkLeafB4x5`, and every padding leaf `nAct ≤ idx < 1024` equals `padLeaf4x5`, then
`sumBTree 32 2048 (wordEval4x5 ...) tB` equals the sum of `runEval4x5` over all concatenated runs. -/
theorem sumBTree_tB_eq_allRuns
    (orbCodeTree tB : BTree ℕ) (htB : tB.WellFormed 10)
    (nAct : ℕ) (hnAct : nAct ≤ 1024)
    (runsOf : ℕ → List (ℕ × ℕ × ℕ))
    (g : TileCfg 4 5 → ℝ)
    (hg_mono : ∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂)
    (hgX : ∀ τ, g (tileFlipX τ) = g τ)
    (hgY : ∀ τ, g (tileFlipY τ) = g τ)
    (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
    (Φa : ℕ → ℕ → ℕ → Fin 4 → ℝ) (Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ)
    (hAct : ∀ idx < nAct,
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB idx)) =
      ((runsOf idx).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum)
    (hPad : ∀ idx, nAct ≤ idx → idx < 1024 → BTree.get 10 tB idx = padLeaf4x5) :
    sumBTree 32 2048 (wordEval4x5 g Φm Φc Φa Φd) tB =
    ∑ idx ∈ Finset.range nAct, ((runsOf idx).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum := by
  rw [sumBTree_eq_sum_get 10 32 2048 _ tB htB]
  rw [show (2 ^ 10 : ℕ) = 1024 from rfl, ← Nat.Ico_zero_eq_range,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le nAct) hnAct, Nat.Ico_zero_eq_range]
  have hzero : ∑ idx ∈ Finset.Ico nAct 1024,
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB idx)) = 0 := by
    apply Finset.sum_eq_zero; intro idx hidx
    rw [Finset.mem_Ico] at hidx
    rw [hPad idx hidx.1 hidx.2]
    exact sum_padLeaf4x5_wordEval g Φm Φc Φa Φd
  rw [hzero, add_zero]
  exact Finset.sum_congr rfl fun idx hidx => hAct idx (Finset.mem_range.mp hidx)

/-! ### Part 3: 96-Bit Packed Lane Arithmetic & Per-Step Basis Table Verifier -/

/-- Mask with bit `95` set in each of the `H` 96-bit lanes: `∑_{m < H} 2^(96 * m + 95)`. -/
def topMask96 : ℕ → ℕ
  | 0 => 0
  | H + 1 => topMask96 H + (1 <<< (96 * H + 95))

/-- Guard mask checking that every 96-bit lane `m < H` is `< 2^42` (bits `42..95` are zero). -/
def guard42Mask96 : ℕ → ℕ
  | 0 => 0
  | H + 1 => guard42Mask96 H + (((1 <<< 54) - 1) <<< (96 * H + 42))

/-- Guard mask checking that every 96-bit lane `m < H` is `< 2^90` (bits `90..95` are zero). -/
def guard90Mask96 : ℕ → ℕ
  | 0 => 0
  | H + 1 => guard90Mask96 H + (((1 <<< 6) - 1) <<< (96 * H + 90))

theorem topMask96_lt (H : ℕ) : topMask96 H < 2 ^ (96 * H) := by
  induction H with
  | zero => simp [topMask96]
  | succ H ih =>
    unfold topMask96
    rw [Nat.shiftLeft_eq, one_mul]
    have h2 : 2 ^ (96 * H) ≤ 2 ^ (96 * H + 95) := Nat.pow_le_pow_right (by omega) (by omega)
    calc topMask96 H + 2 ^ (96 * H + 95)
        < 2 ^ (96 * H) + 2 ^ (96 * H + 95) := by omega
      _ ≤ 2 ^ (96 * H + 95) + 2 ^ (96 * H + 95) := by omega
      _ = 2 ^ (96 * (H + 1)) := by rw [show 96 * (H + 1) = (96 * H + 95) + 1 by omega, pow_succ]; ring

theorem testBit_topMask96 (H i : ℕ) :
    (topMask96 H).testBit i = decide (i / 96 < H ∧ i % 96 = 95) := by
  induction H with
  | zero => simp [topMask96]
  | succ H ih =>
    unfold topMask96
    have hlt2 : topMask96 H < 2 ^ (96 * H + 95) :=
      lt_of_lt_of_le (topMask96_lt H) (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.shiftLeft_eq, one_mul, testBit_add_two_pow_of_lt hlt2, ih]
    by_cases hi : i < 96 * H + 95
    · rw [if_pos hi]
      by_cases hd : i / 96 < H
      · have hd' : i / 96 < H + 1 := by omega
        simp [hd, hd']
      · have hne : ¬(i / 96 < H + 1 ∧ i % 96 = 95) := by omega
        simp only [hd, hne, false_and, decide_false]
    · rw [if_neg hi]
      by_cases heq : i = 96 * H + 95
      · subst heq
        have h1 : (96 * H + 95) / 96 = H := by omega
        have h2 : (96 * H + 95) % 96 = 95 := by omega
        simp [h1, h2]
      · have hnz : i - (96 * H + 95) ≠ 0 := by omega
        have hb1 : (1 : ℕ).testBit (i - (96 * H + 95)) = false := by
          cases h : i - (96 * H + 95) with
          | zero => omega
          | succ _ => simp [Nat.testBit_succ]
        rw [hb1]
        have hne : ¬(i / 96 < H + 1 ∧ i % 96 = 95) := by omega
        simp only [hne, decide_false]

/-- **One-Shot GMP Lane-Wise Comparison (`lane_le_of_sub_topMask`)**:
If every 96-bit lane `m < H` of `A` and `B` is `< 2^95`, `A ≤ topMask96 H + B`, and
`((topMask96 H + B - A) &&& topMask96 H) = topMask96 H`, then `lane 96 m A ≤ lane 96 m B`
for ALL `m < H`! -/
theorem lane_le_of_sub_topMask {H A B : ℕ}
    (hA_lt : ∀ m < H, lane 96 m A < 2 ^ 95)
    (hB_lt : ∀ m < H, lane 96 m B < 2 ^ 95)
    (hle : A ≤ topMask96 H + B)
    (hmask : ((topMask96 H + B - A) &&& topMask96 H) = topMask96 H) :
    ∀ m < H, lane 96 m A ≤ lane 96 m B := by
  have hT_mod : ∀ k ≤ H, topMask96 H % 2 ^ (96 * k) = topMask96 k := by
    intro k hk
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_mod_two_pow, testBit_topMask96, testBit_topMask96]
    by_cases hi : i < 96 * k
    · have hd1 : i / 96 < k := by omega
      have hd2 : i / 96 < H := by omega
      simp [hi, hd1, hd2]
    · have hd1 : ¬(i / 96 < k) := by omega
      simp [hi, hd1]
  have hno_carry_TB : ∀ k ≤ H, topMask96 k + B % 2 ^ (96 * k) < 2 ^ (96 * k) := by
    intro k hk; induction k with
    | zero => simp [topMask96, Nat.mod_one]
    | succ j ihj =>
      have hB_j : lane 96 j B < 2 ^ 95 := hB_lt j (by omega)
      have hmod_split : B % 2 ^ (96 * (j + 1)) = B % 2 ^ (96 * j) + lane 96 j B * 2 ^ (96 * j) := by
        rw [show 96 * (j + 1) = 96 * j + 96 by omega, mod_pow_add]
        congr 1; unfold lane
        rw [Nat.shiftRight_eq_div_pow, show (1 <<< 96) = 2 ^ 96 from by rw [Nat.shiftLeft_eq, one_mul]]
      have hT_split : topMask96 (j + 1) = topMask96 j + 2 ^ 95 * 2 ^ (96 * j) := by
        change topMask96 j + (1 <<< (96 * j + 95)) = _
        rw [Nat.shiftLeft_eq, one_mul, pow_add, mul_comm]
      have ih_j := ihj (by omega)
      rw [hmod_split, hT_split, show 96 * (j + 1) = 96 * j + 96 by omega, pow_add]
      have h96 : (2 : ℕ) ^ 96 = 2 ^ 95 + 2 ^ 95 := by norm_num
      have hpow_pos : 0 < 2 ^ (96 * j) := by positivity
      calc topMask96 j + 2 ^ 95 * 2 ^ (96 * j) + (B % 2 ^ (96 * j) + lane 96 j B * 2 ^ (96 * j))
          = (topMask96 j + B % 2 ^ (96 * j)) + (2 ^ 95 + lane 96 j B) * 2 ^ (96 * j) := by ring
        _ < 2 ^ (96 * j) + (2 ^ 95 + lane 96 j B) * 2 ^ (96 * j) := by omega
        _ = (2 ^ 95 + lane 96 j B + 1) * 2 ^ (96 * j) := by ring
        _ ≤ 2 ^ 96 * 2 ^ (96 * j) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 ^ (96 * j) * 2 ^ 96 := mul_comm _ _
  have hmain : ∀ k ≤ H,
      (∀ m < k, lane 96 m A ≤ lane 96 m B) ∧
      ((topMask96 H + B - A) / 2 ^ (96 * k)) =
        (topMask96 H / 2 ^ (96 * k) + B / 2 ^ (96 * k)) - A / 2 ^ (96 * k) := by
    intro k hk
    induction k with
    | zero => exact ⟨fun m hm => by omega, by simp⟩
    | succ k ih =>
      obtain ⟨hlanes, hdiv⟩ := ih (by omega)
      have hmask_k : ((topMask96 H + B - A) &&& topMask96 H).testBit (96 * k + 95) = true := by
        rw [hmask, testBit_topMask96]
        have h1 : (96 * k + 95) / 96 = k := by omega
        have h2 : (96 * k + 95) % 96 = 95 := by omega
        simp [h1, h2, show k < H by omega]
      rw [Nat.testBit_and] at hmask_k
      have hbit_D : (topMask96 H + B - A).testBit (96 * k + 95) = true := (Bool.and_eq_true _ _ ▸ hmask_k).1
      have hT_k : (topMask96 H / 2 ^ (96 * k)) % 2 ^ 96 = 2 ^ 95 := by
        apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, testBit_topMask96]
        by_cases hj : j < 96
        · have h1 : (96 * k + j) / 96 = k := by omega
          have h2 : (96 * k + j) % 96 = j := by omega
          simp only [hj, decide_true, Bool.true_and, h1, h2, show k < H by omega, true_and]
          rw [Nat.testBit_two_pow]; simp [eq_comm]
        · simp only [hj, decide_false, Bool.false_and]
          rw [Nat.testBit_two_pow]; simp [show 95 ≠ j by omega]
      have hB_k : (B / 2 ^ (96 * k)) % 2 ^ 96 = lane 96 k B := by
        unfold lane; rw [Nat.shiftRight_eq_div_pow, show (1 <<< 96) = 2 ^ 96 from by rw [Nat.shiftLeft_eq, one_mul]]
      have hA_k : (A / 2 ^ (96 * k)) % 2 ^ 96 = lane 96 k A := by
        unfold lane; rw [Nat.shiftRight_eq_div_pow, show (1 <<< 96) = 2 ^ 96 from by rw [Nat.shiftLeft_eq, one_mul]]
      have hAl : lane 96 k A < 2 ^ 95 := hA_lt k (by omega)
      have hBl : lane 96 k B < 2 ^ 95 := hB_lt k (by omega)
      set Q := 2 ^ 96
      have hTQ : topMask96 H / 2 ^ (96 * k) = Q * (topMask96 H / 2 ^ (96 * k) / Q) + 2 ^ 95 := by
        rw [← hT_k, Nat.div_add_mod]
      have hBQ : B / 2 ^ (96 * k) = Q * (B / 2 ^ (96 * k) / Q) + lane 96 k B := by
        rw [← hB_k, Nat.div_add_mod]
      have hAQ : A / 2 ^ (96 * k) = Q * (A / 2 ^ (96 * k) / Q) + lane 96 k A := by
        rw [← hA_k, Nat.div_add_mod]
      have hdiv_TB : (topMask96 H + B) / 2 ^ (96 * k) =
          topMask96 H / 2 ^ (96 * k) + B / 2 ^ (96 * k) := by
        apply add_div_of_mod_lt (by positivity)
        rw [hT_mod k (by omega)]; exact hno_carry_TB k (by omega)
      have hle_div : A / 2 ^ (96 * k) ≤ topMask96 H / 2 ^ (96 * k) + B / 2 ^ (96 * k) := by
        rw [← hdiv_TB]; exact Nat.div_le_div_right hle
      have hge_hi : A / 2 ^ (96 * k) / Q ≤ topMask96 H / 2 ^ (96 * k) / Q + B / 2 ^ (96 * k) / Q := by
        rw [hTQ, hBQ, hAQ] at hle_div
        have hltQ : 2 ^ 95 + lane 96 k B < Q := by omega
        nlinarith
      have heq_sub : topMask96 H / 2 ^ (96 * k) + B / 2 ^ (96 * k) - A / 2 ^ (96 * k) =
          Q * (topMask96 H / 2 ^ (96 * k) / Q + B / 2 ^ (96 * k) / Q - A / 2 ^ (96 * k) / Q) +
          (2 ^ 95 + lane 96 k B - lane 96 k A) := by
        set qT := topMask96 H / 2 ^ (96 * k) / Q
        set qB := B / 2 ^ (96 * k) / Q
        set qA := A / 2 ^ (96 * k) / Q
        have h1 : Q * (qT + qB - qA) = Q * (qT + qB) - Q * qA := Nat.mul_sub_left_distrib Q (qT + qB) qA
        have h2 : Q * (qT + qB) = Q * qT + Q * qB := Nat.mul_add Q qT qB
        have h3 : Q * qA ≤ Q * (qT + qB) := Nat.mul_le_mul_left Q hge_hi
        have h4 : lane 96 k A ≤ 2 ^ 95 + lane 96 k B := by omega
        rw [hTQ, hBQ, hAQ]
        omega
      have hshift_eq : (topMask96 H + B - A) / 2 ^ (96 * k) % 2 ^ 96 =
          (2 ^ 95 + lane 96 k B - lane 96 k A) % 2 ^ 96 := by
        rw [hdiv, heq_sub]; exact Nat.mul_add_mod Q _ _
      have hbit95 : (2 ^ 95 + lane 96 k B - lane 96 k A).testBit 95 = true := by
        have h1 : (topMask96 H + B - A).testBit (96 * k + 95) =
            ((topMask96 H + B - A) / 2 ^ (96 * k) % 2 ^ 96).testBit 95 := by
          rw [Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]; simp
        rw [h1, hshift_eq, Nat.mod_eq_of_lt (by omega)] at hbit_D
        exact hbit_D
      have hlane_k : lane 96 k A ≤ lane 96 k B := by
        by_contra hlt; push_neg at hlt
        have hsmall : 2 ^ 95 + lane 96 k B - lane 96 k A < 2 ^ 95 := by omega
        rw [Nat.testBit_lt_two_pow hsmall] at hbit95; cases hbit95
      refine ⟨?_, ?_⟩
      · intro m hm
        by_cases hmk : m < k
        · exact hlanes m hmk
        · have : m = k := by omega
          subst this; exact hlane_k
      · rw [show 96 * (k + 1) = 96 * k + 96 by omega, pow_add, ← Nat.div_div_eq_div_mul,
            ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
            hdiv, heq_sub, Nat.mul_add_div (show 0 < Q by positivity),
            Nat.div_eq_of_lt (show 2 ^ 95 + lane 96 k B - lane 96 k A < Q by omega), add_zero]
  exact (hmain H le_rfl).1

/-- Check that a packed `H`-lane 96-bit word `w` has every lane `< 2^42` and `w < 2^(96*H)`. -/
def checkWord42 (H w : ℕ) : Bool :=
  ((w &&& guard42Mask96 H) == 0) && (w < (1 <<< (96 * H)))

theorem lane_lt_pow42_of_checkWord42 {H w : ℕ} (h : checkWord42 H w = true) :
    w < 2 ^ (96 * H) ∧ ∀ m < H, lane 96 m w < 2 ^ 42 := by
  unfold checkWord42 at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Nat.shiftLeft_eq, one_mul] at h
  refine ⟨h.2, fun m hm => ?_⟩
  by_contra hge; push_neg at hge
  -- Some bit `j ∈ [42, 96)` is set in `lane 96 m w`
  have hlt96 : lane 96 m w < 2 ^ 96 := by
    unfold lane; rw [show (1 <<< 96) = 2 ^ 96 from by rw [Nat.shiftLeft_eq, one_mul]]
    exact Nat.mod_lt _ (by positivity)
  have hex : ∃ j, 42 ≤ j ∧ j < 96 ∧ (lane 96 m w).testBit j = true := by
    by_contra hno; push_neg at hno
    have hlt42 : lane 96 m w < 2 ^ 42 := by
      have heq : lane 96 m w = lane 96 m w % 2 ^ 42 := by
        apply Nat.eq_of_testBit_eq; intro b
        rw [Nat.testBit_mod_two_pow]
        by_cases hb : b < 42
        · simp [hb]
        · simp only [hb, decide_false, Bool.false_and]
          by_cases hb96 : b < 96
          · exact Bool.eq_false_iff.mpr (hno b (by omega) hb96)
          · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt96 (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [heq]; exact Nat.mod_lt _ (by positivity)
    omega
  rcases hex with ⟨j, hj42, hj96, hbit⟩
  have hwbit : w.testBit (96 * m + j) = true := by
    unfold lane at hbit
    rw [show (1 <<< 96) = 2 ^ 96 from by rw [Nat.shiftLeft_eq, one_mul],
        Nat.testBit_mod_two_pow, Nat.testBit_shiftRight] at hbit
    simpa [hj96] using hbit
  have hgbit : (guard42Mask96 H).testBit (96 * m + j) = true := by
    have hgen : ∀ n, m < n → (guard42Mask96 n).testBit (96 * m + j) = true := by
      intro n; induction n with
      | zero => intro h0; omega
      | succ n ihn =>
        intro hmn
        unfold guard42Mask96
        have hlt_g : guard42Mask96 n < 2 ^ (96 * n) := by
          clear ihn hmn; induction n with
          | zero => simp [guard42Mask96]
          | succ r ihr =>
            unfold guard42Mask96; rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul]
            have : (2 ^ 54 - 1) * 2 ^ (96 * r + 42) + 2 ^ (96 * r) ≤ 2 ^ (96 * (r + 1)) := by
              have hpow : 2 ^ (96 * (r + 1)) = 2 ^ 54 * 2 ^ (96 * r + 42) := by
                rw [show 96 * (r + 1) = 54 + (96 * r + 42) by omega, pow_add]
              have h1 : 2 ^ (96 * r) ≤ 2 ^ (96 * r + 42) := Nat.pow_le_pow_right (by omega) (by omega)
              have h2 : 2 ^ 54 = (2 ^ 54 - 1) + 1 := by norm_num
              rw [hpow, h2, add_mul, one_mul]; omega
            omega
        have hlt_g2 : guard42Mask96 n < 2 ^ (96 * n + 42) :=
          lt_of_lt_of_le hlt_g (Nat.pow_le_pow_right (by omega) (by omega))
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul]; rw [testBit_add_mul_two_pow_of_lt hlt_g2]
        by_cases hmn' : m < n
        · have hidx_lt : 96 * m + j < 96 * n + 42 := by omega
          simp [hidx_lt, ihn hmn']
        · have hmeq : m = n := by omega
          subst hmeq
          simp only [show ¬(96 * m + j < 96 * m + 42) by omega, ↓reduceIte]
          rw [Nat.testBit_two_pow_sub_one]; simp [show 96 * m + j - (96 * m + 42) < 54 by omega]
    exact hgen H hm
  have hzero := congrArg (fun z => z.testBit (96 * m + j)) h.1
  rw [Nat.testBit_and, hwbit, hgbit, Nat.zero_testBit] at hzero; cases hzero

/-- Packing index for `(n1, at_, dt)` in a depth-12 `BTree ℕ`: `(n1 * 13 + at_) * 13 + dt < 4096`. -/
def basisIdx (n1 at_ dt : ℕ) : ℕ := (n1 * 13 + at_) * 13 + dt

/-- Check half-mode bounds (`m0 .. m0 + H - 1`) for an exact degree-52 polynomial `P` against
packed 96-bit words `(bLo, bHi)` and positive lane divisors `Qs` (length `H`). -/
def checkPolyHalf96 (m0 H : ℕ) (Qs : List ℕ) (P : List ℤ) (bLo bHi : ℕ) : Bool :=
  (P.length == 53) && (Qs.length == H) &&
  checkWord42 H bLo && checkWord42 H bHi &&
  (List.range H).all fun m =>
    let q : ℤ := Qs.getD m 0
    let c : ℤ := P.getD (m0 + m) 0
    let lo : ℤ := lane 96 m bLo
    let hi : ℤ := lane 96 m bHi
    (lo * q ≤ c) && (c ≤ hi * q)

/-- Check ALL reachable basis entries for one half (`m0, H`) of one step `st`. -/
def checkStepBasisHalf4x5 (st : QuadStep4x5) (m0 H : ℕ) (Qs : List ℕ)
    (tpLoLo tpLoHi tpHiLo tpHiHi tsLoLo tsLoHi tsHiLo tsHiHi : BTree ℕ) : Bool :=
  let tpOk := (List.range 20).all fun n1 =>
    (List.range 13).all fun at_ =>
      (List.range (at_ + 1)).all fun dt =>
        let idx := basisIdx n1 at_ dt
        checkPolyHalf96 m0 H Qs (tpLoPoly st n1 at_ dt) (BTree.get 12 tpLoLo idx) (BTree.get 12 tpLoHi idx) &&
        checkPolyHalf96 m0 H Qs (tpHiPoly st n1 at_ dt) (BTree.get 12 tpHiLo idx) (BTree.get 12 tpHiHi idx)
  let tsOk := (List.range 21).all fun n1 =>
    (List.range 12).all fun at0 =>
      let at_ := at0 + 1
      (List.range at_).all fun dt =>
        let idx := basisIdx n1 at_ dt
        checkPolyHalf96 m0 H Qs (tsLoPoly st n1 at_ dt) (BTree.get 12 tsLoLo idx) (BTree.get 12 tsLoHi idx) &&
        checkPolyHalf96 m0 H Qs (tsHiPoly st n1 at_ dt) (BTree.get 12 tsHiLo idx) (BTree.get 12 tsHiHi idx)
  tpOk && tsOk

/-! ### Part 4: Per-Step Histogram Accumulation Checker (`checkStepHistHalf4x5`) -/

/-- Extract the `H`-mode 96-bit slice for local vertex `lo < 256` from a bucket word `bw`. -/
def bucketSlice96 (H lo bw : ℕ) : ℕ :=
  (bw >>> (96 * H * lo)) &&& allOnes (96 * H)

/-- Accumulate one packed run `(key, len, sums)` into `(posAcc, negAcc, totPos, totNeg)` for one half. -/
def accumBoth (cond : Bool) (cP1 cP2 wP1 wP2 cN1 cN2 wN1 wN2 : ℕ)
    (s : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if cond then
    (s.1 + cP1 * wP1 + cP2 * wP2,
     s.2.1 + cN1 * wN1 + cN2 * wN2,
     s.2.2.1 + cP1 + cP2,
     s.2.2.2 + cN1 + cN2)
  else s

def accumNegOnly (cond : Bool) (cN1 cN2 wN1 wN2 : ℕ)
    (s : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if cond then
    (s.1, s.2.1 + cN1 * wN1 + cN2 * wN2, s.2.2.1, s.2.2.2 + cN1 + cN2)
  else s

def accumPosOnly (cond : Bool) (cP1 cP2 wP1 wP2 : ℕ)
    (s : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if cond then
    (s.1 + cP1 * wP1 + cP2 * wP2, s.2.1, s.2.2.1 + cP1 + cP2, s.2.2.2)
  else s

def accumRunHalf4x5 (st : QuadStep4x5)
    (tpLoLo tpLoHi tpHiLo tpHiHi tsLoLo tsLoHi tsHiLo tsHiHi : BTree ℕ)
    (run : ℕ × ℕ × ℕ) (posAcc negAcc totPos totNeg : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let key := run.1
  let sums := run.2.2
  let n1  := runN1 key
  let at_ := runAt key
  let dt  := runDt key
  let sM   := lane 16 0 sums
  let cLoS := lane 16 1 sums * st.uLo 0 + lane 16 2 sums * st.uLo 1 + lane 16 3 sums * st.uLo 2 +
              lane 16 4 sums * st.uLo 3 + lane 16 5 sums * st.uLo 4 + lane 16 6 sums * st.uLo 5
  let cHiS := lane 16 1 sums * st.uHi 0 + lane 16 2 sums * st.uHi 1 + lane 16 3 sums * st.uHi 2 +
              lane 16 4 sums * st.uHi 3 + lane 16 5 sums * st.uHi 4 + lane 16 6 sums * st.uHi 5
  let aLoS := lane 16 7 sums * st.wLo 0 + lane 16 8 sums * st.wLo 1 +
              lane 16 9 sums * st.wLo 2 + lane 16 10 sums * st.wLo 3
  let aHiS := lane 16 7 sums * st.wHi 0 + lane 16 8 sums * st.wHi 1 +
              lane 16 9 sums * st.wHi 2 + lane 16 10 sums * st.wHi 3
  let dLoS := lane 16 11 sums * st.wLo 0 + lane 16 12 sums * st.wLo 1 +
              lane 16 13 sums * st.wLo 2 + lane 16 14 sums * st.wLo 3
  let dHiS := lane 16 11 sums * st.wHi 0 + lane 16 12 sums * st.wHi 1 +
              lane 16 13 sums * st.wHi 2 + lane 16 14 sums * st.wHi 3
  let idx0 := basisIdx n1 at_ dt
  let s1 := accumBoth (decide (n1 ≤ 19))
    (sM * st.cLo) (sM * st.cHi) (BTree.get 12 tpLoHi idx0) (BTree.get 12 tpHiHi idx0)
    cLoS cHiS (BTree.get 12 tpLoLo idx0) (BTree.get 12 tpHiLo idx0)
    (posAcc, negAcc, totPos, totNeg)
  let idx1 := basisIdx (n1 - 1) at_ dt
  let s2 := accumNegOnly (decide (1 ≤ n1))
    cLoS cHiS (BTree.get 12 tpLoLo idx1) (BTree.get 12 tpHiLo idx1) s1
  let s3 := accumBoth (1 ≤ at_ && dt < at_)
    dLoS dHiS (BTree.get 12 tsLoHi idx0) (BTree.get 12 tsHiHi idx0)
    aLoS aHiS (BTree.get 12 tsLoLo idx0) (BTree.get 12 tsHiLo idx0) s2
  let idx2 := basisIdx n1 at_ (dt - 1)
  accumPosOnly (1 ≤ at_ && 1 ≤ dt)
    dLoS dHiS (BTree.get 12 tsLoHi idx2) (BTree.get 12 tsHiHi idx2) s3

/-- Flush a completed orbit `oid` against bucket-flow arrays `(dPlusB, dMinusB)` in 3 GMP ops! -/
def flushOrbitHalf4x5 (NB H : ℕ) (dPlusB dMinusB : List ℕ)
    (oid posAcc negAcc totPos totNeg : ℕ) : Bool :=
  if oid == 0 then true
  else
    let b  := oid / 256
    let lo := oid % 256
    let dp := bucketSlice96 H lo (dPlusB.getD b 0)
    let dm := bucketSlice96 H lo (dMinusB.getD b 0)
    let T  := topMask96 H
    let A  := posAcc + dm
    let B  := negAcc + dp
    (oid < NB * 256) &&
    (totPos < (1 <<< 52)) && (totNeg < (1 <<< 52)) &&
    ((dp &&& guard90Mask96 H) == 0) && ((dm &&& guard90Mask96 H) == 0) &&
    (A ≤ T + B) && (((T + B - A) &&& T) == T)

/-- Check that every skipped orbit `k ∈ [loOid, hiOid)` has `dm == 0` in `dMinusB`. -/
def checkSkippedZeroDm (H : ℕ) (dMinusB : List ℕ) (loOid hiOid : ℕ) : Bool :=
  (List.range (hiOid - loOid)).all fun d =>
    let oid := loOid + d
    if oid == 0 then true
    else bucketSlice96 H (oid % 256) (dMinusB.getD (oid / 256) 0) == 0

/-- Fold across all runs (sorted by `oid`), flushing each orbit and checking skipped orbits have `dm = 0`. -/
def checkStepHistAux (st : QuadStep4x5) (NB H : ℕ)
    (tpLoLo tpLoHi tpHiLo tpHiHi tsLoLo tsLoHi tsHiLo tsHiHi : BTree ℕ)
    (dPlusB dMinusB : List ℕ)
    (curOid posAcc negAcc totPos totNeg : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] =>
    flushOrbitHalf4x5 NB H dPlusB dMinusB curOid posAcc negAcc totPos totNeg &&
    checkSkippedZeroDm H dMinusB (curOid + 1) (NB * 256)
  | run :: rest =>
    let key := run.1
    let oid := runOid key
    if !(runN1 key ≤ 20 && runAt key ≤ 12 && runDt key ≤ runAt key) then false
    else if oid == curOid then
      if oid == 0 then
        checkStepHistAux st NB H tpLoLo tpLoHi tpHiLo tpHiHi tsLoLo tsLoHi tsHiLo tsHiHi
          dPlusB dMinusB curOid posAcc negAcc totPos totNeg rest
      else
        let (p', n', tp', tn') := accumRunHalf4x5 st tpLoLo tpLoHi tpHiLo tpHiHi tsLoLo tsLoHi tsHiLo tsHiHi
          run posAcc negAcc totPos totNeg
        checkStepHistAux st NB H tpLoLo tpLoHi tpHiLo tpHiHi tsLoLo tsLoHi tsHiLo tsHiHi
          dPlusB dMinusB curOid p' n' tp' tn' rest
    else if curOid < oid then
      flushOrbitHalf4x5 NB H dPlusB dMinusB curOid posAcc negAcc totPos totNeg &&
      checkSkippedZeroDm H dMinusB (curOid + 1) oid &&
      let (p', n', tp', tn') := accumRunHalf4x5 st tpLoLo tpLoHi tpHiLo tpHiHi tsLoLo tsLoHi tsHiLo tsHiHi
        run 0 0 0 0
      checkStepHistAux st NB H tpLoLo tpLoHi tpHiLo tpHiHi tsLoLo tsLoHi tsHiLo tsHiHi
        dPlusB dMinusB oid p' n' tp' tn' rest
    else false

def checkStepHistHalf4x5 (st : QuadStep4x5) (NB H : ℕ)
    (tpLoLo tpLoHi tpHiLo tpHiHi tsLoLo tsLoHi tsHiLo tsHiHi : BTree ℕ)
    (dPlusB dMinusB : List ℕ) (allRuns : List (ℕ × ℕ × ℕ)) : Bool :=
  checkStepHistAux st NB H tpLoLo tpLoHi tpHiLo tpHiHi tsLoLo tsLoHi tsHiLo tsHiHi
    dPlusB dMinusB 0 0 0 0 0 allRuns

/-! ### Part 5: Active Poset Edge Verifier (`checkFlowEdges4x5`) -/

/-- Precomputed boundary flip permutations for the 4×5 tile (`B = 14`). -/
def flipPerm4x5 (f : Fin 4) : List ℕ :=
  match f.val with
  | 0 => flipPerm 4 5 0
  | 1 => flipPerm 4 5 1
  | 2 => flipPerm 4 5 2
  | _ => flipPerm 4 5 3

theorem flipPerm4x5_eq (f : Fin 4) : flipPerm4x5 f = flipPerm 4 5 f := by
  fin_cases f <;> rfl

def checkFlipPartLeAny4x5 (C₁ C₂ : ℕ) : Bool :=
  checkFlipPartLe 14 (flipPerm4x5 0) C₁ C₂ ||
  checkFlipPartLe 14 (flipPerm4x5 1) C₁ C₂ ||
  checkFlipPartLe 14 (flipPerm4x5 2) C₁ C₂ ||
  checkFlipPartLe 14 (flipPerm4x5 3) C₁ C₂

theorem orbitVal_le_of_checkFlipPartLeAny4x5 {g : TileCfg 4 5 → ℝ}
    (hg0 : ∀ τ, 0 ≤ g τ) {C₁ C₂ : ℕ}
    (hchk : checkFlipPartLeAny4x5 C₁ C₂ = true) :
    orbitVal 4 5 g C₁ ≤ orbitVal 4 5 g C₂ := by
  unfold checkFlipPartLeAny4x5 at hchk
  simp only [Bool.or_eq_true] at hchk
  have hlen : (bdyList 4 5).length = 14 := by decide
  rcases hchk with ((h0 | h1) | h2) | h3
  · rw [flipPerm4x5_eq 0, ← hlen] at h0; exact orbitVal_le_of_checkFlipPartLe hg0 h0
  · rw [flipPerm4x5_eq 1, ← hlen] at h1; exact orbitVal_le_of_checkFlipPartLe hg0 h1
  · rw [flipPerm4x5_eq 2, ← hlen] at h2; exact orbitVal_le_of_checkFlipPartLe hg0 h2
  · rw [flipPerm4x5_eq 3, ← hlen] at h3; exact orbitVal_le_of_checkFlipPartLe hg0 h3

/-- Check that every edge `(bU, bV, loU, loV)` in `blocks` is a valid `D₂`-orbit poset edge. -/
def checkFlowEdges4x5 (orbCodeTree : BTree ℕ) (S : ℕ)
    (blocks : List (ℕ × ℕ × List (ℕ × ℕ × ℕ))) : Bool :=
  blocks.all fun blk =>
    blk.2.2.all fun e =>
      checkFlipPartLeAny4x5
        (BTree.get 16 orbCodeTree (S * blk.1 + e.1))
        (BTree.get 16 orbCodeTree (S * blk.2.1 + e.2.1))

theorem hf_edge_of_checkFlowEdges4x5 {orbCodeTree : BTree ℕ} {NB S : ℕ}
    {blocks : List (ℕ × ℕ × List (ℕ × ℕ × ℕ))}
    (hchk : checkFlowEdges4x5 orbCodeTree S blocks = true)
    (g : TileCfg 4 5 → ℝ) (hg0 : ∀ τ, 0 ≤ g τ) :
    let f : Fin (NB * S) → ℝ := fun v => orbitVal 4 5 g (BTree.get 16 orbCodeTree v.val)
    ∀ blk ∈ blocks, ∀ e ∈ blk.2.2,
      (hu : S * blk.1 + e.1 < NB * S) → (hv : S * blk.2.1 + e.2.1 < NB * S) →
      f ⟨S * blk.1 + e.1, hu⟩ ≤ f ⟨S * blk.2.1 + e.2.1, hv⟩ := by
  intro f blk hblk e he hu hv
  unfold checkFlowEdges4x5 at hchk
  simp only [List.all_eq_true] at hchk
  exact orbitVal_le_of_checkFlipPartLeAny4x5 hg0 (hchk blk hblk e he)


/-! ### Part 6: Soundness of `checkStepBasisHalf4x5`, `checkStepHistHalf4x5` & Master Theorem -/

private theorem evalHomog_eq_sum_range53 (P : List ℤ) (hlen : P.length = 53) (x : ℝ) :
    evalHomog P x = ∑ m ∈ Finset.range 53, (P.getD m 0 : ℝ) * (x ^ m * (1 - x) ^ (52 - m)) := by
  cases P with
  | nil => simp at hlen
  | cons a t =>
    have hlen' : (a :: t).length = 53 := hlen
    unfold evalHomog
    dsimp only
    rw [hlen', show 53 - 1 = 52 by rfl]
    have hgen : ∀ (L : List ℤ) (k : ℕ),
        ((L.zipIdx k).map fun p => (p.1 : ℝ) * x ^ p.2 * (1 - x) ^ (52 - p.2)).sum =
        ∑ j ∈ Finset.range L.length, (L.getD j 0 : ℝ) * (x ^ (k + j) * (1 - x) ^ (52 - (k + j))) := by
      intro L; induction L with
      | nil => intro k; simp
      | cons a t ih =>
        intro k
        simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_cons,
          Finset.sum_range_succ', add_zero, List.getD_cons_zero, List.getD_cons_succ]
        rw [ih (k + 1)]
        have hshift : ∑ j ∈ Finset.range t.length,
            (t.getD j 0 : ℝ) * (x ^ (k + 1 + j) * (1 - x) ^ (52 - (k + 1 + j))) =
            ∑ j ∈ Finset.range t.length,
            (t.getD j 0 : ℝ) * (x ^ (k + (j + 1)) * (1 - x) ^ (52 - (k + (j + 1)))) := by
          apply Finset.sum_congr rfl; intro j _
          rw [show k + 1 + j = k + (j + 1) by omega]
        rw [hshift]; ring
    have h0 := hgen (a :: t) 0
    rw [hlen'] at h0
    simpa [mul_assoc] using h0

/-- Exact degree-52 mode coefficient `m ∈ [0, 52]` for a packed run `(key, len, sums)`. -/
def runModeCoeff (st : QuadStep4x5) (run : ℕ × ℕ × ℕ) (m : ℕ) : ℝ :=
  let key  := run.1
  let sums := run.2.2
  let n1   := runN1 key
  let at_  := runAt key
  let dt   := runDt key
  let sM   := lane 16 0 sums
  let cLoS := lane 16 1 sums * st.uLo 0 + lane 16 2 sums * st.uLo 1 + lane 16 3 sums * st.uLo 2 +
              lane 16 4 sums * st.uLo 3 + lane 16 5 sums * st.uLo 4 + lane 16 6 sums * st.uLo 5
  let cHiS := lane 16 1 sums * st.uHi 0 + lane 16 2 sums * st.uHi 1 + lane 16 3 sums * st.uHi 2 +
              lane 16 4 sums * st.uHi 3 + lane 16 5 sums * st.uHi 4 + lane 16 6 sums * st.uHi 5
  let aLoS := lane 16 7 sums * st.wLo 0 + lane 16 8 sums * st.wLo 1 +
              lane 16 9 sums * st.wLo 2 + lane 16 10 sums * st.wLo 3
  let aHiS := lane 16 7 sums * st.wHi 0 + lane 16 8 sums * st.wHi 1 +
              lane 16 9 sums * st.wHi 2 + lane 16 10 sums * st.wHi 3
  let dLoS := lane 16 11 sums * st.wLo 0 + lane 16 12 sums * st.wLo 1 +
              lane 16 13 sums * st.wLo 2 + lane 16 14 sums * st.wLo 3
  let dHiS := lane 16 11 sums * st.wHi 0 + lane 16 12 sums * st.wHi 1 +
              lane 16 13 sums * st.wHi 2 + lane 16 14 sums * st.wHi 3
  (if n1 ≤ 19 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
    ((sM * st.cLo : ℕ) : ℝ) * ((tpLoPoly st n1 at_ dt).getD m 0 : ℝ) +
    ((sM * st.cHi : ℕ) : ℝ) * ((tpHiPoly st n1 at_ dt).getD m 0 : ℝ) -
    ((cLoS : ℕ) : ℝ) * ((tpLoPoly st n1 at_ dt).getD m 0 : ℝ) -
    ((cHiS : ℕ) : ℝ) * ((tpHiPoly st n1 at_ dt).getD m 0 : ℝ)
   else 0) +
  (if 1 ≤ n1 ∧ n1 ≤ 20 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
    -((cLoS : ℕ) : ℝ) * ((tpLoPoly st (n1 - 1) at_ dt).getD m 0 : ℝ) -
    ((cHiS : ℕ) : ℝ) * ((tpHiPoly st (n1 - 1) at_ dt).getD m 0 : ℝ)
   else 0) +
  (if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ dt < at_ then
    ((dLoS : ℕ) : ℝ) * ((tsLoPoly st n1 at_ dt).getD m 0 : ℝ) +
    ((dHiS : ℕ) : ℝ) * ((tsHiPoly st n1 at_ dt).getD m 0 : ℝ) -
    ((aLoS : ℕ) : ℝ) * ((tsLoPoly st n1 at_ dt).getD m 0 : ℝ) -
    ((aHiS : ℕ) : ℝ) * ((tsHiPoly st n1 at_ dt).getD m 0 : ℝ)
   else 0) +
  (if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ 1 ≤ dt ∧ dt ≤ at_ then
    ((dLoS : ℕ) : ℝ) * ((tsLoPoly st n1 at_ (dt - 1)).getD m 0 : ℝ) +
    ((dHiS : ℕ) : ℝ) * ((tsHiPoly st n1 at_ (dt - 1)).getD m 0 : ℝ)
   else 0)

theorem runEval4x5_eq_sum_mode (orbCodeTree : BTree ℕ) (g : TileCfg 4 5 → ℝ)
    (st : QuadStep4x5) (x : ℝ) (run : ℕ × ℕ × ℕ) :
    runEval4x5 orbCodeTree g (stepΦm st x) (stepΦc st x) (stepΦa st x) (stepΦd st x) run =
    orbitVal 4 5 g (BTree.get 16 orbCodeTree (runOid run.1)) *
      ∑ m ∈ Finset.range 53, runModeCoeff st run m * (x ^ m * (1 - x) ^ (52 - m)) := by
  unfold runEval4x5
  dsimp only
  refine congrArg (_ * ·) ?_
  set n1 := runN1 run.1
  set at_ := runAt run.1
  set dt := runDt run.1
  set sums := run.2.2
  have hfin6 : ∀ f : Fin 6 → ℝ, ∑ r : Fin 6, f r = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
    intro f; simp [Fin.sum_univ_succ]; ring
  have hfin4 : ∀ f : Fin 4 → ℝ, ∑ j : Fin 4, f j = f 0 + f 1 + f 2 + f 3 := by
    intro f; simp [Fin.sum_univ_succ]; ring
  rw [hfin6, hfin4, hfin4]
  unfold stepΦm stepΦc stepΦa stepΦd runModeCoeff
  dsimp only [n1, at_, dt, sums]
  have hT1 : (if n1 ≤ 19 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
      ((lane 16 0 sums * st.cLo : ℕ) : ℝ) * evalHomog (tpLoPoly st n1 at_ dt) x +
      ((lane 16 0 sums * st.cHi : ℕ) : ℝ) * evalHomog (tpHiPoly st n1 at_ dt) x -
      (((lane 16 1 sums * st.uLo 0 + lane 16 2 sums * st.uLo 1 + lane 16 3 sums * st.uLo 2 +
         lane 16 4 sums * st.uLo 3 + lane 16 5 sums * st.uLo 4 + lane 16 6 sums * st.uLo 5 : ℕ) : ℝ)) *
        evalHomog (tpLoPoly st n1 at_ dt) x -
      (((lane 16 1 sums * st.uHi 0 + lane 16 2 sums * st.uHi 1 + lane 16 3 sums * st.uHi 2 +
         lane 16 4 sums * st.uHi 3 + lane 16 5 sums * st.uHi 4 + lane 16 6 sums * st.uHi 5 : ℕ) : ℝ)) *
        evalHomog (tpHiPoly st n1 at_ dt) x
    else 0) =
    ∑ m ∈ Finset.range 53,
      (if n1 ≤ 19 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
        ((lane 16 0 sums * st.cLo : ℕ) : ℝ) * ((tpLoPoly st n1 at_ dt).getD m 0 : ℝ) +
        ((lane 16 0 sums * st.cHi : ℕ) : ℝ) * ((tpHiPoly st n1 at_ dt).getD m 0 : ℝ) -
        (((lane 16 1 sums * st.uLo 0 + lane 16 2 sums * st.uLo 1 + lane 16 3 sums * st.uLo 2 +
           lane 16 4 sums * st.uLo 3 + lane 16 5 sums * st.uLo 4 + lane 16 6 sums * st.uLo 5 : ℕ) : ℝ)) *
          ((tpLoPoly st n1 at_ dt).getD m 0 : ℝ) -
        (((lane 16 1 sums * st.uHi 0 + lane 16 2 sums * st.uHi 1 + lane 16 3 sums * st.uHi 2 +
           lane 16 4 sums * st.uHi 3 + lane 16 5 sums * st.uHi 4 + lane 16 6 sums * st.uHi 5 : ℕ) : ℝ)) *
          ((tpHiPoly st n1 at_ dt).getD m 0 : ℝ)
      else 0) * (x ^ m * (1 - x) ^ (52 - m)) := by
    split_ifs with h
    · rw [evalHomog_eq_sum_range53 _ (tpLoPoly_length st h.1 h.2.1 h.2.2),
          evalHomog_eq_sum_range53 _ (tpHiPoly_length st h.1 h.2.1 h.2.2)]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro m _; ring
    · simp
  have hT2 : (if 1 ≤ n1 ∧ n1 ≤ 20 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
      -(((lane 16 1 sums * st.uLo 0 + lane 16 2 sums * st.uLo 1 + lane 16 3 sums * st.uLo 2 +
          lane 16 4 sums * st.uLo 3 + lane 16 5 sums * st.uLo 4 + lane 16 6 sums * st.uLo 5 : ℕ) : ℝ)) *
        evalHomog (tpLoPoly st (n1 - 1) at_ dt) x -
      (((lane 16 1 sums * st.uHi 0 + lane 16 2 sums * st.uHi 1 + lane 16 3 sums * st.uHi 2 +
         lane 16 4 sums * st.uHi 3 + lane 16 5 sums * st.uHi 4 + lane 16 6 sums * st.uHi 5 : ℕ) : ℝ)) *
        evalHomog (tpHiPoly st (n1 - 1) at_ dt) x
    else 0) =
    ∑ m ∈ Finset.range 53,
      (if 1 ≤ n1 ∧ n1 ≤ 20 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
        -(((lane 16 1 sums * st.uLo 0 + lane 16 2 sums * st.uLo 1 + lane 16 3 sums * st.uLo 2 +
            lane 16 4 sums * st.uLo 3 + lane 16 5 sums * st.uLo 4 + lane 16 6 sums * st.uLo 5 : ℕ) : ℝ)) *
          ((tpLoPoly st (n1 - 1) at_ dt).getD m 0 : ℝ) -
        (((lane 16 1 sums * st.uHi 0 + lane 16 2 sums * st.uHi 1 + lane 16 3 sums * st.uHi 2 +
           lane 16 4 sums * st.uHi 3 + lane 16 5 sums * st.uHi 4 + lane 16 6 sums * st.uHi 5 : ℕ) : ℝ)) *
          ((tpHiPoly st (n1 - 1) at_ dt).getD m 0 : ℝ)
      else 0) * (x ^ m * (1 - x) ^ (52 - m)) := by
    split_ifs with h
    · rw [evalHomog_eq_sum_range53 _ (tpLoPoly_length st (by omega) h.2.2.1 h.2.2.2),
          evalHomog_eq_sum_range53 _ (tpHiPoly_length st (by omega) h.2.2.1 h.2.2.2)]
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro m _; ring
    · simp
  have hT3 : (if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ dt < at_ then
      (((lane 16 11 sums * st.wLo 0 + lane 16 12 sums * st.wLo 1 +
         lane 16 13 sums * st.wLo 2 + lane 16 14 sums * st.wLo 3 : ℕ) : ℝ)) *
        evalHomog (tsLoPoly st n1 at_ dt) x +
      (((lane 16 11 sums * st.wHi 0 + lane 16 12 sums * st.wHi 1 +
         lane 16 13 sums * st.wHi 2 + lane 16 14 sums * st.wHi 3 : ℕ) : ℝ)) *
        evalHomog (tsHiPoly st n1 at_ dt) x -
      (((lane 16 7 sums * st.wLo 0 + lane 16 8 sums * st.wLo 1 +
         lane 16 9 sums * st.wLo 2 + lane 16 10 sums * st.wLo 3 : ℕ) : ℝ)) *
        evalHomog (tsLoPoly st n1 at_ dt) x -
      (((lane 16 7 sums * st.wHi 0 + lane 16 8 sums * st.wHi 1 +
         lane 16 9 sums * st.wHi 2 + lane 16 10 sums * st.wHi 3 : ℕ) : ℝ)) *
        evalHomog (tsHiPoly st n1 at_ dt) x
    else 0) =
    ∑ m ∈ Finset.range 53,
      (if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ dt < at_ then
        (((lane 16 11 sums * st.wLo 0 + lane 16 12 sums * st.wLo 1 +
           lane 16 13 sums * st.wLo 2 + lane 16 14 sums * st.wLo 3 : ℕ) : ℝ)) *
          ((tsLoPoly st n1 at_ dt).getD m 0 : ℝ) +
        (((lane 16 11 sums * st.wHi 0 + lane 16 12 sums * st.wHi 1 +
           lane 16 13 sums * st.wHi 2 + lane 16 14 sums * st.wHi 3 : ℕ) : ℝ)) *
          ((tsHiPoly st n1 at_ dt).getD m 0 : ℝ) -
        (((lane 16 7 sums * st.wLo 0 + lane 16 8 sums * st.wLo 1 +
           lane 16 9 sums * st.wLo 2 + lane 16 10 sums * st.wLo 3 : ℕ) : ℝ)) *
          ((tsLoPoly st n1 at_ dt).getD m 0 : ℝ) -
        (((lane 16 7 sums * st.wHi 0 + lane 16 8 sums * st.wHi 1 +
           lane 16 9 sums * st.wHi 2 + lane 16 10 sums * st.wHi 3 : ℕ) : ℝ)) *
          ((tsHiPoly st n1 at_ dt).getD m 0 : ℝ)
      else 0) * (x ^ m * (1 - x) ^ (52 - m)) := by
    split_ifs with h
    · rw [evalHomog_eq_sum_range53 _ (tsLoPoly_length st h.1 h.2.1 h.2.2.1 (by omega)),
          evalHomog_eq_sum_range53 _ (tsHiPoly_length st h.1 h.2.1 h.2.2.1 (by omega))]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro m _; ring
    · simp
  have hT4 : (if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ 1 ≤ dt ∧ dt ≤ at_ then
      (((lane 16 11 sums * st.wLo 0 + lane 16 12 sums * st.wLo 1 +
         lane 16 13 sums * st.wLo 2 + lane 16 14 sums * st.wLo 3 : ℕ) : ℝ)) *
        evalHomog (tsLoPoly st n1 at_ (dt - 1)) x +
      (((lane 16 11 sums * st.wHi 0 + lane 16 12 sums * st.wHi 1 +
         lane 16 13 sums * st.wHi 2 + lane 16 14 sums * st.wHi 3 : ℕ) : ℝ)) *
        evalHomog (tsHiPoly st n1 at_ (dt - 1)) x
    else 0) =
    ∑ m ∈ Finset.range 53,
      (if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ 1 ≤ dt ∧ dt ≤ at_ then
        (((lane 16 11 sums * st.wLo 0 + lane 16 12 sums * st.wLo 1 +
           lane 16 13 sums * st.wLo 2 + lane 16 14 sums * st.wLo 3 : ℕ) : ℝ)) *
          ((tsLoPoly st n1 at_ (dt - 1)).getD m 0 : ℝ) +
        (((lane 16 11 sums * st.wHi 0 + lane 16 12 sums * st.wHi 1 +
           lane 16 13 sums * st.wHi 2 + lane 16 14 sums * st.wHi 3 : ℕ) : ℝ)) *
          ((tsHiPoly st n1 at_ (dt - 1)).getD m 0 : ℝ)
      else 0) * (x ^ m * (1 - x) ^ (52 - m)) := by
    split_ifs with h
    · rw [evalHomog_eq_sum_range53 _ (tsLoPoly_length st h.1 h.2.1 h.2.2.1 (by omega)),
          evalHomog_eq_sum_range53 _ (tsHiPoly_length st h.1 h.2.1 h.2.2.1 (by omega))]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro m _; ring
    · simp
  have hcomb : ∀ A1 A2 A3 A4 : ℕ → ℝ,
      (∑ m ∈ Finset.range 53, A1 m * (x ^ m * (1 - x) ^ (52 - m))) +
      (∑ m ∈ Finset.range 53, A2 m * (x ^ m * (1 - x) ^ (52 - m))) +
      (∑ m ∈ Finset.range 53, A3 m * (x ^ m * (1 - x) ^ (52 - m))) +
      (∑ m ∈ Finset.range 53, A4 m * (x ^ m * (1 - x) ^ (52 - m))) =
      ∑ m ∈ Finset.range 53, (A1 m + A2 m + A3 m + A4 m) * (x ^ m * (1 - x) ^ (52 - m)) := by
    intro A1 A2 A3 A4
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro m _; ring
  rw [← hcomb, ← hT1, ← hT2, ← hT3, ← hT4]
  set p1L := evalHomog (tpLoPoly st n1 at_ dt) x
  set p1H := evalHomog (tpHiPoly st n1 at_ dt) x
  set p2L := evalHomog (tpLoPoly st (n1 - 1) at_ dt) x
  set p2H := evalHomog (tpHiPoly st (n1 - 1) at_ dt) x
  set s3L := evalHomog (tsLoPoly st n1 at_ dt) x
  set s3H := evalHomog (tsHiPoly st n1 at_ dt) x
  set s4L := evalHomog (tsLoPoly st n1 at_ (dt - 1)) x
  set s4H := evalHomog (tsHiPoly st n1 at_ (dt - 1)) x
  have h1 : (lane 16 0 sums : ℝ) * (if n1 ≤ 19 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
        (st.cLo : ℝ) * p1L + (st.cHi : ℝ) * p1H else 0) -
      ((lane 16 1 sums : ℝ) * (if n1 ≤ 19 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
          (st.uLo 0 : ℝ) * p1L + (st.uHi 0 : ℝ) * p1H else 0) +
       (lane 16 2 sums : ℝ) * (if n1 ≤ 19 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
          (st.uLo 1 : ℝ) * p1L + (st.uHi 1 : ℝ) * p1H else 0) +
       (lane 16 3 sums : ℝ) * (if n1 ≤ 19 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
          (st.uLo 2 : ℝ) * p1L + (st.uHi 2 : ℝ) * p1H else 0) +
       (lane 16 4 sums : ℝ) * (if n1 ≤ 19 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
          (st.uLo 3 : ℝ) * p1L + (st.uHi 3 : ℝ) * p1H else 0) +
       (lane 16 5 sums : ℝ) * (if n1 ≤ 19 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
          (st.uLo 4 : ℝ) * p1L + (st.uHi 4 : ℝ) * p1H else 0) +
       (lane 16 6 sums : ℝ) * (if n1 ≤ 19 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
          (st.uLo 5 : ℝ) * p1L + (st.uHi 5 : ℝ) * p1H else 0)) =
      if n1 ≤ 19 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
        ((lane 16 0 sums * st.cLo : ℕ) : ℝ) * p1L + ((lane 16 0 sums * st.cHi : ℕ) : ℝ) * p1H -
        (((lane 16 1 sums * st.uLo 0 + lane 16 2 sums * st.uLo 1 + lane 16 3 sums * st.uLo 2 +
           lane 16 4 sums * st.uLo 3 + lane 16 5 sums * st.uLo 4 + lane 16 6 sums * st.uLo 5 : ℕ) : ℝ)) * p1L -
        (((lane 16 1 sums * st.uHi 0 + lane 16 2 sums * st.uHi 1 + lane 16 3 sums * st.uHi 2 +
           lane 16 4 sums * st.uHi 3 + lane 16 5 sums * st.uHi 4 + lane 16 6 sums * st.uHi 5 : ℕ) : ℝ)) * p1H
      else 0 := by split_ifs <;> (push_cast; ring)
  have h2 : -((lane 16 1 sums : ℝ) * (if 1 ≤ n1 ∧ n1 ≤ 20 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
          (st.uLo 0 : ℝ) * p2L + (st.uHi 0 : ℝ) * p2H else 0) +
      (lane 16 2 sums : ℝ) * (if 1 ≤ n1 ∧ n1 ≤ 20 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
          (st.uLo 1 : ℝ) * p2L + (st.uHi 1 : ℝ) * p2H else 0) +
      (lane 16 3 sums : ℝ) * (if 1 ≤ n1 ∧ n1 ≤ 20 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
          (st.uLo 2 : ℝ) * p2L + (st.uHi 2 : ℝ) * p2H else 0) +
      (lane 16 4 sums : ℝ) * (if 1 ≤ n1 ∧ n1 ≤ 20 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
          (st.uLo 3 : ℝ) * p2L + (st.uHi 3 : ℝ) * p2H else 0) +
      (lane 16 5 sums : ℝ) * (if 1 ≤ n1 ∧ n1 ≤ 20 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
          (st.uLo 4 : ℝ) * p2L + (st.uHi 4 : ℝ) * p2H else 0) +
      (lane 16 6 sums : ℝ) * (if 1 ≤ n1 ∧ n1 ≤ 20 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
          (st.uLo 5 : ℝ) * p2L + (st.uHi 5 : ℝ) * p2H else 0)) =
      if 1 ≤ n1 ∧ n1 ≤ 20 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
        -(((lane 16 1 sums * st.uLo 0 + lane 16 2 sums * st.uLo 1 + lane 16 3 sums * st.uLo 2 +
            lane 16 4 sums * st.uLo 3 + lane 16 5 sums * st.uLo 4 + lane 16 6 sums * st.uLo 5 : ℕ) : ℝ)) * p2L -
        (((lane 16 1 sums * st.uHi 0 + lane 16 2 sums * st.uHi 1 + lane 16 3 sums * st.uHi 2 +
           lane 16 4 sums * st.uHi 3 + lane 16 5 sums * st.uHi 4 + lane 16 6 sums * st.uHi 5 : ℕ) : ℝ)) * p2H
      else 0 := by split_ifs <;> (push_cast; ring)
  have h3 : (lane 16 11 sums : ℝ) * (if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ dt < at_ then
          (st.wLo 0 : ℝ) * s3L + (st.wHi 0 : ℝ) * s3H else 0) +
      (lane 16 12 sums : ℝ) * (if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ dt < at_ then
          (st.wLo 1 : ℝ) * s3L + (st.wHi 1 : ℝ) * s3H else 0) +
      (lane 16 13 sums : ℝ) * (if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ dt < at_ then
          (st.wLo 2 : ℝ) * s3L + (st.wHi 2 : ℝ) * s3H else 0) +
      (lane 16 14 sums : ℝ) * (if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ dt < at_ then
          (st.wLo 3 : ℝ) * s3L + (st.wHi 3 : ℝ) * s3H else 0) +
      -((lane 16 7 sums : ℝ) * (if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ dt < at_ then
          (st.wLo 0 : ℝ) * s3L + (st.wHi 0 : ℝ) * s3H else 0) +
       (lane 16 8 sums : ℝ) * (if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ dt < at_ then
          (st.wLo 1 : ℝ) * s3L + (st.wHi 1 : ℝ) * s3H else 0) +
       (lane 16 9 sums : ℝ) * (if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ dt < at_ then
          (st.wLo 2 : ℝ) * s3L + (st.wHi 2 : ℝ) * s3H else 0) +
       (lane 16 10 sums : ℝ) * (if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ dt < at_ then
          (st.wLo 3 : ℝ) * s3L + (st.wHi 3 : ℝ) * s3H else 0)) =
      if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ dt < at_ then
        (((lane 16 11 sums * st.wLo 0 + lane 16 12 sums * st.wLo 1 +
           lane 16 13 sums * st.wLo 2 + lane 16 14 sums * st.wLo 3 : ℕ) : ℝ)) * s3L +
        (((lane 16 11 sums * st.wHi 0 + lane 16 12 sums * st.wHi 1 +
           lane 16 13 sums * st.wHi 2 + lane 16 14 sums * st.wHi 3 : ℕ) : ℝ)) * s3H -
        (((lane 16 7 sums * st.wLo 0 + lane 16 8 sums * st.wLo 1 +
           lane 16 9 sums * st.wLo 2 + lane 16 10 sums * st.wLo 3 : ℕ) : ℝ)) * s3L -
        (((lane 16 7 sums * st.wHi 0 + lane 16 8 sums * st.wHi 1 +
           lane 16 9 sums * st.wHi 2 + lane 16 10 sums * st.wHi 3 : ℕ) : ℝ)) * s3H
      else 0 := by split_ifs <;> (push_cast; ring)
  have h4 : (lane 16 11 sums : ℝ) * (if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ 1 ≤ dt ∧ dt ≤ at_ then
          (st.wLo 0 : ℝ) * s4L + (st.wHi 0 : ℝ) * s4H else 0) +
      (lane 16 12 sums : ℝ) * (if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ 1 ≤ dt ∧ dt ≤ at_ then
          (st.wLo 1 : ℝ) * s4L + (st.wHi 1 : ℝ) * s4H else 0) +
      (lane 16 13 sums : ℝ) * (if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ 1 ≤ dt ∧ dt ≤ at_ then
          (st.wLo 2 : ℝ) * s4L + (st.wHi 2 : ℝ) * s4H else 0) +
      (lane 16 14 sums : ℝ) * (if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ 1 ≤ dt ∧ dt ≤ at_ then
          (st.wLo 3 : ℝ) * s4L + (st.wHi 3 : ℝ) * s4H else 0) =
      if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ 1 ≤ dt ∧ dt ≤ at_ then
        (((lane 16 11 sums * st.wLo 0 + lane 16 12 sums * st.wLo 1 +
           lane 16 13 sums * st.wLo 2 + lane 16 14 sums * st.wLo 3 : ℕ) : ℝ)) * s4L +
        (((lane 16 11 sums * st.wHi 0 + lane 16 12 sums * st.wHi 1 +
           lane 16 13 sums * st.wHi 2 + lane 16 14 sums * st.wHi 3 : ℕ) : ℝ)) * s4H
      else 0 := by split_ifs <;> (push_cast; ring)
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 6).val = 3 from rfl,
    show (4 : Fin 6).val = 4 from rfl, show (5 : Fin 6).val = 5 from rfl,
    show (3 : Fin 4).val = 3 from rfl, Nat.add_zero, Nat.reduceAdd]
  rw [← h1, ← h2, ← h3, ← h4]
  ring

/-! #### 96-bit No-Carry Lane Arithmetic Lemmas -/

private theorem lane_add_of_no_carry {W H a b : ℕ}
    (ha : a < 2 ^ (W * H)) (hb : b < 2 ^ (W * H))
    (hnc : ∀ m < H, lane W m a + lane W m b < 2 ^ W) :
    a + b < 2 ^ (W * H) ∧ ∀ m < H, lane W m (a + b) = lane W m a + lane W m b := by
  have hgen : ∀ k ≤ H,
      a % 2 ^ (W * k) + b % 2 ^ (W * k) < 2 ^ (W * k) ∧
      (∀ m < k, lane W m (a + b) = lane W m a + lane W m b) := by
    intro k hk; induction k with
    | zero => simp [Nat.mod_one]
    | succ j ih =>
      obtain ⟨hmod_j, hlanes_j⟩ := ih (by omega)
      have hj : lane W j a + lane W j b < 2 ^ W := hnc j (by omega)
      have ha_s : a % 2 ^ (W * (j + 1)) = a % 2 ^ (W * j) + lane W j a * 2 ^ (W * j) := by
        rw [show W * (j + 1) = W * j + W by ring, mod_pow_add]
        congr 1; unfold lane; rw [Nat.shiftRight_eq_div_pow, show (1 <<< W) = 2 ^ W from by rw [Nat.shiftLeft_eq, one_mul]]
      have hb_s : b % 2 ^ (W * (j + 1)) = b % 2 ^ (W * j) + lane W j b * 2 ^ (W * j) := by
        rw [show W * (j + 1) = W * j + W by ring, mod_pow_add]
        congr 1; unfold lane; rw [Nat.shiftRight_eq_div_pow, show (1 <<< W) = 2 ^ W from by rw [Nat.shiftLeft_eq, one_mul]]
      have hmod_next : a % 2 ^ (W * (j + 1)) + b % 2 ^ (W * (j + 1)) < 2 ^ (W * (j + 1)) := by
        rw [ha_s, hb_s, show W * (j + 1) = W * j + W by ring, pow_add]
        calc a % 2 ^ (W * j) + lane W j a * 2 ^ (W * j) + (b % 2 ^ (W * j) + lane W j b * 2 ^ (W * j))
            = (a % 2 ^ (W * j) + b % 2 ^ (W * j)) + (lane W j a + lane W j b) * 2 ^ (W * j) := by ring
          _ < 2 ^ (W * j) + (lane W j a + lane W j b) * 2 ^ (W * j) := by omega
          _ = (lane W j a + lane W j b + 1) * 2 ^ (W * j) := by ring
          _ ≤ 2 ^ W * 2 ^ (W * j) := Nat.mul_le_mul_right _ (by omega)
          _ = 2 ^ (W * j) * 2 ^ W := mul_comm _ _
      have hdiv_j : (a + b) / 2 ^ (W * j) = a / 2 ^ (W * j) + b / 2 ^ (W * j) :=
        add_div_of_mod_lt (by positivity) hmod_j
      have hlane_j : lane W j (a + b) = lane W j a + lane W j b := by
        unfold lane
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
            show (1 <<< W) = 2 ^ W from by rw [Nat.shiftLeft_eq, one_mul], hdiv_j,
            Nat.add_mod, Nat.mod_eq_of_lt]
        have : a / 2 ^ (W * j) % 2 ^ W = lane W j a := by
          unfold lane; rw [Nat.shiftRight_eq_div_pow, show (1 <<< W) = 2 ^ W from by rw [Nat.shiftLeft_eq, one_mul]]
        have : b / 2 ^ (W * j) % 2 ^ W = lane W j b := by
          unfold lane; rw [Nat.shiftRight_eq_div_pow, show (1 <<< W) = 2 ^ W from by rw [Nat.shiftLeft_eq, one_mul]]
        omega
      refine ⟨hmod_next, fun m hm => ?_⟩
      by_cases hmj : m < j
      · exact hlanes_j m hmj
      · have : m = j := by omega
        subst this; exact hlane_j
  obtain ⟨hmodH, hlanesH⟩ := hgen H le_rfl
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmodH
  exact ⟨hmodH, hlanesH⟩

private theorem lane_mul_of_no_carry {W H c w : ℕ}
    (hw : w < 2 ^ (W * H))
    (hnc : ∀ m < H, c * lane W m w < 2 ^ W) :
    c * w < 2 ^ (W * H) ∧ ∀ m < H, lane W m (c * w) = c * lane W m w := by
  induction c with
  | zero =>
    refine ⟨by simp, fun m _ => ?_⟩
    simp [lane]
  | succ c ih =>
    obtain ⟨hcw_lt, hcw_lanes⟩ := ih (fun m hm => lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ c)) (hnc m hm))
    have hadd := lane_add_of_no_carry hcw_lt hw (fun m hm => by
      rw [hcw_lanes m hm, show c * lane W m w + lane W m w = (c + 1) * lane W m w by ring]
      exact hnc m hm)
    rw [show (c + 1) * w = c * w + w by ring]
    exact ⟨hadd.1, fun m hm => by rw [hadd.2 m hm, hcw_lanes m hm]; ring⟩

private theorem lane_lt_pow90_of_guard90 {H w : ℕ}
    (hw : w < 2 ^ (96 * H)) (hmask : (w &&& guard90Mask96 H) = 0) :
    ∀ m < H, lane 96 m w < 2 ^ 90 := by
  intro m hm
  by_contra hge
  have hlt96 : lane 96 m w < 2 ^ 96 := by
    unfold lane; rw [show (1 <<< 96) = 2 ^ 96 from by rw [Nat.shiftLeft_eq, one_mul]]
    exact Nat.mod_lt _ (by positivity)
  have hex : ∃ j, 90 ≤ j ∧ j < 96 ∧ (lane 96 m w).testBit j = true := by
    by_contra hno
    have hlt90 : lane 96 m w < 2 ^ 90 := by
      have heq : lane 96 m w = lane 96 m w % 2 ^ 90 := by
        apply Nat.eq_of_testBit_eq; intro b
        rw [Nat.testBit_mod_two_pow]
        by_cases hb : b < 90
        · simp [hb]
        · simp only [hb, decide_false, Bool.false_and]
          by_cases hb96 : b < 96
          · exact Bool.eq_false_iff.mpr (fun ht => hno ⟨b, by omega, hb96, ht⟩)
          · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt96 (Nat.pow_le_pow_right (by omega) (by omega)))
      rw [heq]; exact Nat.mod_lt _ (by positivity)
    omega
  rcases hex with ⟨j, hj90, hj96, hbit⟩
  have hwbit : w.testBit (96 * m + j) = true := by
    unfold lane at hbit
    rw [show (1 <<< 96) = 2 ^ 96 from by rw [Nat.shiftLeft_eq, one_mul],
        Nat.testBit_mod_two_pow, Nat.testBit_shiftRight] at hbit
    simpa [hj96] using hbit
  have hgbit : (guard90Mask96 H).testBit (96 * m + j) = true := by
    have hgen : ∀ n, m < n → (guard90Mask96 n).testBit (96 * m + j) = true := by
      intro n; induction n with
      | zero => intro h0; omega
      | succ n ihn =>
        intro hmn
        unfold guard90Mask96
        have hlt_g : guard90Mask96 n < 2 ^ (96 * n) := by
          clear ihn hmn; induction n with
          | zero => simp [guard90Mask96]
          | succ r ihr =>
            unfold guard90Mask96; rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul]
            have : (2 ^ 6 - 1) * 2 ^ (96 * r + 90) + 2 ^ (96 * r) ≤ 2 ^ (96 * (r + 1)) := by
              have hpow : 2 ^ (96 * (r + 1)) = 2 ^ 6 * 2 ^ (96 * r + 90) := by
                rw [show 96 * (r + 1) = 6 + (96 * r + 90) by omega, pow_add]
              have h1 : 2 ^ (96 * r) ≤ 2 ^ (96 * r + 90) := Nat.pow_le_pow_right (by omega) (by omega)
              have h2 : 2 ^ 6 = (2 ^ 6 - 1) + 1 := by norm_num
              rw [hpow, h2, add_mul, one_mul]; omega
            omega
        have hlt_g2 : guard90Mask96 n < 2 ^ (96 * n + 90) :=
          lt_of_lt_of_le hlt_g (Nat.pow_le_pow_right (by omega) (by omega))
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, testBit_add_mul_two_pow_of_lt hlt_g2]
        by_cases hmn' : m < n
        · have hidx_lt : 96 * m + j < 96 * n + 90 := by omega
          simp [hidx_lt, ihn hmn']
        · have hmeq : m = n := by omega
          subst hmeq
          simp only [show ¬(96 * m + j < 96 * m + 90) by omega, ↓reduceIte]
          rw [Nat.testBit_two_pow_sub_one]; simp [show 96 * m + j - (96 * m + 90) < 6 by omega]
    exact hgen H hm
  have hzero := congrArg (fun z => z.testBit (96 * m + j)) hmask
  rw [Nat.testBit_and, hwbit, hgbit, Nat.zero_testBit] at hzero; cases hzero

private theorem bucketSlice96_lt (H lo bw : ℕ) : bucketSlice96 H lo bw < 2 ^ (96 * H) := by
  unfold bucketSlice96 allOnes
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by positivity)

private theorem lane_bucketSlice96 {H lo bw m : ℕ} (hm : m < H) :
    lane 96 m (bucketSlice96 H lo bw) = lane 96 (H * lo + m) bw := by
  apply Nat.eq_of_testBit_eq; intro b
  unfold lane bucketSlice96 allOnes
  rw [show (1 <<< 96) = 2 ^ 96 from by rw [Nat.shiftLeft_eq, one_mul],
      Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod,
      Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight, Nat.testBit_shiftRight,
      Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hb : b < 96
  · have hlt : 96 * m + b < 96 * H := by nlinarith
    have heq : 96 * H * lo + (96 * m + b) = 96 * (H * lo + m) + b := by ring
    simp [hb, hlt, heq]
  · simp [hb]

/-! #### Basis Table & Run Accumulation Soundness -/

private theorem checkPolyHalf96_spec {m0 H : ℕ} {Qs : List ℕ} {P : List ℤ} {bLo bHi : ℕ}
    (h : checkPolyHalf96 m0 H Qs P bLo bHi = true) :
    bLo < 2 ^ (96 * H) ∧ bHi < 2 ^ (96 * H) ∧
    (∀ m < H, lane 96 m bLo < 2 ^ 42) ∧
    (∀ m < H, lane 96 m bHi < 2 ^ 42) ∧
    (∀ m < H,
      ((lane 96 m bLo : ℕ) : ℝ) * ((Qs.getD m 0 : ℕ) : ℝ) ≤ (P.getD (m0 + m) 0 : ℝ) ∧
      (P.getD (m0 + m) 0 : ℝ) ≤ ((lane 96 m bHi : ℕ) : ℝ) * ((Qs.getD m 0 : ℕ) : ℝ)) := by
  unfold checkPolyHalf96 at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨_, _⟩, hlo⟩, hhi⟩, hall⟩
  obtain ⟨hlo_lt, hlo_l⟩ := lane_lt_pow42_of_checkWord42 hlo
  obtain ⟨hhi_lt, hhi_l⟩ := lane_lt_pow42_of_checkWord42 hhi
  refine ⟨hlo_lt, hhi_lt, hlo_l, hhi_l, fun m hm => ?_⟩
  have hm' := hall m hm
  constructor <;> exact_mod_cast (by first | exact hm'.1 | exact hm'.2)

private theorem accum_step_pos {H a w c totA : ℕ}
    (ha_lt : a < 2 ^ (96 * H)) (hw_lt : w < 2 ^ (96 * H))
    (ha_b : ∀ m < H, lane 96 m a ≤ totA * 2 ^ 42)
    (hw_b : ∀ m < H, lane 96 m w < 2 ^ 42)
    (htot : totA + c < 2 ^ 52) :
    a + c * w < 2 ^ (96 * H) ∧
    (∀ m < H, lane 96 m (a + c * w) = lane 96 m a + c * lane 96 m w) ∧
    (∀ m < H, lane 96 m (a + c * w) ≤ (totA + c) * 2 ^ 42) := by
  have hcw := lane_mul_of_no_carry (W := 96) (H := H) (c := c) hw_lt (fun m hm => by
    have h1 := hw_b m hm
    have h2 : c < 2 ^ 52 := by omega
    calc c * lane 96 m w < 2 ^ 52 * 2 ^ 42 := Nat.mul_lt_mul'' h2 h1
      _ = 2 ^ 94 := by norm_num
      _ < 2 ^ 96 := by norm_num)
  have hadd := lane_add_of_no_carry (W := 96) (H := H) ha_lt hcw.1 (fun m hm => by
    rw [hcw.2 m hm]
    have h1 := ha_b m hm
    have h2 : c * lane 96 m w ≤ c * 2 ^ 42 := Nat.mul_le_mul_left c (le_of_lt (hw_b m hm))
    have h3 : (totA + c) * 2 ^ 42 < 2 ^ 96 := by
      calc (totA + c) * 2 ^ 42 < 2 ^ 52 * 2 ^ 42 := Nat.mul_lt_mul_of_pos_right htot (by positivity)
        _ = 2 ^ 94 := by norm_num
        _ < 2 ^ 96 := by norm_num
    nlinarith)
  refine ⟨hadd.1, fun m hm => by rw [hadd.2 m hm, hcw.2 m hm], fun m hm => ?_⟩
  rw [hadd.2 m hm, hcw.2 m hm]
  have h1 := ha_b m hm
  have h2 : c * lane 96 m w ≤ c * 2 ^ 42 := Nat.mul_le_mul_left c (le_of_lt (hw_b m hm))
  nlinarith

private theorem accumBoth_mono (cond : Bool) (cP1 cP2 wP1 wP2 cN1 cN2 wN1 wN2 : ℕ)
    (s : ℕ × ℕ × ℕ × ℕ) :
    s.2.2.1 ≤ (accumBoth cond cP1 cP2 wP1 wP2 cN1 cN2 wN1 wN2 s).2.2.1 ∧
    s.2.2.2 ≤ (accumBoth cond cP1 cP2 wP1 wP2 cN1 cN2 wN1 wN2 s).2.2.2 := by
  unfold accumBoth; cases cond <;> simp <;> omega

private theorem accumNegOnly_mono (cond : Bool) (cN1 cN2 wN1 wN2 : ℕ)
    (s : ℕ × ℕ × ℕ × ℕ) :
    s.2.2.1 ≤ (accumNegOnly cond cN1 cN2 wN1 wN2 s).2.2.1 ∧
    s.2.2.2 ≤ (accumNegOnly cond cN1 cN2 wN1 wN2 s).2.2.2 := by
  unfold accumNegOnly; cases cond <;> simp <;> omega

private theorem accumPosOnly_mono (cond : Bool) (cP1 cP2 wP1 wP2 : ℕ)
    (s : ℕ × ℕ × ℕ × ℕ) :
    s.2.2.1 ≤ (accumPosOnly cond cP1 cP2 wP1 wP2 s).2.2.1 ∧
    s.2.2.2 ≤ (accumPosOnly cond cP1 cP2 wP1 wP2 s).2.2.2 := by
  unfold accumPosOnly; cases cond <;> simp <;> omega

private theorem accumRunHalf4x5_mono (st : QuadStep4x5)
    (tpLoLo tpLoHi tpHiLo tpHiHi tsLoLo tsLoHi tsHiLo tsHiHi : BTree ℕ)
    (run : ℕ × ℕ × ℕ) (posAcc negAcc totPos totNeg : ℕ) :
    let res := accumRunHalf4x5 st tpLoLo tpLoHi tpHiLo tpHiHi tsLoLo tsLoHi tsHiLo tsHiHi
      run posAcc negAcc totPos totNeg
    totPos ≤ res.2.2.1 ∧ totNeg ≤ res.2.2.2 := by
  unfold accumRunHalf4x5
  dsimp only
  change (posAcc, negAcc, totPos, totNeg).2.2.1 ≤ _ ∧ (posAcc, negAcc, totPos, totNeg).2.2.2 ≤ _
  constructor
  · exact le_trans (accumBoth_mono _ _ _ _ _ _ _ _ _ _).1
      (le_trans (accumNegOnly_mono _ _ _ _ _ _).1
        (le_trans (accumBoth_mono _ _ _ _ _ _ _ _ _ _).1
          (accumPosOnly_mono _ _ _ _ _ _).1))
  · exact le_trans (accumBoth_mono _ _ _ _ _ _ _ _ _ _).2
      (le_trans (accumNegOnly_mono _ _ _ _ _ _).2
        (le_trans (accumBoth_mono _ _ _ _ _ _ _ _ _ _).2
          (accumPosOnly_mono _ _ _ _ _ _).2))

private theorem accum_two_pos {H a w1 w2 c1 c2 totA : ℕ}
    (ha : a < 2 ^ (96 * H)) (hw1 : w1 < 2 ^ (96 * H)) (hw2 : w2 < 2 ^ (96 * H))
    (hab : ∀ m < H, lane 96 m a ≤ totA * 2 ^ 42)
    (hw1b : ∀ m < H, lane 96 m w1 < 2 ^ 42) (hw2b : ∀ m < H, lane 96 m w2 < 2 ^ 42)
    (htot : totA + c1 + c2 < 2 ^ 52) :
    a + c1 * w1 + c2 * w2 < 2 ^ (96 * H) ∧
    (∀ m < H, lane 96 m (a + c1 * w1 + c2 * w2) = lane 96 m a + c1 * lane 96 m w1 + c2 * lane 96 m w2) ∧
    (∀ m < H, lane 96 m (a + c1 * w1 + c2 * w2) ≤ (totA + c1 + c2) * 2 ^ 42) := by
  obtain ⟨h1lt, h1l, h1b⟩ := accum_step_pos ha hw1 hab hw1b (lt_of_le_of_lt (Nat.le_add_right _ _) htot)
  obtain ⟨h2lt, h2l, h2b⟩ := accum_step_pos h1lt hw2 h1b hw2b htot
  exact ⟨h2lt, fun m hm => by rw [h2l m hm, h1l m hm], h2b⟩

private theorem accumBoth_spec {m0 H : ℕ} {Qs : List ℕ} {P1 P2 : List ℤ}
    {cond : Bool} {cP1 cP2 wP1 wP2 cN1 cN2 wN1 wN2 : ℕ} {s : ℕ × ℕ × ℕ × ℕ}
    (hs1 : s.1 < 2 ^ (96 * H)) (hs2 : s.2.1 < 2 ^ (96 * H))
    (hbp : ∀ m < H, lane 96 m s.1 ≤ s.2.2.1 * 2 ^ 42)
    (hbn : ∀ m < H, lane 96 m s.2.1 ≤ s.2.2.2 * 2 ^ 42)
    (htp : (accumBoth cond cP1 cP2 wP1 wP2 cN1 cN2 wN1 wN2 s).2.2.1 < 2 ^ 52)
    (htn : (accumBoth cond cP1 cP2 wP1 wP2 cN1 cN2 wN1 wN2 s).2.2.2 < 2 ^ 52)
    (hchk : cond = true → checkPolyHalf96 m0 H Qs P1 wN1 wP1 = true ∧ checkPolyHalf96 m0 H Qs P2 wN2 wP2 = true) :
    let res := accumBoth cond cP1 cP2 wP1 wP2 cN1 cN2 wN1 wN2 s
    res.1 < 2 ^ (96 * H) ∧ res.2.1 < 2 ^ (96 * H) ∧
    (∀ m < H, lane 96 m res.1 ≤ res.2.2.1 * 2 ^ 42) ∧
    (∀ m < H, lane 96 m res.2.1 ≤ res.2.2.2 * 2 ^ 42) ∧
    (∀ m < H,
      ((lane 96 m s.1 : ℝ) - (lane 96 m s.2.1 : ℝ)) * ((Qs.getD m 0 : ℕ) : ℝ) +
        (if cond = true then
          (cP1 : ℝ) * (P1.getD (m0 + m) 0 : ℝ) + (cP2 : ℝ) * (P2.getD (m0 + m) 0 : ℝ) -
          (cN1 : ℝ) * (P1.getD (m0 + m) 0 : ℝ) - (cN2 : ℝ) * (P2.getD (m0 + m) 0 : ℝ)
        else 0) ≤
      ((lane 96 m res.1 : ℝ) - (lane 96 m res.2.1 : ℝ)) * ((Qs.getD m 0 : ℕ) : ℝ)) := by
  cases cond with
  | false =>
    unfold accumBoth; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    exact ⟨hs1, hs2, hbp, hbn, fun _ _ => le_rfl⟩
  | true =>
    unfold accumBoth at htp htn ⊢
    simp only [↓reduceIte] at htp htn ⊢
    obtain ⟨hc1, hc2⟩ := hchk rfl
    obtain ⟨hwN1_lt, hwP1_lt, hwN1_b, hwP1_b, hbnd1⟩ := checkPolyHalf96_spec hc1
    obtain ⟨hwN2_lt, hwP2_lt, hwN2_b, hwP2_b, hbnd2⟩ := checkPolyHalf96_spec hc2
    obtain ⟨hp_lt, hp_l, hp_b⟩ := accum_two_pos hs1 hwP1_lt hwP2_lt hbp hwP1_b hwP2_b htp
    obtain ⟨hn_lt, hn_l, hn_b⟩ := accum_two_pos hs2 hwN1_lt hwN2_lt hbn hwN1_b hwN2_b htn
    refine ⟨hp_lt, hn_lt, hp_b, hn_b, fun m hm => ?_⟩
    rw [hp_l m hm, hn_l m hm]
    obtain ⟨hlo1, hhi1⟩ := hbnd1 m hm
    obtain ⟨hlo2, hhi2⟩ := hbnd2 m hm
    have h1 := mul_le_mul_of_nonneg_left hhi1 (Nat.cast_nonneg cP1)
    have h2 := mul_le_mul_of_nonneg_left hhi2 (Nat.cast_nonneg cP2)
    have h3 := mul_le_mul_of_nonneg_left hlo1 (Nat.cast_nonneg cN1)
    have h4 := mul_le_mul_of_nonneg_left hlo2 (Nat.cast_nonneg cN2)
    push_cast at h1 h2 h3 h4 ⊢; linarith

private theorem accumNegOnly_spec {m0 H : ℕ} {Qs : List ℕ} {P1 P2 : List ℤ}
    {cond : Bool} {cN1 cN2 wN1 wN2 wP1 wP2 : ℕ} {s : ℕ × ℕ × ℕ × ℕ}
    (hs1 : s.1 < 2 ^ (96 * H)) (hs2 : s.2.1 < 2 ^ (96 * H))
    (hbp : ∀ m < H, lane 96 m s.1 ≤ s.2.2.1 * 2 ^ 42)
    (hbn : ∀ m < H, lane 96 m s.2.1 ≤ s.2.2.2 * 2 ^ 42)
    (htn : (accumNegOnly cond cN1 cN2 wN1 wN2 s).2.2.2 < 2 ^ 52)
    (hchk : cond = true → checkPolyHalf96 m0 H Qs P1 wN1 wP1 = true ∧ checkPolyHalf96 m0 H Qs P2 wN2 wP2 = true) :
    let res := accumNegOnly cond cN1 cN2 wN1 wN2 s
    res.1 < 2 ^ (96 * H) ∧ res.2.1 < 2 ^ (96 * H) ∧
    (∀ m < H, lane 96 m res.1 ≤ res.2.2.1 * 2 ^ 42) ∧
    (∀ m < H, lane 96 m res.2.1 ≤ res.2.2.2 * 2 ^ 42) ∧
    (∀ m < H,
      ((lane 96 m s.1 : ℝ) - (lane 96 m s.2.1 : ℝ)) * ((Qs.getD m 0 : ℕ) : ℝ) +
        (if cond = true then
          -(cN1 : ℝ) * (P1.getD (m0 + m) 0 : ℝ) - (cN2 : ℝ) * (P2.getD (m0 + m) 0 : ℝ)
        else 0) ≤
      ((lane 96 m res.1 : ℝ) - (lane 96 m res.2.1 : ℝ)) * ((Qs.getD m 0 : ℕ) : ℝ)) := by
  cases cond with
  | false =>
    unfold accumNegOnly; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    exact ⟨hs1, hs2, hbp, hbn, fun _ _ => le_rfl⟩
  | true =>
    unfold accumNegOnly at htn ⊢
    simp only [↓reduceIte] at htn ⊢
    obtain ⟨hc1, hc2⟩ := hchk rfl
    obtain ⟨hwN1_lt, _, hwN1_b, _, hbnd1⟩ := checkPolyHalf96_spec hc1
    obtain ⟨hwN2_lt, _, hwN2_b, _, hbnd2⟩ := checkPolyHalf96_spec hc2
    obtain ⟨hn_lt, hn_l, hn_b⟩ := accum_two_pos hs2 hwN1_lt hwN2_lt hbn hwN1_b hwN2_b htn
    refine ⟨hs1, hn_lt, hbp, hn_b, fun m hm => ?_⟩
    rw [hn_l m hm]
    obtain ⟨hlo1, _⟩ := hbnd1 m hm
    obtain ⟨hlo2, _⟩ := hbnd2 m hm
    have h1 := mul_le_mul_of_nonneg_left hlo1 (Nat.cast_nonneg cN1)
    have h2 := mul_le_mul_of_nonneg_left hlo2 (Nat.cast_nonneg cN2)
    push_cast at h1 h2 ⊢; linarith

private theorem accumPosOnly_spec {m0 H : ℕ} {Qs : List ℕ} {P1 P2 : List ℤ}
    {cond : Bool} {cP1 cP2 wP1 wP2 wN1 wN2 : ℕ} {s : ℕ × ℕ × ℕ × ℕ}
    (hs1 : s.1 < 2 ^ (96 * H)) (hs2 : s.2.1 < 2 ^ (96 * H))
    (hbp : ∀ m < H, lane 96 m s.1 ≤ s.2.2.1 * 2 ^ 42)
    (hbn : ∀ m < H, lane 96 m s.2.1 ≤ s.2.2.2 * 2 ^ 42)
    (htp : (accumPosOnly cond cP1 cP2 wP1 wP2 s).2.2.1 < 2 ^ 52)
    (hchk : cond = true → checkPolyHalf96 m0 H Qs P1 wN1 wP1 = true ∧ checkPolyHalf96 m0 H Qs P2 wN2 wP2 = true) :
    let res := accumPosOnly cond cP1 cP2 wP1 wP2 s
    res.1 < 2 ^ (96 * H) ∧ res.2.1 < 2 ^ (96 * H) ∧
    (∀ m < H, lane 96 m res.1 ≤ res.2.2.1 * 2 ^ 42) ∧
    (∀ m < H, lane 96 m res.2.1 ≤ res.2.2.2 * 2 ^ 42) ∧
    (∀ m < H,
      ((lane 96 m s.1 : ℝ) - (lane 96 m s.2.1 : ℝ)) * ((Qs.getD m 0 : ℕ) : ℝ) +
        (if cond = true then
          (cP1 : ℝ) * (P1.getD (m0 + m) 0 : ℝ) + (cP2 : ℝ) * (P2.getD (m0 + m) 0 : ℝ)
        else 0) ≤
      ((lane 96 m res.1 : ℝ) - (lane 96 m res.2.1 : ℝ)) * ((Qs.getD m 0 : ℕ) : ℝ)) := by
  cases cond with
  | false =>
    unfold accumPosOnly; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    exact ⟨hs1, hs2, hbp, hbn, fun _ _ => le_rfl⟩
  | true =>
    unfold accumPosOnly at htp ⊢
    simp only [↓reduceIte] at htp ⊢
    obtain ⟨hc1, hc2⟩ := hchk rfl
    obtain ⟨_, hwP1_lt, _, hwP1_b, hbnd1⟩ := checkPolyHalf96_spec hc1
    obtain ⟨_, hwP2_lt, _, hwP2_b, hbnd2⟩ := checkPolyHalf96_spec hc2
    obtain ⟨hp_lt, hp_l, hp_b⟩ := accum_two_pos hs1 hwP1_lt hwP2_lt hbp hwP1_b hwP2_b htp
    refine ⟨hp_lt, hs2, hp_b, hbn, fun m hm => ?_⟩
    rw [hp_l m hm]
    obtain ⟨_, hhi1⟩ := hbnd1 m hm
    obtain ⟨_, hhi2⟩ := hbnd2 m hm
    have h1 := mul_le_mul_of_nonneg_left hhi1 (Nat.cast_nonneg cP1)
    have h2 := mul_le_mul_of_nonneg_left hhi2 (Nat.cast_nonneg cP2)
    push_cast at h1 h2 ⊢; linarith

private theorem accumRunHalf4x5_spec
    {st : QuadStep4x5} {m0 H : ℕ} {Qs : List ℕ}
    {tpLoLo tpLoHi tpHiLo tpHiHi tsLoLo tsLoHi tsHiLo tsHiHi : BTree ℕ}
    (hbasis : checkStepBasisHalf4x5 st m0 H Qs tpLoLo tpLoHi tpHiLo tpHiHi tsLoLo tsLoHi tsHiLo tsHiHi = true)
    {run : ℕ × ℕ × ℕ}
    (hkey : runN1 run.1 ≤ 20 ∧ runAt run.1 ≤ 12 ∧ runDt run.1 ≤ runAt run.1)
    {posAcc negAcc totPos totNeg : ℕ}
    (hp_lt : posAcc < 2 ^ (96 * H)) (hn_lt : negAcc < 2 ^ (96 * H))
    (hp_b : ∀ m < H, lane 96 m posAcc ≤ totPos * 2 ^ 42)
    (hn_b : ∀ m < H, lane 96 m negAcc ≤ totNeg * 2 ^ 42)
    (htp_end : (accumRunHalf4x5 st tpLoLo tpLoHi tpHiLo tpHiHi tsLoLo tsLoHi tsHiLo tsHiHi
      run posAcc negAcc totPos totNeg).2.2.1 < 2 ^ 52)
    (htn_end : (accumRunHalf4x5 st tpLoLo tpLoHi tpHiLo tpHiHi tsLoLo tsLoHi tsHiLo tsHiHi
      run posAcc negAcc totPos totNeg).2.2.2 < 2 ^ 52) :
    let res := accumRunHalf4x5 st tpLoLo tpLoHi tpHiLo tpHiHi tsLoLo tsLoHi tsHiLo tsHiHi
      run posAcc negAcc totPos totNeg
    res.1 < 2 ^ (96 * H) ∧ res.2.1 < 2 ^ (96 * H) ∧
    (∀ m < H, lane 96 m res.1 ≤ res.2.2.1 * 2 ^ 42) ∧
    (∀ m < H, lane 96 m res.2.1 ≤ res.2.2.2 * 2 ^ 42) ∧
    (∀ m < H,
      ((lane 96 m posAcc : ℝ) - (lane 96 m negAcc : ℝ)) * ((Qs.getD m 0 : ℕ) : ℝ) +
        runModeCoeff st run (m0 + m) ≤
      ((lane 96 m res.1 : ℝ) - (lane 96 m res.2.1 : ℝ)) * ((Qs.getD m 0 : ℕ) : ℝ)) := by
  unfold checkStepBasisHalf4x5 at hbasis
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hbasis
  rcases hbasis with ⟨htpOk, htsOk⟩
  have htp_spec : ∀ n1 < 20, ∀ at_ < 13, ∀ dt ≤ at_,
      checkPolyHalf96 m0 H Qs (tpLoPoly st n1 at_ dt)
        (BTree.get 12 tpLoLo (basisIdx n1 at_ dt)) (BTree.get 12 tpLoHi (basisIdx n1 at_ dt)) = true ∧
      checkPolyHalf96 m0 H Qs (tpHiPoly st n1 at_ dt)
        (BTree.get 12 tpHiLo (basisIdx n1 at_ dt)) (BTree.get 12 tpHiHi (basisIdx n1 at_ dt)) = true :=
    fun n1 hn1 at_ hat dt hdt => htpOk n1 hn1 at_ hat dt (by omega)
  have hts_spec : ∀ n1 ≤ 20, ∀ at_ : ℕ, 1 ≤ at_ → at_ ≤ 12 → ∀ dt < at_,
      checkPolyHalf96 m0 H Qs (tsLoPoly st n1 at_ dt)
        (BTree.get 12 tsLoLo (basisIdx n1 at_ dt)) (BTree.get 12 tsLoHi (basisIdx n1 at_ dt)) = true ∧
      checkPolyHalf96 m0 H Qs (tsHiPoly st n1 at_ dt)
        (BTree.get 12 tsHiLo (basisIdx n1 at_ dt)) (BTree.get 12 tsHiHi (basisIdx n1 at_ dt)) = true := by
    intro n1 hn1 at_ hat1 hat2 dt hdt
    have h1 := htsOk n1 (by omega) (at_ - 1) (by omega) dt (by omega)
    rwa [show at_ - 1 + 1 = at_ by omega] at h1
  unfold accumRunHalf4x5 at htp_end htn_end ⊢
  dsimp only at htp_end htn_end ⊢
  set n1 := runN1 run.1
  set at_ := runAt run.1
  set dt := runDt run.1
  set sums := run.2.2
  set sM := lane 16 0 sums
  set cLoS := lane 16 1 sums * st.uLo 0 + lane 16 2 sums * st.uLo 1 + lane 16 3 sums * st.uLo 2 +
              lane 16 4 sums * st.uLo 3 + lane 16 5 sums * st.uLo 4 + lane 16 6 sums * st.uLo 5
  set cHiS := lane 16 1 sums * st.uHi 0 + lane 16 2 sums * st.uHi 1 + lane 16 3 sums * st.uHi 2 +
              lane 16 4 sums * st.uHi 3 + lane 16 5 sums * st.uHi 4 + lane 16 6 sums * st.uHi 5
  set aLoS := lane 16 7 sums * st.wLo 0 + lane 16 8 sums * st.wLo 1 +
              lane 16 9 sums * st.wLo 2 + lane 16 10 sums * st.wLo 3
  set aHiS := lane 16 7 sums * st.wHi 0 + lane 16 8 sums * st.wHi 1 +
              lane 16 9 sums * st.wHi 2 + lane 16 10 sums * st.wHi 3
  set dLoS := lane 16 11 sums * st.wLo 0 + lane 16 12 sums * st.wLo 1 +
              lane 16 13 sums * st.wLo 2 + lane 16 14 sums * st.wLo 3
  set dHiS := lane 16 11 sums * st.wHi 0 + lane 16 12 sums * st.wHi 1 +
              lane 16 13 sums * st.wHi 2 + lane 16 14 sums * st.wHi 3
  set s0 : ℕ × ℕ × ℕ × ℕ := (posAcc, negAcc, totPos, totNeg)
  set s1 := accumBoth (decide (n1 ≤ 19))
    (sM * st.cLo) (sM * st.cHi) (BTree.get 12 tpLoHi (basisIdx n1 at_ dt)) (BTree.get 12 tpHiHi (basisIdx n1 at_ dt))
    cLoS cHiS (BTree.get 12 tpLoLo (basisIdx n1 at_ dt)) (BTree.get 12 tpHiLo (basisIdx n1 at_ dt)) s0
  set s2 := accumNegOnly (decide (1 ≤ n1))
    cLoS cHiS (BTree.get 12 tpLoLo (basisIdx (n1 - 1) at_ dt)) (BTree.get 12 tpHiLo (basisIdx (n1 - 1) at_ dt)) s1
  set s3 := accumBoth (1 ≤ at_ && dt < at_)
    dLoS dHiS (BTree.get 12 tsLoHi (basisIdx n1 at_ dt)) (BTree.get 12 tsHiHi (basisIdx n1 at_ dt))
    aLoS aHiS (BTree.get 12 tsLoLo (basisIdx n1 at_ dt)) (BTree.get 12 tsHiLo (basisIdx n1 at_ dt)) s2
  set s4 := accumPosOnly (1 ≤ at_ && 1 ≤ dt)
    dLoS dHiS (BTree.get 12 tsLoHi (basisIdx n1 at_ (dt - 1))) (BTree.get 12 tsHiHi (basisIdx n1 at_ (dt - 1))) s3
  obtain ⟨hm2p, hm2n⟩ := accumNegOnly_mono (decide (1 ≤ n1)) cLoS cHiS
    (BTree.get 12 tpLoLo (basisIdx (n1 - 1) at_ dt)) (BTree.get 12 tpHiLo (basisIdx (n1 - 1) at_ dt)) s1
  obtain ⟨hm3p, hm3n⟩ := accumBoth_mono (1 ≤ at_ && dt < at_)
    dLoS dHiS (BTree.get 12 tsLoHi (basisIdx n1 at_ dt)) (BTree.get 12 tsHiHi (basisIdx n1 at_ dt))
    aLoS aHiS (BTree.get 12 tsLoLo (basisIdx n1 at_ dt)) (BTree.get 12 tsHiLo (basisIdx n1 at_ dt)) s2
  obtain ⟨hm4p, hm4n⟩ := accumPosOnly_mono (1 ≤ at_ && 1 ≤ dt)
    dLoS dHiS (BTree.get 12 tsLoHi (basisIdx n1 at_ (dt - 1))) (BTree.get 12 tsHiHi (basisIdx n1 at_ (dt - 1))) s3
  change s4.2.2.1 < 2 ^ 52 at htp_end
  change s4.2.2.2 < 2 ^ 52 at htn_end
  have htp3 : s3.2.2.1 < 2 ^ 52 := lt_of_le_of_lt hm4p htp_end
  have htn3 : s3.2.2.2 < 2 ^ 52 := lt_of_le_of_lt hm4n htn_end
  have htn2 : s2.2.2.2 < 2 ^ 52 := lt_of_le_of_lt hm3n htn3
  have htp1 : s1.2.2.1 < 2 ^ 52 := lt_of_le_of_lt hm2p (lt_of_le_of_lt hm3p htp3)
  have htn1 : s1.2.2.2 < 2 ^ 52 := lt_of_le_of_lt hm2n htn2
  obtain ⟨hp1_lt, hn1_lt, hp1_b, hn1_b, hstep1⟩ := accumBoth_spec (m0 := m0) (H := H) (Qs := Qs)
    (P1 := tpLoPoly st n1 at_ dt) (P2 := tpHiPoly st n1 at_ dt)
    hp_lt hn_lt hp_b hn_b htp1 htn1
    (fun hc => htp_spec n1 (by have := of_decide_eq_true hc; omega) at_ (by omega) dt hkey.2.2)
  obtain ⟨hp2_lt, hn2_lt, hp2_b, hn2_b, hstep2⟩ := accumNegOnly_spec (m0 := m0) (H := H) (Qs := Qs)
    (P1 := tpLoPoly st (n1 - 1) at_ dt) (P2 := tpHiPoly st (n1 - 1) at_ dt)
    (wP1 := BTree.get 12 tpLoHi (basisIdx (n1 - 1) at_ dt)) (wP2 := BTree.get 12 tpHiHi (basisIdx (n1 - 1) at_ dt))
    hp1_lt hn1_lt hp1_b hn1_b htn2
    (fun hc => htp_spec (n1 - 1) (by have := of_decide_eq_true hc; omega) at_ (by omega) dt hkey.2.2)
  obtain ⟨hp3_lt, hn3_lt, hp3_b, hn3_b, hstep3⟩ := accumBoth_spec (m0 := m0) (H := H) (Qs := Qs)
    (P1 := tsLoPoly st n1 at_ dt) (P2 := tsHiPoly st n1 at_ dt)
    hp2_lt hn2_lt hp2_b hn2_b htp3 htn3
    (fun hc => by simp at hc; exact hts_spec n1 hkey.1 at_ hc.1 hkey.2.1 dt hc.2)
  obtain ⟨hp4_lt, hn4_lt, hp4_b, hn4_b, hstep4⟩ := accumPosOnly_spec (m0 := m0) (H := H) (Qs := Qs)
    (P1 := tsLoPoly st n1 at_ (dt - 1)) (P2 := tsHiPoly st n1 at_ (dt - 1))
    (wN1 := BTree.get 12 tsLoLo (basisIdx n1 at_ (dt - 1))) (wN2 := BTree.get 12 tsHiLo (basisIdx n1 at_ (dt - 1)))
    hp3_lt hn3_lt hp3_b hn3_b htp_end
    (fun hc => by simp at hc; exact hts_spec n1 hkey.1 at_ hc.1 hkey.2.1 (dt - 1) (by omega))
  refine ⟨hp4_lt, hn4_lt, hp4_b, hn4_b, fun m hm => ?_⟩
  have h1 := hstep1 m hm
  have h2 := hstep2 m hm
  have h3 := hstep3 m hm
  have h4 := hstep4 m hm
  have hc1 : (decide (n1 ≤ 19) = true) ↔ (n1 ≤ 19 ∧ at_ ≤ 12 ∧ dt ≤ at_) := by simp [hkey.2.1, hkey.2.2]
  have hc2 : (decide (1 ≤ n1) = true) ↔ (1 ≤ n1 ∧ n1 ≤ 20 ∧ at_ ≤ 12 ∧ dt ≤ at_) := by simp [hkey.1, hkey.2.1, hkey.2.2]
  have hc3 : ((1 ≤ at_ && dt < at_) = true) ↔ (n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ dt < at_) := by simp [hkey.1, hkey.2.1]
  have hc4 : ((1 ≤ at_ && 1 ≤ dt) = true) ↔ (n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ 1 ≤ dt ∧ dt ≤ at_) := by
    simp [hkey.1, hkey.2.1, hkey.2.2]
  simp only [hc1] at h1
  simp only [hc2] at h2
  simp only [hc3] at h3
  simp only [hc4] at h4
  unfold runModeCoeff; dsimp only [n1, at_, dt, sums, sM, cLoS, cHiS, aLoS, aHiS, dLoS, dHiS]
  linarith

private theorem flushOrbitHalf4x5_spec {NB H : ℕ} {dPlusB dMinusB : List ℕ}
    {oid posAcc negAcc totPos totNeg : ℕ}
    (hoid : oid ≠ 0)
    (hflush : flushOrbitHalf4x5 NB H dPlusB dMinusB oid posAcc negAcc totPos totNeg = true)
    (hp_lt : posAcc < 2 ^ (96 * H)) (hn_lt : negAcc < 2 ^ (96 * H))
    (hp_b : ∀ m < H, lane 96 m posAcc ≤ totPos * 2 ^ 42)
    (hn_b : ∀ m < H, lane 96 m negAcc ≤ totNeg * 2 ^ 42) :
    oid < NB * 256 ∧ totPos < 2 ^ 52 ∧ totNeg < 2 ^ 52 ∧
    ∀ m < H,
      (lane 96 m posAcc : ℝ) - (lane 96 m negAcc : ℝ) ≤
      (lane 96 (H * (oid % 256) + m) (dPlusB.getD (oid / 256) 0) : ℝ) -
      (lane 96 (H * (oid % 256) + m) (dMinusB.getD (oid / 256) 0) : ℝ) := by
  unfold flushOrbitHalf4x5 at hflush
  have hoid_beq : (oid == 0) = false := beq_false_of_ne hoid
  rw [hoid_beq] at hflush
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    Nat.shiftLeft_eq, one_mul] at hflush
  rcases hflush with ⟨⟨⟨⟨⟨⟨hoid_lt, htp⟩, htn⟩, hdp_g⟩, hdm_g⟩, hle⟩, hmask⟩
  set dp := bucketSlice96 H (oid % 256) (dPlusB.getD (oid / 256) 0)
  set dm := bucketSlice96 H (oid % 256) (dMinusB.getD (oid / 256) 0)
  have hdp_lt := bucketSlice96_lt H (oid % 256) (dPlusB.getD (oid / 256) 0)
  have hdm_lt := bucketSlice96_lt H (oid % 256) (dMinusB.getD (oid / 256) 0)
  have hdp_90 : ∀ m < H, lane 96 m dp < 2 ^ 90 := lane_lt_pow90_of_guard90 hdp_lt hdp_g
  have hdm_90 : ∀ m < H, lane 96 m dm < 2 ^ 90 := lane_lt_pow90_of_guard90 hdm_lt hdm_g
  have hA_nc : ∀ m < H, lane 96 m posAcc + lane 96 m dm < 2 ^ 95 := by
    intro m hm
    have h1 := hp_b m hm
    have h2 := hdm_90 m hm
    have h3 : totPos * 2 ^ 42 < 2 ^ 94 := by
      calc totPos * 2 ^ 42 < 2 ^ 52 * 2 ^ 42 := Nat.mul_lt_mul_of_pos_right htp (by positivity)
        _ = 2 ^ 94 := by norm_num
    omega
  have hB_nc : ∀ m < H, lane 96 m negAcc + lane 96 m dp < 2 ^ 95 := by
    intro m hm
    have h1 := hn_b m hm
    have h2 := hdp_90 m hm
    have h3 : totNeg * 2 ^ 42 < 2 ^ 94 := by
      calc totNeg * 2 ^ 42 < 2 ^ 52 * 2 ^ 42 := Nat.mul_lt_mul_of_pos_right htn (by positivity)
        _ = 2 ^ 94 := by norm_num
    omega
  have hA_add := lane_add_of_no_carry (W := 96) (H := H) hp_lt hdm_lt (fun m hm => lt_trans (hA_nc m hm) (by norm_num))
  have hB_add := lane_add_of_no_carry (W := 96) (H := H) hn_lt hdp_lt (fun m hm => lt_trans (hB_nc m hm) (by norm_num))
  have hlane_le := lane_le_of_sub_topMask
    (fun m hm => by rw [hA_add.2 m hm]; exact hA_nc m hm)
    (fun m hm => by rw [hB_add.2 m hm]; exact hB_nc m hm)
    hle hmask
  refine ⟨hoid_lt, htp, htn, fun m hm => ?_⟩
  have hle_m := hlane_le m hm
  rw [hA_add.2 m hm, hB_add.2 m hm, lane_bucketSlice96 hm, lane_bucketSlice96 hm] at hle_m
  have hleR : (lane 96 m posAcc : ℝ) + (lane 96 (H * (oid % 256) + m) (dMinusB.getD (oid / 256) 0) : ℝ) ≤
      (lane 96 m negAcc : ℝ) + (lane 96 (H * (oid % 256) + m) (dPlusB.getD (oid / 256) 0) : ℝ) := by
    exact_mod_cast hle_m
  linarith

private theorem checkSkippedZeroDm_spec {H : ℕ} {dMinusB : List ℕ} {loOid hiOid : ℕ}
    (h : checkSkippedZeroDm H dMinusB loOid hiOid = true) :
    ∀ oid, loOid ≤ oid → oid < hiOid → oid ≠ 0 →
      ∀ m < H, lane 96 (H * (oid % 256) + m) (dMinusB.getD (oid / 256) 0) = 0 := by
  unfold checkSkippedZeroDm at h
  simp only [List.all_eq_true, List.mem_range] at h
  intro oid hlo hhi hne m hm
  have h1 := h (oid - loOid) (by omega)
  rw [show loOid + (oid - loOid) = oid by omega, beq_false_of_ne hne] at h1
  simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at h1
  rw [← lane_bucketSlice96 hm, h1]; simp [lane]

private theorem flushOrbitHalf4x5_tot_lt {NB H : ℕ} {dPlusB dMinusB : List ℕ}
    {oid posAcc negAcc totPos totNeg : ℕ} (hoid : oid ≠ 0)
    (h : flushOrbitHalf4x5 NB H dPlusB dMinusB oid posAcc negAcc totPos totNeg = true) :
    totPos < 2 ^ 52 ∧ totNeg < 2 ^ 52 := by
  unfold flushOrbitHalf4x5 at h
  rw [beq_false_of_ne hoid] at h
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
    Nat.shiftLeft_eq, one_mul] at h
  rcases h with ⟨⟨⟨⟨⟨⟨_, htp⟩, htn⟩, _⟩, _⟩, _⟩, _⟩
  exact ⟨htp, htn⟩

private theorem checkStepHistAux_tot_lt
    {st : QuadStep4x5} {NB H : ℕ}
    {tpLoLo tpLoHi tpHiLo tpHiHi tsLoLo tsLoHi tsHiLo tsHiHi : BTree ℕ}
    {dPlusB dMinusB : List ℕ}
    (curOid posAcc negAcc totPos totNeg : ℕ) (runs : List (ℕ × ℕ × ℕ))
    (hcur : curOid ≠ 0)
    (h : checkStepHistAux st NB H tpLoLo tpLoHi tpHiLo tpHiHi tsLoLo tsLoHi tsHiLo tsHiHi
      dPlusB dMinusB curOid posAcc negAcc totPos totNeg runs = true) :
    totPos < 2 ^ 52 ∧ totNeg < 2 ^ 52 := by
  induction runs generalizing posAcc negAcc totPos totNeg with
  | nil =>
    unfold checkStepHistAux at h
    simp only [Bool.and_eq_true] at h
    exact flushOrbitHalf4x5_tot_lt hcur h.1
  | cons run rest ih =>
    unfold checkStepHistAux at h
    dsimp only at h
    by_cases hbad : (!(runN1 run.1 ≤ 20 && runAt run.1 ≤ 12 && runDt run.1 ≤ runAt run.1)) = true
    · rw [hbad] at h; cases h
    · simp only [Bool.not_eq_true] at hbad
      rw [hbad] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      by_cases heq : runOid run.1 = curOid
      · rw [beq_iff_eq.mpr heq] at h; simp only [↓reduceIte] at h
        have h0 : (runOid run.1 == 0) = false := beq_false_of_ne (by omega)
        rw [h0] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        set res := accumRunHalf4x5 st tpLoLo tpLoHi tpHiLo tpHiHi tsLoLo tsLoHi tsHiLo tsHiHi
          run posAcc negAcc totPos totNeg
        obtain ⟨hmp, hmn⟩ := accumRunHalf4x5_mono st tpLoLo tpLoHi tpHiLo tpHiHi tsLoLo tsLoHi tsHiLo tsHiHi
          run posAcc negAcc totPos totNeg
        obtain ⟨h1, h2⟩ := ih res.1 res.2.1 res.2.2.1 res.2.2.2 h
        exact ⟨lt_of_le_of_lt hmp h1, lt_of_le_of_lt hmn h2⟩
      · rw [beq_false_of_ne heq] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        by_cases hlt : curOid < runOid run.1
        · rw [if_pos hlt] at h
          simp only [Bool.and_eq_true] at h
          exact flushOrbitHalf4x5_tot_lt hcur h.1.1
        · rw [if_neg hlt] at h; cases h

private theorem checkStepHistAux_spec
    {st : QuadStep4x5} {NB m0 H : ℕ} {Qs : List ℕ}
    {tpLoLo tpLoHi tpHiLo tpHiHi tsLoLo tsLoHi tsHiLo tsHiHi : BTree ℕ}
    {dPlusB dMinusB : List ℕ}
    (hbasis : checkStepBasisHalf4x5 st m0 H Qs tpLoLo tpLoHi tpHiLo tpHiHi tsLoLo tsLoHi tsHiLo tsHiHi = true)
    (hNB : 0 < NB)
    (curOid posAcc negAcc totPos totNeg : ℕ) (accSum : ℕ → ℝ) (runs : List (ℕ × ℕ × ℕ))
    (hchk : checkStepHistAux st NB H tpLoLo tpLoHi tpHiLo tpHiHi tsLoLo tsLoHi tsHiLo tsHiHi
      dPlusB dMinusB curOid posAcc negAcc totPos totNeg runs = true)
    (hp_lt : posAcc < 2 ^ (96 * H)) (hn_lt : negAcc < 2 ^ (96 * H))
    (hp_b : ∀ m < H, lane 96 m posAcc ≤ totPos * 2 ^ 42)
    (hn_b : ∀ m < H, lane 96 m negAcc ≤ totNeg * 2 ^ 42)
    (hacc : curOid ≠ 0 → ∀ m < H,
      accSum m ≤ ((lane 96 m posAcc : ℝ) - (lane 96 m negAcc : ℝ)) * ((Qs.getD m 0 : ℕ) : ℝ)) :
    (∀ r ∈ runs, curOid ≤ runOid r.1 ∧ runOid r.1 < NB * 256) ∧
    (∀ oid, curOid ≤ oid → oid < NB * 256 → oid ≠ 0 → ∀ m < H,
      (if oid = curOid then accSum m else 0) +
        ((runs.filter fun r => runOid r.1 == oid).map fun r => runModeCoeff st r (m0 + m)).sum ≤
      ((lane 96 (H * (oid % 256) + m) (dPlusB.getD (oid / 256) 0) : ℝ) -
       (lane 96 (H * (oid % 256) + m) (dMinusB.getD (oid / 256) 0) : ℝ)) * ((Qs.getD m 0 : ℕ) : ℝ)) := by
  induction runs generalizing curOid posAcc negAcc totPos totNeg accSum with
  | nil =>
    unfold checkStepHistAux at hchk
    simp only [Bool.and_eq_true] at hchk
    refine ⟨by simp, fun oid hge hlt hne m hm => ?_⟩
    simp only [List.filter_nil, List.map_nil, List.sum_nil, add_zero]
    by_cases heq : oid = curOid
    · subst heq
      rw [if_pos rfl]
      obtain ⟨_, _, _, hfl⟩ := flushOrbitHalf4x5_spec hne hchk.1 hp_lt hn_lt hp_b hn_b
      exact le_trans (hacc hne m hm) (mul_le_mul_of_nonneg_right (hfl m hm) (Nat.cast_nonneg _))
    · rw [if_neg heq]
      have hdm0 := checkSkippedZeroDm_spec hchk.2 oid (by omega) hlt hne m hm
      rw [hdm0]; simp only [Nat.cast_zero, sub_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  | cons run rest ih =>
    unfold checkStepHistAux at hchk
    dsimp only at hchk
    by_cases hkey : runN1 run.1 ≤ 20 ∧ runAt run.1 ≤ 12 ∧ runDt run.1 ≤ runAt run.1
    · have hbadF : (!(runN1 run.1 ≤ 20 && runAt run.1 ≤ 12 && runDt run.1 ≤ runAt run.1)) = false := by
        simp [hkey.1, hkey.2.1, hkey.2.2]
      rw [hbadF] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      by_cases heq : runOid run.1 = curOid
      · have hbeq : (runOid run.1 == curOid) = true := beq_iff_eq.mpr heq
        rw [hbeq] at hchk; simp only [↓reduceIte] at hchk
        by_cases h0 : runOid run.1 = 0
        · have h0b : (runOid run.1 == 0) = true := beq_iff_eq.mpr h0
          rw [h0b] at hchk; simp only [↓reduceIte] at hchk
          obtain ⟨hmem, hbnd⟩ := ih curOid posAcc negAcc totPos totNeg accSum hchk hp_lt hn_lt hp_b hn_b hacc
          refine ⟨fun r hr => ?_, fun oid hge hlt hne m hm => ?_⟩
          · rcases List.mem_cons.mp hr with rfl | hr'
            · exact ⟨by omega, by omega⟩
            · exact hmem r hr'
          · have hne_run : (runOid run.1 == oid) = false := beq_false_of_ne (by omega)
            simp only [List.filter_cons, hne_run, Bool.false_eq_true, ↓reduceIte]
            exact hbnd oid hge hlt hne m hm
        · have h0b : (runOid run.1 == 0) = false := beq_false_of_ne h0
          rw [h0b] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
          have hcur_ne : curOid ≠ 0 := by omega
          obtain ⟨htp_end, htn_end⟩ := checkStepHistAux_tot_lt curOid _ _ _ _ rest hcur_ne hchk
          obtain ⟨hp'_lt, hn'_lt, hp'_b, hn'_b, hstep⟩ :=
            accumRunHalf4x5_spec hbasis hkey hp_lt hn_lt hp_b hn_b htp_end htn_end
          set res := accumRunHalf4x5 st tpLoLo tpLoHi tpHiLo tpHiHi tsLoLo tsLoHi tsHiLo tsHiHi
            run posAcc negAcc totPos totNeg
          set accSum' : ℕ → ℝ := fun m => accSum m + runModeCoeff st run (m0 + m)
          have hacc' : curOid ≠ 0 → ∀ m < H,
              accSum' m ≤ ((lane 96 m res.1 : ℝ) - (lane 96 m res.2.1 : ℝ)) * ((Qs.getD m 0 : ℕ) : ℝ) := by
            intro hc m hm
            dsimp only [accSum']
            linarith [hacc hc m hm, hstep m hm]
          obtain ⟨hmem, hbnd⟩ := ih curOid res.1 res.2.1 res.2.2.1 res.2.2.2 accSum' hchk hp'_lt hn'_lt hp'_b hn'_b hacc'
          have hcur_lt : curOid < NB * 256 := by
            by_cases hrest : rest = []
            · subst hrest
              unfold checkStepHistAux at hchk
              simp only [Bool.and_eq_true] at hchk
              exact (flushOrbitHalf4x5_spec hcur_ne hchk.1 hp'_lt hn'_lt hp'_b hn'_b).1
            · obtain ⟨r0, rest', rfl⟩ := List.exists_cons_of_ne_nil hrest
              have h0lt := (hmem r0 List.mem_cons_self).2
              have h0ge := (hmem r0 List.mem_cons_self).1
              omega
          refine ⟨fun r hr => ?_, fun oid hge hlt hne m hm => ?_⟩
          · rcases List.mem_cons.mp hr with rfl | hr'
            · exact ⟨by omega, by omega⟩
            · exact hmem r hr'
          · by_cases hoid_cur : oid = curOid
            · subst hoid_cur
              have hrun_eq : (runOid run.1 == oid) = true := beq_iff_eq.mpr heq
              simp only [List.filter_cons, hrun_eq, ↓reduceIte, List.map_cons, List.sum_cons]
              have hb := hbnd oid le_rfl hlt hne m hm
              rw [if_pos rfl] at hb
              dsimp only [accSum'] at hb; linarith
            · have hrun_ne : (runOid run.1 == oid) = false := beq_false_of_ne (by omega)
              simp only [List.filter_cons, hrun_ne, Bool.false_eq_true, ↓reduceIte, if_neg hoid_cur]
              have hb := hbnd oid hge hlt hne m hm
              rwa [if_neg hoid_cur] at hb
      · have hbeq : (runOid run.1 == curOid) = false := beq_false_of_ne heq
        rw [hbeq] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
        by_cases hlt_oid : curOid < runOid run.1
        · rw [if_pos hlt_oid] at hchk
          simp only [Bool.and_eq_true] at hchk
          rcases hchk with ⟨⟨hflush, hskip⟩, hrest_chk⟩
          have hoid_ne0 : runOid run.1 ≠ 0 := by omega
          obtain ⟨htp_end, htn_end⟩ := checkStepHistAux_tot_lt (runOid run.1) _ _ _ _ rest hoid_ne0 hrest_chk
          have h0_lt : (0 : ℕ) < 2 ^ (96 * H) := by positivity
          have h0_b : ∀ m < H, lane 96 m 0 ≤ 0 * 2 ^ 42 := fun m _ => by simp [lane]
          obtain ⟨hp'_lt, hn'_lt, hp'_b, hn'_b, hstep⟩ :=
            accumRunHalf4x5_spec hbasis hkey h0_lt h0_lt h0_b h0_b htp_end htn_end
          set res := accumRunHalf4x5 st tpLoLo tpLoHi tpHiLo tpHiHi tsLoLo tsLoHi tsHiLo tsHiHi
            run 0 0 0 0
          set accSum' : ℕ → ℝ := fun m => runModeCoeff st run (m0 + m)
          have hacc' : runOid run.1 ≠ 0 → ∀ m < H,
              accSum' m ≤ ((lane 96 m res.1 : ℝ) - (lane 96 m res.2.1 : ℝ)) * ((Qs.getD m 0 : ℕ) : ℝ) := by
            intro _ m hm
            have hs := hstep m hm
            simp only [lane, Nat.zero_shiftRight, Nat.zero_mod, Nat.cast_zero, sub_self, zero_mul, zero_add] at hs
            exact hs
          obtain ⟨hmem, hbnd⟩ := ih (runOid run.1) res.1 res.2.1 res.2.2.1 res.2.2.2 accSum' hrest_chk hp'_lt hn'_lt hp'_b hn'_b hacc'
          have hrun_lt : runOid run.1 < NB * 256 := by
            by_cases hrest : rest = []
            · subst hrest
              unfold checkStepHistAux at hrest_chk
              simp only [Bool.and_eq_true] at hrest_chk
              exact (flushOrbitHalf4x5_spec hoid_ne0 hrest_chk.1 hp'_lt hn'_lt hp'_b hn'_b).1
            · obtain ⟨r0, rest', rfl⟩ := List.exists_cons_of_ne_nil hrest
              have h0lt := (hmem r0 List.mem_cons_self).2
              have h0ge := (hmem r0 List.mem_cons_self).1
              omega
          refine ⟨fun r hr => ?_, fun oid hge hlt hne m hm => ?_⟩
          · rcases List.mem_cons.mp hr with rfl | hr'
            · exact ⟨by omega, hrun_lt⟩
            · obtain ⟨h1, h2⟩ := hmem r hr'; exact ⟨by omega, h2⟩
          · by_cases hoid_lt_run : oid < runOid run.1
            · have hfilt_empty : ((run :: rest).filter fun r => runOid r.1 == oid) = [] := by
                rw [List.filter_eq_nil_iff]
                intro r hr; simp only [beq_iff_eq]
                rcases List.mem_cons.mp hr with rfl | hr'
                · omega
                · have := (hmem r hr').1; omega
              rw [hfilt_empty, List.map_nil, List.sum_nil, add_zero]
              by_cases hoid_cur : oid = curOid
              · subst hoid_cur; rw [if_pos rfl]
                obtain ⟨_, _, _, hfl⟩ := flushOrbitHalf4x5_spec hne hflush hp_lt hn_lt hp_b hn_b
                exact le_trans (hacc hne m hm) (mul_le_mul_of_nonneg_right (hfl m hm) (Nat.cast_nonneg _))
              · rw [if_neg hoid_cur]
                have hdm0 := checkSkippedZeroDm_spec hskip oid (by omega) hoid_lt_run hne m hm
                rw [hdm0]; simp only [Nat.cast_zero, sub_zero]
                exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            · have hoid_ge_run : runOid run.1 ≤ oid := by omega
              rw [if_neg (show oid ≠ curOid by omega)]
              have hb := hbnd oid hoid_ge_run hlt hne m hm
              by_cases hoid_eq_run : oid = runOid run.1
              · subst hoid_eq_run
                simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, zero_add]
                rw [if_pos rfl] at hb; exact hb
              · have hne_run : (runOid run.1 == oid) = false := beq_false_of_ne (Ne.symm hoid_eq_run)
                simp only [List.filter_cons, hne_run, Bool.false_eq_true, ↓reduceIte, zero_add]
                rw [if_neg hoid_eq_run, zero_add] at hb; exact hb
        · rw [if_neg hlt_oid] at hchk; cases hchk
    · have hbadT : (!(runN1 run.1 ≤ 20 && runAt run.1 ≤ 12 && runDt run.1 ≤ runAt run.1)) = true := by
        simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
        omega
      rw [hbadT] at hchk; cases hchk

/-! #### Half-Step Bernstein Nonpositivity (`step_half_nonpos_of_cert`) -/

private theorem finIdx_lt256 {NB : ℕ} (b : Fin NB) (lo : Fin 256) :
    256 * b.val + lo.val < NB * 256 := by
  have hb := b.isLt; have hlo := lo.isLt; omega

private theorem step_half_nonpos_of_cert
    {orbCodeTree : BTree ℕ} (hcode0 : BTree.get 16 orbCodeTree 0 = 0)
    {allRuns : List (ℕ × ℕ × ℕ)}
    {st : QuadStep4x5} {d NB m0 H : ℕ} {Qs : List ℕ}
    {tpLoLo tpLoHi tpHiLo tpHiHi tsLoLo tsLoHi tsHiLo tsHiHi : BTree ℕ}
    {dPlusB dMinusB : List ℕ}
    {blocks : List (ℕ × ℕ × List (ℕ × ℕ × ℕ))}
    (hNB : 0 < NB)
    (hbasis : checkStepBasisHalf4x5 st m0 H Qs tpLoLo tpLoHi tpHiLo tpHiHi tsLoLo tsLoHi tsHiLo tsHiHi = true)
    (hhist : checkStepHistHalf4x5 st NB H tpLoLo tpLoHi tpHiLo tpHiHi tsLoLo tsLoHi tsHiLo tsHiHi
      dPlusB dMinusB allRuns = true)
    (hflow : checkBucketFlow d NB 256 76 20 H dPlusB dMinusB blocks = true)
    (hedges : checkFlowEdges4x5 orbCodeTree 256 blocks = true)
    {g : TileCfg 4 5 → ℝ}
    (hg0 : ∀ τ, 0 ≤ g τ) (hg_mono : ∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂)
    (hgX : ∀ τ, g (tileFlipX τ) = g τ) (hgY : ∀ τ, g (tileFlipY τ) = g τ)
    (hg_bot : g (botCfg 4 5) = 0)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∑ m : Fin H,
      (allRuns.map fun run =>
        orbitVal 4 5 g (BTree.get 16 orbCodeTree (runOid run.1)) * runModeCoeff st run (m0 + m.val)).sum *
      (x ^ (m0 + m.val) * (1 - x) ^ (52 - (m0 + m.val))) ≤ 0 := by
  have h0_lt : (0 : ℕ) < 2 ^ (96 * H) := by positivity
  have h0_b : ∀ m < H, lane 96 m 0 ≤ 0 * 2 ^ 42 := fun m _ => by simp [lane]
  obtain ⟨hmem, hbnd⟩ := checkStepHistAux_spec hbasis hNB 0 0 0 0 0 (fun _ => 0) allRuns hhist
    h0_lt h0_lt h0_b h0_b (fun h => absurd rfl h)
  let f : Fin (NB * 256) → ℝ := fun v => orbitVal 4 5 g (BTree.get 16 orbCodeTree v.val)
  have hf0 : ∀ v : Fin (NB * 256), 0 ≤ f v := fun v => orbitVal_nonneg hg0 _
  have hf_zero : f ⟨0, by omega⟩ = 0 := by
    dsimp only [f]; rw [hcode0]; exact orbitVal_zero_eq_zero (by decide) hg0 hg_mono hgX hgY hg_bot
  let R : Fin H → ℕ := fun m => Qs.getD m.val 0
  let Δ : Fin (NB * 256) → Fin H → ℝ := fun v m =>
    if v.val = 0 then
      ((lane 96 (H * 0 + m.val) (dPlusB.getD 0 0) : ℝ) -
       (lane 96 (H * 0 + m.val) (dMinusB.getD 0 0) : ℝ)) * (R m : ℝ)
    else
      ((allRuns.filter fun r => runOid r.1 == v.val).map fun r => runModeCoeff st r (m0 + m.val)).sum
  have hround : ∀ (b : Fin NB) (lo : Fin 256) (m : Fin H),
      Δ ⟨256 * b.val + lo.val, finIdx_lt256 b lo⟩ m ≤
        ((lane (76 + 20) (H * lo.val + m.val) (dPlusB.getD b.val 0) : ℝ) -
         (lane (76 + 20) (H * lo.val + m.val) (dMinusB.getD b.val 0) : ℝ)) * (R m : ℝ) := by
    intro b lo m
    dsimp only [Δ]
    by_cases h0 : 256 * b.val + lo.val = 0
    · rw [if_pos h0]
      have hb0 : b.val = 0 := by omega
      have hlo0 : lo.val = 0 := by omega
      rw [hb0, hlo0]
    · rw [if_neg h0]
      have h1 := hbnd (256 * b.val + lo.val) (Nat.zero_le _) (finIdx_lt256 b lo) h0 m.val m.isLt
      have hdiv : (256 * b.val + lo.val) / 256 = b.val := by have := lo.isLt; omega
      have hmod : (256 * b.val + lo.val) % 256 = lo.val := by have := lo.isLt; omega
      rw [if_neg h0, zero_add, hdiv, hmod] at h1
      exact h1
  have hbern := bernstein_half_nonpos_of_checkBucketFlow (L := 53) (m0 := m0)
    hflow f hf0 (hf_edge_of_checkFlowEdges4x5 hedges g hg0) R Δ hround x hx
  -- Show the mode-wise sum over `allRuns` equals the bucket sum `∑ b, ∑ lo, f * Δ`
  have hmode_eq : ∀ m : Fin H,
      (allRuns.map fun run =>
        orbitVal 4 5 g (BTree.get 16 orbCodeTree (runOid run.1)) * runModeCoeff st run (m0 + m.val)).sum =
      ∑ b : Fin NB, ∑ lo : Fin 256,
        f ⟨256 * b.val + lo.val, finIdx_lt256 b lo⟩ * Δ ⟨256 * b.val + lo.val, finIdx_lt256 b lo⟩ m := by
    intro m
    -- First reindex `∑ b : Fin NB, ∑ lo : Fin 256` to `∑ oid ∈ Finset.range (NB * 256)`
    have hreindex : ∑ b : Fin NB, ∑ lo : Fin 256,
        f ⟨256 * b.val + lo.val, finIdx_lt256 b lo⟩ * Δ ⟨256 * b.val + lo.val, finIdx_lt256 b lo⟩ m =
        ∑ oid ∈ Finset.range (NB * 256),
          orbitVal 4 5 g (BTree.get 16 orbCodeTree oid) *
            ((allRuns.filter fun r => runOid r.1 == oid).map fun r => runModeCoeff st r (m0 + m.val)).sum := by
      have hsum_fin : ∀ {N : ℕ} (F : Fin N → ℝ),
          ∑ i : Fin N, F i = ∑ i ∈ Finset.range N, if h : i < N then F ⟨i, h⟩ else 0 := by
        intro N F
        have h1 : ∑ i : Fin N, F i = ∑ i : Fin N, (if h : i.val < N then F ⟨i.val, h⟩ else 0) := by
          apply Finset.sum_congr rfl; intro i _; simp [i.isLt]
        rw [h1, Fin.sum_univ_eq_sum_range (fun i => if h : i < N then F ⟨i, h⟩ else 0)]
      rw [hsum_fin]
      simp_rw [hsum_fin]
      have hsplit : ∀ n, ∑ b ∈ Finset.range n, ∑ lo ∈ Finset.range 256,
          (fun oid => orbitVal 4 5 g (BTree.get 16 orbCodeTree oid) *
            ((allRuns.filter fun r => runOid r.1 == oid).map fun r => runModeCoeff st r (m0 + m.val)).sum)
            (256 * b + lo) =
          ∑ oid ∈ Finset.range (n * 256),
            orbitVal 4 5 g (BTree.get 16 orbCodeTree oid) *
              ((allRuns.filter fun r => runOid r.1 == oid).map fun r => runModeCoeff st r (m0 + m.val)).sum := by
        intro n; induction n with
        | zero => simp
        | succ n ihn =>
          rw [Finset.sum_range_succ, ihn, show (n + 1) * 256 = n * 256 + 256 by ring,
              Finset.sum_range_add]
          refine congrArg (_ + ·) (Finset.sum_congr rfl fun lo _ => ?_)
          dsimp only; rw [Nat.mul_comm 256 n]
      refine Eq.trans ?_ (hsplit NB)
      apply Finset.sum_congr rfl; intro b hb
      rw [Finset.mem_range] at hb
      simp only [hb, ↓reduceDIte]
      apply Finset.sum_congr rfl; intro lo hlo
      rw [Finset.mem_range] at hlo
      simp only [hlo, ↓reduceDIte]
      dsimp only [f, Δ]
      by_cases h0 : 256 * b + lo = 0
      · rw [if_pos h0, h0, hcode0, orbitVal_zero_eq_zero (by decide) hg0 hg_mono hgX hgY hg_bot, zero_mul, zero_mul]
      · rw [if_neg h0]
    rw [hreindex]
    -- Now partition `allRuns` by `runOid r.1 ∈ Finset.range (NB * 256)`
    have hpart : ∀ (L : List (ℕ × ℕ × ℕ)),
        (∀ r ∈ L, runOid r.1 < NB * 256) →
        (L.map fun run =>
          orbitVal 4 5 g (BTree.get 16 orbCodeTree (runOid run.1)) * runModeCoeff st run (m0 + m.val)).sum =
        ∑ oid ∈ Finset.range (NB * 256),
          orbitVal 4 5 g (BTree.get 16 orbCodeTree oid) *
            ((L.filter fun r => runOid r.1 == oid).map fun r => runModeCoeff st r (m0 + m.val)).sum := by
      intro L; induction L with
      | nil => intro _; simp
      | cons r rs ih =>
        intro hr
        have hr0 : runOid r.1 < NB * 256 := hr r List.mem_cons_self
        have ihrs := ih (fun x hx => hr x (List.mem_cons_of_mem _ hx))
        simp only [List.map_cons, List.sum_cons, ihrs]
        have hstep_oid : ∀ oid ∈ Finset.range (NB * 256),
            orbitVal 4 5 g (BTree.get 16 orbCodeTree oid) *
              (((r :: rs).filter fun x => runOid x.1 == oid).map fun x => runModeCoeff st x (m0 + m.val)).sum =
            (if oid = runOid r.1 then
              orbitVal 4 5 g (BTree.get 16 orbCodeTree (runOid r.1)) * runModeCoeff st r (m0 + m.val)
             else 0) +
            orbitVal 4 5 g (BTree.get 16 orbCodeTree oid) *
              ((rs.filter fun x => runOid x.1 == oid).map fun x => runModeCoeff st x (m0 + m.val)).sum := by
          intro oid _
          by_cases he : oid = runOid r.1
          · subst he; simp [List.filter_cons, mul_add]
          · have hne : (runOid r.1 == oid) = false := beq_false_of_ne (Ne.symm he)
            simp [List.filter_cons, hne, he]
        rw [Finset.sum_congr rfl hstep_oid, Finset.sum_add_distrib, Finset.sum_ite_eq',
            if_pos (Finset.mem_range.mpr hr0)]
    exact hpart allRuns (fun r hr => (hmem r hr).2)
  have hEq : ∑ m : Fin H,
      (allRuns.map fun run =>
        orbitVal 4 5 g (BTree.get 16 orbCodeTree (runOid run.1)) * runModeCoeff st run (m0 + m.val)).sum *
      (x ^ (m0 + m.val) * (1 - x) ^ (52 - (m0 + m.val))) =
    ∑ m : Fin H,
      (∑ b : Fin NB, ∑ lo : Fin 256,
        f ⟨256 * b.val + lo.val, finIdx_lt256 b lo⟩ * Δ ⟨256 * b.val + lo.val, finIdx_lt256 b lo⟩ m) *
      (x ^ (m0 + m.val) * (1 - x) ^ (53 - 1 - (m0 + m.val))) := by
    apply Finset.sum_congr rfl; intro m _
    rw [hmode_eq m, show 53 - 1 = 52 by rfl]
  rw [hEq]; exact hbern

/-! #### Per-Step Certificate Structure & Local Tile Nonpositivity -/

/-- Complete certificate for one half (`m0, H`) of a `QuadStep4x5` step. -/
structure StepHalfCert4x5 (orbCodeTree : BTree ℕ) (allRuns : List (ℕ × ℕ × ℕ))
    (st : QuadStep4x5) (m0 H : ℕ) where
  d : ℕ
  NB : ℕ
  hNB : 0 < NB
  Qs : List ℕ
  tpLoLo : BTree ℕ
  tpLoHi : BTree ℕ
  tpHiLo : BTree ℕ
  tpHiHi : BTree ℕ
  tsLoLo : BTree ℕ
  tsLoHi : BTree ℕ
  tsHiLo : BTree ℕ
  tsHiHi : BTree ℕ
  dPlusB : List ℕ
  dMinusB : List ℕ
  blocks : List (ℕ × ℕ × List (ℕ × ℕ × ℕ))
  hbasis : checkStepBasisHalf4x5 st m0 H Qs tpLoLo tpLoHi tpHiLo tpHiHi tsLoLo tsLoHi tsHiLo tsHiHi = true
  hhist : checkStepHistHalf4x5 st NB H tpLoLo tpLoHi tpHiLo tpHiHi tsLoLo tsLoHi tsHiLo tsHiHi
    dPlusB dMinusB allRuns = true
  hflow : checkBucketFlow d NB 256 76 20 H dPlusB dMinusB blocks = true
  hedges : checkFlowEdges4x5 orbCodeTree 256 blocks = true

/-- Shared geometric certificate for the 4×5 tile (`tA` → Beneš → `tB` → `allRuns`). -/
structure GeomCert4x5 where
  orbCodeTree : BTree ℕ
  hcode0 : BTree.get 16 orbCodeTree 0 = 0
  tA : BTree ℕ
  cntTree : BTree ℕ
  htA_wf : tA.WellFormed 10
  hcnt_wf : cntTree.WellFormed 10
  htA_chk : checkTreeA tA cntTree = true
  tB : BTree ℕ
  htB_wf : tB.WellFormed 10
  hbenes : ∀ F : ℕ → ℝ, sumBTree 32 2048 F tA = sumBTree 32 2048 F tB
  nActive : ℕ
  hnActive : nActive ≤ 1024
  leafRuns : ℕ → List (ℕ × ℕ × ℕ)
  hactive : ∀ idx < nActive,
    ∀ (g : TileCfg 4 5 → ℝ)
      (Φm : ℕ → ℕ → ℕ → ℝ) (Φc : ℕ → ℕ → ℕ → Fin 6 → ℝ)
      (Φa Φd : ℕ → ℕ → ℕ → Fin 4 → ℝ),
      (∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) →
      (∀ τ, g (tileFlipX τ) = g τ) → (∀ τ, g (tileFlipY τ) = g τ) →
      ∑ k ∈ Finset.range 2048, wordEval4x5 g Φm Φc Φa Φd (lane 32 k (BTree.get 10 tB idx)) =
        ((leafRuns idx).map (runEval4x5 orbCodeTree g Φm Φc Φa Φd)).sum
  hpad : ∀ idx, nActive ≤ idx → idx < 1024 → BTree.get 10 tB idx = padLeaf4x5

/-- Flat list of all runs from a `GeomCert4x5`. -/
def GeomCert4x5.allRuns (gc : GeomCert4x5) : List (ℕ × ℕ × ℕ) :=
  ((List.range gc.nActive).map gc.leafRuns).flatten

/-- Complete certificate for one `QuadStep4x5` step (both halves `0..26` and `27..52`). -/
structure StepCert4x5 (gc : GeomCert4x5) where
  st : QuadStep4x5
  hstd : IsStdGrid st
  hcLo : 0 < st.cLo
  hcHi : 0 < st.cHi
  hwPos : 0 < st.wDenom
  hwLo_sum : ∑ j : Fin 4, sqOrbSize4x5 j * st.wLo j = st.wDenom
  hwHi_sum : ∑ j : Fin 4, sqOrbSize4x5 j * st.wHi j = st.wDenom
  hpLo_eq : 4 * st.pLoNum = 4 * st.pHiNum + st.cLo + st.cHi
  hpLo_le : st.pLoNum ≤ st.denom
  half0 : StepHalfCert4x5 gc.orbCodeTree gc.allRuns st 0 27
  half1 : StepHalfCert4x5 gc.orbCodeTree gc.allRuns st 27 26

/-- **Per-Step Local Tile Nonpositivity**: any verified `StepCert4x5` proves the local 4×5
tile derivative inequality for ALL nonnegative monotone `g` and ALL `t ∈ [st.sLo, st.sHi]`. -/
theorem local_tile_nonpos_of_step_cert (gc : GeomCert4x5) (sc : StepCert4x5 gc)
    {t : ℝ} (ht : t ∈ Set.Icc sc.st.sLo sc.st.sHi)
    (g : TileCfg 4 5 → ℝ)
    (hg0 : ∀ τ, 0 ≤ g τ)
    (hg_mono : ∀ τ₁ τ₂, PartLe τ₁ τ₂ → g τ₁ ≤ g τ₂) :
    ∑ τ : TileCfg 4 5, g τ *
      (sc.st.pDerivOf t * (∑ i : TileSite 4 5, sc.st.uOf t i * tileDWeightSite 4 5 (sc.st.pOf t) t i τ) +
       (1 : ℝ) * (∑ j : TileSq 4 5, sc.st.wOf t j * tileDWeightSq 4 5 (sc.st.pOf t) t j τ)) ≤ 0 := by
  refine local_tile_of_D2Inv (sc.st.pOf t) t (sc.st.pDerivOf t) 1
    (sc.st.uOf t) (sc.st.uOf_flipX t) (sc.st.uOf_flipY t)
    (sc.st.wOf t) (sc.st.wOf_flipX t) (sc.st.wOf_flipY t) ?_ g hg0 hg_mono
  intro g' hg'0 hg'_mono hg'X hg'Y
  -- Shift `g'` so `g'' (bot) = 0`, preserving nonnegativity, monotonicity, and `D₂`-invariance
  let bot : TileCfg 4 5 := botCfg 4 5
  let g'' : TileCfg 4 5 → ℝ := fun τ => g' τ - g' bot
  have hg''_bot : g'' bot = 0 := sub_self _
  have hg''_mono : ∀ τ₁ τ₂, PartLe τ₁ τ₂ → g'' τ₁ ≤ g'' τ₂ :=
    fun τ₁ τ₂ hle => sub_le_sub_right (hg'_mono τ₁ τ₂ hle) _
  have hg''0 : ∀ τ, 0 ≤ g'' τ := by
    intro τ; dsimp only [g'']
    have hbot_le : PartLe bot τ := by
      intro b₁ b₂ _ _ hr
      exfalso; have := hr.1; simp [bot, botCfg] at this
    linarith [hg'_mono bot τ hbot_le]
  have hg''X : ∀ τ, g'' (tileFlipX τ) = g'' τ := fun τ => by dsimp only [g'']; rw [hg'X τ]
  have hg''Y : ∀ τ, g'' (tileFlipY τ) = g'' τ := fun τ => by dsimp only [g'']; rw [hg'Y τ]
  rw [tile_sum_shift_bot (sc.st.pOf t) t (sc.st.pDerivOf t) 1 (sc.st.uOf t) (sc.st.wOf t) g']
  -- Scale by `st.wDenom * polyScaleConst > 0`
  have hscale_pos : (0 : ℝ) < (sc.st.wDenom : ℝ) * polyScaleConst := by
    apply mul_pos (Nat.cast_pos.mpr sc.hwPos)
    unfold polyScaleConst pDenom4x5 sDenom4x5; norm_num
  suffices hscaled : (sc.st.wDenom : ℝ) * polyScaleConst *
      ∑ τ : TileCfg 4 5, g'' τ *
        (sc.st.pDerivOf t * (∑ i : TileSite 4 5, sc.st.uOf t i * tileDWeightSite 4 5 (sc.st.pOf t) t i τ) +
         (1 : ℝ) * (∑ j : TileSq 4 5, sc.st.wOf t j * tileDWeightSq 4 5 (sc.st.pOf t) t j τ)) ≤ 0 by
    nlinarith
  set x := sc.st.xOf t
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := by
    have hds : sc.st.ds = 1 / 20 := by
      unfold QuadStep4x5.ds QuadStep4x5.sHi QuadStep4x5.sLo
      rw [sc.hstd.1, sc.hstd.2.2.2.1]; push_cast; ring
    have hds_pos : (0 : ℝ) < sc.st.ds := by rw [hds]; norm_num
    exact ⟨div_nonneg (sub_nonneg.mpr ht.1) (le_of_lt hds_pos),
           by dsimp only [x]; unfold QuadStep4x5.xOf; rw [div_le_one hds_pos]; unfold QuadStep4x5.ds; linarith [ht.2]⟩
  -- Chain: local tile sum → canonical `wordEval4x5` → `tA` → Beneš → `tB` → `allRuns`
  rw [local_tile_eq_canon_sum_wordEval sc.st sc.hstd sc.hcLo sc.hcHi sc.hwPos ht g'' hg''_mono hg''X hg''Y]
  have htA_eq := sumBTree_tA_eq_canon_sum gc.htA_chk
    (wordEval4x5 g'' (stepΦm sc.st x) (stepΦc sc.st x) (stepΦa sc.st x) (stepΦd sc.st x))
    (by unfold wordEval4x5; simp)
  simp only [beq_iff_eq] at htA_eq
  rw [← htA_eq]
  rw [gc.hbenes _]
  rw [sumBTree_tB_eq_allRuns gc.orbCodeTree gc.tB gc.htB_wf gc.nActive gc.hnActive gc.leafRuns
    g'' hg''_mono hg''X hg''Y (stepΦm sc.st x) (stepΦc sc.st x) (stepΦa sc.st x) (stepΦd sc.st x)
    (fun idx hidx => gc.hactive idx hidx g'' _ _ _ _ hg''_mono hg''X hg''Y) gc.hpad]
  -- Expand each `runEval4x5` into its degree-52 Bernstein sum and swap sums
  have hall_eq : (gc.allRuns.map (runEval4x5 gc.orbCodeTree g'' (stepΦm sc.st x) (stepΦc sc.st x) (stepΦa sc.st x) (stepΦd sc.st x))).sum =
      ∑ idx ∈ Finset.range gc.nActive,
        ((gc.leafRuns idx).map (runEval4x5 gc.orbCodeTree g'' (stepΦm sc.st x) (stepΦc sc.st x) (stepΦa sc.st x) (stepΦd sc.st x))).sum := by
    unfold GeomCert4x5.allRuns
    rw [List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
    have hrange : ∀ (n : ℕ) (f : ℕ → ℝ), ((List.range n).map f).sum = ∑ idx ∈ Finset.range n, f idx := by
      intro n f; induction n with
      | zero => simp
      | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp
    exact hrange gc.nActive _
  rw [← hall_eq]
  have hswap : ∀ (L : List (ℕ × ℕ × ℕ)),
      (L.map (runEval4x5 gc.orbCodeTree g'' (stepΦm sc.st x) (stepΦc sc.st x) (stepΦa sc.st x) (stepΦd sc.st x))).sum =
      ∑ m ∈ Finset.range 53,
        (L.map fun run =>
          orbitVal 4 5 g'' (BTree.get 16 gc.orbCodeTree (runOid run.1)) * runModeCoeff sc.st run m).sum *
        (x ^ m * (1 - x) ^ (52 - m)) := by
    intro L; induction L with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons, ih, runEval4x5_eq_sum_mode, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro m _; ring
  rw [hswap gc.allRuns]
  -- Split `Finset.range 53` into Half 0 (`0..26`, length 27) + Half 1 (`27..52`, length 26)
  rw [show (53 : ℕ) = 27 + 26 by rfl, Finset.sum_range_add]
  have h0 : ∑ m ∈ Finset.range 27,
      (gc.allRuns.map fun run =>
        orbitVal 4 5 g'' (BTree.get 16 gc.orbCodeTree (runOid run.1)) * runModeCoeff sc.st run m).sum *
      (x ^ m * (1 - x) ^ (52 - m)) ≤ 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    simpa using step_half_nonpos_of_cert gc.hcode0 sc.half0.hNB sc.half0.hbasis sc.half0.hhist
      sc.half0.hflow sc.half0.hedges hg''0 hg''_mono hg''X hg''Y hg''_bot hx
  have h1 : ∑ m ∈ Finset.range 26,
      (gc.allRuns.map fun run =>
        orbitVal 4 5 g'' (BTree.get 16 gc.orbCodeTree (runOid run.1)) * runModeCoeff sc.st run (27 + m)).sum *
      (x ^ (27 + m) * (1 - x) ^ (52 - (27 + m))) ≤ 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact step_half_nonpos_of_cert gc.hcode0 sc.half1.hNB sc.half1.hbasis sc.half1.hhist
      sc.half1.hflow sc.half1.hedges hg''0 hg''_mono hg''X hg''Y hg''_bot hx
  linarith

/-! #### Master 10-Step Upper-Bound Theorem (`critical_le_of_4x5_cert`) -/

/-- **Master 4×5 Upper-Bound Theorem**: given the shared geometric certificate `gc` and
10 verified `QuadStep4x5` step certificates partitioning `[0, 1/2]` in steps of `1/20`
with `p(0) = p₀` and `p(1/2) = 1/2`, we have `criticalProbability ≤ p₀`. -/
theorem critical_le_of_4x5_cert
    (gc : GeomCert4x5)
    (p₀ : unitInterval)
    (steps : Fin 10 → StepCert4x5 gc)
    (hs_grid : ∀ k : Fin 10, (steps k).st.sLoNum = k.val * 500000000)
    (hp_start : (steps 0).st.pLo = (p₀ : ℝ))
    (hp_end : (steps 9).st.pHi = 1 / 2)
    (hp_join : ∀ (k : ℕ) (hk : k + 1 < 10),
      (steps ⟨k, by omega⟩).st.pHiNum = (steps ⟨k + 1, hk⟩).st.pLoNum) :
    (criticalProbability : ℝ) ≤ (p₀ : ℝ) := by
  let s_grid : Fin 11 → ℝ := fun k => (k.val : ℝ) / 20
  have hsLo_eq : ∀ k : Fin 10, (steps k).st.sLo = s_grid k.castSucc := by
    intro k; unfold QuadStep4x5.sLo; rw [hs_grid k, (steps k).hstd.1]
    dsimp only [s_grid]; simp [Fin.val_castSucc]; ring
  have hsHi_eq : ∀ k : Fin 10, (steps k).st.sHi = s_grid k.succ := by
    intro k; unfold QuadStep4x5.sHi
    have h1 := (steps k).hstd.2.2.2.1
    rw [hs_grid k] at h1
    rw [h1, (steps k).hstd.1]; dsimp only [s_grid]; simp [Fin.val_succ]; ring
  have hds_eq : ∀ k : Fin 10, (steps k).st.ds = 1 / 20 := by
    intro k; unfold QuadStep4x5.ds
    rw [hsLo_eq k, hsHi_eq k]; dsimp only [s_grid]; simp [Fin.val_castSucc, Fin.val_succ]; ring
  have hds_ne : ∀ k : Fin 10, (steps k).st.ds ≠ 0 := fun k => by rw [hds_eq k]; norm_num
  have hpLo_real : ∀ k : Fin 10,
      (steps k).st.pLo = (steps k).st.pHi +
        (steps k).st.ds * (((steps k).st.cLo : ℝ) + ((steps k).st.cHi : ℝ)) / (2 * ((steps k).st.wDenom : ℝ)) := by
    intro k
    have h4 : (4 : ℝ) * ((steps k).st.pLoNum : ℝ) =
        4 * ((steps k).st.pHiNum : ℝ) + ((steps k).st.cLo : ℝ) + ((steps k).st.cHi : ℝ) := by
      exact_mod_cast (steps k).hpLo_eq
    unfold QuadStep4x5.pLo QuadStep4x5.pHi
    rw [hds_eq k, (steps k).hstd.1, (steps k).hstd.2.1]
    push_cast
    linarith
  have hxOf_mem : ∀ (k : Fin 10) (t : ℝ), t ∈ Set.Icc (steps k).st.sLo (steps k).st.sHi →
      (steps k).st.xOf t ∈ Set.Icc (0 : ℝ) 1 := by
    intro k t ht
    have hds_pos : (0 : ℝ) < (steps k).st.ds := by rw [hds_eq k]; norm_num
    exact ⟨div_nonneg (sub_nonneg.mpr ht.1) (le_of_lt hds_pos),
           by unfold QuadStep4x5.xOf; rw [div_le_one hds_pos]; unfold QuadStep4x5.ds; linarith [ht.2]⟩
  refine critical_le_of_piecewise_tile 4 5 10 (by omega) (by omega) (by omega) p₀
    s_grid (by simp [s_grid]) (by simp [s_grid]; norm_num)
    (fun k => by dsimp only [s_grid]; simp [Fin.val_castSucc, Fin.val_succ]; linarith)
    (fun k t => (steps k).st.pOf t) (fun k t => (steps k).st.pDerivOf t)
    ?_ ?_ ?_ ?_ ?_
    (fun k t => (steps k).st.uOf t) ?_
    (fun k t => (steps k).st.wOf t) ?_
    ?_
  · -- hp_start
    have hs0 : (steps 0).st.sLo = 0 := by rw [hsLo_eq 0]; simp [s_grid]
    change (steps 0).st.pOf 0 = (p₀ : ℝ)
    rw [← hs0, (steps 0).st.pOf_sLo (hpLo_real 0), hp_start]
  · -- hp_end
    have hs9 : (steps 9).st.sHi = 1 / 2 := by rw [hsHi_eq 9]; simp [s_grid]; norm_num
    change (steps 9).st.pOf (1 / 2) = 1 / 2
    rw [← hs9, (steps 9).st.pOf_sHi (hds_ne 9), hp_end, hs9]
  · -- hp_join
    intro k hk
    have hhi : (steps ⟨k, by omega⟩).st.sHi = s_grid ⟨k + 1, by omega⟩ := hsHi_eq ⟨k, by omega⟩
    have hlo : (steps ⟨k + 1, hk⟩).st.sLo = s_grid ⟨k + 1, by omega⟩ := hsLo_eq ⟨k + 1, hk⟩
    rw [← hhi, (steps ⟨k, by omega⟩).st.pOf_sHi (hds_ne ⟨k, by omega⟩),
        hhi, ← hlo, (steps ⟨k + 1, hk⟩).st.pOf_sLo (hpLo_real ⟨k + 1, hk⟩)]
    unfold QuadStep4x5.pHi QuadStep4x5.pLo
    rw [hp_join k hk, (steps ⟨k, by omega⟩).hstd.1, (steps ⟨k + 1, hk⟩).hstd.1]
  · -- hp_deriv
    intro k t _
    exact (steps k).st.hasDerivAt_pOf (hds_ne k) (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (steps k).hwPos)) t
  · -- hp_bounds
    intro k t ht
    rw [← hsLo_eq k, ← hsHi_eq k] at ht
    have hpHi0 : (0 : ℝ) ≤ (steps k).st.pHi := by
      unfold QuadStep4x5.pHi; positivity
    have hpLo1 : (steps k).st.pLo ≤ 1 := by
      unfold QuadStep4x5.pLo
      have hd : (0 : ℝ) < ((steps k).st.denom : ℝ) := by rw [(steps k).hstd.1]; norm_num
      rw [div_le_one hd]
      exact_mod_cast (steps k).hpLo_le
    exact (steps k).st.pOf_bounds hpHi0 hpLo1 (hpLo_real k)
      (by rw [hds_eq k]; norm_num) (Nat.cast_pos.mpr (steps k).hwPos) (hxOf_mem k t ht)
  · -- hu
    intro k t ht
    rw [← hsLo_eq k, ← hsHi_eq k] at ht
    exact (steps k).st.sum_uOf (steps k).hcLo (steps k).hcHi (hxOf_mem k t ht)
  · -- hw
    intro k t _
    exact (steps k).st.sum_wOf (steps k).hwPos (steps k).hwLo_sum (steps k).hwHi_sum t
  · -- hlocal
    intro k t ht g hg0 hg_mono
    rw [← hsLo_eq k, ← hsHi_eq k] at ht
    exact local_tile_nonpos_of_step_cert gc (steps k) ht g hg0 hg_mono

end SquareSite.Upper.Tile4x5Master
