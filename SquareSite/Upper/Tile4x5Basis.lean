import SquareSite.Upper.Tile4x5Flow

/-!
# 4×5 Exact Bernstein Basis Polynomials & Rounding (`Tile4x5Basis.lean`)

Constructs the exact degree-52 homogeneous Bernstein `List Int` basis polynomials
(`tpLoPoly`, `tpHiPoly`, `tsLoPoly`, `tsHiPoly`) for any `QuadStep4x5` step with
`denom = 10^10`, `wDenom = 10^9`, `ds = 1/20`, proves the exact local derivative
factorization for any 4×5 active state `(s, a)`, and proves rounding soundness for
packed `Nat` lower/upper bounds `checkPolyBounds`.
-/

namespace SquareSite.Upper.Tile4x5Basis

open SquareSite.Upper.TorusRusso
open SquareSite.Upper.TileCertEngine
open SquareSite.Upper.TileVerifier
open SquareSite.Upper.TileCertBridge
open SquareSite.Upper.Tile4x5Engine
open SquareSite.Upper.Tile4x5Flow

/-! ### Part 1: Polynomial Power & Degree Elevation Helpers -/

def polyPow (p : List Int) : Nat → List Int
  | 0 => [1]
  | n + 1 => polyMul p (polyPow p n)

def polyElevN : Nat → List Int → List Int
  | 0, p => p
  | k + 1, p => polyElevN k (polyElev p)

theorem polyPow_ne_nil {p : List Int} (hp : p ≠ []) (n : Nat) : polyPow p n ≠ [] := by
  induction n with
  | zero => simp [polyPow]
  | succ n ih =>
    intro h
    have hlen := polyMul_length hp ih
    rw [polyPow] at h; rw [h] at hlen
    have hp1 : 1 ≤ p.length := List.length_pos_iff.mpr hp
    have hih1 : 1 ≤ (polyPow p n).length := List.length_pos_iff.mpr ih
    simp at hlen; omega

theorem polyPow_length {p : List Int} (hp : p ≠ []) (n : Nat) :
    (polyPow p n).length = n * (p.length - 1) + 1 := by
  induction n with
  | zero => simp [polyPow]
  | succ n ih =>
    rw [polyPow, polyMul_length hp (polyPow_ne_nil hp n), ih]
    have hp1 : 1 ≤ p.length := List.length_pos_iff.mpr hp
    have : (n + 1) * (p.length - 1) = n * (p.length - 1) + (p.length - 1) := by ring
    omega

theorem evalHomog_pow {p : List Int} (hp : p ≠ []) (n : Nat) (x : ℝ) :
    evalHomog (polyPow p n) x = (evalHomog p x) ^ n := by
  induction n with
  | zero => simp [polyPow, evalHomog]
  | succ n ih =>
    rw [polyPow, evalHomog_mul hp (polyPow_ne_nil hp n), ih, pow_succ']

theorem polyElev_length (xs : List Int) : (polyElev xs).length = xs.length + 1 := by
  unfold polyElev
  have : ∀ (us vs : List Int), vs.length = us.length + 1 → (polyAdd us vs).length = us.length + 1 := by
    intro us
    induction us with
    | nil => intro vs h; simp [polyAdd, h]
    | cons u us ih =>
      intro vs h
      cases vs with
      | nil => simp at h
      | cons v vs =>
        simp only [polyAdd, List.length_cons] at h ⊢
        exact congrArg Nat.succ (ih vs (by omega))
  exact this xs (0 :: xs) (by simp)

theorem polyElevN_length (k : Nat) (xs : List Int) : (polyElevN k xs).length = xs.length + k := by
  induction k generalizing xs with
  | zero => simp [polyElevN]
  | succ k ih =>
    rw [polyElevN, ih, polyElev_length]; omega

theorem evalHomog_elevN (k : Nat) {xs : List Int} (hxs : xs ≠ []) (x : ℝ) :
    evalHomog (polyElevN k xs) x = evalHomog xs x := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    have hne : polyElev xs ≠ [] := by
      intro h; have := polyElev_length xs; rw [h] at this; simp at this
    rw [polyElevN, ih hne, evalHomog_elev xs hxs]

/-! ### Part 2: Exact Scaled `p(t)`, `1 - p(t)`, `s(t)`, `1 - s(t)` Polynomials -/

def pDenom4x5 : Nat := 40000000000
def sDenom4x5 : Nat := 20

def pPoly (st : QuadStep4x5) : List Int :=
  [(4 * st.pHiNum + st.cLo + st.cHi : Nat),
   (8 * st.pHiNum + 2 * st.cHi : Nat),
   (4 * st.pHiNum : Nat)]

def qPoly (st : QuadStep4x5) : List Int :=
  [(pDenom4x5 : Int) - (4 * st.pHiNum + st.cLo + st.cHi : Nat),
   (2 * pDenom4x5 : Int) - (8 * st.pHiNum + 2 * st.cHi : Nat),
   (pDenom4x5 : Int) - (4 * st.pHiNum : Nat)]

def sPoly (st : QuadStep4x5) : List Int :=
  [(st.sLoNum / 500000000 : Nat), (st.sHiNum / 500000000 : Nat)]

def rPoly (st : QuadStep4x5) : List Int :=
  [(sDenom4x5 : Int) - (st.sLoNum / 500000000 : Nat),
   (sDenom4x5 : Int) - (st.sHiNum / 500000000 : Nat)]

/-- Predicate asserting a `QuadStep4x5` uses the standard 4×5 grid (`denom = 10^10`,
`wDenom = 10^9`, `sLoNum = 5e8 * k`, `sHiNum = 5e8 * (k + 1)`). -/
def IsStdGrid (st : QuadStep4x5) : Prop :=
  st.denom = 10000000000 ∧
  st.wDenom = 1000000000 ∧
  st.sLoNum % 500000000 = 0 ∧
  st.sHiNum = st.sLoNum + 500000000 ∧
  st.sHiNum ≤ 10000000000

theorem evalHomog_pPoly {st : QuadStep4x5} (hstd : IsStdGrid st) (t : ℝ) :
    evalHomog (pPoly st) (st.xOf t) = (pDenom4x5 : ℝ) * st.pOf t := by
  rcases hstd with ⟨hD, hW, _, hHi, _⟩
  unfold pPoly evalHomog QuadStep4x5.pOf QuadStep4x5.pHi QuadStep4x5.ds QuadStep4x5.sLo QuadStep4x5.sHi pDenom4x5
  rw [hD, hW, hHi]
  simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel, List.zipIdx_cons, List.zipIdx_nil,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem evalHomog_qPoly {st : QuadStep4x5} (hstd : IsStdGrid st) (t : ℝ) :
    evalHomog (qPoly st) (st.xOf t) = (pDenom4x5 : ℝ) * (1 - st.pOf t) := by
  have hp := evalHomog_pPoly hstd t
  unfold qPoly pPoly evalHomog pDenom4x5 at *
  simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel, List.zipIdx_cons, List.zipIdx_nil,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hp ⊢
  push_cast at hp ⊢
  have h1 : ((40000000000 : ℝ) - (4 * (st.pHiNum : ℝ) + (st.cLo : ℝ) + (st.cHi : ℝ))) * st.xOf t ^ 0 * (1 - st.xOf t) ^ 2 +
      ((80000000000 - (8 * (st.pHiNum : ℝ) + 2 * (st.cHi : ℝ))) * st.xOf t ^ 1 * (1 - st.xOf t) ^ 1 +
       ((40000000000 - 4 * (st.pHiNum : ℝ)) * st.xOf t ^ 2 * (1 - st.xOf t) ^ 0 + 0)) +
      ((4 * (st.pHiNum : ℝ) + (st.cLo : ℝ) + (st.cHi : ℝ)) * st.xOf t ^ 0 * (1 - st.xOf t) ^ 2 +
      ((8 * (st.pHiNum : ℝ) + 2 * (st.cHi : ℝ)) * st.xOf t ^ 1 * (1 - st.xOf t) ^ 1 +
       (4 * (st.pHiNum : ℝ) * st.xOf t ^ 2 * (1 - st.xOf t) ^ 0 + 0))) = 40000000000 := by ring
  linarith

theorem evalHomog_sPoly {st : QuadStep4x5} (hstd : IsStdGrid st) (t : ℝ) :
    evalHomog (sPoly st) (st.xOf t) = (sDenom4x5 : ℝ) * t := by
  rcases hstd with ⟨hD, _, hMod, hHi, _⟩
  have hdivLo : (st.sLoNum / 500000000 : Nat) * 500000000 = st.sLoNum :=
    Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hMod)
  have hdivHi : (st.sHiNum / 500000000 : Nat) = st.sLoNum / 500000000 + 1 := by
    rw [hHi, Nat.add_div_right _ (by norm_num)]
  have hds : st.ds = 1 / 20 := by
    unfold QuadStep4x5.ds QuadStep4x5.sHi QuadStep4x5.sLo
    rw [hD, hHi]; push_cast; ring
  unfold sPoly evalHomog QuadStep4x5.xOf QuadStep4x5.sLo sDenom4x5
  rw [hds, hD, hdivHi]
  simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel, List.zipIdx_cons, List.zipIdx_nil,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have h1 : ((st.sLoNum / 500000000 : Nat) : ℝ) * 500000000 = (st.sLoNum : ℝ) := by exact_mod_cast hdivLo
  simp only [Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_natCast, Int.cast_one, Nat.cast_ofNat]
  calc ((st.sLoNum / 500000000 : Nat) : ℝ) * ((t - (st.sLoNum : ℝ) / 10000000000) / (1 / 20)) ^ 0 *
        (1 - (t - (st.sLoNum : ℝ) / 10000000000) / (1 / 20)) ^ (0 + 1 - 0) +
        ((((st.sLoNum / 500000000 : Nat) : ℝ) + 1) * ((t - (st.sLoNum : ℝ) / 10000000000) / (1 / 20)) ^ (0 + 1) *
        (1 - (t - (st.sLoNum : ℝ) / 10000000000) / (1 / 20)) ^ 0 + 0)
      = 20 * t + (((st.sLoNum / 500000000 : Nat) : ℝ) * 500000000 - (st.sLoNum : ℝ)) / 500000000 := by ring
    _ = 20 * t := by rw [h1]; ring

theorem evalHomog_rPoly {st : QuadStep4x5} (hstd : IsStdGrid st) (t : ℝ) :
    evalHomog (rPoly st) (st.xOf t) = (sDenom4x5 : ℝ) * (1 - t) := by
  have hs := evalHomog_sPoly hstd t
  unfold rPoly sPoly evalHomog sDenom4x5 at *
  simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel, List.zipIdx_cons, List.zipIdx_nil,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hs ⊢
  push_cast at hs ⊢
  have h1 : ((20 : ℝ) - ((st.sLoNum / 500000000 : Nat) : ℝ)) * st.xOf t ^ 0 * (1 - st.xOf t) ^ 1 +
      (((20 : ℝ) - ((st.sHiNum / 500000000 : Nat) : ℝ)) * st.xOf t ^ 1 * (1 - st.xOf t) ^ 0 + 0) +
      (((st.sLoNum / 500000000 : Nat) : ℝ) * st.xOf t ^ 0 * (1 - st.xOf t) ^ 1 +
      (((st.sHiNum / 500000000 : Nat) : ℝ) * st.xOf t ^ 1 * (1 - st.xOf t) ^ 0 + 0)) = 20 := by ring
  linarith

/-! ### Part 3: Degree-52 Basis Polynomials `tpLoPoly`, `tpHiPoly`, `tsLoPoly`, `tsHiPoly` -/

def tpLoPoly (st : QuadStep4x5) (n1 at_ dt : Nat) : List Int :=
  polyScale ((pDenom4x5 : Int) * (sDenom4x5 : Int) ^ (12 - at_))
    (polyElevN (13 - at_)
      (polyMul
        (polyMul (polyPow (pPoly st) n1) (polyPow (qPoly st) (19 - n1)))
        (polyMul (polyMul (polyPow (sPoly st) dt) (polyPow (rPoly st) (at_ - dt))) [1, 0])))

def tpHiPoly (st : QuadStep4x5) (n1 at_ dt : Nat) : List Int :=
  polyScale ((pDenom4x5 : Int) * (sDenom4x5 : Int) ^ (12 - at_))
    (polyElevN (13 - at_)
      (polyMul
        (polyMul (polyPow (pPoly st) n1) (polyPow (qPoly st) (19 - n1)))
        (polyMul (polyMul (polyPow (sPoly st) dt) (polyPow (rPoly st) (at_ - dt))) [0, 1])))

def tsLoPoly (st : QuadStep4x5) (n1 at_ dt : Nat) : List Int :=
  polyScale ((sDenom4x5 : Int) ^ (13 - at_))
    (polyElevN (12 - at_)
      (polyMul
        (polyMul (polyPow (pPoly st) n1) (polyPow (qPoly st) (20 - n1)))
        (polyMul (polyMul (polyPow (sPoly st) dt) (polyPow (rPoly st) (at_ - 1 - dt))) [1, 0])))

def tsHiPoly (st : QuadStep4x5) (n1 at_ dt : Nat) : List Int :=
  polyScale ((sDenom4x5 : Int) ^ (13 - at_))
    (polyElevN (12 - at_)
      (polyMul
        (polyMul (polyPow (pPoly st) n1) (polyPow (qPoly st) (20 - n1)))
        (polyMul (polyMul (polyPow (sPoly st) dt) (polyPow (rPoly st) (at_ - 1 - dt))) [0, 1])))

private theorem polyMul_ne_nil {as bs : List Int} (ha : as ≠ []) (hb : bs ≠ []) : polyMul as bs ≠ [] := by
  intro h
  have hlen := polyMul_length ha hb
  rw [h] at hlen
  have h1 : 1 ≤ as.length := List.length_pos_iff.mpr ha
  have h2 : 1 ≤ bs.length := List.length_pos_iff.mpr hb
  simp at hlen; omega

theorem tpLoPoly_length (st : QuadStep4x5) {n1 at_ dt : Nat} (hn : n1 ≤ 19) (ha : at_ ≤ 12) (hd : dt ≤ at_) :
    (tpLoPoly st n1 at_ dt).length = 53 := by
  unfold tpLoPoly polyScale
  rw [List.length_map, polyElevN_length]
  have hp : pPoly st ≠ [] := by simp [pPoly]
  have hq : qPoly st ≠ [] := by simp [qPoly]
  have hs : sPoly st ≠ [] := by simp [sPoly]
  have hr : rPoly st ≠ [] := by simp [rPoly]
  have h1 : [1, 0] ≠ ([] : List Int) := by simp
  rw [polyMul_length (polyMul_ne_nil (polyPow_ne_nil hp _) (polyPow_ne_nil hq _))
        (polyMul_ne_nil (polyMul_ne_nil (polyPow_ne_nil hs _) (polyPow_ne_nil hr _)) h1),
      polyMul_length (polyPow_ne_nil hp _) (polyPow_ne_nil hq _),
      polyMul_length (polyMul_ne_nil (polyPow_ne_nil hs _) (polyPow_ne_nil hr _)) h1,
      polyMul_length (polyPow_ne_nil hs _) (polyPow_ne_nil hr _),
      polyPow_length hp, polyPow_length hq, polyPow_length hs, polyPow_length hr]
  simp only [pPoly, qPoly, sPoly, rPoly, List.length_cons, List.length_nil]
  omega

theorem tpHiPoly_length (st : QuadStep4x5) {n1 at_ dt : Nat} (hn : n1 ≤ 19) (ha : at_ ≤ 12) (hd : dt ≤ at_) :
    (tpHiPoly st n1 at_ dt).length = 53 := by
  unfold tpHiPoly polyScale
  rw [List.length_map, polyElevN_length]
  have hp : pPoly st ≠ [] := by simp [pPoly]
  have hq : qPoly st ≠ [] := by simp [qPoly]
  have hs : sPoly st ≠ [] := by simp [sPoly]
  have hr : rPoly st ≠ [] := by simp [rPoly]
  have h1 : [0, 1] ≠ ([] : List Int) := by simp
  rw [polyMul_length (polyMul_ne_nil (polyPow_ne_nil hp _) (polyPow_ne_nil hq _))
        (polyMul_ne_nil (polyMul_ne_nil (polyPow_ne_nil hs _) (polyPow_ne_nil hr _)) h1),
      polyMul_length (polyPow_ne_nil hp _) (polyPow_ne_nil hq _),
      polyMul_length (polyMul_ne_nil (polyPow_ne_nil hs _) (polyPow_ne_nil hr _)) h1,
      polyMul_length (polyPow_ne_nil hs _) (polyPow_ne_nil hr _),
      polyPow_length hp, polyPow_length hq, polyPow_length hs, polyPow_length hr]
  simp only [pPoly, qPoly, sPoly, rPoly, List.length_cons, List.length_nil]
  omega

theorem tsLoPoly_length (st : QuadStep4x5) {n1 at_ dt : Nat} (hn : n1 ≤ 20) (ha1 : 1 ≤ at_) (ha : at_ ≤ 12) (hd : dt ≤ at_ - 1) :
    (tsLoPoly st n1 at_ dt).length = 53 := by
  unfold tsLoPoly polyScale
  rw [List.length_map, polyElevN_length]
  have hp : pPoly st ≠ [] := by simp [pPoly]
  have hq : qPoly st ≠ [] := by simp [qPoly]
  have hs : sPoly st ≠ [] := by simp [sPoly]
  have hr : rPoly st ≠ [] := by simp [rPoly]
  have h1 : [1, 0] ≠ ([] : List Int) := by simp
  rw [polyMul_length (polyMul_ne_nil (polyPow_ne_nil hp _) (polyPow_ne_nil hq _))
        (polyMul_ne_nil (polyMul_ne_nil (polyPow_ne_nil hs _) (polyPow_ne_nil hr _)) h1),
      polyMul_length (polyPow_ne_nil hp _) (polyPow_ne_nil hq _),
      polyMul_length (polyMul_ne_nil (polyPow_ne_nil hs _) (polyPow_ne_nil hr _)) h1,
      polyMul_length (polyPow_ne_nil hs _) (polyPow_ne_nil hr _),
      polyPow_length hp, polyPow_length hq, polyPow_length hs, polyPow_length hr]
  simp only [pPoly, qPoly, sPoly, rPoly, List.length_cons, List.length_nil]
  omega

theorem tsHiPoly_length (st : QuadStep4x5) {n1 at_ dt : Nat} (hn : n1 ≤ 20) (ha1 : 1 ≤ at_) (ha : at_ ≤ 12) (hd : dt ≤ at_ - 1) :
    (tsHiPoly st n1 at_ dt).length = 53 := by
  unfold tsHiPoly polyScale
  rw [List.length_map, polyElevN_length]
  have hp : pPoly st ≠ [] := by simp [pPoly]
  have hq : qPoly st ≠ [] := by simp [qPoly]
  have hs : sPoly st ≠ [] := by simp [sPoly]
  have hr : rPoly st ≠ [] := by simp [rPoly]
  have h1 : [0, 1] ≠ ([] : List Int) := by simp
  rw [polyMul_length (polyMul_ne_nil (polyPow_ne_nil hp _) (polyPow_ne_nil hq _))
        (polyMul_ne_nil (polyMul_ne_nil (polyPow_ne_nil hs _) (polyPow_ne_nil hr _)) h1),
      polyMul_length (polyPow_ne_nil hp _) (polyPow_ne_nil hq _),
      polyMul_length (polyMul_ne_nil (polyPow_ne_nil hs _) (polyPow_ne_nil hr _)) h1,
      polyMul_length (polyPow_ne_nil hs _) (polyPow_ne_nil hr _),
      polyPow_length hp, polyPow_length hq, polyPow_length hs, polyPow_length hr]
  simp only [pPoly, qPoly, sPoly, rPoly, List.length_cons, List.length_nil]
  omega

/-- Common positive scaling constant `C_scale = (4*10^10)^20 * 20^12`. -/
noncomputable def polyScaleConst : ℝ := (pDenom4x5 : ℝ) ^ 20 * (sDenom4x5 : ℝ) ^ 12

theorem polyScaleConst_pos : 0 < polyScaleConst := by
  unfold polyScaleConst pDenom4x5 sDenom4x5; positivity

theorem evalHomog_tpLoPoly {st : QuadStep4x5} (hstd : IsStdGrid st)
    {n1 at_ dt : Nat} (hn : n1 ≤ 19) (ha : at_ ≤ 12) (hd : dt ≤ at_) (t : ℝ) :
    evalHomog (tpLoPoly st n1 at_ dt) (st.xOf t) =
    polyScaleConst * (1 - st.xOf t) *
      (st.pOf t ^ n1 * (1 - st.pOf t) ^ (19 - n1)) * (t ^ dt * (1 - t) ^ (at_ - dt)) := by
  have hp : pPoly st ≠ [] := by simp [pPoly]
  have hq : qPoly st ≠ [] := by simp [qPoly]
  have hs : sPoly st ≠ [] := by simp [sPoly]
  have hr : rPoly st ≠ [] := by simp [rPoly]
  have h1 : [1, 0] ≠ ([] : List Int) := by simp
  unfold tpLoPoly polyScaleConst
  rw [evalHomog_scale,
      evalHomog_elevN _ (polyMul_ne_nil (polyMul_ne_nil (polyPow_ne_nil hp _) (polyPow_ne_nil hq _))
        (polyMul_ne_nil (polyMul_ne_nil (polyPow_ne_nil hs _) (polyPow_ne_nil hr _)) h1)),
      evalHomog_mul (polyMul_ne_nil (polyPow_ne_nil hp _) (polyPow_ne_nil hq _))
        (polyMul_ne_nil (polyMul_ne_nil (polyPow_ne_nil hs _) (polyPow_ne_nil hr _)) h1),
      evalHomog_mul (polyPow_ne_nil hp _) (polyPow_ne_nil hq _),
      evalHomog_mul (polyMul_ne_nil (polyPow_ne_nil hs _) (polyPow_ne_nil hr _)) h1,
      evalHomog_mul (polyPow_ne_nil hs _) (polyPow_ne_nil hr _),
      evalHomog_pow hp, evalHomog_pow hq, evalHomog_pow hs, evalHomog_pow hr,
      evalHomog_pPoly hstd, evalHomog_qPoly hstd, evalHomog_sPoly hstd, evalHomog_rPoly hstd]
  have hlin : evalHomog [1, 0] (st.xOf t) = 1 - st.xOf t := by
    simp [evalHomog]
  rw [hlin]
  push_cast
  have hp20 : (pDenom4x5 : ℝ) * (pDenom4x5 : ℝ) ^ n1 * (pDenom4x5 : ℝ) ^ (19 - n1) = (pDenom4x5 : ℝ) ^ 20 := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have hs12 : (sDenom4x5 : ℝ) ^ (12 - at_) * (sDenom4x5 : ℝ) ^ dt * (sDenom4x5 : ℝ) ^ (at_ - dt) = (sDenom4x5 : ℝ) ^ 12 := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [mul_pow, mul_pow, mul_pow, mul_pow]
  calc ((pDenom4x5 : ℝ) * (sDenom4x5 : ℝ) ^ (12 - at_)) *
        (((pDenom4x5 : ℝ) ^ n1 * st.pOf t ^ n1 * ((pDenom4x5 : ℝ) ^ (19 - n1) * (1 - st.pOf t) ^ (19 - n1))) *
         (((sDenom4x5 : ℝ) ^ dt * t ^ dt * ((sDenom4x5 : ℝ) ^ (at_ - dt) * (1 - t) ^ (at_ - dt))) * (1 - st.xOf t)))
      = ((pDenom4x5 : ℝ) * (pDenom4x5 : ℝ) ^ n1 * (pDenom4x5 : ℝ) ^ (19 - n1)) *
        ((sDenom4x5 : ℝ) ^ (12 - at_) * (sDenom4x5 : ℝ) ^ dt * (sDenom4x5 : ℝ) ^ (at_ - dt)) *
        (1 - st.xOf t) * (st.pOf t ^ n1 * (1 - st.pOf t) ^ (19 - n1)) * (t ^ dt * (1 - t) ^ (at_ - dt)) := by ring
    _ = _ := by rw [hp20, hs12]

theorem evalHomog_tpHiPoly {st : QuadStep4x5} (hstd : IsStdGrid st)
    {n1 at_ dt : Nat} (hn : n1 ≤ 19) (ha : at_ ≤ 12) (hd : dt ≤ at_) (t : ℝ) :
    evalHomog (tpHiPoly st n1 at_ dt) (st.xOf t) =
    polyScaleConst * st.xOf t *
      (st.pOf t ^ n1 * (1 - st.pOf t) ^ (19 - n1)) * (t ^ dt * (1 - t) ^ (at_ - dt)) := by
  have hp : pPoly st ≠ [] := by simp [pPoly]
  have hq : qPoly st ≠ [] := by simp [qPoly]
  have hs : sPoly st ≠ [] := by simp [sPoly]
  have hr : rPoly st ≠ [] := by simp [rPoly]
  have h1 : [0, 1] ≠ ([] : List Int) := by simp
  unfold tpHiPoly polyScaleConst
  rw [evalHomog_scale,
      evalHomog_elevN _ (polyMul_ne_nil (polyMul_ne_nil (polyPow_ne_nil hp _) (polyPow_ne_nil hq _))
        (polyMul_ne_nil (polyMul_ne_nil (polyPow_ne_nil hs _) (polyPow_ne_nil hr _)) h1)),
      evalHomog_mul (polyMul_ne_nil (polyPow_ne_nil hp _) (polyPow_ne_nil hq _))
        (polyMul_ne_nil (polyMul_ne_nil (polyPow_ne_nil hs _) (polyPow_ne_nil hr _)) h1),
      evalHomog_mul (polyPow_ne_nil hp _) (polyPow_ne_nil hq _),
      evalHomog_mul (polyMul_ne_nil (polyPow_ne_nil hs _) (polyPow_ne_nil hr _)) h1,
      evalHomog_mul (polyPow_ne_nil hs _) (polyPow_ne_nil hr _),
      evalHomog_pow hp, evalHomog_pow hq, evalHomog_pow hs, evalHomog_pow hr,
      evalHomog_pPoly hstd, evalHomog_qPoly hstd, evalHomog_sPoly hstd, evalHomog_rPoly hstd]
  have hlin : evalHomog [0, 1] (st.xOf t) = st.xOf t := by
    simp [evalHomog]
  rw [hlin]
  push_cast
  have hp20 : (pDenom4x5 : ℝ) * (pDenom4x5 : ℝ) ^ n1 * (pDenom4x5 : ℝ) ^ (19 - n1) = (pDenom4x5 : ℝ) ^ 20 := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  have hs12 : (sDenom4x5 : ℝ) ^ (12 - at_) * (sDenom4x5 : ℝ) ^ dt * (sDenom4x5 : ℝ) ^ (at_ - dt) = (sDenom4x5 : ℝ) ^ 12 := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [mul_pow, mul_pow, mul_pow, mul_pow]
  calc ((pDenom4x5 : ℝ) * (sDenom4x5 : ℝ) ^ (12 - at_)) *
        (((pDenom4x5 : ℝ) ^ n1 * st.pOf t ^ n1 * ((pDenom4x5 : ℝ) ^ (19 - n1) * (1 - st.pOf t) ^ (19 - n1))) *
         (((sDenom4x5 : ℝ) ^ dt * t ^ dt * ((sDenom4x5 : ℝ) ^ (at_ - dt) * (1 - t) ^ (at_ - dt))) * st.xOf t))
      = ((pDenom4x5 : ℝ) * (pDenom4x5 : ℝ) ^ n1 * (pDenom4x5 : ℝ) ^ (19 - n1)) *
        ((sDenom4x5 : ℝ) ^ (12 - at_) * (sDenom4x5 : ℝ) ^ dt * (sDenom4x5 : ℝ) ^ (at_ - dt)) *
        st.xOf t * (st.pOf t ^ n1 * (1 - st.pOf t) ^ (19 - n1)) * (t ^ dt * (1 - t) ^ (at_ - dt)) := by ring
    _ = _ := by rw [hp20, hs12]

theorem evalHomog_tsLoPoly {st : QuadStep4x5} (hstd : IsStdGrid st)
    {n1 at_ dt : Nat} (hn : n1 ≤ 20) (ha1 : 1 ≤ at_) (ha : at_ ≤ 12) (hd : dt ≤ at_ - 1) (t : ℝ) :
    evalHomog (tsLoPoly st n1 at_ dt) (st.xOf t) =
    polyScaleConst * (1 - st.xOf t) *
      (st.pOf t ^ n1 * (1 - st.pOf t) ^ (20 - n1)) * (t ^ dt * (1 - t) ^ (at_ - 1 - dt)) := by
  have hp : pPoly st ≠ [] := by simp [pPoly]
  have hq : qPoly st ≠ [] := by simp [qPoly]
  have hs : sPoly st ≠ [] := by simp [sPoly]
  have hr : rPoly st ≠ [] := by simp [rPoly]
  have h1 : [1, 0] ≠ ([] : List Int) := by simp
  unfold tsLoPoly polyScaleConst
  rw [evalHomog_scale,
      evalHomog_elevN _ (polyMul_ne_nil (polyMul_ne_nil (polyPow_ne_nil hp _) (polyPow_ne_nil hq _))
        (polyMul_ne_nil (polyMul_ne_nil (polyPow_ne_nil hs _) (polyPow_ne_nil hr _)) h1)),
      evalHomog_mul (polyMul_ne_nil (polyPow_ne_nil hp _) (polyPow_ne_nil hq _))
        (polyMul_ne_nil (polyMul_ne_nil (polyPow_ne_nil hs _) (polyPow_ne_nil hr _)) h1),
      evalHomog_mul (polyPow_ne_nil hp _) (polyPow_ne_nil hq _),
      evalHomog_mul (polyMul_ne_nil (polyPow_ne_nil hs _) (polyPow_ne_nil hr _)) h1,
      evalHomog_mul (polyPow_ne_nil hs _) (polyPow_ne_nil hr _),
      evalHomog_pow hp, evalHomog_pow hq, evalHomog_pow hs, evalHomog_pow hr,
      evalHomog_pPoly hstd, evalHomog_qPoly hstd, evalHomog_sPoly hstd, evalHomog_rPoly hstd]
  have hlin : evalHomog [1, 0] (st.xOf t) = 1 - st.xOf t := by simp [evalHomog]
  rw [hlin]
  push_cast
  have hp20 : (pDenom4x5 : ℝ) ^ n1 * (pDenom4x5 : ℝ) ^ (20 - n1) = (pDenom4x5 : ℝ) ^ 20 := by
    rw [← pow_add]; congr 1; omega
  have hs12 : (sDenom4x5 : ℝ) ^ (13 - at_) * (sDenom4x5 : ℝ) ^ dt * (sDenom4x5 : ℝ) ^ (at_ - 1 - dt) = (sDenom4x5 : ℝ) ^ 12 := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [mul_pow, mul_pow, mul_pow, mul_pow]
  calc (sDenom4x5 : ℝ) ^ (13 - at_) *
        (((pDenom4x5 : ℝ) ^ n1 * st.pOf t ^ n1 * ((pDenom4x5 : ℝ) ^ (20 - n1) * (1 - st.pOf t) ^ (20 - n1))) *
         (((sDenom4x5 : ℝ) ^ dt * t ^ dt * ((sDenom4x5 : ℝ) ^ (at_ - 1 - dt) * (1 - t) ^ (at_ - 1 - dt))) * (1 - st.xOf t)))
      = ((pDenom4x5 : ℝ) ^ n1 * (pDenom4x5 : ℝ) ^ (20 - n1)) *
        ((sDenom4x5 : ℝ) ^ (13 - at_) * (sDenom4x5 : ℝ) ^ dt * (sDenom4x5 : ℝ) ^ (at_ - 1 - dt)) *
        (1 - st.xOf t) * (st.pOf t ^ n1 * (1 - st.pOf t) ^ (20 - n1)) * (t ^ dt * (1 - t) ^ (at_ - 1 - dt)) := by ring
    _ = _ := by rw [hp20, hs12]

theorem evalHomog_tsHiPoly {st : QuadStep4x5} (hstd : IsStdGrid st)
    {n1 at_ dt : Nat} (hn : n1 ≤ 20) (ha1 : 1 ≤ at_) (ha : at_ ≤ 12) (hd : dt ≤ at_ - 1) (t : ℝ) :
    evalHomog (tsHiPoly st n1 at_ dt) (st.xOf t) =
    polyScaleConst * st.xOf t *
      (st.pOf t ^ n1 * (1 - st.pOf t) ^ (20 - n1)) * (t ^ dt * (1 - t) ^ (at_ - 1 - dt)) := by
  have hp : pPoly st ≠ [] := by simp [pPoly]
  have hq : qPoly st ≠ [] := by simp [qPoly]
  have hs : sPoly st ≠ [] := by simp [sPoly]
  have hr : rPoly st ≠ [] := by simp [rPoly]
  have h1 : [0, 1] ≠ ([] : List Int) := by simp
  unfold tsHiPoly polyScaleConst
  rw [evalHomog_scale,
      evalHomog_elevN _ (polyMul_ne_nil (polyMul_ne_nil (polyPow_ne_nil hp _) (polyPow_ne_nil hq _))
        (polyMul_ne_nil (polyMul_ne_nil (polyPow_ne_nil hs _) (polyPow_ne_nil hr _)) h1)),
      evalHomog_mul (polyMul_ne_nil (polyPow_ne_nil hp _) (polyPow_ne_nil hq _))
        (polyMul_ne_nil (polyMul_ne_nil (polyPow_ne_nil hs _) (polyPow_ne_nil hr _)) h1),
      evalHomog_mul (polyPow_ne_nil hp _) (polyPow_ne_nil hq _),
      evalHomog_mul (polyMul_ne_nil (polyPow_ne_nil hs _) (polyPow_ne_nil hr _)) h1,
      evalHomog_mul (polyPow_ne_nil hs _) (polyPow_ne_nil hr _),
      evalHomog_pow hp, evalHomog_pow hq, evalHomog_pow hs, evalHomog_pow hr,
      evalHomog_pPoly hstd, evalHomog_qPoly hstd, evalHomog_sPoly hstd, evalHomog_rPoly hstd]
  have hlin : evalHomog [0, 1] (st.xOf t) = st.xOf t := by simp [evalHomog]
  rw [hlin]
  push_cast
  have hp20 : (pDenom4x5 : ℝ) ^ n1 * (pDenom4x5 : ℝ) ^ (20 - n1) = (pDenom4x5 : ℝ) ^ 20 := by
    rw [← pow_add]; congr 1; omega
  have hs12 : (sDenom4x5 : ℝ) ^ (13 - at_) * (sDenom4x5 : ℝ) ^ dt * (sDenom4x5 : ℝ) ^ (at_ - 1 - dt) = (sDenom4x5 : ℝ) ^ 12 := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  rw [mul_pow, mul_pow, mul_pow, mul_pow]
  calc (sDenom4x5 : ℝ) ^ (13 - at_) *
        (((pDenom4x5 : ℝ) ^ n1 * st.pOf t ^ n1 * ((pDenom4x5 : ℝ) ^ (20 - n1) * (1 - st.pOf t) ^ (20 - n1))) *
         (((sDenom4x5 : ℝ) ^ dt * t ^ dt * ((sDenom4x5 : ℝ) ^ (at_ - 1 - dt) * (1 - t) ^ (at_ - 1 - dt))) * st.xOf t))
      = ((pDenom4x5 : ℝ) ^ n1 * (pDenom4x5 : ℝ) ^ (20 - n1)) *
        ((sDenom4x5 : ℝ) ^ (13 - at_) * (sDenom4x5 : ℝ) ^ dt * (sDenom4x5 : ℝ) ^ (at_ - 1 - dt)) *
        st.xOf t * (st.pOf t ^ n1 * (1 - st.pOf t) ^ (20 - n1)) * (t ^ dt * (1 - t) ^ (at_ - 1 - dt)) := by ring
    _ = _ := by rw [hp20, hs12]

/-! ### Part 4: Packed Basis-Polynomial Rounding Soundness -/

/-- Check that every mode `m < L` of exact integer polynomial `P` is bracketed by
`lane B m bLo * Qs[m] ≤ P[m] ≤ lane B m bHi * Qs[m]`. -/
def checkPolyBounds (L B : Nat) (Qs : List Nat) (P : List Int) (bLo bHi : Nat) : Bool :=
  (P.length == L) && (Qs.length == L) &&
  (List.range L).all fun m ↦
    let q : Int := Qs.getD m 0
    let c : Int := P.getD m 0
    let lo : Int := lane B m bLo
    let hi : Int := lane B m bHi
    (lo * q ≤ c) && (c ≤ hi * q)

theorem bounds_of_checkPolyBounds {L B : Nat} {Qs : List Nat} {P : List Int} {bLo bHi : Nat}
    (hok : checkPolyBounds L B Qs P bLo bHi = true) :
    P.length = L ∧
    ∀ m < L,
      (lane B m bLo : Int) * (Qs.getD m 0 : Int) ≤ P.getD m 0 ∧
      P.getD m 0 ≤ (lane B m bHi : Int) * (Qs.getD m 0 : Int) := by
  unfold checkPolyBounds at hok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hok
  refine ⟨hok.1.1, fun m hm ↦ ?_⟩
  have h := hok.2 m hm
  simp only [decide_eq_true_eq] at h
  exact h

private theorem finIdx_lt {NB S : Nat} (b : Nat) (hb : b < NB) (lo : Nat) (hlo : lo < S) :
    S * b + lo < NB * S := by
  calc S * b + lo < S * b + S := Nat.add_lt_add_left hlo _
    _ = S * (b + 1) := by ring
    _ ≤ S * NB := Nat.mul_le_mul_left S hb
    _ = NB * S := Nat.mul_comm S NB

/-- **Mode-Weighted Bucket-Flow Bernstein Domination**:
If `checkBucketFlow` holds for `H` modes `0..H-1` (starting at mode offset `m0` out of `L = 53`),
and for each mode `m < H` the exact coefficients `Δ v [m0 + m]` satisfy
`Δ v [m0 + m] ≤ (dPlus - dMinus) * R_m`, then the weighted sum over modes `m0 .. m0 + H - 1`
is `≤ 0` for all `x ∈ [0, 1]`. -/
theorem bernstein_half_nonpos_of_checkBucketFlow {d NB S W G H L m0 : Nat}
    {dPlusB dMinusB : List Nat}
    {blocks : List (Nat × Nat × List (Nat × Nat × Nat))}
    (hok : checkBucketFlow d NB S W G H dPlusB dMinusB blocks = true)
    (f : Fin (NB * S) → ℝ) (hf0 : ∀ v, 0 ≤ f v)
    (hf_edge : ∀ blk ∈ blocks, ∀ e ∈ blk.2.2,
      (hu : S * blk.1 + e.1 < NB * S) → (hv : S * blk.2.1 + e.2.1 < NB * S) →
      f ⟨S * blk.1 + e.1, hu⟩ ≤ f ⟨S * blk.2.1 + e.2.1, hv⟩)
    (R : Fin H → Nat)
    (Δ : Fin (NB * S) → Fin H → ℝ)
    (hround : ∀ (b : Fin NB) (lo : Fin S) (m : Fin H),
      Δ ⟨S * b.val + lo.val, by
          have hb := b.isLt; have hlo := lo.isLt
          calc S * b.val + lo.val < S * b.val + S := Nat.add_lt_add_left hlo _
            _ = S * (b.val + 1) := by ring
            _ ≤ S * NB := Nat.mul_le_mul_left S hb
            _ = NB * S := Nat.mul_comm S NB⟩ m ≤
        ((lane (W + G) (H * lo.val + m.val) (dPlusB.getD b.val 0) : ℝ) -
         (lane (W + G) (H * lo.val + m.val) (dMinusB.getD b.val 0) : ℝ)) * (R m : ℝ))
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∑ m : Fin H,
      (∑ b : Fin NB, ∑ lo : Fin S,
        f ⟨S * b.val + lo.val, by
          have hb := b.isLt; have hlo := lo.isLt
          calc S * b.val + lo.val < S * b.val + S := Nat.add_lt_add_left hlo _
            _ = S * (b.val + 1) := by ring
            _ ≤ S * NB := Nat.mul_le_mul_left S hb
            _ = NB * S := Nat.mul_comm S NB⟩ *
        Δ ⟨S * b.val + lo.val, by
          have hb := b.isLt; have hlo := lo.isLt
          calc S * b.val + lo.val < S * b.val + S := Nat.add_lt_add_left hlo _
            _ = S * (b.val + 1) := by ring
            _ ≤ S * NB := Nat.mul_le_mul_left S hb
            _ = NB * S := Nat.mul_comm S NB⟩ m) *
      (x ^ (m0 + m.val) * (1 - x) ^ (L - 1 - (m0 + m.val))) ≤ 0 := by
  apply Finset.sum_nonpos
  intro m _
  have hflow := sum_nonpos_of_checkBucketFlow hok f hf_edge m.val m.isLt
  have hle : ∑ b : Fin NB, ∑ lo : Fin S,
      f ⟨S * b.val + lo.val, finIdx_lt b.val b.isLt lo.val lo.isLt⟩ * Δ ⟨S * b.val + lo.val, finIdx_lt b.val b.isLt lo.val lo.isLt⟩ m ≤
      (R m : ℝ) * ∑ b : Fin NB, ∑ lo : Fin S,
        f ⟨S * b.val + lo.val, finIdx_lt b.val b.isLt lo.val lo.isLt⟩ *
        ((lane (W + G) (H * lo.val + m.val) (dPlusB.getD b.val 0) : ℝ) -
         (lane (W + G) (H * lo.val + m.val) (dMinusB.getD b.val 0) : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro b _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro lo _
    have hr := hround b lo m
    have hf_nn := hf0 ⟨S * b.val + lo.val, finIdx_lt b.val b.isLt lo.val lo.isLt⟩
    have := mul_le_mul_of_nonneg_left hr hf_nn
    linarith
  have hsum_nonpos : ∑ b : Fin NB, ∑ lo : Fin S,
      f ⟨S * b.val + lo.val, finIdx_lt b.val b.isLt lo.val lo.isLt⟩ * Δ ⟨S * b.val + lo.val, finIdx_lt b.val b.isLt lo.val lo.isLt⟩ m ≤ 0 :=
    le_trans hle (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hflow)
  exact mul_nonpos_of_nonpos_of_nonneg hsum_nonpos
    (mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg (sub_nonneg.mpr hx.2) _))

end SquareSite.Upper.Tile4x5Basis
