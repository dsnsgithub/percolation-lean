import SquareSite.Upper.Tile4x5FastStep

/-!
# Fused 10-Step Histogram (`hhist`) Engine & Bridge to `StepCert4x5Fast`

Scans `AllRuns` (`leafRunsFast_0..692`) ONCE across all 10 steps simultaneously (94 total modes
packed at 96 bits/lane) using a 3-level `Vec21 / Vec13 / Vec13` precomputed feature-weight trie
(`FTrie`) and chunked leaf ranges (`stepLeafRange`).

Combining `checkDegDBasis`, `checkFusedBounds`, `checkFusedStep`, `stepLeafRange`, `finishHist`,
and `checkDirectFlow` (against `masterRawAll_valid`) yields `StepCert4x5Fast geomCert` for every
step with zero `sorry`s and 100% kernel verification.
-/

namespace SquareSite.Upper.Tile4x5FusedHist

open SquareSite.Upper.TorusRusso
open SquareSite.Upper.TileCertEngine
open SquareSite.Upper.TileVerifier
open SquareSite.Upper.TilePartition
open SquareSite.Upper.TileMaster
open SquareSite.Upper.TileCertBridge
open SquareSite.Upper.Tile4x5Engine
open SquareSite.Upper.Tile4x5Flow
open SquareSite.Upper.Tile4x5Basis
open SquareSite.Upper.Tile4x5Geom
open SquareSite.Upper.Tile4x5Canon
open SquareSite.Upper.Tile4x5Witness
open SquareSite.Upper.Tile4x5Master
open SquareSite.Upper.Tile4x5FastStep
open SquareSite.Upper.Tile4x5

abbrev FTrie := Vec21 (Vec13 (Vec13 FEntry))

/-- Total fused modes across all 10 steps: `7+9+11+9+15+9+7+13+7+7 = 94`. -/
def totalModes : ℕ := 94

/-! ### Part 1: Checking `FTrie` Bounds (`< 2^66` per 96-bit lane) & Step Alignment -/

def checkEntryBound (gMask lim : ℕ) (e : FEntry) : Bool :=
  (e.p0 < lim) && (e.p0 &&& gMask == 0) &&
  (e.p11 < lim) && (e.p11 &&& gMask == 0) &&
  (e.p12 < lim) && (e.p12 &&& gMask == 0) &&
  (e.p13 < lim) && (e.p13 &&& gMask == 0) &&
  (e.p14 < lim) && (e.p14 &&& gMask == 0) &&
  (e.n1 < lim) && (e.n1 &&& gMask == 0) &&
  (e.n2 < lim) && (e.n2 &&& gMask == 0) &&
  (e.n3 < lim) && (e.n3 &&& gMask == 0) &&
  (e.n4 < lim) && (e.n4 &&& gMask == 0) &&
  (e.n5 < lim) && (e.n5 &&& gMask == 0) &&
  (e.n6 < lim) && (e.n6 &&& gMask == 0) &&
  (e.n7 < lim) && (e.n7 &&& gMask == 0) &&
  (e.n8 < lim) && (e.n8 &&& gMask == 0) &&
  (e.n9 < lim) && (e.n9 &&& gMask == 0) &&
  (e.n10 < lim) && (e.n10 &&& gMask == 0)

def checkBoundsDt (gMask lim : ℕ) (v1 : Vec13 FEntry) : ℕ → Bool
  | 0 => true
  | dt + 1 => checkEntryBound gMask lim (v1.get dt) && checkBoundsDt gMask lim v1 dt

def checkBoundsAt (gMask lim : ℕ) (v2 : Vec13 (Vec13 FEntry)) : ℕ → Bool
  | 0 => true
  | at_ + 1 => checkBoundsDt gMask lim (v2.get at_) (at_ + 1) && checkBoundsAt gMask lim v2 at_

def checkBoundsN1 (gMask lim : ℕ) (ft : FTrie) : ℕ → Bool
  | 0 => true
  | n1 + 1 => checkBoundsAt gMask lim (ft.get n1) 13 && checkBoundsN1 gMask lim ft n1

def checkFusedBounds (ft : FTrie) : Bool :=
  let gMask := guardMask 66 30 totalModes
  let lim := 1 <<< (96 * totalModes)
  checkBoundsN1 gMask lim ft 21

/-- Expected per-feature coefficients for step `(st, b)` at `(n1, at_, dt)` and mode `j`. -/
def expP0 (st : QuadStep4x5) (b : DegDBasis) (n1 at_ dt j : ℕ) : ℕ :=
  if n1 ≤ 19 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
    st.cLo * lane 36 j (lookup3 b.tpLoU n1 at_ dt) +
    st.cHi * lane 36 j (lookup3 b.tpHiU n1 at_ dt)
  else 0

def expPd (st : QuadStep4x5) (b : DegDBasis) (n1 at_ dt j : ℕ) (r : Fin 4) : ℕ :=
  (if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ dt < at_ then
    st.wLo r * lane 36 j (lookup3 b.tsLoU n1 at_ dt) +
    st.wHi r * lane 36 j (lookup3 b.tsHiU n1 at_ dt)
   else 0) +
  (if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ 1 ≤ dt ∧ dt ≤ at_ then
    st.wLo r * lane 36 j (lookup3 b.tsLoU n1 at_ (dt - 1)) +
    st.wHi r * lane 36 j (lookup3 b.tsHiU n1 at_ (dt - 1))
   else 0)

def expNc (st : QuadStep4x5) (b : DegDBasis) (n1 at_ dt j : ℕ) (r : Fin 6) : ℕ :=
  (if n1 ≤ 19 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
    st.uLo r * lane 36 j (lookup3 b.tpLoL n1 at_ dt) +
    st.uHi r * lane 36 j (lookup3 b.tpHiL n1 at_ dt)
   else 0) +
  (if 1 ≤ n1 ∧ n1 ≤ 20 ∧ at_ ≤ 12 ∧ dt ≤ at_ then
    st.uLo r * lane 36 j (lookup3 b.tpLoL (n1 - 1) at_ dt) +
    st.uHi r * lane 36 j (lookup3 b.tpHiL (n1 - 1) at_ dt)
   else 0)

def expNa (st : QuadStep4x5) (b : DegDBasis) (n1 at_ dt j : ℕ) (r : Fin 4) : ℕ :=
  if n1 ≤ 20 ∧ 1 ≤ at_ ∧ at_ ≤ 12 ∧ dt < at_ then
    st.wLo r * lane 36 j (lookup3 b.tsLoL n1 at_ dt) +
    st.wHi r * lane 36 j (lookup3 b.tsHiL n1 at_ dt)
  else 0

def checkEntryStepMode (st : QuadStep4x5) (b : DegDBasis) (off n1 at_ dt : ℕ) (e : FEntry) : ℕ → Bool
  | 0 => true
  | j + 1 =>
    let m := off + j
    (lane 96 m e.p0 == expP0 st b n1 at_ dt j) &&
    (lane 96 m e.p11 == expPd st b n1 at_ dt j 0) &&
    (lane 96 m e.p12 == expPd st b n1 at_ dt j 1) &&
    (lane 96 m e.p13 == expPd st b n1 at_ dt j 2) &&
    (lane 96 m e.p14 == expPd st b n1 at_ dt j 3) &&
    (lane 96 m e.n1 == expNc st b n1 at_ dt j 0) &&
    (lane 96 m e.n2 == expNc st b n1 at_ dt j 1) &&
    (lane 96 m e.n3 == expNc st b n1 at_ dt j 2) &&
    (lane 96 m e.n4 == expNc st b n1 at_ dt j 3) &&
    (lane 96 m e.n5 == expNc st b n1 at_ dt j 4) &&
    (lane 96 m e.n6 == expNc st b n1 at_ dt j 5) &&
    (lane 96 m e.n7 == expNa st b n1 at_ dt j 0) &&
    (lane 96 m e.n8 == expNa st b n1 at_ dt j 1) &&
    (lane 96 m e.n9 == expNa st b n1 at_ dt j 2) &&
    (lane 96 m e.n10 == expNa st b n1 at_ dt j 3) &&
    checkEntryStepMode st b off n1 at_ dt e j

def checkStepDt (st : QuadStep4x5) (b : DegDBasis) (off n1 at_ : ℕ) (v1 : Vec13 FEntry) : ℕ → Bool
  | 0 => true
  | dt + 1 =>
    checkEntryStepMode st b off n1 at_ dt (v1.get dt) (b.D + 1) &&
    checkStepDt st b off n1 at_ v1 dt

def checkStepAt (st : QuadStep4x5) (b : DegDBasis) (off n1 : ℕ) (v2 : Vec13 (Vec13 FEntry)) : ℕ → Bool
  | 0 => true
  | at_ + 1 =>
    checkStepDt st b off n1 at_ (v2.get at_) (at_ + 1) &&
    checkStepAt st b off n1 v2 at_

def checkStepN1 (st : QuadStep4x5) (b : DegDBasis) (off : ℕ) (ft : FTrie) : ℕ → Bool
  | 0 => true
  | n1 + 1 =>
    checkStepAt st b off n1 (ft.get n1) 13 &&
    checkStepN1 st b off ft n1

def checkFusedStep (st : QuadStep4x5) (b : DegDBasis) (off : ℕ) (ft : FTrie) : Bool :=
  decide (off + (b.D + 1) ≤ totalModes) &&
  checkStepN1 st b off ft 21

/-! ### Part 2: Per-Run Packed Evaluation & No-Carry Soundness -/

def runPosEntry (e : FEntry) (sums : ℕ) : ℕ :=
  (sums &&& 0xFFFF) * e.p0 +
  ((sums >>> 176) &&& 0xFFFF) * e.p11 +
  ((sums >>> 192) &&& 0xFFFF) * e.p12 +
  ((sums >>> 208) &&& 0xFFFF) * e.p13 +
  ((sums >>> 224) &&& 0xFFFF) * e.p14

def runNegEntry (e : FEntry) (sums : ℕ) : ℕ :=
  ((sums >>> 16) &&& 0xFFFF) * e.n1 +
  ((sums >>> 32) &&& 0xFFFF) * e.n2 +
  ((sums >>> 48) &&& 0xFFFF) * e.n3 +
  ((sums >>> 64) &&& 0xFFFF) * e.n4 +
  ((sums >>> 80) &&& 0xFFFF) * e.n5 +
  ((sums >>> 96) &&& 0xFFFF) * e.n6 +
  ((sums >>> 112) &&& 0xFFFF) * e.n7 +
  ((sums >>> 128) &&& 0xFFFF) * e.n8 +
  ((sums >>> 144) &&& 0xFFFF) * e.n9 +
  ((sums >>> 160) &&& 0xFFFF) * e.n10

private theorem lane16_eq_mask (sums i : ℕ) :
    ((sums >>> (16 * i)) &&& 0xFFFF) = lane 16 i sums := by
  unfold lane
  change (sums >>> (16 * i)) &&& (2 ^ 16 - 1) = (sums >>> (16 * i)) % (1 <<< 16)
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, one_mul]

private theorem lane16_lt (sums i : ℕ) : lane 16 i sums < 2 ^ 16 := by
  unfold lane; rw [Nat.shiftLeft_eq, one_mul]; exact Nat.mod_lt _ (by decide)

private theorem checkFusedBounds_extract {ft : FTrie} (h : checkFusedBounds ft = true)
    {n1 at_ dt : ℕ} (hn1 : n1 < 21) (hat : at_ < 13) (hdt : dt ≤ at_) :
    checkEntryBound (guardMask 66 30 totalModes) (1 <<< (96 * totalModes)) (lookup3 ft n1 at_ dt) = true := by
  unfold checkFusedBounds at h
  have h1 : ∀ k, checkBoundsN1 (guardMask 66 30 totalModes) (1 <<< (96 * totalModes)) ft k = true →
      ∀ i < k, checkBoundsAt (guardMask 66 30 totalModes) (1 <<< (96 * totalModes)) (ft.get i) 13 = true := by
    intro k; induction k with
    | zero => intro _ i hi; omega
    | succ k ih =>
      intro hk i hi; unfold checkBoundsN1 at hk; simp only [Bool.and_eq_true] at hk
      by_cases he : i = k
      · subst he; exact hk.1
      · exact ih hk.2 i (by omega)
  have h2 : ∀ (v2 : Vec13 (Vec13 FEntry)) k, checkBoundsAt (guardMask 66 30 totalModes) (1 <<< (96 * totalModes)) v2 k = true →
      ∀ a < k, checkBoundsDt (guardMask 66 30 totalModes) (1 <<< (96 * totalModes)) (v2.get a) (a + 1) = true := by
    intro v2 k; induction k with
    | zero => intro _ a ha; omega
    | succ k ih =>
      intro hk a ha; unfold checkBoundsAt at hk; simp only [Bool.and_eq_true] at hk
      by_cases he : a = k
      · subst he; exact hk.1
      · exact ih hk.2 a (by omega)
  have h3 : ∀ (v1 : Vec13 FEntry) k, checkBoundsDt (guardMask 66 30 totalModes) (1 <<< (96 * totalModes)) v1 k = true →
      ∀ d < k, checkEntryBound (guardMask 66 30 totalModes) (1 <<< (96 * totalModes)) (v1.get d) = true := by
    intro v1 k; induction k with
    | zero => intro _ d hd; omega
    | succ k ih =>
      intro hk d hd; unfold checkBoundsDt at hk; simp only [Bool.and_eq_true] at hk
      by_cases he : d = k
      · subst he; exact hk.1
      · exact ih hk.2 d (by omega)
  exact h3 _ (at_ + 1) (h2 _ 13 (h1 21 h n1 hn1) at_ hat) dt (by omega)

private theorem checkFusedStep_extract {st : QuadStep4x5} {b : DegDBasis} {off : ℕ} {ft : FTrie}
    (h : checkFusedStep st b off ft = true)
    {n1 at_ dt j : ℕ} (hn1 : n1 < 21) (hat : at_ < 13) (hdt : dt ≤ at_) (hj : j < b.D + 1) :
    let e := lookup3 ft n1 at_ dt
    let m := off + j
    off + (b.D + 1) ≤ totalModes ∧
    lane 96 m e.p0 = expP0 st b n1 at_ dt j ∧
    lane 96 m e.p11 = expPd st b n1 at_ dt j 0 ∧
    lane 96 m e.p12 = expPd st b n1 at_ dt j 1 ∧
    lane 96 m e.p13 = expPd st b n1 at_ dt j 2 ∧
    lane 96 m e.p14 = expPd st b n1 at_ dt j 3 ∧
    lane 96 m e.n1 = expNc st b n1 at_ dt j 0 ∧
    lane 96 m e.n2 = expNc st b n1 at_ dt j 1 ∧
    lane 96 m e.n3 = expNc st b n1 at_ dt j 2 ∧
    lane 96 m e.n4 = expNc st b n1 at_ dt j 3 ∧
    lane 96 m e.n5 = expNc st b n1 at_ dt j 4 ∧
    lane 96 m e.n6 = expNc st b n1 at_ dt j 5 ∧
    lane 96 m e.n7 = expNa st b n1 at_ dt j 0 ∧
    lane 96 m e.n8 = expNa st b n1 at_ dt j 1 ∧
    lane 96 m e.n9 = expNa st b n1 at_ dt j 2 ∧
    lane 96 m e.n10 = expNa st b n1 at_ dt j 3 := by
  unfold checkFusedStep at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1, ?_⟩
  have h1 : ∀ k, checkStepN1 st b off ft k = true →
      ∀ i < k, checkStepAt st b off i (ft.get i) 13 = true := by
    intro k; induction k with
    | zero => intro _ i hi; omega
    | succ k ih =>
      intro hk i hi; unfold checkStepN1 at hk; simp only [Bool.and_eq_true] at hk
      by_cases he : i = k
      · subst he; exact hk.1
      · exact ih hk.2 i (by omega)
  have h2 : ∀ (v2 : Vec13 (Vec13 FEntry)) k, checkStepAt st b off n1 v2 k = true →
      ∀ a < k, checkStepDt st b off n1 a (v2.get a) (a + 1) = true := by
    intro v2 k; induction k with
    | zero => intro _ a ha; omega
    | succ k ih =>
      intro hk a ha; unfold checkStepAt at hk; simp only [Bool.and_eq_true] at hk
      by_cases he : a = k
      · subst he; exact hk.1
      · exact ih hk.2 a (by omega)
  have h3 : ∀ (v1 : Vec13 FEntry) k, checkStepDt st b off n1 at_ v1 k = true →
      ∀ d < k, checkEntryStepMode st b off n1 at_ d (v1.get d) (b.D + 1) = true := by
    intro v1 k; induction k with
    | zero => intro _ d hd; omega
    | succ k ih =>
      intro hk d hd; unfold checkStepDt at hk; simp only [Bool.and_eq_true] at hk
      by_cases he : d = k
      · subst he; exact hk.1
      · exact ih hk.2 d (by omega)
  have h4 : ∀ (e : FEntry) k, checkEntryStepMode st b off n1 at_ dt e k = true →
      ∀ jj < k,
        let m := off + jj
        lane 96 m e.p0 = expP0 st b n1 at_ dt jj ∧
        lane 96 m e.p11 = expPd st b n1 at_ dt jj 0 ∧
        lane 96 m e.p12 = expPd st b n1 at_ dt jj 1 ∧
        lane 96 m e.p13 = expPd st b n1 at_ dt jj 2 ∧
        lane 96 m e.p14 = expPd st b n1 at_ dt jj 3 ∧
        lane 96 m e.n1 = expNc st b n1 at_ dt jj 0 ∧
        lane 96 m e.n2 = expNc st b n1 at_ dt jj 1 ∧
        lane 96 m e.n3 = expNc st b n1 at_ dt jj 2 ∧
        lane 96 m e.n4 = expNc st b n1 at_ dt jj 3 ∧
        lane 96 m e.n5 = expNc st b n1 at_ dt jj 4 ∧
        lane 96 m e.n6 = expNc st b n1 at_ dt jj 5 ∧
        lane 96 m e.n7 = expNa st b n1 at_ dt jj 0 ∧
        lane 96 m e.n8 = expNa st b n1 at_ dt jj 1 ∧
        lane 96 m e.n9 = expNa st b n1 at_ dt jj 2 ∧
        lane 96 m e.n10 = expNa st b n1 at_ dt jj 3 := by
    intro e k; induction k with
    | zero => intro _ jj hjj; omega
    | succ k ih =>
      intro hk jj hjj; unfold checkEntryStepMode at hk
      simp only [Bool.and_eq_true, beq_iff_eq] at hk
      by_cases he : jj = k
      · subst he
        exact ⟨hk.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1, hk.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
               hk.1.1.1.1.1.1.1.1.1.1.1.1.1.2, hk.1.1.1.1.1.1.1.1.1.1.1.1.2,
               hk.1.1.1.1.1.1.1.1.1.1.1.2, hk.1.1.1.1.1.1.1.1.1.1.2,
               hk.1.1.1.1.1.1.1.1.1.2, hk.1.1.1.1.1.1.1.1.2,
               hk.1.1.1.1.1.1.1.2, hk.1.1.1.1.1.1.2,
               hk.1.1.1.1.1.2, hk.1.1.1.1.2,
               hk.1.1.1.2, hk.1.1.2, hk.1.2⟩
      · exact ih hk.2 jj (by omega)
  exact h4 _ (b.D + 1) (h3 _ (at_ + 1) (h2 _ 13 (h1 21 h.2 n1 hn1) at_ hat) dt (by omega)) j hj

private theorem term_mul_bound {c x : ℕ} (hc : c < 2 ^ 16)
    (hx_lt : x < 2 ^ (96 * totalModes)) (hx_g : x &&& guardMask 66 30 totalModes = 0) :
    c * x < 2 ^ (96 * totalModes) ∧
    (∀ m < totalModes, lane 96 m (c * x) = c * lane 96 m x) ∧
    (∀ m < totalModes, lane 96 m (c * x) < 2 ^ 82) := by
  have hx_l : ∀ m < totalModes, lane 96 m x < 2 ^ 66 := fun m hm =>
    lane_lt_of_guardMask (W := 66) (G := 30) hx_g hm
  have hmul_lt : ∀ m < totalModes, c * lane 96 m x < 2 ^ 82 := fun m hm => by
    calc c * lane 96 m x < 2 ^ 16 * 2 ^ 66 := Nat.mul_lt_mul_of_lt_of_lt hc (hx_l m hm)
      _ = 2 ^ 82 := by rw [← pow_add]
  have hno : ∀ m < totalModes, c * lane 96 m x < 2 ^ 96 := fun m hm =>
    lt_trans (hmul_lt m hm) (Nat.pow_lt_pow_right (by omega) (by omega))
  obtain ⟨h1, h2⟩ := lane_mul_scalar hx_lt hno
  exact ⟨h1, h2, fun m hm => by rw [h2 m hm]; exact hmul_lt m hm⟩

private theorem add_packed_bound {a b Ka Kb : ℕ}
    (ha : a < 2 ^ (96 * totalModes)) (hb : b < 2 ^ (96 * totalModes))
    (hla : ∀ m < totalModes, lane 96 m a < Ka * 2 ^ 82)
    (hlb : ∀ m < totalModes, lane 96 m b < Kb * 2 ^ 82)
    (hK : Ka + Kb ≤ 2 ^ 14) :
    a + b < 2 ^ (96 * totalModes) ∧
    (∀ m < totalModes, lane 96 m (a + b) = lane 96 m a + lane 96 m b) ∧
    (∀ m < totalModes, lane 96 m (a + b) < (Ka + Kb) * 2 ^ 82) := by
  have hsum : ∀ m < totalModes, lane 96 m a + lane 96 m b < (Ka + Kb) * 2 ^ 82 := fun m hm => by
    rw [Nat.add_mul]; exact Nat.add_lt_add (hla m hm) (hlb m hm)
  have hno : ∀ m < totalModes, lane 96 m a + lane 96 m b < 2 ^ 96 := fun m hm =>
    calc lane 96 m a + lane 96 m b < (Ka + Kb) * 2 ^ 82 := hsum m hm
      _ ≤ 2 ^ 14 * 2 ^ 82 := Nat.mul_le_mul_right _ hK
      _ = 2 ^ 96 := by rw [← pow_add]
  obtain ⟨h1, h2⟩ := lane_add_no_carry ha hb hno
  exact ⟨h1, h2, fun m hm => by rw [h2 m hm]; exact hsum m hm⟩

theorem runPosEntry_spec {ft : FTrie} (hft : checkFusedBounds ft = true)
    {st : QuadStep4x5} {b : DegDBasis} {off : ℕ} (hstep : checkFusedStep st b off ft = true)
    {run : ℕ × ℕ × ℕ} (hn1 : runN1 run.1 < 21) (hat : runAt run.1 < 13) (hdt : runDt run.1 ≤ runAt run.1) :
    let e := lookup3 ft (runN1 run.1) (runAt run.1) (runDt run.1)
    let p := runPosEntry e run.2.2
    p < 2 ^ (96 * totalModes) ∧
    (∀ m < totalModes, lane 96 m p < 5 * 2 ^ 82) ∧
    (∀ j < b.D + 1, lane 96 (off + j) p = runPosMode st b run j) := by
  have hb := checkFusedBounds_extract hft hn1 hat hdt
  unfold checkEntryBound at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.shiftLeft_eq, one_mul] at hb
  set e := lookup3 ft (runN1 run.1) (runAt run.1) (runDt run.1)
  set sums := run.2.2
  have hb_p0 : e.p0 < 2 ^ (96 * totalModes) ∧ e.p0 &&& guardMask 66 30 totalModes = 0 :=
    ⟨hb.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1,
     hb.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
  have hb_p11 : e.p11 < 2 ^ (96 * totalModes) ∧ e.p11 &&& guardMask 66 30 totalModes = 0 :=
    ⟨hb.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
     hb.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
  have hb_p12 : e.p12 < 2 ^ (96 * totalModes) ∧ e.p12 &&& guardMask 66 30 totalModes = 0 :=
    ⟨hb.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
     hb.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
  have hb_p13 : e.p13 < 2 ^ (96 * totalModes) ∧ e.p13 &&& guardMask 66 30 totalModes = 0 :=
    ⟨hb.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
     hb.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
  have hb_p14 : e.p14 < 2 ^ (96 * totalModes) ∧ e.p14 &&& guardMask 66 30 totalModes = 0 :=
    ⟨hb.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
     hb.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
  have h0 := term_mul_bound (lane16_lt sums 0) hb_p0.1 hb_p0.2
  have h11 := term_mul_bound (lane16_lt sums 11) hb_p11.1 hb_p11.2
  have h12 := term_mul_bound (lane16_lt sums 12) hb_p12.1 hb_p12.2
  have h13 := term_mul_bound (lane16_lt sums 13) hb_p13.1 hb_p13.2
  have h14 := term_mul_bound (lane16_lt sums 14) hb_p14.1 hb_p14.2
  have ha1 := add_packed_bound (Ka := 1) (Kb := 1) h0.1 h11.1 (by simpa using h0.2.2) (by simpa using h11.2.2) (by decide)
  have ha2 := add_packed_bound (Ka := 2) (Kb := 1) ha1.1 h12.1 ha1.2.2 (by simpa using h12.2.2) (by decide)
  have ha3 := add_packed_bound (Ka := 3) (Kb := 1) ha2.1 h13.1 ha2.2.2 (by simpa using h13.2.2) (by decide)
  have ha4 := add_packed_bound (Ka := 4) (Kb := 1) ha3.1 h14.1 ha3.2.2 (by simpa using h14.2.2) (by decide)
  have heq_p : runPosEntry e sums =
      lane 16 0 sums * e.p0 + lane 16 11 sums * e.p11 + lane 16 12 sums * e.p12 +
      lane 16 13 sums * e.p13 + lane 16 14 sums * e.p14 := by
    unfold runPosEntry
    rw [show (sums &&& 0xFFFF) = ((sums >>> (16 * 0)) &&& 0xFFFF) by simp, lane16_eq_mask sums 0,
        show 176 = 16 * 11 by rfl, lane16_eq_mask sums 11,
        show 192 = 16 * 12 by rfl, lane16_eq_mask sums 12,
        show 208 = 16 * 13 by rfl, lane16_eq_mask sums 13,
        show 224 = 16 * 14 by rfl, lane16_eq_mask sums 14]
  dsimp only
  rw [heq_p]
  refine ⟨ha4.1, ha4.2.2, fun j hj => ?_⟩
  have hs := checkFusedStep_extract hstep hn1 hat hdt hj
  have hm : off + j < totalModes := by omega
  rw [ha4.2.1 _ hm, ha3.2.1 _ hm, ha2.2.1 _ hm, ha1.2.1 _ hm,
      h0.2.1 _ hm, h11.2.1 _ hm, h12.2.1 _ hm, h13.2.1 _ hm, h14.2.1 _ hm,
      hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1]
  unfold runPosMode expP0 expPd
  dsimp only [sums]
  split_ifs <;> ring

theorem runNegEntry_spec {ft : FTrie} (hft : checkFusedBounds ft = true)
    {st : QuadStep4x5} {b : DegDBasis} {off : ℕ} (hstep : checkFusedStep st b off ft = true)
    {run : ℕ × ℕ × ℕ} (hn1 : runN1 run.1 < 21) (hat : runAt run.1 < 13) (hdt : runDt run.1 ≤ runAt run.1) :
    let e := lookup3 ft (runN1 run.1) (runAt run.1) (runDt run.1)
    let n := runNegEntry e run.2.2
    n < 2 ^ (96 * totalModes) ∧
    (∀ m < totalModes, lane 96 m n < 10 * 2 ^ 82) ∧
    (∀ j < b.D + 1, lane 96 (off + j) n = runNegMode st b run j) := by
  have hb := checkFusedBounds_extract hft hn1 hat hdt
  unfold checkEntryBound at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.shiftLeft_eq, one_mul] at hb
  set e := lookup3 ft (runN1 run.1) (runAt run.1) (runDt run.1)
  set sums := run.2.2
  have hb_n1 : e.n1 < 2 ^ (96 * totalModes) ∧ e.n1 &&& guardMask 66 30 totalModes = 0 :=
    ⟨hb.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, hb.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
  have hb_n2 : e.n2 < 2 ^ (96 * totalModes) ∧ e.n2 &&& guardMask 66 30 totalModes = 0 :=
    ⟨hb.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, hb.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
  have hb_n3 : e.n3 < 2 ^ (96 * totalModes) ∧ e.n3 &&& guardMask 66 30 totalModes = 0 :=
    ⟨hb.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, hb.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
  have hb_n4 : e.n4 < 2 ^ (96 * totalModes) ∧ e.n4 &&& guardMask 66 30 totalModes = 0 :=
    ⟨hb.1.1.1.1.1.1.1.1.1.1.1.1.1.2, hb.1.1.1.1.1.1.1.1.1.1.1.1.2⟩
  have hb_n5 : e.n5 < 2 ^ (96 * totalModes) ∧ e.n5 &&& guardMask 66 30 totalModes = 0 :=
    ⟨hb.1.1.1.1.1.1.1.1.1.1.1.2, hb.1.1.1.1.1.1.1.1.1.1.2⟩
  have hb_n6 : e.n6 < 2 ^ (96 * totalModes) ∧ e.n6 &&& guardMask 66 30 totalModes = 0 :=
    ⟨hb.1.1.1.1.1.1.1.1.1.2, hb.1.1.1.1.1.1.1.1.2⟩
  have hb_n7 : e.n7 < 2 ^ (96 * totalModes) ∧ e.n7 &&& guardMask 66 30 totalModes = 0 :=
    ⟨hb.1.1.1.1.1.1.1.2, hb.1.1.1.1.1.1.2⟩
  have hb_n8 : e.n8 < 2 ^ (96 * totalModes) ∧ e.n8 &&& guardMask 66 30 totalModes = 0 :=
    ⟨hb.1.1.1.1.1.2, hb.1.1.1.1.2⟩
  have hb_n9 : e.n9 < 2 ^ (96 * totalModes) ∧ e.n9 &&& guardMask 66 30 totalModes = 0 :=
    ⟨hb.1.1.1.2, hb.1.1.2⟩
  have hb_n10 : e.n10 < 2 ^ (96 * totalModes) ∧ e.n10 &&& guardMask 66 30 totalModes = 0 :=
    ⟨hb.1.2, hb.2⟩
  have h1 := term_mul_bound (lane16_lt sums 1) hb_n1.1 hb_n1.2
  have h2 := term_mul_bound (lane16_lt sums 2) hb_n2.1 hb_n2.2
  have h3 := term_mul_bound (lane16_lt sums 3) hb_n3.1 hb_n3.2
  have h4 := term_mul_bound (lane16_lt sums 4) hb_n4.1 hb_n4.2
  have h5 := term_mul_bound (lane16_lt sums 5) hb_n5.1 hb_n5.2
  have h6 := term_mul_bound (lane16_lt sums 6) hb_n6.1 hb_n6.2
  have h7 := term_mul_bound (lane16_lt sums 7) hb_n7.1 hb_n7.2
  have h8 := term_mul_bound (lane16_lt sums 8) hb_n8.1 hb_n8.2
  have h9 := term_mul_bound (lane16_lt sums 9) hb_n9.1 hb_n9.2
  have h10 := term_mul_bound (lane16_lt sums 10) hb_n10.1 hb_n10.2
  have ha1 := add_packed_bound (Ka := 1) (Kb := 1) h1.1 h2.1 (by simpa using h1.2.2) (by simpa using h2.2.2) (by decide)
  have ha2 := add_packed_bound (Ka := 2) (Kb := 1) ha1.1 h3.1 ha1.2.2 (by simpa using h3.2.2) (by decide)
  have ha3 := add_packed_bound (Ka := 3) (Kb := 1) ha2.1 h4.1 ha2.2.2 (by simpa using h4.2.2) (by decide)
  have ha4 := add_packed_bound (Ka := 4) (Kb := 1) ha3.1 h5.1 ha3.2.2 (by simpa using h5.2.2) (by decide)
  have ha5 := add_packed_bound (Ka := 5) (Kb := 1) ha4.1 h6.1 ha4.2.2 (by simpa using h6.2.2) (by decide)
  have ha6 := add_packed_bound (Ka := 6) (Kb := 1) ha5.1 h7.1 ha5.2.2 (by simpa using h7.2.2) (by decide)
  have ha7 := add_packed_bound (Ka := 7) (Kb := 1) ha6.1 h8.1 ha6.2.2 (by simpa using h8.2.2) (by decide)
  have ha8 := add_packed_bound (Ka := 8) (Kb := 1) ha7.1 h9.1 ha7.2.2 (by simpa using h9.2.2) (by decide)
  have ha9 := add_packed_bound (Ka := 9) (Kb := 1) ha8.1 h10.1 ha8.2.2 (by simpa using h10.2.2) (by decide)
  have heq_n : runNegEntry e sums =
      lane 16 1 sums * e.n1 + lane 16 2 sums * e.n2 + lane 16 3 sums * e.n3 +
      lane 16 4 sums * e.n4 + lane 16 5 sums * e.n5 + lane 16 6 sums * e.n6 +
      lane 16 7 sums * e.n7 + lane 16 8 sums * e.n8 + lane 16 9 sums * e.n9 +
      lane 16 10 sums * e.n10 := by
    unfold runNegEntry
    rw [show 16 = 16 * 1 by rfl, lane16_eq_mask sums 1,
        show 32 = 16 * 2 by rfl, lane16_eq_mask sums 2,
        show 48 = 16 * 3 by rfl, lane16_eq_mask sums 3,
        show 64 = 16 * 4 by rfl, lane16_eq_mask sums 4,
        show 80 = 16 * 5 by rfl, lane16_eq_mask sums 5,
        show 96 = 16 * 6 by rfl, lane16_eq_mask sums 6,
        show 112 = 16 * 7 by rfl, lane16_eq_mask sums 7,
        show 128 = 16 * 8 by rfl, lane16_eq_mask sums 8,
        show 144 = 16 * 9 by rfl, lane16_eq_mask sums 9,
        show 160 = 16 * 10 by rfl, lane16_eq_mask sums 10]
  dsimp only
  rw [heq_n]
  refine ⟨ha9.1, ha9.2.2, fun j hj => ?_⟩
  have hs := checkFusedStep_extract hstep hn1 hat hdt hj
  have hm : off + j < totalModes := by omega
  rw [ha9.2.1 _ hm, ha8.2.1 _ hm, ha7.2.1 _ hm, ha6.2.1 _ hm, ha5.2.1 _ hm,
      ha4.2.1 _ hm, ha3.2.1 _ hm, ha2.2.1 _ hm, ha1.2.1 _ hm,
      h1.2.1 _ hm, h2.2.1 _ hm, h3.2.1 _ hm, h4.2.1 _ hm, h5.2.1 _ hm,
      h6.2.1 _ hm, h7.2.1 _ hm, h8.2.1 _ hm, h9.2.1 _ hm, h10.2.1 _ hm,
      hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  unfold runNegMode expNc expNa
  dsimp only [sums]
  split_ifs <;> ring

/-! ### Part 3: Compositional Chunked Fused `hhist` Scanner -/

structure StepDemandInfo where
  off : ℕ
  nModes : ℕ
  flowShift : ℕ
  spT : BTree (BTree ℕ)
  smT : BTree (BTree ℕ)

structure HistState where
  started : Bool
  curOid : ℕ
  accPos : ℕ
  accNeg : ℕ
  cnt : ℕ
  deriving DecidableEq

def checkOrbitStepModes (off flowShift accPos accNeg sp sm : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 =>
    decide (lane 96 (off + j) accPos + (lane 64 j sm <<< flowShift) ≤
            lane 96 (off + j) accNeg + (lane 64 j sp <<< flowShift)) &&
    checkOrbitStepModes off flowShift accPos accNeg sp sm j

def checkOrbitFlush (steps : List StepDemandInfo) (oid accPos accNeg : ℕ) : Bool :=
  steps.all fun sd =>
    checkOrbitStepModes sd.off sd.flowShift accPos accNeg (get2L sd.spT oid) (get2L sd.smT oid) sd.nModes

def checkZeroStep (steps : List StepDemandInfo) (v : ℕ) : Bool :=
  steps.all fun sd => get2L sd.smT v == 0

def checkZeroRangeAux (steps : List StepDemandInfo) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => checkZeroStep steps (lo + k) && checkZeroRangeAux steps lo k

def checkZeroRange (steps : List StepDemandInfo) (lo hi : ℕ) : Bool :=
  checkZeroRangeAux steps lo (hi - lo)

def stepRun (ft : FTrie) (steps : List StepDemandInfo) (st : HistState) (run : ℕ × ℕ × ℕ) :
    Option HistState :=
  let key := run.1
  let oid := runOid key
  let n1 := runN1 key
  let at_ := runAt key
  let dt := runDt key
  if n1 < 21 && at_ < 13 && dt ≤ at_ && oid < 202 * 256 then
    let e := lookup3 ft n1 at_ dt
    let p := runPosEntry e run.2.2
    let n := runNegEntry e run.2.2
    if !st.started then
      if checkZeroRange steps 1 oid then
        some ⟨true, oid, p, n, 1⟩
      else none
    else if oid == st.curOid then
      if st.cnt < 65 then
        some ⟨true, oid, st.accPos + p, st.accNeg + n, st.cnt + 1⟩
      else none
    else if st.curOid < oid then
      if (st.curOid == 0 || checkOrbitFlush steps st.curOid st.accPos st.accNeg) &&
         checkZeroRange steps (st.curOid + 1) oid then
        some ⟨true, oid, p, n, 1⟩
      else none
    else none
  else none

def stepRuns (ft : FTrie) (steps : List StepDemandInfo) :
    List (ℕ × ℕ × ℕ) → HistState → Option HistState
  | [], st => some st
  | r :: rs, st =>
    match stepRun ft steps st r with
    | none => none
    | some st' => stepRuns ft steps rs st'

def stepLeafRange (ft : FTrie) (steps : List StepDemandInfo)
    (leafRuns : ℕ → List (ℕ × ℕ × ℕ)) (lo : ℕ) : ℕ → HistState → Option HistState
  | 0, st => some st
  | k + 1, st =>
    match stepRuns ft steps (leafRuns lo) st with
    | none => none
    | some st' => stepLeafRange ft steps leafRuns (lo + 1) k st'

def finishHist (steps : List StepDemandInfo) (st : HistState) : Bool :=
  if st.started then
    (st.curOid == 0 || checkOrbitFlush steps st.curOid st.accPos st.accNeg) &&
    checkZeroRange steps (st.curOid + 1) (202 * 256)
  else
    checkZeroRange steps 1 (202 * 256)

theorem stepRuns_append (ft : FTrie) (steps : List StepDemandInfo)
    (L1 L2 : List (ℕ × ℕ × ℕ)) (st : HistState) :
    stepRuns ft steps (L1 ++ L2) st = (stepRuns ft steps L1 st).bind (stepRuns ft steps L2) := by
  induction L1 generalizing st with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.cons_append, stepRuns]
    cases h : stepRun ft steps st r with
    | none => rfl
    | some st' => exact ih st'

theorem stepLeafRange_add (ft : FTrie) (steps : List StepDemandInfo)
    (leafRuns : ℕ → List (ℕ × ℕ × ℕ)) (lo c1 c2 : ℕ) (st : HistState) :
    stepLeafRange ft steps leafRuns lo (c1 + c2) st =
      (stepLeafRange ft steps leafRuns lo c1 st).bind
        (stepLeafRange ft steps leafRuns (lo + c1) c2) := by
  induction c1 generalizing lo st with
  | zero => simp [stepLeafRange]
  | succ c1 ih =>
    rw [show c1 + 1 + c2 = (c1 + c2) + 1 by omega]
    simp only [stepLeafRange]
    cases h : stepRuns ft steps (leafRuns lo) st with
    | none => rfl
    | some st' =>
      dsimp only
      rw [ih (lo + 1) st', show lo + 1 + c1 = lo + (c1 + 1) by omega]

theorem stepLeafRange_eq_stepRuns_flatten (ft : FTrie) (steps : List StepDemandInfo)
    (leafRuns : ℕ → List (ℕ × ℕ × ℕ)) (lo c : ℕ) (st : HistState) :
    stepLeafRange ft steps leafRuns lo c st =
      stepRuns ft steps (((List.range c).map (fun i => leafRuns (lo + i))).flatten) st := by
  induction c generalizing lo st with
  | zero => simp [stepLeafRange, stepRuns]
  | succ c ih =>
    rw [stepLeafRange_add ft steps leafRuns lo c 1 st, List.range_succ, List.map_append,
        List.flatten_append, stepRuns_append, ih lo st]
    cases h : stepRuns ft steps ((List.range c).map (fun i => leafRuns (lo + i))).flatten st with
    | none => rfl
    | some st' =>
      simp only [Option.bind, List.map_singleton, List.flatten_singleton, stepLeafRange]
      cases stepRuns ft steps (leafRuns (lo + c)) st' <;> rfl

/-! ### Part 4: Soundness of the Fused Scanner & Bridge to `StepCert4x5Fast` -/

private theorem checkOrbitFlush_extract {steps : List StepDemandInfo} {oid accPos accNeg : ℕ}
    (h : checkOrbitFlush steps oid accPos accNeg = true) {sd : StepDemandInfo} (hsd : sd ∈ steps)
    {j : ℕ} (hj : j < sd.nModes) :
    lane 96 (sd.off + j) accPos + lane 64 j (get2L sd.smT oid) * 2 ^ sd.flowShift ≤
    lane 96 (sd.off + j) accNeg + lane 64 j (get2L sd.spT oid) * 2 ^ sd.flowShift := by
  unfold checkOrbitFlush at h
  rw [List.all_eq_true] at h
  have h1 := h sd hsd
  have haux : ∀ k, checkOrbitStepModes sd.off sd.flowShift accPos accNeg (get2L sd.spT oid) (get2L sd.smT oid) k = true →
      ∀ jj < k, lane 96 (sd.off + jj) accPos + (lane 64 jj (get2L sd.smT oid) <<< sd.flowShift) ≤
                lane 96 (sd.off + jj) accNeg + (lane 64 jj (get2L sd.spT oid) <<< sd.flowShift) := by
    intro k; induction k with
    | zero => intro _ jj hjj; omega
    | succ k ih =>
      intro hk jj hjj; unfold checkOrbitStepModes at hk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      by_cases he : jj = k
      · subst he; exact hk.1
      · exact ih hk.2 jj (by omega)
  have hle := haux sd.nModes h1 j hj
  simpa only [Nat.shiftLeft_eq] using hle

private theorem checkZeroRange_extract {steps : List StepDemandInfo} {lo hi : ℕ}
    (h : checkZeroRange steps lo hi = true) {sd : StepDemandInfo} (hsd : sd ∈ steps)
    {v : ℕ} (hv1 : lo ≤ v) (hv2 : v < hi) :
    get2L sd.smT v = 0 := by
  unfold checkZeroRange at h
  have haux : ∀ k, checkZeroRangeAux steps lo k = true → ∀ d < k, get2L sd.smT (lo + d) = 0 := by
    intro k; induction k with
    | zero => intro _ d hd; omega
    | succ k ih =>
      intro hk d hd; unfold checkZeroRangeAux at hk; simp only [Bool.and_eq_true] at hk
      by_cases he : d = k
      · subst he; unfold checkZeroStep at hk
        have := (List.all_eq_true.mp hk.1) sd hsd
        simpa only [beq_iff_eq] using this
      · exact ih hk.2 d (by omega)
  have h0 := haux (hi - lo) h (v - lo) (by omega)
  rwa [show lo + (v - lo) = v by omega] at h0

/-- Core invariant for `stepRuns`: relates any prefix of runs to the demand sum up to `curOid`
plus the currently open orbit accumulator `(curOid, accPos, accNeg, cnt)`. -/
private theorem stepRuns_inv {ft : FTrie} (hft : checkFusedBounds ft = true)
    {st : QuadStep4x5} {b : DegDBasis} {steps : List StepDemandInfo} {sd : StepDemandInfo}
    (hsd : sd ∈ steps) (hsd_m : sd.nModes = b.D + 1)
    (hstep : checkFusedStep st b sd.off ft = true)
    {f : ℕ → ℝ} (hf0 : ∀ v, 0 ≤ f v) (hf_bot : f 0 = 0)
    {j : ℕ} (hj : j < b.D + 1)
    (runs : List (ℕ × ℕ × ℕ)) (s0 s1 : HistState)
    (hs0_cnt : s0.cnt ≤ 65)
    (hs0_oid : s0.started = true → s0.curOid < 202 * 256)
    (hs0_p : s0.accPos < 2 ^ (96 * totalModes) ∧ (s0.started = true → ∀ m < totalModes, lane 96 m s0.accPos < (5 * s0.cnt) * 2 ^ 82))
    (hs0_n : s0.accNeg < 2 ^ (96 * totalModes) ∧ (s0.started = true → ∀ m < totalModes, lane 96 m s0.accNeg < (10 * s0.cnt) * 2 ^ 82))
    (hs0_not : s0.started = false → s0.curOid = 0 ∧ s0.accPos = 0 ∧ s0.accNeg = 0 ∧ s0.cnt = 0)
    (hrun : stepRuns ft steps runs s0 = some s1) :
    s1.cnt ≤ 65 ∧
    (s1.started = true → s1.curOid < 202 * 256) ∧
    (s1.accPos < 2 ^ (96 * totalModes) ∧ (s1.started = true → ∀ m < totalModes, lane 96 m s1.accPos < (5 * s1.cnt) * 2 ^ 82)) ∧
    (s1.accNeg < 2 ^ (96 * totalModes) ∧ (s1.started = true → ∀ m < totalModes, lane 96 m s1.accNeg < (10 * s1.cnt) * 2 ^ 82)) ∧
    (s1.started = false → s1.curOid = 0 ∧ s1.accPos = 0 ∧ s1.accNeg = 0 ∧ s1.cnt = 0) ∧
    (s0.started = true → s1.started = true ∧ s0.curOid ≤ s1.curOid) ∧
    (let curTerm (s : HistState) : ℝ :=
       if s.started then f s.curOid * ((lane 96 (sd.off + j) s.accPos : ℝ) - (lane 96 (sd.off + j) s.accNeg : ℝ)) else 0
     let limOid (s : HistState) : ℕ := if s.started then s.curOid else 0
     curTerm s0 +
     (runs.map fun run => f (runOid run.1) * ((runPosMode st b run j : ℝ) - (runNegMode st b run j : ℝ))).sum ≤
     curTerm s1 +
     ((2 ^ sd.flowShift : ℕ) : ℝ) *
       ∑ v ∈ Finset.Ico (limOid s0) (limOid s1),
         f v * ((lane 64 j (get2L sd.spT v) : ℝ) - (lane 64 j (get2L sd.smT v) : ℝ))) := by
  induction runs generalizing s0 with
  | nil =>
    unfold stepRuns at hrun; injection hrun with h; subst h
    refine ⟨hs0_cnt, hs0_oid, hs0_p, hs0_n, hs0_not, fun h => ⟨h, le_rfl⟩, ?_⟩
    simp
  | cons r rs ih =>
    unfold stepRuns at hrun
    cases h1 : stepRun ft steps s0 r with
    | none => rw [h1] at hrun; cases hrun
    | some sm =>
      rw [h1] at hrun
      unfold stepRun at h1
      dsimp only at h1
      by_cases hcond : (runN1 r.1 < 21 && runAt r.1 < 13 && runDt r.1 ≤ runAt r.1 && runOid r.1 < 202 * 256) = true
      · rw [if_pos hcond] at h1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨⟨⟨hn1, hat⟩, hdt⟩, hoid⟩ := hcond
        by_cases hstart : s0.started = false
        · have hnot : (!s0.started) = true := by rw [hstart]; rfl
          rw [if_pos hnot] at h1
          by_cases hzr0 : checkZeroRange steps 1 (runOid r.1) = true
          · rw [if_pos hzr0] at h1
            injection h1 with hsm; subst hsm
            obtain ⟨hcur0, hp0, hn0, hcnt0⟩ := hs0_not hstart
            have hp_spec := runPosEntry_spec hft hstep hn1 hat hdt
            have hn_spec := runNegEntry_spec hft hstep hn1 hat hdt
            obtain ⟨hc1, hoid1, hp1, hn1', hnot1, hmono1, hineq1⟩ :=
              ih _ (by dsimp; omega) (fun _ => hoid)
                ⟨hp_spec.1, fun _ => by simpa using hp_spec.2.1⟩
                ⟨hn_spec.1, fun _ => by simpa using hn_spec.2.1⟩
                (fun h => by cases h) hrun
            refine ⟨hc1, hoid1, hp1, hn1', hnot1, (fun h => by rw [hstart] at h; cases h), ?_⟩
            dsimp only at hineq1 ⊢
            simp only [hstart, ↓reduceIte, Bool.false_eq_true, zero_add] at hineq1 ⊢
            have hoid_le : runOid r.1 ≤ s1.curOid := (hmono1 rfl).2
            have hs1_t : s1.started = true := (hmono1 rfl).1
            simp only [hs1_t, ↓reduceIte] at hineq1 ⊢
            have hsum_split : ∑ v ∈ Finset.Ico 0 s1.curOid,
                f v * ((lane 64 j (get2L sd.spT v) : ℝ) - (lane 64 j (get2L sd.smT v) : ℝ)) =
                (∑ v ∈ Finset.Ico 0 (runOid r.1),
                  f v * ((lane 64 j (get2L sd.spT v) : ℝ) - (lane 64 j (get2L sd.smT v) : ℝ))) +
                (∑ v ∈ Finset.Ico (runOid r.1) s1.curOid,
                  f v * ((lane 64 j (get2L sd.spT v) : ℝ) - (lane 64 j (get2L sd.smT v) : ℝ))) :=
              (Finset.sum_Ico_consecutive _ (Nat.zero_le _) hoid_le).symm
            have hpref_nn : 0 ≤ ∑ v ∈ Finset.Ico 0 (runOid r.1),
                f v * ((lane 64 j (get2L sd.spT v) : ℝ) - (lane 64 j (get2L sd.smT v) : ℝ)) := by
              apply Finset.sum_nonneg; intro v hv
              have hv_lt : v < runOid r.1 := (Finset.mem_Ico.mp hv).2
              by_cases hv0 : v = 0
              · subst hv0; simp [hf_bot]
              · have hsm0 : get2L sd.smT v = 0 := checkZeroRange_extract hzr0 hsd (by omega) hv_lt
                rw [hsm0]; simp only [lane, Nat.zero_shiftRight, Nat.zero_mod, Nat.cast_zero, sub_zero]
                exact mul_nonneg (hf0 v) (Nat.cast_nonneg _)
            rw [hp_spec.2.2 j hj, hn_spec.2.2 j hj] at hineq1; rw [List.map_cons, List.sum_cons]
            rw [hsum_split, mul_add]
            have hpref_scaled : 0 ≤ ((2 ^ sd.flowShift : ℕ) : ℝ) * ∑ v ∈ Finset.Ico 0 (runOid r.1),
                f v * ((lane 64 j (get2L sd.spT v) : ℝ) - (lane 64 j (get2L sd.smT v) : ℝ)) :=
              mul_nonneg (Nat.cast_nonneg _) hpref_nn
            linarith
          · rw [if_neg hzr0] at h1; cases h1
        · have hs0_t : s0.started = true := by cases h : s0.started <;> simp_all
          have hnot : (!s0.started) ≠ true := by rw [hs0_t]; decide
          rw [if_neg hnot] at h1
          by_cases hsame : (runOid r.1 == s0.curOid) = true
          · rw [if_pos hsame] at h1
            have hoid_eq : runOid r.1 = s0.curOid := beq_iff_eq.mp hsame
            by_cases hcnt : s0.cnt < 65
            · rw [if_pos hcnt] at h1
              injection h1 with hsm; subst hsm
              have hp_spec := runPosEntry_spec hft hstep hn1 hat hdt
              have hn_spec := runNegEntry_spec hft hstep hn1 hat hdt
              have hadd_p := add_packed_bound (Ka := 5 * s0.cnt) (Kb := 5) hs0_p.1 hp_spec.1 (hs0_p.2 hs0_t) hp_spec.2.1 (by omega)
              have hadd_n := add_packed_bound (Ka := 10 * s0.cnt) (Kb := 10) hs0_n.1 hn_spec.1 (hs0_n.2 hs0_t) hn_spec.2.1 (by omega)
              have h5 : 5 * s0.cnt + 5 = 5 * (s0.cnt + 1) := by omega
              have h10 : 10 * s0.cnt + 10 = 10 * (s0.cnt + 1) := by omega
              rw [h5] at hadd_p; rw [h10] at hadd_n
              obtain ⟨hc1, hoid1, hp1, hn1', hnot1, hmono1, hineq1⟩ :=
                ih _ (by dsimp; omega) (fun _ => hoid)
                  ⟨hadd_p.1, fun _ => hadd_p.2.2⟩ ⟨hadd_n.1, fun _ => hadd_n.2.2⟩ (fun h => by cases h) hrun
              refine ⟨hc1, hoid1, hp1, hn1', hnot1, (fun _ => by rw [← hoid_eq]; exact hmono1 rfl), ?_⟩
              dsimp only at hineq1 ⊢
              simp only [hs0_t, ↓reduceIte, hoid_eq] at hineq1 ⊢
              have hstep_off : sd.off + (b.D + 1) ≤ totalModes := (checkFusedStep_extract hstep hn1 hat hdt hj).1
              have hm : sd.off + j < totalModes := by omega
              rw [hadd_p.2.1 _ hm, hadd_n.2.1 _ hm, hp_spec.2.2 j hj, hn_spec.2.2 j hj] at hineq1
              rw [List.map_cons, List.sum_cons, hoid_eq]
              push_cast at hineq1 ⊢
              linarith
            · rw [if_neg hcnt] at h1; cases h1
          · rw [if_neg hsame] at h1
            by_cases hlt : s0.curOid < runOid r.1
            · rw [if_pos hlt] at h1
              by_cases hflush : ((s0.curOid == 0 || checkOrbitFlush steps s0.curOid s0.accPos s0.accNeg) &&
                  checkZeroRange steps (s0.curOid + 1) (runOid r.1)) = true
              · rw [if_pos hflush] at h1
                injection h1 with hsm; subst hsm
                simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hflush
                obtain ⟨hfl_or, hzr⟩ := hflush
                have hp_spec := runPosEntry_spec hft hstep hn1 hat hdt
                have hn_spec := runNegEntry_spec hft hstep hn1 hat hdt
                obtain ⟨hc1, hoid1, hp1, hn1', hnot1, hmono1, hineq1⟩ :=
                  ih _ (by dsimp; omega) (fun _ => hoid)
                    ⟨hp_spec.1, fun _ => by simpa using hp_spec.2.1⟩
                    ⟨hn_spec.1, fun _ => by simpa using hn_spec.2.1⟩
                    (fun h => by cases h) hrun
                have hs1_t : s1.started = true := (hmono1 rfl).1
                have hoid_le : runOid r.1 ≤ s1.curOid := (hmono1 rfl).2
                refine ⟨hc1, hoid1, hp1, hn1', hnot1, fun _ => ⟨hs1_t, by omega⟩, ?_⟩
                dsimp only at hineq1 ⊢
                simp only [hs0_t, hs1_t, ↓reduceIte] at hineq1 ⊢
                have hcur_le : f s0.curOid * ((lane 96 (sd.off + j) s0.accPos : ℝ) - (lane 96 (sd.off + j) s0.accNeg : ℝ)) ≤
                    ((2 ^ sd.flowShift : ℕ) : ℝ) *
                      (f s0.curOid * ((lane 64 j (get2L sd.spT s0.curOid) : ℝ) - (lane 64 j (get2L sd.smT s0.curOid) : ℝ))) := by
                  rcases hfl_or with h0 | hfl
                  · rw [h0, hf_bot]; simp
                  · have hleN := checkOrbitFlush_extract hfl hsd (by rw [hsd_m]; exact hj)
                    have hleR : (lane 96 (sd.off + j) s0.accPos : ℝ) +
                        (lane 64 j (get2L sd.smT s0.curOid) : ℝ) * ((2 ^ sd.flowShift : ℕ) : ℝ) ≤
                        (lane 96 (sd.off + j) s0.accNeg : ℝ) +
                        (lane 64 j (get2L sd.spT s0.curOid) : ℝ) * ((2 ^ sd.flowShift : ℕ) : ℝ) := by
                      exact_mod_cast hleN
                    have hdiff : (lane 96 (sd.off + j) s0.accPos : ℝ) - (lane 96 (sd.off + j) s0.accNeg : ℝ) ≤
                        ((2 ^ sd.flowShift : ℕ) : ℝ) * ((lane 64 j (get2L sd.spT s0.curOid) : ℝ) - (lane 64 j (get2L sd.smT s0.curOid) : ℝ)) := by
                      linarith
                    have hmul := mul_le_mul_of_nonneg_left hdiff (hf0 s0.curOid)
                    linarith
                have hgap_nn : 0 ≤ ∑ v ∈ Finset.Ico (s0.curOid + 1) (runOid r.1),
                    f v * ((lane 64 j (get2L sd.spT v) : ℝ) - (lane 64 j (get2L sd.smT v) : ℝ)) := by
                  apply Finset.sum_nonneg; intro v hv
                  have hv1 := (Finset.mem_Ico.mp hv).1
                  have hv2 := (Finset.mem_Ico.mp hv).2
                  have hsm0 : get2L sd.smT v = 0 := checkZeroRange_extract hzr hsd hv1 hv2
                  rw [hsm0]; simp only [lane, Nat.zero_shiftRight, Nat.zero_mod, Nat.cast_zero, sub_zero]
                  exact mul_nonneg (hf0 v) (Nat.cast_nonneg _)
                have hsplit1 : ∑ v ∈ Finset.Ico s0.curOid s1.curOid,
                    f v * ((lane 64 j (get2L sd.spT v) : ℝ) - (lane 64 j (get2L sd.smT v) : ℝ)) =
                    (∑ v ∈ Finset.Ico s0.curOid (runOid r.1),
                      f v * ((lane 64 j (get2L sd.spT v) : ℝ) - (lane 64 j (get2L sd.smT v) : ℝ))) +
                    (∑ v ∈ Finset.Ico (runOid r.1) s1.curOid,
                      f v * ((lane 64 j (get2L sd.spT v) : ℝ) - (lane 64 j (get2L sd.smT v) : ℝ))) :=
                  (Finset.sum_Ico_consecutive _ (by omega) hoid_le).symm
                have hsplit2 : ∑ v ∈ Finset.Ico s0.curOid (runOid r.1),
                    f v * ((lane 64 j (get2L sd.spT v) : ℝ) - (lane 64 j (get2L sd.smT v) : ℝ)) =
                    f s0.curOid * ((lane 64 j (get2L sd.spT s0.curOid) : ℝ) - (lane 64 j (get2L sd.smT s0.curOid) : ℝ)) +
                    ∑ v ∈ Finset.Ico (s0.curOid + 1) (runOid r.1),
                      f v * ((lane 64 j (get2L sd.spT v) : ℝ) - (lane 64 j (get2L sd.smT v) : ℝ)) :=
                  Finset.sum_eq_sum_Ico_succ_bot hlt _
                rw [hp_spec.2.2 j hj, hn_spec.2.2 j hj] at hineq1; rw [List.map_cons, List.sum_cons]
                rw [hsplit1, hsplit2, mul_add, mul_add]
                have hgap_scaled : 0 ≤ ((2 ^ sd.flowShift : ℕ) : ℝ) * ∑ v ∈ Finset.Ico (s0.curOid + 1) (runOid r.1),
                    f v * ((lane 64 j (get2L sd.spT v) : ℝ) - (lane 64 j (get2L sd.smT v) : ℝ)) :=
                  mul_nonneg (Nat.cast_nonneg _) hgap_nn
                linarith
              · rw [if_neg hflush] at h1; cases h1
            · rw [if_neg hlt] at h1; cases h1
      · rw [if_neg hcond] at h1; cases h1

/-- Pre-verified block bound for `masterRawAll` (every block index `< 202`). -/
private theorem blocks_lt_of_all {L : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
    (h : L.all (fun r => decide (r.1 < 202) && decide (r.2.1 < 202)) = true) :
    ∀ r ∈ L, r.1 < 202 ∧ r.2.1 < 202 := by
  intro r hr
  have := List.all_eq_true.mp h r hr
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using this

set_option maxRecDepth 8192 in
theorem masterRawAll_blocks_lt : ∀ r ∈ masterRawAll, r.1 < 202 ∧ r.2.1 < 202 := by
  intro r hr
  unfold masterRawAll at hr
  simp only [List.mem_append] at hr
  rcases hr with ((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
  · exact blocks_lt_of_all (L := masterRaw_0) rfl r h
  · exact blocks_lt_of_all (L := masterRaw_1) rfl r h
  · exact blocks_lt_of_all (L := masterRaw_2) rfl r h
  · exact blocks_lt_of_all (L := masterRaw_3) rfl r h
  · exact blocks_lt_of_all (L := masterRaw_4) rfl r h
  · exact blocks_lt_of_all (L := masterRaw_5) rfl r h
  · exact blocks_lt_of_all (L := masterRaw_6) rfl r h
  · exact blocks_lt_of_all (L := masterRaw_7) rfl r h
  · exact blocks_lt_of_all (L := masterRaw_8) rfl r h
  · exact blocks_lt_of_all (L := masterRaw_9) rfl r h
  · exact blocks_lt_of_all (L := masterRaw_10) rfl r h
  · exact blocks_lt_of_all (L := masterRaw_11) rfl r h
  · exact blocks_lt_of_all (L := masterRaw_12) rfl r h
  · exact blocks_lt_of_all (L := masterRaw_13) rfl r h
  · exact blocks_lt_of_all (L := masterRaw_14) rfl r h
  · exact blocks_lt_of_all (L := masterRaw_15) rfl r h

/-- **Master Builder**: constructs `StepCert4x5Fast geomCert`. -/
noncomputable def mkStepCert4x5Fast
    {ft : FTrie} (hft : checkFusedBounds ft = true)
    {steps : List StepDemandInfo} {st_end : HistState}
    (hscan : stepLeafRange ft steps geomCert.leafRuns 0 geomCert.nActive ⟨false, 0, 0, 0, 0⟩ = some st_end)
    (hfin : finishHist steps st_end = true)
    (st : QuadStep4x5) (b : DegDBasis) (sd : StepDemandInfo) (flowRaw : List (ℕ × List ℕ))
    (hstd : IsStdGrid st) (hcLo : 0 < st.cLo) (hcHi : 0 < st.cHi) (hwPos : 0 < st.wDenom)
    (hwLo_sum : ∑ j : Fin 4, sqOrbSize4x5 j * st.wLo j = st.wDenom)
    (hwHi_sum : ∑ j : Fin 4, sqOrbSize4x5 j * st.wHi j = st.wDenom)
    (hpLo_eq : 4 * st.pLoNum = 4 * st.pHiNum + st.cLo + st.cHi)
    (hpLo_le : st.pLoNum ≤ st.denom)
    (hsd : sd ∈ steps) (hsd_m : sd.nModes = b.D + 1)
    (hbasis : checkDegDBasis st b = true)
    (hfused : checkFusedStep st b sd.off ft = true)
    (hflow : checkDirectFlow (b.D + 1) sd.spT sd.smT masterRawAll flowRaw = true) :
    StepCert4x5Fast geomCert where
  st := st
  hstd := hstd
  hcLo := hcLo
  hcHi := hcHi
  hwPos := hwPos
  hwLo_sum := hwLo_sum
  hwHi_sum := hwHi_sum
  hpLo_eq := hpLo_eq
  hpLo_le := hpLo_le
  hruns_nonpos := by
    intro x hx g hg0 hg_mono hgX hgY hg_bot
    have hrun_le : (geomCert.allRuns.map (runEval4x5 geomCert.orbCodeTree g (stepΦm st x) (stepΦc st x) (stepΦa st x) (stepΦd st x))).sum ≤
        ∑ j ∈ Finset.range (b.D + 1),
          ((geomCert.allRuns.map fun run =>
            orbitVal 4 5 g (BTree.get 16 geomCert.orbCodeTree (runOid run.1)) *
              ((runPosMode st b run j : ℝ) - (runNegMode st b run j : ℝ))).sum) *
          (((2 ^ (b.qShift.getD j 0) : ℕ) : ℝ) * (x ^ j * (1 - x) ^ (b.D - j))) := by
      have hswap : ∀ (L : List (ℕ × ℕ × ℕ)),
          (L.map fun run => orbitVal 4 5 g (BTree.get 16 geomCert.orbCodeTree (runOid run.1)) *
            ∑ j ∈ Finset.range (b.D + 1),
              ((runPosMode st b run j : ℝ) - (runNegMode st b run j : ℝ)) *
                ((2 ^ (b.qShift.getD j 0) : ℕ) : ℝ) * (x ^ j * (1 - x) ^ (b.D - j))).sum =
          ∑ j ∈ Finset.range (b.D + 1),
            ((L.map fun run => orbitVal 4 5 g (BTree.get 16 geomCert.orbCodeTree (runOid run.1)) *
              ((runPosMode st b run j : ℝ) - (runNegMode st b run j : ℝ))).sum) *
            (((2 ^ (b.qShift.getD j 0) : ℕ) : ℝ) * (x ^ j * (1 - x) ^ (b.D - j))) := by
        intro L; induction L with
        | nil => simp
        | cons r rs ih =>
          rw [List.map_cons, List.sum_cons, ih]
          simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
          rw [add_left_inj]; apply Finset.sum_congr rfl; intro j _; ring
      rw [← hswap]
      have hlist_le : ∀ (L : List (ℕ × ℕ × ℕ)) (F G : ℕ × ℕ × ℕ → ℝ),
          (∀ r ∈ L, F r ≤ G r) → (L.map F).sum ≤ (L.map G).sum := by
        intro L F G hFG; induction L with
        | nil => simp
        | cons r rs ih =>
          simp only [List.map_cons, List.sum_cons]
          exact add_le_add (hFG r List.mem_cons_self) (ih (fun x hx => hFG x (List.mem_cons_of_mem _ hx)))
      exact hlist_le _ _ _ (fun r _ => runEval4x5_le_degD hg0 hstd hpLo_eq hpLo_le hbasis hx r)
    refine le_trans hrun_le ?_
    apply Finset.sum_nonpos; intro j hj
    have hj' : j < b.D + 1 := Finset.mem_range.mp hj
    have hbasis_nn : 0 ≤ ((2 ^ (b.qShift.getD j 0) : ℕ) : ℝ) * (x ^ j * (1 - x) ^ (b.D - j)) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hx.1 j) (pow_nonneg (by linarith [hx.2]) _))
    apply mul_nonpos_of_nonpos_of_nonneg _ hbasis_nn
    have hgbot_orb : orbitVal 4 5 g (BTree.get 16 geomCert.orbCodeTree 0) = 0 := by
      rw [geomCert.hcode0]
      exact orbitVal_zero_eq_zero (by decide) hg0 hg_mono hgX hgY hg_bot
    have hscan_all : stepRuns ft steps geomCert.allRuns ⟨false, 0, 0, 0, 0⟩ = some st_end := by
      unfold GeomCert4x5.allRuns
      have h1 := stepLeafRange_eq_stepRuns_flatten ft steps geomCert.leafRuns 0 geomCert.nActive ⟨false, 0, 0, 0, 0⟩
      simp only [Nat.zero_add] at h1
      rw [← h1]; exact hscan
    let f : ℕ → ℝ := fun v => orbitVal 4 5 g (BTree.get 16 geomCert.orbCodeTree v)
    have hf0 : ∀ v, 0 ≤ f v := fun v => orbitVal_nonneg hg0 _
    obtain ⟨_, hoid_end, _, _, _, _, hineq⟩ :=
      stepRuns_inv (f := f) hft hsd hsd_m hfused hf0 hgbot_orb hj' geomCert.allRuns ⟨false, 0, 0, 0, 0⟩ st_end
        (by dsimp; omega) (fun h => by cases h)
        ⟨by positivity, fun h => by cases h⟩
        ⟨by positivity, fun h => by cases h⟩
        (fun _ => ⟨rfl, rfl, rfl, rfl⟩) hscan_all
    dsimp only at hineq
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at hineq
    have hhist_le : (geomCert.allRuns.map fun run => f (runOid run.1) *
        ((runPosMode st b run j : ℝ) - (runNegMode st b run j : ℝ))).sum ≤
        ((2 ^ sd.flowShift : ℕ) : ℝ) * ∑ v ∈ Finset.range (202 * 256),
          f v * ((lane 64 j (get2L sd.spT v) : ℝ) - (lane 64 j (get2L sd.smT v) : ℝ)) := by
      unfold finishHist at hfin
      cases hst : st_end.started
      · rw [hst] at hfin hineq
        simp only [Bool.false_eq_true, ↓reduceIte, Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero] at hineq ⊢
        have htail_nn : 0 ≤ ∑ v ∈ Finset.range (202 * 256),
            f v * ((lane 64 j (get2L sd.spT v) : ℝ) - (lane 64 j (get2L sd.smT v) : ℝ)) := by
          apply Finset.sum_nonneg; intro v hv
          have hv_lt : v < 202 * 256 := Finset.mem_range.mp hv
          by_cases hv0 : v = 0
          · subst hv0; simp [f, hgbot_orb]
          · have hsm0 : get2L sd.smT v = 0 := checkZeroRange_extract hfin hsd (by omega) hv_lt
            rw [hsm0]; simp only [lane, Nat.zero_shiftRight, Nat.zero_mod, Nat.cast_zero, sub_zero]
            exact mul_nonneg (hf0 v) (Nat.cast_nonneg _)
        have hscaled : 0 ≤ ((2 ^ sd.flowShift : ℕ) : ℝ) * ∑ v ∈ Finset.range (202 * 256),
            f v * ((lane 64 j (get2L sd.spT v) : ℝ) - (lane 64 j (get2L sd.smT v) : ℝ)) :=
          mul_nonneg (Nat.cast_nonneg _) htail_nn
        linarith
      · rw [hst] at hfin hineq
        simp only [↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hfin hineq
        obtain ⟨hfl_or, hzr⟩ := hfin
        have hoid_lt : st_end.curOid < 202 * 256 := hoid_end hst
        have hcur_le : f st_end.curOid * ((lane 96 (sd.off + j) st_end.accPos : ℝ) - (lane 96 (sd.off + j) st_end.accNeg : ℝ)) ≤
            ((2 ^ sd.flowShift : ℕ) : ℝ) *
              (f st_end.curOid * ((lane 64 j (get2L sd.spT st_end.curOid) : ℝ) - (lane 64 j (get2L sd.smT st_end.curOid) : ℝ))) := by
          rcases hfl_or with h0 | hfl
          · rw [h0]; simp [f, hgbot_orb]
          · have hleN := checkOrbitFlush_extract hfl hsd (by rw [hsd_m]; exact hj')
            have hleR : (lane 96 (sd.off + j) st_end.accPos : ℝ) +
                (lane 64 j (get2L sd.smT st_end.curOid) : ℝ) * ((2 ^ sd.flowShift : ℕ) : ℝ) ≤
                (lane 96 (sd.off + j) st_end.accNeg : ℝ) +
                (lane 64 j (get2L sd.spT st_end.curOid) : ℝ) * ((2 ^ sd.flowShift : ℕ) : ℝ) := by
              exact_mod_cast hleN
            have hdiff : (lane 96 (sd.off + j) st_end.accPos : ℝ) - (lane 96 (sd.off + j) st_end.accNeg : ℝ) ≤
                ((2 ^ sd.flowShift : ℕ) : ℝ) * ((lane 64 j (get2L sd.spT st_end.curOid) : ℝ) - (lane 64 j (get2L sd.smT st_end.curOid) : ℝ)) := by
              linarith
            have hmul := mul_le_mul_of_nonneg_left hdiff (hf0 st_end.curOid)
            linarith
        have htail_nn : 0 ≤ ∑ v ∈ Finset.Ico (st_end.curOid + 1) (202 * 256),
            f v * ((lane 64 j (get2L sd.spT v) : ℝ) - (lane 64 j (get2L sd.smT v) : ℝ)) := by
          apply Finset.sum_nonneg; intro v hv
          have hsm0 : get2L sd.smT v = 0 := checkZeroRange_extract hzr hsd (Finset.mem_Ico.mp hv).1 (Finset.mem_Ico.mp hv).2
          rw [hsm0]; simp only [lane, Nat.zero_shiftRight, Nat.zero_mod, Nat.cast_zero, sub_zero]
          exact mul_nonneg (hf0 v) (Nat.cast_nonneg _)
        have hsplit1 : ∑ v ∈ Finset.range (202 * 256),
            f v * ((lane 64 j (get2L sd.spT v) : ℝ) - (lane 64 j (get2L sd.smT v) : ℝ)) =
            (∑ v ∈ Finset.Ico 0 st_end.curOid,
              f v * ((lane 64 j (get2L sd.spT v) : ℝ) - (lane 64 j (get2L sd.smT v) : ℝ))) +
            (∑ v ∈ Finset.Ico st_end.curOid (202 * 256),
              f v * ((lane 64 j (get2L sd.spT v) : ℝ) - (lane 64 j (get2L sd.smT v) : ℝ))) := by
          rw [← Nat.Ico_zero_eq_range]
          exact (Finset.sum_Ico_consecutive _ (Nat.zero_le _) (le_of_lt hoid_lt)).symm
        have hsplit2 : ∑ v ∈ Finset.Ico st_end.curOid (202 * 256),
            f v * ((lane 64 j (get2L sd.spT v) : ℝ) - (lane 64 j (get2L sd.smT v) : ℝ)) =
            f st_end.curOid * ((lane 64 j (get2L sd.spT st_end.curOid) : ℝ) - (lane 64 j (get2L sd.smT st_end.curOid) : ℝ)) +
            ∑ v ∈ Finset.Ico (st_end.curOid + 1) (202 * 256),
              f v * ((lane 64 j (get2L sd.spT v) : ℝ) - (lane 64 j (get2L sd.smT v) : ℝ)) :=
          Finset.sum_eq_sum_Ico_succ_bot hoid_lt _
        rw [hsplit1, hsplit2, mul_add, mul_add]
        have htail_scaled : 0 ≤ ((2 ^ sd.flowShift : ℕ) : ℝ) * ∑ v ∈ Finset.Ico (st_end.curOid + 1) (202 * 256),
            f v * ((lane 64 j (get2L sd.spT v) : ℝ) - (lane 64 j (get2L sd.smT v) : ℝ)) :=
          mul_nonneg (Nat.cast_nonneg _) htail_nn
        linarith
    have hflow_le : ∑ v ∈ Finset.range (202 * 256),
        f v * ((lane 64 j (get2L sd.spT v) : ℝ) - (lane 64 j (get2L sd.smT v) : ℝ)) ≤ 0 :=
      directFlow_nonpos masterRawAll_blocks_lt masterRawAll_valid hflow hg0 hgbot_orb hj'
    exact le_trans hhist_le (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hflow_le)

end SquareSite.Upper.Tile4x5FusedHist
