import SquareSite.Upper.Tile4x5FusedHist

/-!
# Fast Packed Demand & Flow Verifier for 4×5 Certificates

Provides `checkDirectFlowPacked` with three kernel-level optimizations over `checkDirectFlow`:
1. Structural `BTree` demand check (`checkOuterDemandsTree`) skipping zero leaves — ~12× faster
   than indexed `checkAllDemandsBound`.
2. Structural 4-tree lockstep balance check (`checkOuterBalanceTree`) — avoids 200k+ `BTree.get`.
3. Chunk-level `guardMask` + `div`/`mod` unpacking (`accumMasterFlowPacked`) — checks
   `pw &&& guardMask 54 10 (64 * M) == 0` and `sw &&& guardMask 54 10 M == 0` once per chunk
   (up to 64 edges) instead of per edge, bridged directly to `∃ flowRaw, checkDirectFlow ... = true`.
-/

namespace SquareSite.Upper.Tile4x5PackedFlow

open SquareSite.Upper.TileCertEngine
open SquareSite.Upper.Tile4x5FastStep

/-! ## 1. Structural `BTree` Demand Bound Check -/

def checkLeafDemandsTree (gMask lim : ℕ) : ℕ → BTree ℕ → Bool
  | 0, .leaf x =>
    if x == 0 then true else (x < lim) && (x &&& gMask == 0)
  | d + 1, .node l r =>
    checkLeafDemandsTree gMask lim d l && checkLeafDemandsTree gMask lim d r
  | _, _ => false

def checkOuterDemandsTree (gMask lim : ℕ) : ℕ → BTree (BTree ℕ) → Bool
  | 0, .leaf t => checkLeafDemandsTree gMask lim 8 t
  | d + 1, .node l r =>
    checkOuterDemandsTree gMask lim d l && checkOuterDemandsTree gMask lim d r
  | _, _ => false

private theorem checkLeafDemandsTree_get {M d : ℕ} {t : BTree ℕ}
    (h : checkLeafDemandsTree (guardMask 54 10 M) (1 <<< (64 * M)) d t = true)
    (i : ℕ) :
    let x := t.get d i
    ((x < 1 <<< (64 * M)) && (x &&& guardMask 54 10 M == 0)) = true := by
  induction d generalizing t i with
  | zero =>
    cases t with
    | leaf x =>
      unfold checkLeafDemandsTree at h
      simp only [BTree.get]
      by_cases hx : x == 0
      · rw [beq_iff_eq] at hx; subst hx
        have hpos : 0 < 1 <<< (64 * M) := by simp [Nat.shiftLeft_eq]
        simp [hpos]
      · simp only [hx, ↓reduceIte] at h
        exact h
    | node _ _ => cases h
  | succ d ih =>
    cases t with
    | leaf _ => cases h
    | node l r =>
      unfold checkLeafDemandsTree at h
      simp only [Bool.and_eq_true] at h
      unfold BTree.get
      split_ifs
      · exact ih h.1 (i >>> 1)
      · exact ih h.2 (i >>> 1)

private theorem checkOuterDemandsTree_get {M d : ℕ} {t : BTree (BTree ℕ)}
    (h : checkOuterDemandsTree (guardMask 54 10 M) (1 <<< (64 * M)) d t = true)
    (b lo : ℕ) :
    let x := (t.get d b).get 8 lo
    ((x < 1 <<< (64 * M)) && (x &&& guardMask 54 10 M == 0)) = true := by
  induction d generalizing t b with
  | zero =>
    cases t with
    | leaf tb =>
      unfold checkOuterDemandsTree at h
      simp only [BTree.get]
      exact checkLeafDemandsTree_get h lo
    | node _ _ => cases h
  | succ d ih =>
    cases t with
    | leaf _ => cases h
    | node l r =>
      unfold checkOuterDemandsTree at h
      simp only [Bool.and_eq_true] at h
      have hget : (BTree.node l r).get (d + 1) b =
          if b &&& 1 == 0 then l.get d (b >>> 1) else r.get d (b >>> 1) := rfl
      dsimp only
      rw [hget]
      split_ifs
      · exact ih h.1 (b >>> 1)
      · exact ih h.2 (b >>> 1)

private theorem checkAllDemandsBound_of_trees {M : ℕ} {spT smT : BTree (BTree ℕ)}
    (hsp : checkOuterDemandsTree (guardMask 54 10 M) (1 <<< (64 * M)) 8 spT = true)
    (hsm : checkOuterDemandsTree (guardMask 54 10 M) (1 <<< (64 * M)) 8 smT = true)
    (n : ℕ) :
    checkAllDemandsBound M spT smT n = true := by
  induction n with
  | zero => rfl
  | succ b ihb =>
    unfold checkAllDemandsBound
    simp only [Bool.and_eq_true, ihb, and_true]
    have hbucket : ∀ k,
        checkBucketDemandsBound M (guardMask 54 10 M) (1 <<< (64 * M))
          (spT.get 8 b) (smT.get 8 b) k = true := by
      intro k; induction k with
      | zero => rfl
      | succ lo ihlo =>
        unfold checkBucketDemandsBound
        have h1 := checkOuterDemandsTree_get hsp b lo
        have h2 := checkOuterDemandsTree_get hsm b lo
        simp only [Bool.and_eq_true] at h1 h2 ⊢
        exact ⟨⟨⟨⟨h1.1, h1.2⟩, h2.1⟩, h2.2⟩, ihlo⟩
    exact hbucket 256

/-! ## 2. Structural 4-Tree Lockstep Balance Check -/

def checkLeafBalanceTree (M : ℕ) (skipZero : Bool) :
    ℕ → BTree ℕ → BTree ℕ → BTree ℕ → BTree ℕ → Bool
  | 0, .leaf sp, .leaf sm, .leaf outW, .leaf inW =>
    if skipZero then true else swarLe 64 M (sp + inW) (sm + outW)
  | d + 1, .node spL spR, .node smL smR, .node obL obR, .node ibL ibR =>
    checkLeafBalanceTree M skipZero d spL smL obL ibL &&
    checkLeafBalanceTree M false d spR smR obR ibR
  | _, _, _, _, _ => false

def checkOuterBalanceTree (M : ℕ) (skipZero : Bool) :
    ℕ → BTree (BTree ℕ) → BTree (BTree ℕ) → BTree (BTree ℕ) → BTree (BTree ℕ) → Bool
  | 0, .leaf spB, .leaf smB, .leaf ob, .leaf ib =>
    checkLeafBalanceTree M skipZero 8 spB smB ob ib
  | d + 1, .node spL spR, .node smL smR, .node obL obR, .node ibL ibR =>
    checkOuterBalanceTree M skipZero d spL smL obL ibL &&
    checkOuterBalanceTree M false d spR smR obR ibR
  | _, _, _, _, _ => false

private theorem checkLeafBalanceTree_get {M d : ℕ} {skipZero : Bool}
    {spB smB ob ib : BTree ℕ}
    (h : checkLeafBalanceTree M skipZero d spB smB ob ib = true)
    (lo : ℕ) (hlo : lo < 2 ^ d) (hne : skipZero = false ∨ lo ≠ 0) :
    swarLe 64 M (spB.get d lo + ib.get d lo) (smB.get d lo + ob.get d lo) = true := by
  induction d generalizing skipZero spB smB ob ib lo with
  | zero =>
    cases spB <;> cases smB <;> cases ob <;> cases ib <;> try (cases h)
    unfold checkLeafBalanceTree at h
    have hlo0 : lo = 0 := by omega
    have hsk : skipZero = false := by
      rcases hne with h1 | h2
      · exact h1
      · exact (h2 hlo0).elim
    subst hsk
    simpa [BTree.get] using h
  | succ d ih =>
    cases spB <;> cases smB <;> cases ob <;> cases ib <;> try (cases h)
    unfold checkLeafBalanceTree at h
    simp only [Bool.and_eq_true] at h
    have hdiv_lt : lo >>> 1 < 2 ^ d := by
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
      have : 2 ^ (d + 1) = 2 ^ d * 2 := by rw [Nat.pow_succ]
      omega
    unfold BTree.get
    split_ifs with hbit
    · apply ih h.1 (lo >>> 1) hdiv_lt
      rcases hne with h1 | h2
      · exact Or.inl h1
      · right
        rw [beq_iff_eq] at hbit
        have hmod : lo % 2 = 0 := by simpa [Nat.and_one_is_mod] using hbit
        rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
        omega
    · exact ih h.2 (lo >>> 1) hdiv_lt (Or.inl rfl)

private theorem checkOuterBalanceTree_get {M d : ℕ} {skipZero : Bool}
    {spT smT outT inT : BTree (BTree ℕ)}
    (h : checkOuterBalanceTree M skipZero d spT smT outT inT = true)
    (b lo : ℕ) (hb : b < 2 ^ d) (hlo : lo < 256)
    (hne : skipZero = false ∨ ¬(b = 0 ∧ lo = 0)) :
    swarLe 64 M ((spT.get d b).get 8 lo + (inT.get d b).get 8 lo)
      ((smT.get d b).get 8 lo + (outT.get d b).get 8 lo) = true := by
  induction d generalizing skipZero spT smT outT inT b with
  | zero =>
    cases spT <;> cases smT <;> cases outT <;> cases inT <;> try (cases h)
    unfold checkOuterBalanceTree at h
    have hb0 : b = 0 := by omega
    simp only [BTree.get]
    apply checkLeafBalanceTree_get h lo hlo
    rcases hne with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (fun hlo0 => h2 ⟨hb0, hlo0⟩)
  | succ d ih =>
    cases spT <;> cases smT <;> cases outT <;> cases inT <;> try (cases h)
    unfold checkOuterBalanceTree at h
    simp only [Bool.and_eq_true] at h
    have hdiv_lt : b >>> 1 < 2 ^ d := by
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
      have : 2 ^ (d + 1) = 2 ^ d * 2 := by rw [Nat.pow_succ]
      omega
    have hget : ∀ {α} (l r : BTree α), (BTree.node l r).get (d + 1) b =
        if b &&& 1 == 0 then l.get d (b >>> 1) else r.get d (b >>> 1) := fun _ _ => rfl
    rw [hget, hget, hget, hget]
    split_ifs with hbit
    · apply ih h.1 (b >>> 1) hdiv_lt
      rcases hne with h1 | h2
      · exact Or.inl h1
      · right
        intro ⟨hbdiv, hlo0⟩
        rw [beq_iff_eq] at hbit
        have hmod : b % 2 = 0 := by simpa [Nat.and_one_is_mod] using hbit
        rw [Nat.shiftRight_eq_div_pow, Nat.pow_one] at hbdiv
        exact h2 ⟨by omega, hlo0⟩
    · exact ih h.2 (b >>> 1) hdiv_lt (Or.inl rfl)

private theorem checkAllBucketsBalance_of_trees {M : ℕ}
    {spT smT outT inT : BTree (BTree ℕ)}
    (h : checkOuterBalanceTree M true 8 spT smT outT inT = true)
    (n : ℕ) (hn : n ≤ 256) :
    checkAllBucketsBalance M spT smT outT inT n = true := by
  induction n with
  | zero => rfl
  | succ b ihb =>
    unfold checkAllBucketsBalance
    simp only [Bool.and_eq_true, ihb (by omega), and_true]
    have hbucket : ∀ k, k ≤ 256 →
        checkBucketBalance M b (spT.get 8 b) (smT.get 8 b)
          (outT.get 8 b) (inT.get 8 b) k = true := by
      intro k hk; induction k with
      | zero => rfl
      | succ lo ihlo =>
        unfold checkBucketBalance
        simp only [Bool.and_eq_true, ihlo (by omega), and_true]
        split_ifs with h0
        · rfl
        · apply checkOuterBalanceTree_get h b lo (by omega) (by omega)
          right
          intro ⟨hb0, hlo0⟩
          apply h0
          simp [hb0, hlo0]
    exact hbucket 256 (le_refl 256)

/-! ## 3. Chunk-Level Packed Flow Accumulator & Soundness -/

/-- Unpack the sparse list of active edge weights for one block from `(mask, pw)`. -/
def unpackFlowBlock (powW : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | n + 1, mask, pw =>
    if mask == 0 then []
    else if mask % 2 == 0 then
      unpackFlowBlock powW n (mask / 2) pw
    else
      (pw % powW) :: unpackFlowBlock powW n (mask / 2) (pw / powW)

/-- Unpack the full `List (ℕ × List ℕ)` flow witness from packed `(mask, pw)` pairs. -/
def unpackFlowList (powW : ℕ) :
    List (ℕ × ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × List ℕ)
  | [], [] => []
  | (_, _, n, _, _) :: rs, (mask, pw) :: fs =>
    if mask == 0 && pw == 0 then
      (0, []) :: unpackFlowList powW rs fs
    else
      (mask, unpackFlowBlock powW n mask pw) :: unpackFlowList powW rs fs
  | _, _ => []

/-- Chunk-level packed flow accumulator: uses `div`/`mod` for `pw`, `uv`, `mask`,
with no per-edge `guardMask` check (verified once per chunk in `accumMasterFlowPacked`). -/
def accumBlockFlowPacked (powW : ℕ) :
    ℕ → ℕ → ℕ → ℕ → BTree ℕ → BTree ℕ → ℕ → Option (BTree ℕ × BTree ℕ × ℕ)
  | 0, _, _, pw, ob, ib, sw =>
    if pw == 0 then some (ob, ib, sw) else none
  | n + 1, uv, mask, pw, ob, ib, sw =>
    if mask == 0 then
      if pw == 0 then some (ob, ib, sw) else none
    else if mask % 2 == 0 then
      accumBlockFlowPacked powW n (uv / 65536) (mask / 2) pw ob ib sw
    else
      let w := pw % powW
      let loU := uv % 256
      let loV := (uv / 256) % 256
      accumBlockFlowPacked powW n (uv / 65536) (mask / 2) (pw / powW)
        (ob.addAt 8 loU w) (ib.addAt 8 loV w) (sw + w)

/-- Packed master-edge flow accumulator with chunk-level guard checks. -/
def accumMasterFlowPacked (powW gMask gMask64 : ℕ) :
    List (ℕ × ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ) →
    BTree (BTree ℕ) → BTree (BTree ℕ) → ℕ → Option (BTree (BTree ℕ) × BTree (BTree ℕ) × ℕ)
  | [], [], ot, it, sw => some (ot, it, sw)
  | (bU, bV, n, uv, _) :: rs, (mask, pw) :: fs, ot, it, sw =>
    if mask == 0 && pw == 0 then
      accumMasterFlowPacked powW gMask gMask64 rs fs ot it sw
    else if (n <= 64) && (pw &&& gMask64 == 0) then
      let ob0 := ot.get 8 bU
      let ib0 := it.get 8 bV
      match accumBlockFlowPacked powW n uv mask pw ob0 ib0 sw with
      | none => none
      | some (ob1, ib1, sw1) =>
        if sw1 &&& gMask == 0 then
          let ot1 := btreeModify 8 ot bU (fun _ => ob1)
          let it1 := btreeModify 8 it bV (fun _ => ib1)
          accumMasterFlowPacked powW gMask gMask64 rs fs ot1 it1 sw1
        else none
    else none
  | _, _, _, _, _ => none

/-- Complete fast packed direct flow verifier for one step (`M` modes, 64-bit lanes). -/
def checkDirectFlowPacked (M : ℕ) (spT smT : BTree (BTree ℕ))
    (masterRaw : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (flowPacked : List (ℕ × ℕ)) : Bool :=
  let powW := 1 <<< (64 * M)
  let gMask := guardMask 54 10 M
  let gMask64 := guardMask 54 10 (64 * M)
  checkOuterDemandsTree gMask powW 8 spT &&
  checkOuterDemandsTree gMask powW 8 smT &&
  match accumMasterFlowPacked powW gMask gMask64 masterRaw flowPacked zeroBucketTree zeroBucketTree 0 with
  | none => false
  | some (outT, inT, _) =>
    checkOuterBalanceTree M true 8 spT smT outT inT

/-! ### Bitwise / GuardMask / SWAR Helper Lemmas -/

private theorem mod_powW_lt (x W : ℕ) : x % (1 <<< W) < 1 <<< W := by
  have hpos : 0 < 1 <<< W := by simp [Nat.shiftLeft_eq]
  exact Nat.mod_lt x hpos

private theorem guardMask_of_lanes {M x : ℕ}
    (h : ∀ m < M, lane 64 m x < 2 ^ 54) :
    x &&& guardMask 54 10 M = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, testBit_guardMask (by omega : 0 < 54 + 10), Nat.zero_testBit]
  by_cases hm : k / 64 < M
  · by_cases hj : 54 ≤ k % 64
    · simp only [show 54 + 10 = 64 from rfl, hm, hj, decide_true, Bool.and_true]
      have hlt := h (k / 64) hm
      unfold lane at hlt
      rw [Nat.shiftLeft_eq, one_mul, Nat.shiftRight_eq_div_pow] at hlt
      have hbit : (x / 2 ^ (64 * (k / 64)) % 2 ^ 64).testBit (k % 64) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hj))
      rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow] at hbit
      have hmodlt : k % 64 < 64 := Nat.mod_lt k (by omega)
      have hk : k % 64 + 64 * (k / 64) = k := Nat.mod_add_div k 64
      rw [hk] at hbit
      simpa [hmodlt] using hbit
    · simp [show 54 + 10 = 64 from rfl, hj]
  · simp [show 54 + 10 = 64 from rfl, hm]

private theorem guardMask_slice_mod {M k pw : ℕ}
    (h : pw &&& guardMask 54 10 ((k + 1) * M) = 0) :
    (pw % 2 ^ (64 * M)) &&& guardMask 54 10 M = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_mod_two_pow, testBit_guardMask (by omega : 0 < 54 + 10),
    Nat.zero_testBit]
  by_cases hlt : j < 64 * M
  · have hdiv : j / 64 < (k + 1) * M := by
      have : j / 64 < M := by omega
      have : M ≤ (k + 1) * M := Nat.le_mul_of_pos_left M (Nat.succ_pos k)
      omega
    have hb : (pw &&& guardMask 54 10 ((k + 1) * M)).testBit j = false := by rw [h]; simp
    rw [Nat.testBit_and, testBit_guardMask (by omega : 0 < 54 + 10)] at hb
    simp only [show 54 + 10 = 64 from rfl, hlt, decide_true, Bool.true_and]
    by_cases hj : 54 ≤ j % 64
    · simp only [show 54 + 10 = 64 from rfl, hdiv, hj, decide_true, Bool.and_true] at hb
      simp [hb]
    · simp [hj]
  · simp [hlt]

private theorem guardMask_slice_div {M k pw : ℕ}
    (h : pw &&& guardMask 54 10 ((k + 1) * M) = 0) :
    (pw / 2 ^ (64 * M)) &&& guardMask 54 10 (k * M) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_div_two_pow, testBit_guardMask (by omega : 0 < 54 + 10),
    Nat.zero_testBit]
  by_cases hdiv : j / 64 < k * M
  · by_cases hj : 54 ≤ j % 64
    · have hb : (pw &&& guardMask 54 10 ((k + 1) * M)).testBit (64 * M + j) = false := by
        rw [h]; simp
      rw [Nat.testBit_and, testBit_guardMask (by omega : 0 < 54 + 10)] at hb
      have hdiv2 : (64 * M + j) / 64 = M + j / 64 := by
        rw [Nat.mul_add_div (by omega : 0 < 64)]
      have hmod2 : (64 * M + j) % 64 = j % 64 := by
        rw [Nat.mul_add_mod]
      have hlt2 : M + j / 64 < (k + 1) * M := by
        rw [Nat.succ_mul]; omega
      simp only [show 54 + 10 = 64 from rfl, hdiv2, hmod2, hlt2, hj, decide_true,
        Bool.and_true] at hb
      simp only [show 54 + 10 = 64 from rfl, hdiv, hj, decide_true, Bool.and_true]
      simpa [Nat.add_comm] using hb
    · simp [show 54 + 10 = 64 from rfl, hj]
  · simp [show 54 + 10 = 64 from rfl, hdiv]

private theorem accumBlockFlow_mask_zero (gMask : ℕ) :
    ∀ n uv ob ib sw, accumBlockFlow gMask n uv 0 [] ob ib sw = some (ob, ib, sw) := by
  intro n; induction n with
  | zero => intros; rfl
  | succ n ih => intros; unfold accumBlockFlow; simp [ih]

private theorem accumBlockFlowPacked_sound (M : ℕ)
    {n uv mask pw : ℕ} {ob0 ib0 ob1 ib1 : BTree ℕ} {sw0 sw1 : ℕ}
    (hsw0_lt : sw0 < 2 ^ (64 * M))
    (hsw0_lanes : ∀ m < M, lane 64 m sw0 + n * 2 ^ 54 < 2 ^ 64)
    (hpw_gm : pw &&& guardMask 54 10 (n * M) = 0)
    (h : accumBlockFlowPacked (1 <<< (64 * M)) n uv mask pw ob0 ib0 sw0 = some (ob1, ib1, sw1)) :
    sw1 < 2 ^ (64 * M) ∧
    (∀ m < M, lane 64 m sw0 ≤ lane 64 m sw1) ∧
    (∀ w ∈ unpackFlowBlock (1 <<< (64 * M)) n mask pw,
      (w < 1 <<< (64 * M)) ∧ (w &&& guardMask 54 10 M == 0) = true) ∧
    (sw1 &&& guardMask 54 10 M = 0 →
      accumBlockFlow (guardMask 54 10 M) n uv mask
        (unpackFlowBlock (1 <<< (64 * M)) n mask pw) ob0 ib0 sw0 = some (ob1, ib1, sw1)) := by
  induction n generalizing uv mask pw ob0 ib0 sw0 with
  | zero =>
    unfold accumBlockFlowPacked at h
    split_ifs at h with hpw
    injection h with hpair; rcases hpair with ⟨rfl, rfl, rfl⟩
    refine ⟨hsw0_lt, fun _ _ => le_refl _, ?_, fun _ => ?_⟩
    · simp [unpackFlowBlock]
    · simp [accumBlockFlow, unpackFlowBlock]
  | succ n ih =>
    unfold accumBlockFlowPacked at h
    unfold unpackFlowBlock
    split_ifs at h with hm0 hpw hbit
    · -- mask == 0
      rw [if_pos hm0]
      injection h with hpair; rcases hpair with ⟨rfl, rfl, rfl⟩
      rw [beq_iff_eq] at hm0; subst hm0
      refine ⟨hsw0_lt, fun _ _ => le_refl _, by simp, fun _ => ?_⟩
      exact accumBlockFlow_mask_zero _ (n + 1) uv ob1 ib1 sw1
    · -- mask ≠ 0, mask % 2 == 0
      rw [if_neg hm0, if_pos hbit]
      have hpw_sub : pw &&& guardMask 54 10 (n * M) = 0 := by
        apply Nat.eq_of_testBit_eq; intro j
        have hb : (pw &&& guardMask 54 10 ((n + 1) * M)).testBit j = false := by
          rw [hpw_gm]; simp
        rw [Nat.testBit_and, testBit_guardMask (by omega : 0 < 54 + 10)] at hb ⊢
        rw [Nat.zero_testBit]
        by_cases hlt : j / 64 < n * M
        · have hlt2 : j / 64 < (n + 1) * M := by rw [Nat.succ_mul]; omega
          simp only [show 54 + 10 = 64 from rfl, hlt, hlt2, decide_true, Bool.true_and] at hb ⊢
          exact hb
        · simp [show 54 + 10 = 64 from rfl, hlt]
      have hlanes_sub : ∀ m < M, lane 64 m sw0 + n * 2 ^ 54 < 2 ^ 64 := by
        intro m hm; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right (2 ^ 54) (Nat.le_succ n)) _) (hsw0_lanes m hm)
      obtain ⟨hsw1_lt, hle, hws, hacc⟩ := ih hsw0_lt hlanes_sub hpw_sub h
      refine ⟨hsw1_lt, hle, hws, fun hsw1_gm => ?_⟩
      unfold accumBlockFlow
      have hbit' : (mask &&& 1 == 0) = true := by simpa [Nat.and_one_is_mod] using hbit
      rw [if_pos hbit']
      have huv : uv >>> 16 = uv / 65536 := by
        rw [Nat.shiftRight_eq_div_pow]
      have hmk : mask >>> 1 = mask / 2 := by
        rw [Nat.shiftRight_eq_div_pow]
      rw [huv, hmk]
      exact hacc hsw1_gm
    · -- mask ≠ 0, mask % 2 ≠ 0
      rw [if_neg hm0, if_neg hbit]
      dsimp only at h
      have hpow : 1 <<< (64 * M) = 2 ^ (64 * M) := by simp [Nat.shiftLeft_eq]
      have hw_lt : pw % (1 <<< (64 * M)) < 2 ^ (64 * M) := by
        rw [← hpow]; exact mod_powW_lt pw (64 * M)
      have hw_gm : (pw % (1 <<< (64 * M))) &&& guardMask 54 10 M = 0 := by
        rw [hpow]; exact guardMask_slice_mod hpw_gm
      have hdiv_gm : (pw / (1 <<< (64 * M))) &&& guardMask 54 10 (n * M) = 0 := by
        rw [hpow]; exact guardMask_slice_div hpw_gm
      have hw_lanes : ∀ m < M, lane 64 m (pw % (1 <<< (64 * M))) < 2 ^ 54 :=
        fun m hm => lane_lt_of_guardMask hw_gm hm
      have hno_carry : ∀ m < M, lane 64 m sw0 + lane 64 m (pw % (1 <<< (64 * M))) < 2 ^ 64 := by
        intro m hm
        have h1 := hsw0_lanes m hm
        have h2 := hw_lanes m hm
        rw [Nat.succ_mul] at h1
        omega
      obtain ⟨hsw'_lt, hsw'_lanes_eq⟩ := lane_add_no_carry hsw0_lt hw_lt hno_carry
      have hsw'_lanes_bound : ∀ m < M, lane 64 m (sw0 + pw % (1 <<< (64 * M))) + n * 2 ^ 54 < 2 ^ 64 := by
        intro m hm
        rw [hsw'_lanes_eq m hm]
        have h1 := hsw0_lanes m hm
        have h2 := hw_lanes m hm
        rw [Nat.succ_mul] at h1
        omega
      obtain ⟨hsw1_lt, hle', hws_rest, hacc'⟩ := ih hsw'_lt hsw'_lanes_bound hdiv_gm h
      refine ⟨hsw1_lt, ?_, ?_, fun hsw1_gm => ?_⟩
      · intro m hm
        have h1 := hle' m hm
        rw [hsw'_lanes_eq m hm] at h1
        omega
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hmem
        · exact ⟨mod_powW_lt pw (64 * M), beq_iff_eq.mpr hw_gm⟩
        · exact hws_rest w hmem
      · unfold accumBlockFlow
        have hbit' : ¬((mask &&& 1 == 0) = true) := by
          simpa [Nat.and_one_is_mod] using hbit
        rw [if_neg hbit']
        dsimp only
        have hsw'_gm : (sw0 + pw % (1 <<< (64 * M))) &&& guardMask 54 10 M = 0 := by
          apply guardMask_of_lanes
          intro m hm
          have h1 := hle' m hm
          have h2 : lane 64 m sw1 < 2 ^ 54 := lane_lt_of_guardMask hsw1_gm hm
          omega
        rw [if_pos (beq_iff_eq.mpr hsw'_gm)]
        have huv : uv >>> 16 = uv / 65536 := by rw [Nat.shiftRight_eq_div_pow]
        have hmk : mask >>> 1 = mask / 2 := by rw [Nat.shiftRight_eq_div_pow]
        have hloU : uv &&& 0xFF = uv % 256 := by
          change uv &&& (2 ^ 8 - 1) = uv % 2 ^ 8
          exact Nat.and_two_pow_sub_one_eq_mod uv 8
        have hloV : (uv >>> 8) &&& 0xFF = (uv / 256) % 256 := by
          rw [Nat.shiftRight_eq_div_pow]
          change (uv / 2 ^ 8) &&& (2 ^ 8 - 1) = (uv / 2 ^ 8) % 2 ^ 8
          exact Nat.and_two_pow_sub_one_eq_mod (uv / 2 ^ 8) 8
        rw [huv, hmk, hloU, hloV]
        exact hacc' hsw1_gm

private theorem accumMasterFlowPacked_sound (M : ℕ)
    {masterRaw : List (ℕ × ℕ × ℕ × ℕ × ℕ)} {flowPacked : List (ℕ × ℕ)}
    {ot0 it0 ot1 it1 : BTree (BTree ℕ)} {sw0 sw1 : ℕ}
    (hsw0_lt : sw0 < 2 ^ (64 * M))
    (hsw0_gm : sw0 &&& guardMask 54 10 M = 0)
    (h : accumMasterFlowPacked (1 <<< (64 * M)) (guardMask 54 10 M) (guardMask 54 10 (64 * M))
      masterRaw flowPacked ot0 it0 sw0 = some (ot1, it1, sw1)) :
    sw1 < 2 ^ (64 * M) ∧
    sw1 &&& guardMask 54 10 M = 0 ∧
    accumMasterFlow (guardMask 54 10 M) masterRaw
      (unpackFlowList (1 <<< (64 * M)) masterRaw flowPacked) ot0 it0 sw0 =
      some (ot1, it1, sw1) ∧
    checkFlowWeightsBound M
      (unpackFlowList (1 <<< (64 * M)) masterRaw flowPacked) = true := by
  induction masterRaw generalizing flowPacked ot0 it0 sw0 with
  | nil =>
    cases flowPacked with
    | nil =>
      unfold accumMasterFlowPacked at h
      injection h with hpair; rcases hpair with ⟨rfl, rfl, rfl⟩
      exact ⟨hsw0_lt, hsw0_gm, by simp [accumMasterFlow, unpackFlowList], by simp [unpackFlowList, checkFlowWeightsBound]⟩
    | cons _ _ => cases h
  | cons r rs ih =>
    cases flowPacked with
    | nil => cases h
    | cons fl fs =>
      rcases r with ⟨bU, bV, n, uv, perm⟩
      rcases fl with ⟨mask, pw⟩
      unfold accumMasterFlowPacked at h
      unfold unpackFlowList
      split_ifs at h with hskip hpre
      · rw [if_pos hskip]
        obtain ⟨h1_lt, h1_gm, hrec, hfw⟩ := ih hsw0_lt hsw0_gm h
        refine ⟨h1_lt, h1_gm, ?_, ?_⟩
        · unfold accumMasterFlow; simp [hrec]
        · unfold checkFlowWeightsBound at hfw ⊢; simp [hfw]
      · rw [if_neg hskip]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpre
        obtain ⟨hn64, hpw64⟩ := hpre
        cases hblk : accumBlockFlowPacked (1 <<< (64 * M))
            n uv mask pw (ot0.get 8 bU) (it0.get 8 bV) sw0 with
        | none => dsimp only at h; rw [hblk] at h; cases h
        | some triple =>
          rcases triple with ⟨ob1, ib1, sw'⟩
          dsimp only at h; rw [hblk] at h; dsimp only at h
          split_ifs at h with hsw'_gm_b
          have hsw'_gm : sw' &&& guardMask 54 10 M = 0 := beq_iff_eq.mp hsw'_gm_b
          have hsw0_lanes : ∀ m < M, lane 64 m sw0 + n * 2 ^ 54 < 2 ^ 64 := by
            intro m hm
            have hlt : lane 64 m sw0 < 2 ^ 54 := lane_lt_of_guardMask hsw0_gm hm
            have h65 : 65 * 2 ^ 54 < 2 ^ 64 := by norm_num
            have : n * 2 ^ 54 ≤ 64 * 2 ^ 54 := Nat.mul_le_mul_right _ hn64
            omega
          have hpw_n : pw &&& guardMask 54 10 (n * M) = 0 := by
            apply Nat.eq_of_testBit_eq; intro j
            have hb : (pw &&& guardMask 54 10 (64 * M)).testBit j = false := by
              rw [hpw64]; simp
            rw [Nat.testBit_and, testBit_guardMask (by omega : 0 < 54 + 10)] at hb ⊢
            rw [Nat.zero_testBit]
            by_cases hlt : j / 64 < n * M
            · have hlt64 : j / 64 < 64 * M :=
                lt_of_lt_of_le hlt (Nat.mul_le_mul_right M hn64)
              simp only [show 54 + 10 = 64 from rfl, hlt, hlt64, decide_true, Bool.true_and] at hb ⊢
              exact hb
            · simp [show 54 + 10 = 64 from rfl, hlt]
          obtain ⟨hsw'_lt, _, hblk_w, hblk_acc⟩ :=
            accumBlockFlowPacked_sound M hsw0_lt hsw0_lanes hpw_n hblk
          have hblk_eq := hblk_acc hsw'_gm
          obtain ⟨h1_lt, h1_gm, hrec, hfw⟩ := ih hsw'_lt hsw'_gm h
          refine ⟨h1_lt, h1_gm, ?_, ?_⟩
          · unfold accumMasterFlow
            by_cases hzero : (mask == 0 && (unpackFlowBlock (1 <<< (64 * M)) n mask pw).isEmpty) = true
            · rw [if_pos hzero]
              simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hzero
              rw [hzero.2, hzero.1] at hblk_eq
              rw [accumBlockFlow_mask_zero] at hblk_eq
              simp only [Option.some.injEq, Prod.mk.injEq] at hblk_eq
              rcases hblk_eq with ⟨h1, h2, h3⟩
              subst h3
              have hmod_id : ∀ d (t : BTree (BTree ℕ)) i, btreeModify d t i (fun _ => t.get d i) = t := by
                intro d; induction d with
                | zero =>
                  intro t i; cases t with | leaf _ => rfl | node _ _ => rfl
                | succ d ihd =>
                  intro t i; cases t with
                  | leaf _ => rfl
                  | node l r =>
                    unfold btreeModify BTree.get
                    split_ifs <;> simp [ihd]
              have hot_eq : btreeModify 8 ot0 bU (fun _ => ob1) = ot0 := by
                rw [← h1]; exact hmod_id 8 ot0 bU
              have hit_eq : btreeModify 8 it0 bV (fun _ => ib1) = it0 := by
                rw [← h2]; exact hmod_id 8 it0 bV
              rw [hot_eq, hit_eq] at hrec
              exact hrec
            · rw [if_neg hzero]
              dsimp only
              rw [hblk_eq]
              exact hrec
          · unfold checkFlowWeightsBound at hfw ⊢
            simp only [List.all_cons, Bool.and_eq_true, List.all_eq_true] at hfw ⊢
            refine ⟨fun w hw => ?_, hfw⟩
            obtain ⟨hlt, hgm⟩ := hblk_w w hw
            simp [hlt, hgm]

/-- Bridge from fast packed flow verification to `∃ flowRaw, checkDirectFlow ... = true`. -/
theorem checkDirectFlow_of_packed {M : ℕ} {spT smT : BTree (BTree ℕ)}
    {masterRaw : List (ℕ × ℕ × ℕ × ℕ × ℕ)} {flowPacked : List (ℕ × ℕ)}
    (h : checkDirectFlowPacked M spT smT masterRaw flowPacked = true) :
    ∃ flowRaw, checkDirectFlow M spT smT masterRaw flowRaw = true := by
  refine ⟨unpackFlowList (1 <<< (64 * M)) masterRaw flowPacked, ?_⟩
  unfold checkDirectFlowPacked at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hsp, hsm⟩, hacc⟩ := h
  have hdem : checkAllDemandsBound M spT smT 202 = true :=
    checkAllDemandsBound_of_trees hsp hsm 202
  cases hres : accumMasterFlowPacked (1 <<< (64 * M)) (guardMask 54 10 M) (guardMask 54 10 (64 * M))
      masterRaw flowPacked zeroBucketTree zeroBucketTree 0 with
  | none => rw [hres] at hacc; simp at hacc
  | some triple =>
    rcases triple with ⟨outT, inT, sw⟩
    rw [hres] at hacc
    have h0_lt : (0 : ℕ) < 2 ^ (64 * M) := Nat.two_pow_pos _
    have h0_gm : (0 : ℕ) &&& guardMask 54 10 M = 0 := by simp
    obtain ⟨_, _, hacc_eq, hfw⟩ := accumMasterFlowPacked_sound M h0_lt h0_gm hres
    unfold checkDirectFlow
    simp only [Bool.and_eq_true, hdem, hfw, true_and]
    rw [hacc_eq]
    exact checkAllBucketsBalance_of_trees hacc 202 (by omega)


/-! ## 4. Block-Split Flow Verification & Compact BTree Packing -/

def unpackBTree1 (powW x : ℕ) : BTree ℕ :=
  .node (.leaf (x % powW)) (.leaf (x / powW))

def unpackBTree2 (powW pow2 x : ℕ) : BTree ℕ :=
  .node (unpackBTree1 powW (x % pow2)) (unpackBTree1 powW (x / pow2))

def unpackBTree3 (powW pow2 pow4 x : ℕ) : BTree ℕ :=
  .node (unpackBTree2 powW pow2 (x % pow4)) (unpackBTree2 powW pow2 (x / pow4))

def unpackBTree4 (powW pow2 pow4 pow8 x : ℕ) : BTree ℕ :=
  if x == 0 then zeroBTree 4
  else .node (unpackBTree3 powW pow2 pow4 (x % pow8)) (unpackBTree3 powW pow2 pow4 (x / pow8))

def btreeEqNat : ℕ → BTree ℕ → BTree ℕ → Bool
  | 0, .leaf a, .leaf b => a == b
  | d + 1, .node l1 r1, .node l2 r2 => btreeEqNat d l1 l2 && btreeEqNat d r1 r2
  | _, _, _ => false

def btreeEqOuter : ℕ → BTree (BTree ℕ) → BTree (BTree ℕ) → Bool
  | 0, .leaf a, .leaf b => btreeEqNat 8 a b
  | d + 1, .node l1 r1, .node l2 r2 => btreeEqOuter d l1 l2 && btreeEqOuter d r1 r2
  | _, _, _ => false

private theorem btreeEqNat_eq {d : ℕ} {t1 t2 : BTree ℕ}
    (h : btreeEqNat d t1 t2 = true) : t1 = t2 := by
  induction d generalizing t1 t2 with
  | zero =>
    cases t1 <;> cases t2 <;> try (cases h)
    unfold btreeEqNat at h
    rw [beq_iff_eq] at h
    rw [h]
  | succ d ih =>
    cases t1 <;> cases t2 <;> try (cases h)
    unfold btreeEqNat at h
    simp only [Bool.and_eq_true] at h
    rw [ih h.1, ih h.2]

private theorem btreeEqOuter_eq {d : ℕ} {t1 t2 : BTree (BTree ℕ)}
    (h : btreeEqOuter d t1 t2 = true) : t1 = t2 := by
  induction d generalizing t1 t2 with
  | zero =>
    cases t1 <;> cases t2 <;> try (cases h)
    unfold btreeEqOuter at h
    rw [btreeEqNat_eq h]
  | succ d ih =>
    cases t1 <;> cases t2 <;> try (cases h)
    unfold btreeEqOuter at h
    simp only [Bool.and_eq_true] at h
    rw [ih h.1, ih h.2]

theorem accumMasterFlow_append {gMask : ℕ}
    {rs1 rs2 : List (ℕ × ℕ × ℕ × ℕ × ℕ)} {fs1 fs2 : List (ℕ × List ℕ)}
    {ot0 it0 ot1 it1 ot2 it2 : BTree (BTree ℕ)} {sw0 sw1 sw2 : ℕ}
    (h1 : accumMasterFlow gMask rs1 fs1 ot0 it0 sw0 = some (ot1, it1, sw1))
    (h2 : accumMasterFlow gMask rs2 fs2 ot1 it1 sw1 = some (ot2, it2, sw2)) :
    accumMasterFlow gMask (rs1 ++ rs2) (fs1 ++ fs2) ot0 it0 sw0 = some (ot2, it2, sw2) := by
  induction rs1 generalizing fs1 ot0 it0 sw0 with
  | nil =>
    cases fs1 with
    | nil =>
      unfold accumMasterFlow at h1
      injection h1 with hpair; rcases hpair with ⟨rfl, rfl, rfl⟩
      simpa using h2
    | cons _ _ => cases h1
  | cons r rs ih =>
    cases fs1 with
    | nil => cases h1
    | cons f fs =>
      rcases r with ⟨bU, bV, n, uv, perm⟩
      rcases f with ⟨mask, ws⟩
      simp only [List.cons_append]
      unfold accumMasterFlow at h1 ⊢
      split_ifs at h1 ⊢ with hskip
      · exact ih h1
      · cases hblk : accumBlockFlow gMask n uv mask ws (ot0.get 8 bU) (it0.get 8 bV) sw0 with
        | none => dsimp only at h1; rw [hblk] at h1; cases h1
        | some triple =>
          rcases triple with ⟨ob1, ib1, sw'⟩
          dsimp only at h1 ⊢
          rw [hblk] at h1 ⊢
          exact ih h1

theorem checkFlowWeightsBound_append {M : ℕ} {fs1 fs2 : List (ℕ × List ℕ)}
    (h1 : checkFlowWeightsBound M fs1 = true)
    (h2 : checkFlowWeightsBound M fs2 = true) :
    checkFlowWeightsBound M (fs1 ++ fs2) = true := by
  unfold checkFlowWeightsBound at h1 h2 ⊢
  rw [List.all_append, h1, h2]
  rfl

theorem accumMasterFlow_chain {M : ℕ}
    {rs1 rs2 : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
    {ot0 it0 ot1 it1 ot2 it2 : BTree (BTree ℕ)} {sw0 sw1 sw2 : ℕ}
    (h1 : ∃ f1, accumMasterFlow (guardMask 54 10 M) rs1 f1 ot0 it0 sw0 = some (ot1, it1, sw1) ∧
      checkFlowWeightsBound M f1 = true)
    (h2 : ∃ f2, accumMasterFlow (guardMask 54 10 M) rs2 f2 ot1 it1 sw1 = some (ot2, it2, sw2) ∧
      checkFlowWeightsBound M f2 = true) :
    ∃ f, accumMasterFlow (guardMask 54 10 M) (rs1 ++ rs2) f ot0 it0 sw0 = some (ot2, it2, sw2) ∧
      checkFlowWeightsBound M f = true := by
  rcases h1 with ⟨f1, ha1, hw1⟩
  rcases h2 with ⟨f2, ha2, hw2⟩
  exact ⟨f1 ++ f2, accumMasterFlow_append ha1 ha2, checkFlowWeightsBound_append hw1 hw2⟩

def checkFlowPartPacked (M : ℕ)
    (masterPart : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (flowPacked : List (ℕ × ℕ))
    (ot0 it0 : BTree (BTree ℕ)) (sw0 : ℕ)
    (ot1 it1 : BTree (BTree ℕ)) (sw1 : ℕ) : Bool :=
  let powW := 1 <<< (64 * M)
  let gMask := guardMask 54 10 M
  let gMask64 := guardMask 54 10 (64 * M)
  (sw0 < powW) && (sw0 &&& gMask == 0) &&
  match accumMasterFlowPacked powW gMask gMask64 masterPart flowPacked ot0 it0 sw0 with
  | none => false
  | some (ot', it', sw') =>
    (sw' == sw1) &&
    btreeEqOuter 8 ot' ot1 && btreeEqOuter 8 it' it1

theorem accumMasterFlow_part_of_packed {M : ℕ}
    {masterPart : List (ℕ × ℕ × ℕ × ℕ × ℕ)} {flowPacked : List (ℕ × ℕ)}
    {ot0 it0 ot1 it1 : BTree (BTree ℕ)} {sw0 sw1 : ℕ}
    (h : checkFlowPartPacked M masterPart flowPacked ot0 it0 sw0 ot1 it1 sw1 = true) :
    ∃ flowRaw,
      accumMasterFlow (guardMask 54 10 M) masterPart flowRaw ot0 it0 sw0 = some (ot1, it1, sw1) ∧
      checkFlowWeightsBound M flowRaw = true := by
  unfold checkFlowPartPacked at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hsw0_lt, hsw0_gm⟩, hacc⟩ := h
  have hsw0_lt' : sw0 < 2 ^ (64 * M) := by simpa [Nat.shiftLeft_eq] using hsw0_lt
  cases hres : accumMasterFlowPacked (1 <<< (64 * M)) (guardMask 54 10 M) (guardMask 54 10 (64 * M))
      masterPart flowPacked ot0 it0 sw0 with
  | none => rw [hres] at hacc; cases hacc
  | some triple =>
    rcases triple with ⟨ot', it', sw'⟩
    rw [hres] at hacc
    simp only [Bool.and_eq_true, beq_iff_eq] at hacc
    obtain ⟨⟨hsw_eq, hot_eq⟩, hit_eq⟩ := hacc
    subst hsw_eq
    have hot := btreeEqOuter_eq hot_eq
    have hit := btreeEqOuter_eq hit_eq
    subst hot; subst hit
    obtain ⟨_, _, hacc_eq, hfw⟩ := accumMasterFlowPacked_sound M hsw0_lt' hsw0_gm hres
    exact ⟨unpackFlowList (1 <<< (64 * M)) masterPart flowPacked, hacc_eq, hfw⟩

def checkFlowFinalPacked (M : ℕ) (spT smT : BTree (BTree ℕ))
    (masterPart : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (flowPacked : List (ℕ × ℕ))
    (ot0 it0 : BTree (BTree ℕ)) (sw0 : ℕ) : Bool :=
  let powW := 1 <<< (64 * M)
  let gMask := guardMask 54 10 M
  let gMask64 := guardMask 54 10 (64 * M)
  (sw0 < powW) && (sw0 &&& gMask == 0) &&
  checkOuterDemandsTree gMask powW 8 spT &&
  checkOuterDemandsTree gMask powW 8 smT &&
  match accumMasterFlowPacked powW gMask gMask64 masterPart flowPacked ot0 it0 sw0 with
  | none => false
  | some (outT, inT, _) =>
    checkOuterBalanceTree M true 8 spT smT outT inT

theorem checkDirectFlow_of_prefix_and_final {M : ℕ} {spT smT : BTree (BTree ℕ)}
    {masterPre masterLast : List (ℕ × ℕ × ℕ × ℕ × ℕ)} {flowLast : List (ℕ × ℕ)}
    {ot0 it0 : BTree (BTree ℕ)} {sw0 : ℕ}
    (hpre : ∃ flowPre,
      accumMasterFlow (guardMask 54 10 M) masterPre flowPre zeroBucketTree zeroBucketTree 0 =
        some (ot0, it0, sw0) ∧
      checkFlowWeightsBound M flowPre = true)
    (hlast : checkFlowFinalPacked M spT smT masterLast flowLast ot0 it0 sw0 = true) :
    ∃ flowRaw, checkDirectFlow M spT smT (masterPre ++ masterLast) flowRaw = true := by
  rcases hpre with ⟨flowPre, haccPre, hfwPre⟩
  unfold checkFlowFinalPacked at hlast
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hlast
  obtain ⟨⟨⟨⟨hsw0_lt, hsw0_gm⟩, hsp⟩, hsm⟩, hacc⟩ := hlast
  have hsw0_lt' : sw0 < 2 ^ (64 * M) := by simpa [Nat.shiftLeft_eq] using hsw0_lt
  have hdem : checkAllDemandsBound M spT smT 202 = true :=
    checkAllDemandsBound_of_trees hsp hsm 202
  cases hres : accumMasterFlowPacked (1 <<< (64 * M)) (guardMask 54 10 M) (guardMask 54 10 (64 * M))
      masterLast flowLast ot0 it0 sw0 with
  | none => rw [hres] at hacc; cases hacc
  | some triple =>
    rcases triple with ⟨outT, inT, sw1⟩
    rw [hres] at hacc
    obtain ⟨_, _, haccLast, hfwLast⟩ := accumMasterFlowPacked_sound M hsw0_lt' hsw0_gm hres
    refine ⟨flowPre ++ unpackFlowList (1 <<< (64 * M)) masterLast flowLast, ?_⟩
    unfold checkDirectFlow
    simp only [Bool.and_eq_true, hdem, checkFlowWeightsBound_append hfwPre hfwLast, true_and]
    rw [accumMasterFlow_append haccPre haccLast]
    exact checkAllBucketsBalance_of_trees hacc 202 (by omega)


def checkFlowPart2Packed (M : ℕ)
    (rs1 rs2 : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (fs1 fs2 : List (ℕ × ℕ))
    (ot0 it0 : BTree (BTree ℕ)) (sw0 : ℕ)
    (ot1 it1 : BTree (BTree ℕ)) (sw1 : ℕ) : Bool :=
  let powW := 1 <<< (64 * M)
  let gMask := guardMask 54 10 M
  let gMask64 := guardMask 54 10 (64 * M)
  (sw0 < powW) && (sw0 &&& gMask == 0) &&
  match accumMasterFlowPacked powW gMask gMask64 rs1 fs1 ot0 it0 sw0 with
  | none => false
  | some (otM, itM, swM) =>
    match accumMasterFlowPacked powW gMask gMask64 rs2 fs2 otM itM swM with
    | none => false
    | some (ot', it', sw') =>
      (sw' == sw1) &&
      btreeEqOuter 8 ot' ot1 && btreeEqOuter 8 it' it1

theorem accumMasterFlow_part2_of_packed {M : ℕ}
    {rs1 rs2 : List (ℕ × ℕ × ℕ × ℕ × ℕ)} {fs1 fs2 : List (ℕ × ℕ)}
    {ot0 it0 ot1 it1 : BTree (BTree ℕ)} {sw0 sw1 : ℕ}
    (h : checkFlowPart2Packed M rs1 rs2 fs1 fs2 ot0 it0 sw0 ot1 it1 sw1 = true) :
    ∃ flowRaw,
      accumMasterFlow (guardMask 54 10 M) (rs1 ++ rs2) flowRaw ot0 it0 sw0 = some (ot1, it1, sw1) ∧
      checkFlowWeightsBound M flowRaw = true := by
  unfold checkFlowPart2Packed at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hsw0_lt, hsw0_gm⟩, hacc⟩ := h
  have hsw0_lt' : sw0 < 2 ^ (64 * M) := by simpa [Nat.shiftLeft_eq] using hsw0_lt
  cases hres1 : accumMasterFlowPacked (1 <<< (64 * M)) (guardMask 54 10 M) (guardMask 54 10 (64 * M))
      rs1 fs1 ot0 it0 sw0 with
  | none => rw [hres1] at hacc; cases hacc
  | some t1 =>
    rcases t1 with ⟨otM, itM, swM⟩
    rw [hres1] at hacc; dsimp only at hacc
    cases hres2 : accumMasterFlowPacked (1 <<< (64 * M)) (guardMask 54 10 M) (guardMask 54 10 (64 * M))
        rs2 fs2 otM itM swM with
    | none => rw [hres2] at hacc; cases hacc
    | some t2 =>
      rcases t2 with ⟨ot', it', sw'⟩
      rw [hres2] at hacc
      simp only [Bool.and_eq_true, beq_iff_eq] at hacc
      obtain ⟨⟨hsw_eq, hot_eq⟩, hit_eq⟩ := hacc
      subst hsw_eq
      have hot := btreeEqOuter_eq hot_eq
      have hit := btreeEqOuter_eq hit_eq
      subst hot; subst hit
      obtain ⟨hM_lt, hM_gm, hacc1, hfw1⟩ := accumMasterFlowPacked_sound M hsw0_lt' hsw0_gm hres1
      obtain ⟨_, _, hacc2, hfw2⟩ := accumMasterFlowPacked_sound M hM_lt hM_gm hres2
      exact ⟨unpackFlowList (1 <<< (64 * M)) rs1 fs1 ++ unpackFlowList (1 <<< (64 * M)) rs2 fs2,
        accumMasterFlow_append hacc1 hacc2, checkFlowWeightsBound_append hfw1 hfw2⟩

def checkFlowFinal2Packed (M : ℕ) (spT smT : BTree (BTree ℕ))
    (rs1 rs2 : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (fs1 fs2 : List (ℕ × ℕ))
    (ot0 it0 : BTree (BTree ℕ)) (sw0 : ℕ) : Bool :=
  let powW := 1 <<< (64 * M)
  let gMask := guardMask 54 10 M
  let gMask64 := guardMask 54 10 (64 * M)
  (sw0 < powW) && (sw0 &&& gMask == 0) &&
  checkOuterDemandsTree gMask powW 8 spT &&
  checkOuterDemandsTree gMask powW 8 smT &&
  match accumMasterFlowPacked powW gMask gMask64 rs1 fs1 ot0 it0 sw0 with
  | none => false
  | some (otM, itM, swM) =>
    match accumMasterFlowPacked powW gMask gMask64 rs2 fs2 otM itM swM with
    | none => false
    | some (outT, inT, _) =>
      checkOuterBalanceTree M true 8 spT smT outT inT

theorem checkDirectFlow_of_prefix_and_final2 {M : ℕ} {spT smT : BTree (BTree ℕ)}
    {masterPre rs1 rs2 : List (ℕ × ℕ × ℕ × ℕ × ℕ)} {fs1 fs2 : List (ℕ × ℕ)}
    {ot0 it0 : BTree (BTree ℕ)} {sw0 : ℕ}
    (hpre : ∃ flowPre,
      accumMasterFlow (guardMask 54 10 M) masterPre flowPre zeroBucketTree zeroBucketTree 0 =
        some (ot0, it0, sw0) ∧
      checkFlowWeightsBound M flowPre = true)
    (hlast : checkFlowFinal2Packed M spT smT rs1 rs2 fs1 fs2 ot0 it0 sw0 = true) :
    ∃ flowRaw, checkDirectFlow M spT smT (masterPre ++ (rs1 ++ rs2)) flowRaw = true := by
  rcases hpre with ⟨flowPre, haccPre, hfwPre⟩
  unfold checkFlowFinal2Packed at hlast
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hlast
  obtain ⟨⟨⟨⟨hsw0_lt, hsw0_gm⟩, hsp⟩, hsm⟩, hacc⟩ := hlast
  have hsw0_lt' : sw0 < 2 ^ (64 * M) := by simpa [Nat.shiftLeft_eq] using hsw0_lt
  have hdem : checkAllDemandsBound M spT smT 202 = true :=
    checkAllDemandsBound_of_trees hsp hsm 202
  cases hres1 : accumMasterFlowPacked (1 <<< (64 * M)) (guardMask 54 10 M) (guardMask 54 10 (64 * M))
      rs1 fs1 ot0 it0 sw0 with
  | none => rw [hres1] at hacc; cases hacc
  | some t1 =>
    rcases t1 with ⟨otM, itM, swM⟩
    rw [hres1] at hacc; dsimp only at hacc
    cases hres2 : accumMasterFlowPacked (1 <<< (64 * M)) (guardMask 54 10 M) (guardMask 54 10 (64 * M))
        rs2 fs2 otM itM swM with
    | none => rw [hres2] at hacc; cases hacc
    | some t2 =>
      rcases t2 with ⟨outT, inT, sw1⟩
      rw [hres2] at hacc
      obtain ⟨hM_lt, hM_gm, hacc1, hfw1⟩ := accumMasterFlowPacked_sound M hsw0_lt' hsw0_gm hres1
      obtain ⟨_, _, hacc2, hfw2⟩ := accumMasterFlowPacked_sound M hM_lt hM_gm hres2
      have haccLast := accumMasterFlow_append hacc1 hacc2
      have hfwLast := checkFlowWeightsBound_append hfw1 hfw2
      refine ⟨flowPre ++ (unpackFlowList (1 <<< (64 * M)) rs1 fs1 ++ unpackFlowList (1 <<< (64 * M)) rs2 fs2), ?_⟩
      unfold checkDirectFlow
      simp only [Bool.and_eq_true, hdem, checkFlowWeightsBound_append hfwPre hfwLast, true_and]
      rw [accumMasterFlow_append haccPre haccLast]
      exact checkAllBucketsBalance_of_trees hacc 202 (by omega)

end SquareSite.Upper.Tile4x5PackedFlow
