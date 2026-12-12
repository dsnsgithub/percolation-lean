import SquareSite.Upper.Tile4x5Engine

/-!
# GMP-Bucket Flow Verifier (`Tile4x5Flow.lean`)

Verifies multi-mode flow conservation over `M ≤ NB * S` vertices (e.g., `NB = 202` buckets of
`S = 256` vertices for `M = 51,623` orbits in `4×5`) using a depth-`d` `BTree` over buckets
(`d = 8`, only `256` leaves) and pure GMP `Nat` balanced sums inside each `(sb, db)` block.

For each block `(sb, db, es)`:
- Every edge `(slo, dlo, w) ∈ es` represents flow `w` (packing `H` modes of `W+G` bits each)
  from vertex `S * sb + slo` to vertex `S * db + dlo`.
- `outSum` and `inSum` accumulate all edges in the block directly into `S * H`-lane GMP `Nat`s.
- Only ONE `BTree.addAt d` per block is performed on `lhsTree` and `rhsTree`.
- `BTree.checkEq d lhsTree rhsTree` certifies exact conservation across all `NB * S * H` lanes!
-/

namespace SquareSite.Upper.Tile4x5Flow

open SquareSite.Upper.TileCertEngine

/-- Balanced sum of a list of natural numbers (O(log n) recursion depth). -/
def balSumList (xs : List Nat) : Nat :=
  let rec go (fuel : Nat) (l : List Nat) : Nat :=
    match fuel, l with
    | _, [] => 0
    | _, [x] => x
    | 0, l => l.foldl (· + ·) 0
    | fuel + 1, l =>
      let mid := l.length / 2
      go fuel (l.take mid) + go fuel (l.drop mid)
  go 24 xs

theorem balSumList_eq_sum (xs : List Nat) : balSumList xs = xs.sum := by
  unfold balSumList
  suffices h : ∀ (fuel : Nat) (l : List Nat), balSumList.go fuel l = l.sum from h 24 xs
  intro fuel
  induction fuel with
  | zero =>
    intro l
    cases l with
    | nil => rfl
    | cons a tl =>
      cases tl with
      | nil => simp [balSumList.go]
      | cons b tl' =>
        simp only [balSumList.go]
        have hfold : ∀ (ys : List Nat) (acc : Nat), ys.foldl (· + ·) acc = acc + ys.sum := by
          intro ys
          induction ys with
          | nil => intro acc; simp
          | cons y ys' ih => intro acc; simp [ih, Nat.add_assoc]
        simpa using hfold (a :: b :: tl') 0
  | succ f ih =>
    intro l
    cases l with
    | nil => rfl
    | cons a tl =>
      cases tl with
      | nil => simp [balSumList.go]
      | cons b tl' =>
        simp only [balSumList.go]
        rw [ih, ih, ← List.sum_append, List.take_append_drop]

/-- Bound for a shifted `H`-lane word `w <<< (H * B * lo) < 2 ^ (B * (S * H))`. -/
theorem shift_lt_buckLim {B H S lo w : Nat}
    (hlo : lo < S) (hw_lt : w < 2 ^ (H * B)) :
    w <<< (H * B * lo) < 2 ^ (B * (S * H)) := by
  rw [Nat.shiftLeft_eq]
  have h1 : w * 2 ^ (H * B * lo) < 2 ^ (H * B) * 2 ^ (H * B * lo) :=
    Nat.mul_lt_mul_of_pos_right hw_lt (Nat.two_pow_pos _)
  have h2 : H * B + H * B * lo ≤ B * (S * H) := by
    have hlo1 : lo + 1 ≤ S := hlo
    calc H * B + H * B * lo = H * B * (lo + 1) := by ring
      _ ≤ H * B * S := Nat.mul_le_mul_left _ hlo1
      _ = B * (S * H) := by ring
  calc w * 2 ^ (H * B * lo) < 2 ^ (H * B) * 2 ^ (H * B * lo) := h1
    _ = 2 ^ (H * B + H * B * lo) := by rw [← pow_add]
    _ ≤ 2 ^ (B * (S * H)) := Nat.pow_le_pow_right (by norm_num) h2

/-- Guard-mask soundness for a shifted `H`-lane word `w <<< (H * (W + G) * lo)`:
if `w &&& guardMask W G H == 0` and `lo < S`, then `(w <<< (H * (W + G) * lo)) &&& guardMask W G (S * H) == 0`. -/
theorem shift_guardMask_zero {W G H S lo w : Nat}
    (hpos : 0 < W + G) (hlo : lo < S)
    (hw : w &&& guardMask W G H = 0)
    (hw_lt : w < 1 <<< (H * (W + G))) :
    (w <<< (H * (W + G) * lo)) &&& guardMask W G (S * H) = 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_shiftLeft, testBit_guardMask hpos]
  by_cases hk : H * (W + G) * lo ≤ k
  · simp only [hk, decide_true, Bool.true_and]
    set j := k - H * (W + G) * lo
    by_cases hj : j < H * (W + G)
    · have hw_bit : (w &&& guardMask W G H).testBit j = false := by rw [hw]; exact Nat.zero_testBit j
      rw [Nat.testBit_and, testBit_guardMask hpos] at hw_bit
      have hdiv : k / (W + G) = H * lo + j / (W + G) := by
        have h1 : k = (W + G) * (H * lo) + j := by
          have : H * (W + G) * lo = (W + G) * (H * lo) := by ring
          omega
        rw [h1, Nat.mul_add_div hpos]
      have hmod : k % (W + G) = j % (W + G) := by
        have h1 : k = (W + G) * (H * lo) + j := by
          have : H * (W + G) * lo = (W + G) * (H * lo) := by ring
          omega
        rw [h1, Nat.mul_add_mod]
      have hj_div : j / (W + G) < H := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hj)
      have hk_div : k / (W + G) < S * H := by
        rw [hdiv]
        have : H * lo + H ≤ H * S := by
          have : lo + 1 ≤ S := hlo
          calc H * lo + H = H * (lo + 1) := by ring
            _ ≤ H * S := Nat.mul_le_mul_left H this
        have : H * S = S * H := Nat.mul_comm H S
        omega
      simp only [hj_div, hk_div, hmod, decide_true, Bool.true_and] at hw_bit ⊢
      exact hw_bit
    · have hwf : w.testBit j = false := by
        apply Nat.testBit_lt_two_pow
        have h1 : 1 <<< (H * (W + G)) = 2 ^ (H * (W + G)) := by simp [Nat.shiftLeft_eq]
        rw [h1] at hw_lt
        exact lt_of_lt_of_le hw_lt (Nat.pow_le_pow_right (by norm_num) (by omega))
      simp [hwf]
  · simp [hk]

/-- Lane extraction of a shifted `H`-lane word `w <<< (H * B * lo)`. -/
theorem lane_shift_vertex {B H lo lo' m w : Nat}
    (_hB : 0 < B) (hm : m < H) (hw_lt : w < 1 <<< (H * B)) :
    lane B (H * lo' + m) (w <<< (H * B * lo)) =
    if lo = lo' then lane B m w else 0 := by
  unfold lane
  have h1 : 1 <<< B = 2 ^ B := by simp [Nat.shiftLeft_eq]
  have h2 : 1 <<< (H * B) = 2 ^ (H * B) := by simp [Nat.shiftLeft_eq]
  rw [h2] at hw_lt
  split_ifs with hEq
  · subst hEq
    have hshift : B * (H * lo + m) = H * B * lo + B * m := by ring
    rw [hshift, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, pow_add,
        Nat.mul_comm w (2 ^ (H * B * lo)),
        Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _), ← Nat.shiftRight_eq_div_pow]
  · rw [h1]
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.zero_testBit, Nat.testBit_mod_two_pow]
    by_cases hk : k < B
    · simp only [hk, decide_true, Bool.true_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
      by_cases hle : H * B * lo ≤ B * (H * lo' + m) + k
      · simp only [hle, decide_true, Bool.true_and]
        have hge : H * B ≤ B * (H * lo' + m) + k - H * B * lo := by
          have hmul1 : B * (H * lo' + m) = H * B * lo' + B * m := by ring
          by_cases hlt : lo' < lo
          · have : lo' + 1 ≤ lo := hlt
            have hle1 : H * B * (lo' + 1) ≤ H * B * lo := Nat.mul_le_mul_left _ this
            have hexp1 : H * B * (lo' + 1) = H * B * lo' + H * B := by ring
            have hmk : B * m + k < H * B := by
              calc B * m + k < B * m + B := Nat.add_lt_add_left hk _
                _ = B * (m + 1) := by ring
                _ ≤ B * H := Nat.mul_le_mul_left B hm
                _ = H * B := Nat.mul_comm B H
            omega
          · have hgt : lo + 1 ≤ lo' := by omega
            have hle2 : H * B * (lo + 1) ≤ H * B * lo' := Nat.mul_le_mul_left _ hgt
            have hexp2 : H * B * (lo + 1) = H * B * lo + H * B := by ring
            omega
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hw_lt (Nat.pow_le_pow_right (by norm_num) hge))
      · simp [hle]
    · simp [hk]

theorem addNodeList_wellFormed {d : Nat} {t : BTree Nat} (ht : t.WellFormed d)
    (idx : Nat) (xs : List Nat) : (addNodeList d t idx xs).WellFormed d := by
  induction xs generalizing t idx with
  | nil => exact ht
  | cons x xs ih => exact ih (BTree.wellFormed_addAt ht idx x) (idx + 1)

/-- Add all block outgoing sums into `outTree` (depth `d`). -/
def addBlocksOut (d H B : Nat) (t : BTree Nat) : List (Nat × Nat × List (Nat × Nat × Nat)) → BTree Nat
  | [] => t
  | (sb, _, es) :: rest =>
    let outSum := balSumList (es.map fun e ↦ e.2.2 <<< (H * B * e.1))
    addBlocksOut d H B (BTree.addAt d t sb outSum) rest

/-- Add all block incoming sums into `inTree` (depth `d`). -/
def addBlocksIn (d H B : Nat) (t : BTree Nat) : List (Nat × Nat × List (Nat × Nat × Nat)) → BTree Nat
  | [] => t
  | (_, db, es) :: rest =>
    let inSum := balSumList (es.map fun e ↦ e.2.2 <<< (H * B * e.2.1))
    addBlocksIn d H B (BTree.addAt d t db inSum) rest

theorem addBlocksOut_wellFormed {d H B : Nat} {t : BTree Nat} (ht : t.WellFormed d)
    (blocks : List (Nat × Nat × List (Nat × Nat × Nat))) :
    (addBlocksOut d H B t blocks).WellFormed d := by
  induction blocks generalizing t with
  | nil => exact ht
  | cons blk rest ih =>
    rcases blk with ⟨sb, db, es⟩
    exact ih (BTree.wellFormed_addAt ht sb _)

theorem addBlocksIn_wellFormed {d H B : Nat} {t : BTree Nat} (ht : t.WellFormed d)
    (blocks : List (Nat × Nat × List (Nat × Nat × Nat))) :
    (addBlocksIn d H B t blocks).WellFormed d := by
  induction blocks generalizing t with
  | nil => exact ht
  | cons blk rest ih =>
    rcases blk with ⟨sb, db, es⟩
    exact ih (BTree.wellFormed_addAt ht db _)

theorem addBlocksOut_get {d H B : Nat} {t : BTree Nat} (ht : t.WellFormed d)
    (blocks : List (Nat × Nat × List (Nat × Nat × Nat)))
    (hb : ∀ blk ∈ blocks, blk.1 < 2 ^ d)
    (b : Nat) (hb_lt : b < 2 ^ d) :
    BTree.get d (addBlocksOut d H B t blocks) b =
    BTree.get d t b +
      ((blocks.filter fun blk ↦ blk.1 == b).map fun blk ↦
        (blk.2.2.map fun e ↦ e.2.2 <<< (H * B * e.1)).sum).sum := by
  induction blocks generalizing t with
  | nil => simp [addBlocksOut]
  | cons blk rest ih =>
    rcases blk with ⟨sb, db, es⟩
    simp only [addBlocksOut, List.filter_cons]
    have hsb : sb < 2 ^ d := hb (sb, db, es) (List.mem_cons_self ..)
    have hrest : ∀ blk' ∈ rest, blk'.1 < 2 ^ d := fun blk' h ↦ hb blk' (List.mem_cons_of_mem _ h)
    rw [ih (BTree.wellFormed_addAt ht sb _) hrest, BTree.get_addAt ht sb b _,
        Nat.mod_eq_of_lt hb_lt, Nat.mod_eq_of_lt hsb, balSumList_eq_sum]
    by_cases hEq : sb = b
    · subst hEq; simp [Nat.add_assoc]
    · have hne1 : b ≠ sb := Ne.symm hEq
      have hne2 : (sb == b) = false := beq_false_of_ne hEq
      simp [hne1, hne2]

theorem addBlocksIn_get {d H B : Nat} {t : BTree Nat} (ht : t.WellFormed d)
    (blocks : List (Nat × Nat × List (Nat × Nat × Nat)))
    (hb : ∀ blk ∈ blocks, blk.2.1 < 2 ^ d)
    (b : Nat) (hb_lt : b < 2 ^ d) :
    BTree.get d (addBlocksIn d H B t blocks) b =
    BTree.get d t b +
      ((blocks.filter fun blk ↦ blk.2.1 == b).map fun blk ↦
        (blk.2.2.map fun e ↦ e.2.2 <<< (H * B * e.2.1)).sum).sum := by
  induction blocks generalizing t with
  | nil => simp [addBlocksIn]
  | cons blk rest ih =>
    rcases blk with ⟨sb, db, es⟩
    simp only [addBlocksIn, List.filter_cons]
    have hdb : db < 2 ^ d := hb (sb, db, es) (List.mem_cons_self ..)
    have hrest : ∀ blk' ∈ rest, blk'.2.1 < 2 ^ d := fun blk' h ↦ hb blk' (List.mem_cons_of_mem _ h)
    rw [ih (BTree.wellFormed_addAt ht db _) hrest, BTree.get_addAt ht db b _,
        Nat.mod_eq_of_lt hb_lt, Nat.mod_eq_of_lt hdb, balSumList_eq_sum]
    by_cases hEq : db = b
    · subst hEq; simp [Nat.add_assoc]
    · have hne1 : b ≠ db := Ne.symm hEq
      have hne2 : (db == b) = false := beq_false_of_ne hEq
      simp [hne1, hne2]

/-- Flatten a list of `(sb, db, es)` blocks into a flat list of global edges `(S*sb+slo, S*db+dlo, w)`. -/
def flattenBlocks (S : Nat) (blocks : List (Nat × Nat × List (Nat × Nat × Nat))) :
    List (Nat × Nat × Nat) :=
  blocks.flatMap fun blk ↦ blk.2.2.map fun e ↦ (S * blk.1 + e.1, S * blk.2.1 + e.2.1, e.2.2)

/-- Complete GMP-bucket flow balance checker!
Verifies exact flow conservation across `NB` buckets × `S` vertices × `H` modes in one shot. -/
def checkBucketFlow (d NB S W G H : Nat) (dPlusB dMinusB : List Nat)
    (blocks : List (Nat × Nat × List (Nat × Nat × Nat))) : Bool :=
  let B := W + G
  let gEdge := guardMask W G H
  let gBuck := guardMask W G (S * H)
  let edgeLim := 1 <<< (H * B)
  let buckLim := 1 <<< (B * (S * H))
  let totalEdges := balSumList (blocks.map fun blk ↦ blk.2.2.length)
  (0 < W) && (0 < G) && (0 < H) && (0 < S) &&
  (NB ≤ 1 <<< d) && (dPlusB.length == NB) && (dMinusB.length == NB) &&
  (totalEdges + 1 < 1 <<< G) &&
  (dPlusB.all fun x ↦ x < buckLim && (x &&& gBuck == 0)) &&
  (dMinusB.all fun x ↦ x < buckLim && (x &&& gBuck == 0)) &&
  (blocks.all fun blk ↦
    blk.1 < NB && blk.2.1 < NB &&
    blk.2.2.all fun e ↦ e.1 < S && e.2.1 < S && e.2.2 < edgeLim && (e.2.2 &&& gEdge == 0)) &&
  (let t0 := BTree.mkConst d 0
   let lhs := addBlocksIn d H B (addNodeList d t0 0 dPlusB) blocks
   let rhs := addBlocksOut d H B (addNodeList d t0 0 dMinusB) blocks
   BTree.checkEq d lhs rhs)

private theorem finIdx_lt {NB S : Nat} (b : Nat) (hb : b < NB) (lo : Nat) (hlo : lo < S) :
    S * b + lo < NB * S := by
  calc S * b + lo < S * b + S := Nat.add_lt_add_left hlo _
    _ = S * (b + 1) := by ring
    _ ≤ S * NB := Nat.mul_le_mul_left S hb
    _ = NB * S := Nat.mul_comm S NB

/-- **Soundness of GMP-Bucket Flow Balance**:
If `checkBucketFlow` returns `true` and `f : Fin (NB * S) → ℝ` is monotone on every edge
`(S * sb + slo, S * db + dlo)` in `blocks`, then for every mode `m < H`:
`∑ v : Fin (NB * S), f v * (dPlus_m(v) - dMinus_m(v)) ≤ 0`! -/
theorem sum_nonpos_of_checkBucketFlow {d NB S W G H : Nat}
    {dPlusB dMinusB : List Nat}
    {blocks : List (Nat × Nat × List (Nat × Nat × Nat))}
    (hok : checkBucketFlow d NB S W G H dPlusB dMinusB blocks = true)
    (f : Fin (NB * S) → ℝ)
    (hf_edge : ∀ blk ∈ blocks, ∀ e ∈ blk.2.2,
      (hu : S * blk.1 + e.1 < NB * S) → (hv : S * blk.2.1 + e.2.1 < NB * S) →
      f ⟨S * blk.1 + e.1, hu⟩ ≤ f ⟨S * blk.2.1 + e.2.1, hv⟩)
    (m : Nat) (hm : m < H) :
    ∑ b : Fin NB, ∑ lo : Fin S,
      f ⟨S * b.val + lo.val, by
        have hb := b.isLt; have hlo := lo.isLt
        calc S * b.val + lo.val < S * b.val + S := Nat.add_lt_add_left hlo _
          _ = S * (b.val + 1) := by ring
          _ ≤ S * NB := Nat.mul_le_mul_left S hb
          _ = NB * S := Nat.mul_comm S NB⟩ *
      ((lane (W + G) (H * lo.val + m) (dPlusB.getD b.val 0) : ℝ) -
       (lane (W + G) (H * lo.val + m) (dMinusB.getD b.val 0) : ℝ)) ≤ 0 := by
  unfold checkBucketFlow at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    Nat.shiftLeft_eq, one_mul] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hW, hG⟩, hH⟩, hS⟩, hNB⟩, hdP_len⟩, hdM_len⟩, htot⟩, hgP⟩, hgM⟩, hblks⟩, hcheckEq⟩ := hok
  have hWG : 0 < W + G := by omega
  have hNB_lt : ∀ blk ∈ blocks, blk.1 < 2 ^ d ∧ blk.2.1 < 2 ^ d := fun blk hblk ↦ by
    have := (hblks blk hblk).1
    exact ⟨lt_of_lt_of_le this.1 hNB, lt_of_lt_of_le this.2 hNB⟩
  -- Helper: lane distributes over list sums of guarded words!
  have hlane_sum : ∀ (xs : List Nat),
      (∀ x ∈ xs, x < 2 ^ ((W + G) * (S * H)) ∧ x &&& guardMask W G (S * H) = 0) →
      xs.length < 2 ^ G →
      ∀ j < S * H, lane (W + G) j xs.sum = (xs.map (lane (W + G) j)).sum := by
    intro xs hxs hlen j hj
    have hfold : xs.foldl (· + ·) 0 = xs.sum := by
      have : ∀ (l : List Nat) (a : Nat), l.foldl (· + ·) a = a + l.sum := by
        intro l; induction l with
        | nil => intro a; simp
        | cons y ys ih => intro a; simp [ih, Nat.add_assoc]
      simpa using this xs 0
    rw [← hfold]
    exact (lane_foldl_add (W := W) (G := G) (L := S * H) xs hlen hxs).2 j hj
  -- Step 1: For every bucket b < NB and lo < S, extract exact lane balance!
  have hbal : ∀ (b : Fin NB) (lo : Fin S),
      (lane (W + G) (H * lo.val + m) (dPlusB.getD b.val 0) : ℝ) -
      (lane (W + G) (H * lo.val + m) (dMinusB.getD b.val 0) : ℝ) =
      (((blocks.filter fun blk ↦ blk.1 == b.val).flatMap fun blk ↦
          (blk.2.2.filter fun e ↦ e.1 == lo.val).map fun e ↦ (lane (W + G) m e.2.2 : ℝ)).sum) -
      (((blocks.filter fun blk ↦ blk.2.1 == b.val).flatMap fun blk ↦
          (blk.2.2.filter fun e ↦ e.2.1 == lo.val).map fun e ↦ (lane (W + G) m e.2.2 : ℝ)).sum) := by
    intro b lo
    have hb_lt : b.val < 2 ^ d := lt_of_lt_of_le b.isLt hNB
    have hwf0 := BTree.wellFormed_mkConst d 0
    have hwfP := addNodeList_wellFormed (d := d) hwf0 0 dPlusB
    have hwfM := addNodeList_wellFormed (d := d) hwf0 0 dMinusB
    have hEq_b := BTree.get_eq_of_checkEq hcheckEq b.val
    rw [addBlocksIn_get hwfP blocks (fun blk h ↦ (hNB_lt blk h).2) b.val hb_lt,
        addBlocksOut_get hwfM blocks (fun blk h ↦ (hNB_lt blk h).1) b.val hb_lt,
        addNodeList_get hwf0 0 dPlusB (by omega) b.val hb_lt,
        addNodeList_get hwf0 0 dMinusB (by omega) b.val hb_lt,
        BTree.get_mkConst d 0 b.val] at hEq_b
    simp only [Nat.zero_add, Nat.sub_zero] at hEq_b
    have hidx_lt : H * lo.val + m < S * H := by
      calc H * lo.val + m < H * lo.val + H := Nat.add_lt_add_left hm _
        _ = H * (lo.val + 1) := by ring
        _ ≤ H * S := Nat.mul_le_mul_left H lo.isLt
        _ = S * H := Nat.mul_comm H S
    -- Flatten nested list sums into single list sums so hlane_sum applies cleanly!
    set inWords : List Nat := (blocks.filter fun blk ↦ blk.2.1 == b.val).flatMap fun blk ↦
      blk.2.2.map fun e ↦ e.2.2 <<< (H * (W + G) * e.2.1)
    set outWords : List Nat := (blocks.filter fun blk ↦ blk.1 == b.val).flatMap fun blk ↦
      blk.2.2.map fun e ↦ e.2.2 <<< (H * (W + G) * e.1)
    have hflat_sum : ∀ {α : Type} (l : List α) (g : α → List Nat),
        (l.map fun a ↦ (g a).sum).sum = (l.flatMap g).sum := by
      intro α l g; induction l with
      | nil => simp
      | cons a as ih => simp [ih]
    have hEq_flat : (dPlusB.getD b.val 0 :: inWords).sum = (dMinusB.getD b.val 0 :: outWords).sum := by
      simp only [List.sum_cons, inWords, outWords]
      rw [← hflat_sum, ← hflat_sum]
      have hbP : b.val < dPlusB.length := by omega
      have hbM : b.val < dMinusB.length := by omega
      have hgetP : dPlusB.getD b.val 0 = dPlusB[b.val] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbP]; rfl
      have hgetM : dMinusB.getD b.val 0 = dMinusB[b.val] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbM]; rfl
      rw [hgetP, hgetM]
      simpa [Nat.sub_zero, hbP, hbM] using hEq_b
    have hP_ok : dPlusB.getD b.val 0 < 2 ^ ((W + G) * (S * H)) ∧
        dPlusB.getD b.val 0 &&& guardMask W G (S * H) = 0 := by
      have hb' : b.val < dPlusB.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb']
      exact hgP _ (List.getElem_mem hb')
    have hM_ok : dMinusB.getD b.val 0 < 2 ^ ((W + G) * (S * H)) ∧
        dMinusB.getD b.val 0 &&& guardMask W G (S * H) = 0 := by
      have hb' : b.val < dMinusB.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb']
      exact hgM _ (List.getElem_mem hb')
    have hin_ok : ∀ x ∈ inWords, x < 2 ^ ((W + G) * (S * H)) ∧ x &&& guardMask W G (S * H) = 0 := by
      intro x hx
      simp only [inWords, List.mem_flatMap, List.mem_filter, List.mem_map] at hx
      rcases hx with ⟨blk, ⟨hblk, _⟩, e, he, rfl⟩
      have he_ok := (hblks blk hblk).2 e he
      exact ⟨shift_lt_buckLim he_ok.1.1.2 he_ok.1.2,
        shift_guardMask_zero hWG he_ok.1.1.2 he_ok.2 (by simpa [Nat.shiftLeft_eq] using he_ok.1.2)⟩
    have hout_ok : ∀ x ∈ outWords, x < 2 ^ ((W + G) * (S * H)) ∧ x &&& guardMask W G (S * H) = 0 := by
      intro x hx
      simp only [outWords, List.mem_flatMap, List.mem_filter, List.mem_map] at hx
      rcases hx with ⟨blk, ⟨hblk, _⟩, e, he, rfl⟩
      have he_ok := (hblks blk hblk).2 e he
      exact ⟨shift_lt_buckLim he_ok.1.1.1 he_ok.1.2,
        shift_guardMask_zero hWG he_ok.1.1.1 he_ok.2 (by simpa [Nat.shiftLeft_eq] using he_ok.1.2)⟩
    have hlen_le_tot : ∀ (blks : List (Nat × Nat × List (Nat × Nat × Nat)))
        (p : (Nat × Nat × List (Nat × Nat × Nat)) → Bool),
        ((blks.filter p).flatMap fun blk ↦ blk.2.2.map fun e ↦ e.2.2).length ≤
        (blks.map fun blk ↦ blk.2.2.length).sum := by
      intro blks p
      induction blks with
      | nil => simp
      | cons blk rest ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        split_ifs
        · simp only [List.flatMap_cons, List.length_append, List.length_map]; omega
        · omega
    have hin_len : (dPlusB.getD b.val 0 :: inWords).length < 2 ^ G := by
      have h1 : inWords.length ≤ (blocks.map fun blk ↦ blk.2.2.length).sum := by
        have hlen_eq : inWords.length = ((blocks.filter fun blk ↦ blk.2.1 == b.val).flatMap fun blk ↦
            blk.2.2.map fun e ↦ e.2.2).length := by
          simp [inWords, List.length_flatMap]
        rw [hlen_eq]
        exact hlen_le_tot blocks (fun blk ↦ blk.2.1 == b.val)
      rw [balSumList_eq_sum] at htot
      simp only [List.length_cons]; omega
    have hout_len : (dMinusB.getD b.val 0 :: outWords).length < 2 ^ G := by
      have h1 : outWords.length ≤ (blocks.map fun blk ↦ blk.2.2.length).sum := by
        have hlen_eq : outWords.length = ((blocks.filter fun blk ↦ blk.1 == b.val).flatMap fun blk ↦
            blk.2.2.map fun e ↦ e.2.2).length := by
          simp [outWords, List.length_flatMap]
        rw [hlen_eq]
        exact hlen_le_tot blocks (fun blk ↦ blk.1 == b.val)
      rw [balSumList_eq_sum] at htot
      simp only [List.length_cons]; omega
    have hlane_eq := congrArg (lane (W + G) (H * lo.val + m)) hEq_flat
    rw [hlane_sum _ (fun x hx ↦ by rcases List.mem_cons.mp hx with rfl | hx'; exacts [hP_ok, hin_ok x hx']) hin_len _ hidx_lt,
        hlane_sum _ (fun x hx ↦ by rcases List.mem_cons.mp hx with rfl | hx'; exacts [hM_ok, hout_ok x hx']) hout_len _ hidx_lt] at hlane_eq
    simp only [List.map_cons, List.sum_cons] at hlane_eq
    have hfilt_in : ∀ (es : List (Nat × Nat × Nat)),
        (∀ e ∈ es, e.2.2 < 1 <<< (H * (W + G))) →
        (es.map fun e ↦ lane (W + G) (H * lo.val + m) (e.2.2 <<< (H * (W + G) * e.2.1))).sum =
        ((es.filter fun e ↦ e.2.1 == lo.val).map fun e ↦ lane (W + G) m e.2.2).sum := by
      intro es hes
      induction es with
      | nil => simp
      | cons e es' ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        have he_lt := hes e (List.mem_cons_self ..)
        rw [lane_shift_vertex hWG hm he_lt, ih (fun e' h ↦ hes e' (List.mem_cons_of_mem _ h))]
        by_cases hEq : e.2.1 = lo.val <;> simp [hEq]
    have hfilt_out : ∀ (es : List (Nat × Nat × Nat)),
        (∀ e ∈ es, e.2.2 < 1 <<< (H * (W + G))) →
        (es.map fun e ↦ lane (W + G) (H * lo.val + m) (e.2.2 <<< (H * (W + G) * e.1))).sum =
        ((es.filter fun e ↦ e.1 == lo.val).map fun e ↦ lane (W + G) m e.2.2).sum := by
      intro es hes
      induction es with
      | nil => simp
      | cons e es' ih =>
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        have he_lt := hes e (List.mem_cons_self ..)
        rw [lane_shift_vertex hWG hm he_lt, ih (fun e' h ↦ hes e' (List.mem_cons_of_mem _ h))]
        by_cases hEq : e.1 = lo.val <;> simp [hEq]
    have hmap_in : (inWords.map (lane (W + G) (H * lo.val + m))).sum =
        ((blocks.filter fun blk ↦ blk.2.1 == b.val).flatMap fun blk ↦
          (blk.2.2.filter fun e ↦ e.2.1 == lo.val).map fun e ↦ lane (W + G) m e.2.2).sum := by
      simp only [inWords, List.map_flatMap]
      rw [← hflat_sum, ← hflat_sum]
      congr 1
      apply List.map_congr_left
      intro blk hblk
      have hblk_mem : blk ∈ blocks := (List.mem_filter.mp hblk).1
      rw [List.map_map]
      exact hfilt_in blk.2.2 (fun e he ↦ by simpa [Nat.shiftLeft_eq] using (hblks blk hblk_mem).2 e he |>.1.2)
    have hmap_out : (outWords.map (lane (W + G) (H * lo.val + m))).sum =
        ((blocks.filter fun blk ↦ blk.1 == b.val).flatMap fun blk ↦
          (blk.2.2.filter fun e ↦ e.1 == lo.val).map fun e ↦ lane (W + G) m e.2.2).sum := by
      simp only [outWords, List.map_flatMap]
      rw [← hflat_sum, ← hflat_sum]
      congr 1
      apply List.map_congr_left
      intro blk hblk
      have hblk_mem : blk ∈ blocks := (List.mem_filter.mp hblk).1
      rw [List.map_map]
      exact hfilt_out blk.2.2 (fun e he ↦ by simpa [Nat.shiftLeft_eq] using (hblks blk hblk_mem).2 e he |>.1.2)
    rw [hmap_in, hmap_out] at hlane_eq

    have hEqR : (lane (W + G) (H * lo.val + m) (dPlusB.getD b.val 0) : ℝ) +
        (((blocks.filter fun blk ↦ blk.2.1 == b.val).flatMap fun blk ↦
          (blk.2.2.filter fun e ↦ e.2.1 == lo.val).map fun e ↦ (lane (W + G) m e.2.2 : ℝ)).sum) =
        (lane (W + G) (H * lo.val + m) (dMinusB.getD b.val 0) : ℝ) +
        (((blocks.filter fun blk ↦ blk.1 == b.val).flatMap fun blk ↦
          (blk.2.2.filter fun e ↦ e.1 == lo.val).map fun e ↦ (lane (W + G) m e.2.2 : ℝ)).sum) := by
      have hR : ((lane (W + G) (H * lo.val + m) (dPlusB.getD b.val 0) +
          ((blocks.filter fun blk ↦ blk.2.1 == b.val).flatMap fun blk ↦
            (blk.2.2.filter fun e ↦ e.2.1 == lo.val).map fun e ↦ lane (W + G) m e.2.2).sum : Nat) : ℝ) =
          ((lane (W + G) (H * lo.val + m) (dMinusB.getD b.val 0) +
          ((blocks.filter fun blk ↦ blk.1 == b.val).flatMap fun blk ↦
            (blk.2.2.filter fun e ↦ e.1 == lo.val).map fun e ↦ lane (W + G) m e.2.2).sum : Nat) : ℝ) := by
        exact_mod_cast hlane_eq
      push_cast at hR
      rw [List.map_flatMap, List.map_flatMap] at hR
      simpa [List.map_map, Function.comp_def] using hR
    linarith
  -- Step 2: Telescope the double sum over (b, lo) using hf_edge!
  simp_rw [hbal]
  have htele : ∀ (blks : List (Nat × Nat × List (Nat × Nat × Nat))),
      (∀ blk ∈ blks, blk.1 < NB ∧ blk.2.1 < NB ∧ ∀ e ∈ blk.2.2, e.1 < S ∧ e.2.1 < S) →
      (∀ blk ∈ blks, ∀ e ∈ blk.2.2,
        (hu : S * blk.1 + e.1 < NB * S) → (hv : S * blk.2.1 + e.2.1 < NB * S) →
        f ⟨S * blk.1 + e.1, hu⟩ ≤ f ⟨S * blk.2.1 + e.2.1, hv⟩) →
      ∑ b : Fin NB, ∑ lo : Fin S,
        f ⟨S * b.val + lo.val, by
          have hb := b.isLt; have hlo := lo.isLt
          calc S * b.val + lo.val < S * b.val + S := Nat.add_lt_add_left hlo _
            _ = S * (b.val + 1) := by ring
            _ ≤ S * NB := Nat.mul_le_mul_left S hb
            _ = NB * S := Nat.mul_comm S NB⟩ *
        ((((blks.filter fun blk ↦ blk.1 == b.val).flatMap fun blk ↦
            (blk.2.2.filter fun e ↦ e.1 == lo.val).map fun e ↦ (lane (W + G) m e.2.2 : ℝ)).sum) -
         (((blks.filter fun blk ↦ blk.2.1 == b.val).flatMap fun blk ↦
            (blk.2.2.filter fun e ↦ e.2.1 == lo.val).map fun e ↦ (lane (W + G) m e.2.2 : ℝ)).sum)) ≤ 0 := by
    intro blks
    induction blks with
    | nil => intro _ _; simp
    | cons blk rest ih =>
      intro hbd hedge
      rcases blk with ⟨sb, db, es⟩
      have hblk_bd := hbd (sb, db, es) (List.mem_cons_self ..)
      have hsb_lt : sb < NB := hblk_bd.1
      have hdb_lt : db < NB := hblk_bd.2.1
      have hes_bd : ∀ e ∈ es, e.1 < S ∧ e.2.1 < S := hblk_bd.2.2
      have hsplit : ∑ b : Fin NB, ∑ lo : Fin S,
          f ⟨S * b.val + lo.val, finIdx_lt b.val b.isLt lo.val lo.isLt⟩ *
          (((((sb, db, es) :: rest).filter fun blk' ↦ blk'.1 == b.val).flatMap fun blk' ↦
              (blk'.2.2.filter fun e ↦ e.1 == lo.val).map fun e ↦ (lane (W + G) m e.2.2 : ℝ)).sum -
           ((((sb, db, es) :: rest).filter fun blk' ↦ blk'.2.1 == b.val).flatMap fun blk' ↦
              (blk'.2.2.filter fun e ↦ e.2.1 == lo.val).map fun e ↦ (lane (W + G) m e.2.2 : ℝ)).sum) =
          (∑ lo : Fin S,
            f ⟨S * sb + lo.val, by
              have hlo := lo.isLt
              calc S * sb + lo.val < S * sb + S := Nat.add_lt_add_left hlo _
                _ = S * (sb + 1) := by ring
                _ ≤ S * NB := Nat.mul_le_mul_left S hsb_lt
                _ = NB * S := Nat.mul_comm S NB⟩ *
            ((es.filter fun e ↦ e.1 == lo.val).map fun e ↦ (lane (W + G) m e.2.2 : ℝ)).sum -
           ∑ lo : Fin S,
            f ⟨S * db + lo.val, by
              have hlo := lo.isLt
              calc S * db + lo.val < S * db + S := Nat.add_lt_add_left hlo _
                _ = S * (db + 1) := by ring
                _ ≤ S * NB := Nat.mul_le_mul_left S hdb_lt
                _ = NB * S := Nat.mul_comm S NB⟩ *
            ((es.filter fun e ↦ e.2.1 == lo.val).map fun e ↦ (lane (W + G) m e.2.2 : ℝ)).sum) +
          ∑ b : Fin NB, ∑ lo : Fin S,
            f ⟨S * b.val + lo.val, finIdx_lt b.val b.isLt lo.val lo.isLt⟩ *
            ((((rest.filter fun blk' ↦ blk'.1 == b.val).flatMap fun blk' ↦
                (blk'.2.2.filter fun e ↦ e.1 == lo.val).map fun e ↦ (lane (W + G) m e.2.2 : ℝ)).sum) -
             (((rest.filter fun blk' ↦ blk'.2.1 == b.val).flatMap fun blk' ↦
                (blk'.2.2.filter fun e ↦ e.2.1 == lo.val).map fun e ↦ (lane (W + G) m e.2.2 : ℝ)).sum)) := by
        have hpt : ∀ (b : Fin NB) (lo : Fin S),
            f ⟨S * b.val + lo.val, finIdx_lt b.val b.isLt lo.val lo.isLt⟩ *
            (((((sb, db, es) :: rest).filter fun blk' ↦ blk'.1 == b.val).flatMap fun blk' ↦
                (blk'.2.2.filter fun e ↦ e.1 == lo.val).map fun e ↦ (lane (W + G) m e.2.2 : ℝ)).sum -
             ((((sb, db, es) :: rest).filter fun blk' ↦ blk'.2.1 == b.val).flatMap fun blk' ↦
                (blk'.2.2.filter fun e ↦ e.2.1 == lo.val).map fun e ↦ (lane (W + G) m e.2.2 : ℝ)).sum) =
            (if sb = b.val then f ⟨S * b.val + lo.val, finIdx_lt b.val b.isLt lo.val lo.isLt⟩ * ((es.filter fun e ↦ e.1 == lo.val).map fun e ↦ (lane (W + G) m e.2.2 : ℝ)).sum else 0) -
            (if db = b.val then f ⟨S * b.val + lo.val, finIdx_lt b.val b.isLt lo.val lo.isLt⟩ * ((es.filter fun e ↦ e.2.1 == lo.val).map fun e ↦ (lane (W + G) m e.2.2 : ℝ)).sum else 0) +
            f ⟨S * b.val + lo.val, finIdx_lt b.val b.isLt lo.val lo.isLt⟩ *
            ((((rest.filter fun blk' ↦ blk'.1 == b.val).flatMap fun blk' ↦
                (blk'.2.2.filter fun e ↦ e.1 == lo.val).map fun e ↦ (lane (W + G) m e.2.2 : ℝ)).sum) -
             (((rest.filter fun blk' ↦ blk'.2.1 == b.val).flatMap fun blk' ↦
                (blk'.2.2.filter fun e ↦ e.2.1 == lo.val).map fun e ↦ (lane (W + G) m e.2.2 : ℝ)).sum)) := by
          intro b lo
          simp only [List.filter_cons]
          by_cases h1 : sb = b.val <;> by_cases h2 : db = b.val <;>
            simp [h1, h2] <;> ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        congr 1
        have hs1 : (∑ b : Fin NB, ∑ lo : Fin S,
            if sb = b.val then f ⟨S * b.val + lo.val, finIdx_lt b.val b.isLt lo.val lo.isLt⟩ * ((es.filter fun e ↦ e.1 == lo.val).map fun e ↦ (lane (W + G) m e.2.2 : ℝ)).sum else 0) =
            ∑ lo : Fin S, f ⟨S * sb + lo.val, finIdx_lt sb hsb_lt lo.val lo.isLt⟩ * ((es.filter fun e ↦ e.1 == lo.val).map fun e ↦ (lane (W + G) m e.2.2 : ℝ)).sum := by
          rw [Finset.sum_eq_single ⟨sb, hsb_lt⟩]
          · simp
          · intro b _ hne; simp [show sb ≠ b.val from fun h ↦ hne (Fin.ext h.symm)]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hs2 : (∑ b : Fin NB, ∑ lo : Fin S,
            if db = b.val then f ⟨S * b.val + lo.val, finIdx_lt b.val b.isLt lo.val lo.isLt⟩ * ((es.filter fun e ↦ e.2.1 == lo.val).map fun e ↦ (lane (W + G) m e.2.2 : ℝ)).sum else 0) =
            ∑ lo : Fin S, f ⟨S * db + lo.val, finIdx_lt db hdb_lt lo.val lo.isLt⟩ * ((es.filter fun e ↦ e.2.1 == lo.val).map fun e ↦ (lane (W + G) m e.2.2 : ℝ)).sum := by
          rw [Finset.sum_eq_single ⟨db, hdb_lt⟩]
          · simp
          · intro b _ hne; simp [show db ≠ b.val from fun h ↦ hne (Fin.ext h.symm)]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hs1, hs2]
      rw [hsplit]
      have hblock_le : ∀ (es' : List (Nat × Nat × Nat)),
          (∀ e ∈ es', e.1 < S ∧ e.2.1 < S) →
          (∀ e ∈ es', (hu : S * sb + e.1 < NB * S) → (hv : S * db + e.2.1 < NB * S) →
            f ⟨S * sb + e.1, hu⟩ ≤ f ⟨S * db + e.2.1, hv⟩) →
          (∑ lo : Fin S, f ⟨S * sb + lo.val, finIdx_lt sb hsb_lt lo.val lo.isLt⟩ * ((es'.filter fun e ↦ e.1 == lo.val).map fun e ↦ (lane (W + G) m e.2.2 : ℝ)).sum -
           ∑ lo : Fin S, f ⟨S * db + lo.val, finIdx_lt db hdb_lt lo.val lo.isLt⟩ * ((es'.filter fun e ↦ e.2.1 == lo.val).map fun e ↦ (lane (W + G) m e.2.2 : ℝ)).sum) ≤ 0 := by
        intro es'
        induction es' with
        | nil => intro _ _; simp
        | cons e tl ihe =>
          intro hbd' he'
          have h1 := hbd' e (List.mem_cons_self ..)
          have hu_lt : S * sb + e.1 < NB * S := by
            calc S * sb + e.1 < S * sb + S := Nat.add_lt_add_left h1.1 _
              _ = S * (sb + 1) := by ring
              _ ≤ S * NB := Nat.mul_le_mul_left S hsb_lt
              _ = NB * S := Nat.mul_comm S NB
          have hv_lt : S * db + e.2.1 < NB * S := by
            calc S * db + e.2.1 < S * db + S := Nat.add_lt_add_left h1.2 _
              _ = S * (db + 1) := by ring
              _ ≤ S * NB := Nat.mul_le_mul_left S hdb_lt
              _ = NB * S := Nat.mul_comm S NB
          have hsp1 : (∑ lo : Fin S, f ⟨S * sb + lo.val, finIdx_lt sb hsb_lt lo.val lo.isLt⟩ * (((e :: tl).filter fun e' ↦ e'.1 == lo.val).map fun e' ↦ (lane (W + G) m e'.2.2 : ℝ)).sum) =
              f ⟨S * sb + e.1, hu_lt⟩ * (lane (W + G) m e.2.2 : ℝ) +
              ∑ lo : Fin S, f ⟨S * sb + lo.val, finIdx_lt sb hsb_lt lo.val lo.isLt⟩ * ((tl.filter fun e' ↦ e'.1 == lo.val).map fun e' ↦ (lane (W + G) m e'.2.2 : ℝ)).sum := by
            have hpt1 : ∀ lo : Fin S,
                f ⟨S * sb + lo.val, finIdx_lt sb hsb_lt lo.val lo.isLt⟩ * (((e :: tl).filter fun e' ↦ e'.1 == lo.val).map fun e' ↦ (lane (W + G) m e'.2.2 : ℝ)).sum =
                (if e.1 = lo.val then f ⟨S * sb + lo.val, finIdx_lt sb hsb_lt lo.val lo.isLt⟩ * (lane (W + G) m e.2.2 : ℝ) else 0) +
                f ⟨S * sb + lo.val, finIdx_lt sb hsb_lt lo.val lo.isLt⟩ * ((tl.filter fun e' ↦ e'.1 == lo.val).map fun e' ↦ (lane (W + G) m e'.2.2 : ℝ)).sum := by
              intro lo; simp only [List.filter_cons]; by_cases h : e.1 = lo.val <;> simp [h] <;> ring
            simp_rw [hpt1, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_eq_single ⟨e.1, h1.1⟩]
            · simp
            · intro lo _ hne; simp [show e.1 ≠ lo.val from fun h ↦ hne (Fin.ext h.symm)]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hsp2 : (∑ lo : Fin S, f ⟨S * db + lo.val, finIdx_lt db hdb_lt lo.val lo.isLt⟩ * (((e :: tl).filter fun e' ↦ e'.2.1 == lo.val).map fun e' ↦ (lane (W + G) m e'.2.2 : ℝ)).sum) =
              f ⟨S * db + e.2.1, hv_lt⟩ * (lane (W + G) m e.2.2 : ℝ) +
              ∑ lo : Fin S, f ⟨S * db + lo.val, finIdx_lt db hdb_lt lo.val lo.isLt⟩ * ((tl.filter fun e' ↦ e'.2.1 == lo.val).map fun e' ↦ (lane (W + G) m e'.2.2 : ℝ)).sum := by
            have hpt2 : ∀ lo : Fin S,
                f ⟨S * db + lo.val, finIdx_lt db hdb_lt lo.val lo.isLt⟩ * (((e :: tl).filter fun e' ↦ e'.2.1 == lo.val).map fun e' ↦ (lane (W + G) m e'.2.2 : ℝ)).sum =
                (if e.2.1 = lo.val then f ⟨S * db + lo.val, finIdx_lt db hdb_lt lo.val lo.isLt⟩ * (lane (W + G) m e.2.2 : ℝ) else 0) +
                f ⟨S * db + lo.val, finIdx_lt db hdb_lt lo.val lo.isLt⟩ * ((tl.filter fun e' ↦ e'.2.1 == lo.val).map fun e' ↦ (lane (W + G) m e'.2.2 : ℝ)).sum := by
              intro lo; simp only [List.filter_cons]; by_cases h : e.2.1 = lo.val <;> simp [h] <;> ring
            simp_rw [hpt2, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_eq_single ⟨e.2.1, h1.2⟩]
            · simp
            · intro lo _ hne; simp [show e.2.1 ≠ lo.val from fun h ↦ hne (Fin.ext h.symm)]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsp1, hsp2]
          have hle_e : (f ⟨S * sb + e.1, hu_lt⟩ - f ⟨S * db + e.2.1, hv_lt⟩) * (lane (W + G) m e.2.2 : ℝ) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (he' e (List.mem_cons_self ..) hu_lt hv_lt)) (Nat.cast_nonneg _)
          have hle_tl := ihe (fun e' h ↦ hbd' e' (List.mem_cons_of_mem _ h))
            (fun e' h ↦ he' e' (List.mem_cons_of_mem _ h))
          linarith
      have h1 := hblock_le es hes_bd (fun e he ↦ hedge (sb, db, es) (List.mem_cons_self ..) e he)
      have h2 := ih (fun blk' h ↦ hbd blk' (List.mem_cons_of_mem _ h))
        (fun blk' h ↦ hedge blk' (List.mem_cons_of_mem _ h))
      linarith
  exact htele blocks (fun blk h ↦ ⟨(hblks blk h).1.1, (hblks blk h).1.2,
    fun e he ↦ ⟨((hblks blk h).2 e he).1.1.1, ((hblks blk h).2 e he).1.1.2⟩⟩) hf_edge

end SquareSite.Upper.Tile4x5Flow
