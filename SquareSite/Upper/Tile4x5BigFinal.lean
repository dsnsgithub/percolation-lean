import SquareSite.Upper.Tile4x5BigFlow

namespace SquareSite.Upper.Tile4x5BigFinal
open SquareSite.Upper.TileCertEngine
open SquareSite.Upper.Tile4x5FastStep
open SquareSite.Upper.Tile4x5PackedFlow
open SquareSite.Upper.Tile4x5BigFlow

def checkOuterQuad (gMask lim : ℕ) (t : BTree (BTree ℕ)) (q : ℕ) : Bool :=
  match t with
  | .node (.node t0 t1) (.node t2 t3) =>
    match q with
    | 0 => checkOuterDemandsTree gMask lim 6 t0
    | 1 => checkOuterDemandsTree gMask lim 6 t1
    | 2 => checkOuterDemandsTree gMask lim 6 t2
    | 3 => checkOuterDemandsTree gMask lim 6 t3
    | _ => false
  | _ => false

theorem checkOuterDemandsTree_of_quads {gMask lim : ℕ} {t : BTree (BTree ℕ)}
    (h0 : checkOuterQuad gMask lim t 0 = true)
    (h1 : checkOuterQuad gMask lim t 1 = true)
    (h2 : checkOuterQuad gMask lim t 2 = true)
    (h3 : checkOuterQuad gMask lim t 3 = true) :
    checkOuterDemandsTree gMask lim 8 t = true := by
  cases t with
  | leaf _ => simp [checkOuterQuad] at h0
  | node l r =>
    cases l with
    | leaf _ => simp [checkOuterQuad] at h0
    | node t0 t1 =>
      cases r with
      | leaf _ => simp [checkOuterQuad] at h0
      | node t2 t3 =>
        simp only [checkOuterQuad] at h0 h1 h2 h3
        simp [checkOuterDemandsTree, h0, h1, h2, h3]

def checkBucketsRange (M strideW : ℕ) (spT smT : BTree (BTree ℕ))
    (ot4 it4 : T4 ℕ) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    let b := lo + k
    checkBucketBigRec M strideW (spT.get 8 b) (smT.get 8 b) (b == 0) 8 0
      (ot4.get 4 b) (it4.get 4 b) &&
    checkBucketsRange M strideW spT smT ot4 it4 lo k

theorem checkAllBucketsBig_step {M strideW : ℕ} {spT smT : BTree (BTree ℕ)}
    {ot4 it4 : T4 ℕ} {lo n : ℕ}
    (hlo : checkAllBucketsBig M strideW spT smT ot4 it4 lo = true)
    (hrng : checkBucketsRange M strideW spT smT ot4 it4 lo n = true) :
    checkAllBucketsBig M strideW spT smT ot4 it4 (lo + n) = true := by
  induction n with
  | zero => simpa using hlo
  | succ k ih =>
    simp only [checkBucketsRange, Bool.and_eq_true] at hrng
    rw [← Nat.add_assoc]
    simp only [checkAllBucketsBig, Bool.and_eq_true]
    exact ⟨hrng.1, ih hrng.2⟩

theorem checkAllBucketsBig_202_of_8 {M strideW : ℕ} {spT smT : BTree (BTree ℕ)}
    {ot4 it4 : T4 ℕ}
    (h0 : checkBucketsRange M strideW spT smT ot4 it4 0 25 = true)
    (h1 : checkBucketsRange M strideW spT smT ot4 it4 25 25 = true)
    (h2 : checkBucketsRange M strideW spT smT ot4 it4 50 25 = true)
    (h3 : checkBucketsRange M strideW spT smT ot4 it4 75 25 = true)
    (h4 : checkBucketsRange M strideW spT smT ot4 it4 100 25 = true)
    (h5 : checkBucketsRange M strideW spT smT ot4 it4 125 25 = true)
    (h6 : checkBucketsRange M strideW spT smT ot4 it4 150 25 = true)
    (h7 : checkBucketsRange M strideW spT smT ot4 it4 175 27 = true) :
    checkAllBucketsBig M strideW spT smT ot4 it4 202 = true := by
  have a0 : checkAllBucketsBig M strideW spT smT ot4 it4 0 = true := rfl
  have a1 := checkAllBucketsBig_step a0 h0
  have a2 := checkAllBucketsBig_step a1 h1
  have a3 := checkAllBucketsBig_step a2 h2
  have a4 := checkAllBucketsBig_step a3 h3
  have a5 := checkAllBucketsBig_step a4 h4
  have a6 := checkAllBucketsBig_step a5 h5
  have a7 := checkAllBucketsBig_step a6 h6
  exact checkAllBucketsBig_step a7 h7

theorem checkFinalBig_of_parts {M : ℕ} {spT smT : BTree (BTree ℕ)}
    {ot4 it4 : T4 ℕ} {swTotal : ℕ}
    (hsw : ((0 < M) && (swTotal < (1 <<< (64 * M))) &&
            (swTotal &&& guardMask 54 10 M == 0)) = true)
    (hp0 : checkOuterQuad (guardMask 54 10 M) (1 <<< (64 * M)) spT 0 = true)
    (hp1 : checkOuterQuad (guardMask 54 10 M) (1 <<< (64 * M)) spT 1 = true)
    (hp2 : checkOuterQuad (guardMask 54 10 M) (1 <<< (64 * M)) spT 2 = true)
    (hp3 : checkOuterQuad (guardMask 54 10 M) (1 <<< (64 * M)) spT 3 = true)
    (hm0 : checkOuterQuad (guardMask 54 10 M) (1 <<< (64 * M)) smT 0 = true)
    (hm1 : checkOuterQuad (guardMask 54 10 M) (1 <<< (64 * M)) smT 1 = true)
    (hm2 : checkOuterQuad (guardMask 54 10 M) (1 <<< (64 * M)) smT 2 = true)
    (hm3 : checkOuterQuad (guardMask 54 10 M) (1 <<< (64 * M)) smT 3 = true)
    (hb0 : checkBucketsRange M (64 * M) spT smT ot4 it4 0 25 = true)
    (hb1 : checkBucketsRange M (64 * M) spT smT ot4 it4 25 25 = true)
    (hb2 : checkBucketsRange M (64 * M) spT smT ot4 it4 50 25 = true)
    (hb3 : checkBucketsRange M (64 * M) spT smT ot4 it4 75 25 = true)
    (hb4 : checkBucketsRange M (64 * M) spT smT ot4 it4 100 25 = true)
    (hb5 : checkBucketsRange M (64 * M) spT smT ot4 it4 125 25 = true)
    (hb6 : checkBucketsRange M (64 * M) spT smT ot4 it4 150 25 = true)
    (hb7 : checkBucketsRange M (64 * M) spT smT ot4 it4 175 27 = true) :
    checkFinalBig M spT smT ot4 it4 swTotal = true := by
  unfold checkFinalBig
  simp only [Bool.and_eq_true] at hsw ⊢
  refine ⟨⟨⟨⟨⟨hsw.1.1, hsw.1.2⟩, hsw.2⟩,
    checkOuterDemandsTree_of_quads hp0 hp1 hp2 hp3⟩,
    checkOuterDemandsTree_of_quads hm0 hm1 hm2 hm3⟩,
    checkAllBucketsBig_202_of_8 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7⟩

theorem BigBlockOK.rewrite_trees {M : ℕ} {rs : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
    {ot1 it1 ot2 it2 : T4 ℕ} {sw1 sw2 : ℕ}
    (h : BigBlockOK M rs ot1 it1 sw1)
    (hot : ot1.eqNat 4 ot2 = true)
    (hit : it1.eqNat 4 it2 = true)
    (hsw : (sw1 == sw2) = true) :
    BigBlockOK M rs ot2 it2 sw2 := by
  have h1 := T4.eqNat_eq hot
  have h2 := T4.eqNat_eq hit
  have h3 : sw1 = sw2 := beq_iff_eq.mp hsw
  subst h1; subst h2; subst h3
  exact h

end SquareSite.Upper.Tile4x5BigFinal
