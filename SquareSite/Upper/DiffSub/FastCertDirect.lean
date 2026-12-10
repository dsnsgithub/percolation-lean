module

public import SquareSite.Upper.DiffSub.FastCertCheck

@[expose] public section

namespace SquareSite.Upper.DiffSub

/-! ### Direct (zero-literal-target) wrappers around `FastCertCheck` -/

theorem NatDecTrie.beq_refl : ∀ (t : NatDecTrie), t.beq t = true
  | .leaf _ => by simp [NatDecTrie.beq]
  | .node a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 => by
      simp [NatDecTrie.beq, beq_refl a0, beq_refl a1, beq_refl a2, beq_refl a3, beq_refl a4,
            beq_refl a5, beq_refl a6, beq_refl a7, beq_refl a8, beq_refl a9]

/-- Direct packed-bucket check without emitting a literal `packedTarget` trie. -/
def checkPackedBucketsDirect (buckets : List AggBucket)
    (allPairs : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : Bool :=
  let tr := accumPackedBuckets allPairs
  ((List.range buckets.length).zip buckets).all fun (i, b) ↦ tr.get i == packCounts b.cnt

theorem checkBuckets_of_direct {M : ℕ}
    {buckets : List AggBucket}
    {allPairs : List (ℕ × ℕ × ℕ × ℕ × ℕ)}
    (hcov : ((allPairs.map fun p ↦ (p.1, p.2.1)) == enumActivePairs) = true)
    (hbounds : checkBucketBounds M buckets = true)
    {bucketMetaDec : DecTrie (ℕ × ℕ × ℕ × ℕ)}
    (hmeta_list : bucketMetaDec.checkList (buckets.map fun b ↦ (b.c, b.na, b.nb, b.kc)) = true)
    (hpair_meta : checkPairMetaFast buckets.length bucketMetaDec allPairs = true)
    (hlen : allPairs.length ≤ 16000)
    (hpacked : checkPackedBucketsDirect buckets allPairs = true) :
    checkBuckets M buckets allPairs = true :=
  checkBuckets_of_fast hcov hbounds hmeta_list hpair_meta hlen
    (NatDecTrie.beq_refl (accumPackedBuckets allPairs)) hpacked

/-- Structural map turning a `DecTrie (List ℤ)` of bucket polynomials into an `IntDecTrie`
for mode `m` (negated: `-d[c][m]`), in O(1000) with zero lookups. -/
def polyDecToNegD (m : ℕ) : DecTrie (List ℤ) → IntDecTrie
  | .leaf ps => .leaf (-(ps.getD m 0))
  | .node a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
      .node (polyDecToNegD m a0) (polyDecToNegD m a1) (polyDecToNegD m a2)
            (polyDecToNegD m a3) (polyDecToNegD m a4) (polyDecToNegD m a5)
            (polyDecToNegD m a6) (polyDecToNegD m a7) (polyDecToNegD m a8)
            (polyDecToNegD m a9)

theorem polyDecToNegD_hasDepth (m : ℕ) : ∀ {d : ℕ} {t : DecTrie (List ℤ)},
    t.HasDepth d → (polyDecToNegD m t).HasDepth d
  | 0, .leaf _, _ => trivial
  | d + 1, .node _ _ _ _ _ _ _ _ _ _, h => by
      obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
      exact ⟨polyDecToNegD_hasDepth m h0, polyDecToNegD_hasDepth m h1,
             polyDecToNegD_hasDepth m h2, polyDecToNegD_hasDepth m h3,
             polyDecToNegD_hasDepth m h4, polyDecToNegD_hasDepth m h5,
             polyDecToNegD_hasDepth m h6, polyDecToNegD_hasDepth m h7,
             polyDecToNegD_hasDepth m h8, polyDecToNegD_hasDepth m h9⟩

theorem polyDecToNegD_get (m : ℕ) : ∀ (t : DecTrie (List ℤ)) (i : ℕ),
    (polyDecToNegD m t).get i = -((t.get i).getD m 0)
  | .leaf _, _ => rfl
  | .node a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, i => by
      dsimp only [polyDecToNegD, IntDecTrie.get, DecTrie.get]
      split
      · exact polyDecToNegD_get m a0 _
      · exact polyDecToNegD_get m a1 _
      · exact polyDecToNegD_get m a2 _
      · exact polyDecToNegD_get m a3 _
      · exact polyDecToNegD_get m a4 _
      · exact polyDecToNegD_get m a5 _
      · exact polyDecToNegD_get m a6 _
      · exact polyDecToNegD_get m a7 _
      · exact polyDecToNegD_get m a8 _
      · exact polyDecToNegD_get m a9 _

theorem polyDecBeq_refl : ∀ (t : DecTrie (List ℤ)), polyDecBeq t t = true
  | .leaf _ => by simp [polyDecBeq]
  | .node a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 => by
      simp [polyDecBeq, polyDecBeq_refl a0, polyDecBeq_refl a1, polyDecBeq_refl a2,
            polyDecBeq_refl a3, polyDecBeq_refl a4, polyDecBeq_refl a5, polyDecBeq_refl a6,
            polyDecBeq_refl a7, polyDecBeq_refl a8, polyDecBeq_refl a9]

private theorem accumPolysDec_hasDepth_aux (iw : IntervalWeights) :
    ∀ (bs : List AggBucket) (tr : DecTrie (List ℤ)),
      tr.HasDepth 3 →
      (bs.foldl (fun tr b ↦ polyDecAdd tr b.c (bucketPoly17 iw b.na b.nb b.kc b.cnt)) tr).HasDepth 3
  | [], _, hd => hd
  | b :: rest, tr, hd =>
      accumPolysDec_hasDepth_aux iw rest _ (polyDecAdd_hasDepth hd _ _)

theorem accumPolysDec_hasDepth (iw : IntervalWeights) (buckets : List AggBucket) :
    (accumPolysDec iw buckets).HasDepth 3 :=
  accumPolysDec_hasDepth_aux iw buckets (polyDecZero 3) (polyDecZero_hasDepth 3)

/-- Check all 18 modes of an interval directly using a single cached `accumPolysDec` computation
and zero literal polynomial/demand tries. -/
def checkIntervalFlowsDirect (hasseLen : ℕ) (hasseDec : DecTrie (ℕ × ℕ))
    (iw : IntervalWeights) (buckets : List AggBucket)
    (flowModes : List (List (ℕ × ℤ))) : Bool :=
  flowModes.length == 18 &&
  let dPoly := accumPolysDec iw buckets
  ((List.range 18).zip flowModes).all fun (m, fList) ↦
    checkSingleModeFlow hasseLen hasseDec (polyDecToNegD m dPoly) fList

theorem checkIntervalFlows_of_direct {M : ℕ} (hM : M ≤ 1000)
    (iw : IntervalWeights) (buckets : List AggBucket)
    (hbuck_ok : ∀ b ∈ buckets, b.c < M ∧ b.na ≤ 12 ∧ b.nb ≤ b.kc ∧ b.kc ≤ 6)
    (hasseEdges : List (ℕ × ℕ × ℕ)) (hhasse_le : hasseEdges.length ≤ 8192)
    (hhasse_lt : ∀ e ∈ hasseEdges, e.1 < M ∧ e.2.1 < M)
    (hasseDec : DecTrie (ℕ × ℕ))
    (hhasseDec : hasseDec.checkList (hasseEdges.map fun e ↦ (e.1, e.2.1)) = true)
    (flowModes : List (List (ℕ × ℤ)))
    (hdirect : checkIntervalFlowsDirect hasseEdges.length hasseDec iw buckets flowModes = true) :
    checkIntervalFlows M iw buckets hasseEdges.length
      (BinTrie.ofList (0, 0) 13 (hasseEdges.map fun e ↦ (e.1, e.2.1))) flowModes = true := by
  simp only [checkIntervalFlowsDirect, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hdirect
  obtain ⟨hfm_len, hall⟩ := hdirect
  let dPoly := accumPolysDec iw buckets
  let negDModes := (List.range 18).map fun m ↦ polyDecToNegD m dPoly
  refine checkIntervalFlows_of_fast hM iw buckets hbuck_ok hasseEdges hhasse_le hhasse_lt
    hasseDec hhasseDec dPoly (polyDecBeq_refl dPoly) negDModes (by simp [negDModes]) ?_ ?_
    flowModes hfm_len ?_
  · intro m hm
    simp only [negDModes, List.getElem_map, List.getElem_range]
    exact polyDecToNegD_hasDepth m (accumPolysDec_hasDepth iw buckets)
  · intro m hm
    simp only [negDModes, List.getElem_map, List.getElem_range, checkNegDMode,
      List.all_eq_true, beq_iff_eq]
    intro c _
    exact polyDecToNegD_get m dPoly c
  · intro m hm
    simp only [negDModes, List.getElem_map, List.getElem_range]
    have hmem : (m, flowModes[m]'(by omega)) ∈ (List.range 18).zip flowModes := by
      rw [List.mem_iff_getElem]
      exact ⟨m, by simp [hfm_len, hm], by simp [List.getElem_zip]⟩
    exact hall _ hmem

/-- Slice of `enumActivePairs` for `ma ∈ [lo, hi)`, enabling fast sharded coverage checks. -/
def enumActivePairsRange (lo hi : ℕ) : List (ℕ × ℕ) :=
  ((List.range 4096).extract lo hi).flatMap fun ma ↦
    (submasksOf (checkerMask34 ma)).map fun mb ↦ (ma, mb)

theorem enumActivePairs_eq_append (lo mid hi : ℕ) (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    enumActivePairsRange lo hi = enumActivePairsRange lo mid ++ enumActivePairsRange mid hi := by
  unfold enumActivePairsRange
  rw [← List.flatMap_append]
  congr 1
  simp only [List.extract_eq_drop_take]
  have hd : hi - lo = (mid - lo) + (hi - mid) := by omega
  rw [hd, List.take_add, List.drop_drop, show lo + (mid - lo) = mid by omega]

theorem enumActivePairs_eq_range : enumActivePairs = enumActivePairsRange 0 4096 := by
  unfold enumActivePairs enumActivePairsRange
  simp [List.extract_eq_drop_take]

end SquareSite.Upper.DiffSub
