module

public import SquareSite.Upper.DiffSub.FastCertDirect

@[expose] public section

namespace SquareSite.Upper.DiffSub

/-! ### Low-RAM single-mode basis-memoized flow verification bridge -/

def intDecZero : ℕ → IntDecTrie
  | 0 => .leaf 0
  | d + 1 => let c := intDecZero d; .node c c c c c c c c c c

theorem intDecZero_hasDepth : ∀ d, (intDecZero d).HasDepth d
  | 0 => trivial
  | d + 1 => by
      have h := intDecZero_hasDepth d
      exact ⟨h, h, h, h, h, h, h, h, h, h⟩

theorem intDecZero_get : ∀ d i, (intDecZero d).get i = 0
  | 0, _ => rfl
  | d + 1, i => by
      dsimp only [intDecZero, IntDecTrie.get]
      split <;> exact intDecZero_get d _

/-- Single-mode bucket polynomial negation using direct-match basis lookup functions `bv0`, `bv1`. -/
def bucketNegValMatch (bv0 bv1 : ℕ → ℕ → ℕ → ℤ) (iw : IntervalWeights) (b : AggBucket) : ℤ :=
  let dp : ℤ := (iw.p1 : ℤ) - (iw.p0 : ℤ)
  let ds : ℤ := (iw.s0 : ℤ) - (iw.s1 : ℤ)
  let t1 := if 1 ≤ b.na then
      dp * ((iw.u0 * b.cnt.vin0 + iw.u1 * b.cnt.vin1 + iw.u2 * b.cnt.vin2 + iw.u3 * b.cnt.vin3 : ℕ) : ℤ) *
        bv0 (b.na - 1) b.nb (b.kc - b.nb) else 0
  let t2 := if b.na ≤ 11 then
      -(dp * ((iw.u0 * b.cnt.vout0 + iw.u1 * b.cnt.vout1 + iw.u2 * b.cnt.vout2 + iw.u3 * b.cnt.vout3 : ℕ) : ℤ)) *
        bv0 b.na b.nb (b.kc - b.nb) else 0
  let t3 := if 1 ≤ b.nb then
      -(ds * ((iw.w0 * b.cnt.win0 + iw.w1 * b.cnt.win1 : ℕ) : ℤ)) *
        bv1 b.na (b.nb - 1) (b.kc - b.nb) else 0
  let t4 := if b.nb < b.kc then
      ds * ((iw.w0 * b.cnt.wout0 + iw.w1 * b.cnt.wout1 : ℕ) : ℤ) *
        bv1 b.na b.nb (b.kc - 1 - b.nb) else 0
  t1 + t2 + t3 + t4

def accumNegDModeMatch (bv0 bv1 : ℕ → ℕ → ℕ → ℤ) (iw : IntervalWeights)
    (buckets : List AggBucket) : IntDecTrie :=
  buckets.foldl (fun tr b ↦ tr.add b.c (bucketNegValMatch bv0 bv1 iw b)) (intDecZero 3)

private theorem accumNegDModeMatch_hasDepth_aux (bv0 bv1 : ℕ → ℕ → ℕ → ℤ) (iw : IntervalWeights) :
    ∀ (bs : List AggBucket) (tr : IntDecTrie), tr.HasDepth 3 →
      (bs.foldl (fun tr b ↦ tr.add b.c (bucketNegValMatch bv0 bv1 iw b)) tr).HasDepth 3
  | [], _, hd => hd
  | _ :: rest, tr, hd => accumNegDModeMatch_hasDepth_aux bv0 bv1 iw rest _ (IntDecTrie.hasDepth_add hd _ _)

theorem accumNegDModeMatch_hasDepth (bv0 bv1 : ℕ → ℕ → ℕ → ℤ) (iw : IntervalWeights)
    (buckets : List AggBucket) : (accumNegDModeMatch bv0 bv1 iw buckets).HasDepth 3 :=
  accumNegDModeMatch_hasDepth_aux bv0 bv1 iw buckets (intDecZero 3) (intDecZero_hasDepth 3)

private theorem addScaledZ_getD (cond : Bool) (acc v : List ℤ) (coef : ℤ) (m : ℕ)
    (hm : m < 18) (hacc : acc.length = 18) (hv : cond = true → v.length = 18) :
    (addScaledZ cond acc coef v).getD m 0 =
      acc.getD m 0 + if cond = true then coef * v.getD m 0 else 0 := by
  cases cond
  · simp [addScaledZ]
  · by_cases h0 : coef = 0
    · subst h0; simp [addScaledZ]
    · have hne : (coef != 0) = true := by simp [h0]
      simp only [addScaledZ, Bool.true_and, hne, ↓reduceIte]
      have hv18 := hv rfl
      have hlen : (List.zipWith (fun a x ↦ a + coef * x) acc v).length = 18 := by simp [hacc, hv18]
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [hlen]; exact hm),
          List.getElem?_eq_getElem (by rw [hacc]; exact hm),
          List.getElem?_eq_getElem (by rw [hv18]; exact hm),
          Option.getD_some, Option.getD_some, Option.getD_some, List.getElem_zipWith]

private theorem bucketNegValMatch_eq (iw : IntervalWeights) (m : ℕ) (hm : m < 18)
    (bv0 bv1 : ℕ → ℕ → ℕ → ℤ)
    (hbv0 : ∀ a < 12, ∀ c < 7, ∀ d < 7 - c,
      bv0 a c d = (basisPoly17 iw.p0 iw.p1 iw.P iw.s0 iw.s1 iw.S a (11 - a) c d (6 - c - d)).getD m 0)
    (hbv1 : ∀ a < 13, ∀ c < 6, ∀ d < 6 - c,
      bv1 a c d = (basisPoly17 iw.p0 iw.p1 iw.P iw.s0 iw.s1 iw.S a (12 - a) c d (5 - c - d)).getD m 0)
    (b : AggBucket) (hna : b.na ≤ 12) (hnb : b.nb ≤ b.kc) (hkc : b.kc ≤ 6) :
    bucketNegValMatch bv0 bv1 iw b = -((bucketPoly17 iw b.na b.nb b.kc b.cnt).getD m 0) := by
  unfold bucketNegValMatch bucketPoly17
  dsimp only
  have hl0 : (List.replicate 18 (0 : ℤ)).length = 18 := by simp
  have hl1 : ∀ h : decide (1 ≤ b.na) = true,
      (basisPoly17 iw.p0 iw.p1 iw.P iw.s0 iw.s1 iw.S (b.na - 1) (12 - b.na) b.nb (b.kc - b.nb) (6 - b.kc)).length = 18 :=
    fun h ↦ basisPoly17_length _ _ _ _ _ _ _ _ _ _ _ (by rw [decide_eq_true_eq] at h; omega)
  have hl2 : ∀ h : decide (b.na ≤ 11) = true,
      (basisPoly17 iw.p0 iw.p1 iw.P iw.s0 iw.s1 iw.S b.na (11 - b.na) b.nb (b.kc - b.nb) (6 - b.kc)).length = 18 :=
    fun h ↦ basisPoly17_length _ _ _ _ _ _ _ _ _ _ _ (by rw [decide_eq_true_eq] at h; omega)
  have hl3 : ∀ h : decide (1 ≤ b.nb) = true,
      (basisPoly17 iw.p0 iw.p1 iw.P iw.s0 iw.s1 iw.S b.na (12 - b.na) (b.nb - 1) (b.kc - b.nb) (6 - b.kc)).length = 18 :=
    fun h ↦ basisPoly17_length _ _ _ _ _ _ _ _ _ _ _ (by rw [decide_eq_true_eq] at h; omega)
  have hl4 : ∀ h : decide (b.nb < b.kc) = true,
      (basisPoly17 iw.p0 iw.p1 iw.P iw.s0 iw.s1 iw.S b.na (12 - b.na) b.nb (b.kc - 1 - b.nb) (6 - b.kc)).length = 18 :=
    fun h ↦ basisPoly17_length _ _ _ _ _ _ _ _ _ _ _ (by rw [decide_eq_true_eq] at h; omega)
  have ha1 : (addScaledZ (decide (1 ≤ b.na)) (List.replicate 18 (0 : ℤ))
      (-(((iw.p1 : ℤ) - (iw.p0 : ℤ)) * ((iw.u0 * b.cnt.vin0 + iw.u1 * b.cnt.vin1 + iw.u2 * b.cnt.vin2 + iw.u3 * b.cnt.vin3 : ℕ) : ℤ)))
      (basisPoly17 iw.p0 iw.p1 iw.P iw.s0 iw.s1 iw.S (b.na - 1) (12 - b.na) b.nb (b.kc - b.nb) (6 - b.kc))).length = 18 :=
    addScaledZ_length _ _ _ _ hl0 hl1
  have ha2 : (addScaledZ (decide (b.na ≤ 11)) _
      (((iw.p1 : ℤ) - (iw.p0 : ℤ)) * ((iw.u0 * b.cnt.vout0 + iw.u1 * b.cnt.vout1 + iw.u2 * b.cnt.vout2 + iw.u3 * b.cnt.vout3 : ℕ) : ℤ))
      (basisPoly17 iw.p0 iw.p1 iw.P iw.s0 iw.s1 iw.S b.na (11 - b.na) b.nb (b.kc - b.nb) (6 - b.kc))).length = 18 :=
    addScaledZ_length _ _ _ _ ha1 hl2
  have ha3 : (addScaledZ (decide (1 ≤ b.nb)) _
      (((iw.s0 : ℤ) - (iw.s1 : ℤ)) * ((iw.w0 * b.cnt.win0 + iw.w1 * b.cnt.win1 : ℕ) : ℤ))
      (basisPoly17 iw.p0 iw.p1 iw.P iw.s0 iw.s1 iw.S b.na (12 - b.na) (b.nb - 1) (b.kc - b.nb) (6 - b.kc))).length = 18 :=
    addScaledZ_length _ _ _ _ ha2 hl3
  rw [addScaledZ_getD _ _ _ _ m hm ha3 hl4,
      addScaledZ_getD _ _ _ _ m hm ha2 hl3,
      addScaledZ_getD _ _ _ _ m hm ha1 hl2,
      addScaledZ_getD _ _ _ _ m hm hl0 hl1]
  have hrep0 : (List.replicate 18 (0 : ℤ)).getD m 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hm]; rfl
  rw [hrep0, zero_add]
  have he1 : (if 1 ≤ b.na then
        ((iw.p1 : ℤ) - (iw.p0 : ℤ)) * ((iw.u0 * b.cnt.vin0 + iw.u1 * b.cnt.vin1 + iw.u2 * b.cnt.vin2 + iw.u3 * b.cnt.vin3 : ℕ) : ℤ) *
          bv0 (b.na - 1) b.nb (b.kc - b.nb) else 0) =
      -(if decide (1 ≤ b.na) = true then
        -(((iw.p1 : ℤ) - (iw.p0 : ℤ)) * ((iw.u0 * b.cnt.vin0 + iw.u1 * b.cnt.vin1 + iw.u2 * b.cnt.vin2 + iw.u3 * b.cnt.vin3 : ℕ) : ℤ)) *
          (basisPoly17 iw.p0 iw.p1 iw.P iw.s0 iw.s1 iw.S (b.na - 1) (12 - b.na) b.nb (b.kc - b.nb) (6 - b.kc)).getD m 0 else 0) := by
    by_cases h : 1 ≤ b.na
    · simp only [h, decide_true, ↓reduceIte]
      rw [hbv0 (b.na - 1) (by omega) b.nb (by omega) (b.kc - b.nb) (by omega),
          show 11 - (b.na - 1) = 12 - b.na by omega,
          show 6 - b.nb - (b.kc - b.nb) = 6 - b.kc by omega]
      ring
    · simp [h]
  have he2 : (if b.na ≤ 11 then
        -(((iw.p1 : ℤ) - (iw.p0 : ℤ)) * ((iw.u0 * b.cnt.vout0 + iw.u1 * b.cnt.vout1 + iw.u2 * b.cnt.vout2 + iw.u3 * b.cnt.vout3 : ℕ) : ℤ)) *
          bv0 b.na b.nb (b.kc - b.nb) else 0) =
      -(if decide (b.na ≤ 11) = true then
        ((iw.p1 : ℤ) - (iw.p0 : ℤ)) * ((iw.u0 * b.cnt.vout0 + iw.u1 * b.cnt.vout1 + iw.u2 * b.cnt.vout2 + iw.u3 * b.cnt.vout3 : ℕ) : ℤ) *
          (basisPoly17 iw.p0 iw.p1 iw.P iw.s0 iw.s1 iw.S b.na (11 - b.na) b.nb (b.kc - b.nb) (6 - b.kc)).getD m 0 else 0) := by
    by_cases h : b.na ≤ 11
    · simp only [h, decide_true, ↓reduceIte]
      rw [hbv0 b.na (by omega) b.nb (by omega) (b.kc - b.nb) (by omega),
          show 6 - b.nb - (b.kc - b.nb) = 6 - b.kc by omega]
      ring
    · simp [h]
  have he3 : (if 1 ≤ b.nb then
        -(((iw.s0 : ℤ) - (iw.s1 : ℤ)) * ((iw.w0 * b.cnt.win0 + iw.w1 * b.cnt.win1 : ℕ) : ℤ)) *
          bv1 b.na (b.nb - 1) (b.kc - b.nb) else 0) =
      -(if decide (1 ≤ b.nb) = true then
        ((iw.s0 : ℤ) - (iw.s1 : ℤ)) * ((iw.w0 * b.cnt.win0 + iw.w1 * b.cnt.win1 : ℕ) : ℤ) *
          (basisPoly17 iw.p0 iw.p1 iw.P iw.s0 iw.s1 iw.S b.na (12 - b.na) (b.nb - 1) (b.kc - b.nb) (6 - b.kc)).getD m 0 else 0) := by
    by_cases h : 1 ≤ b.nb
    · simp only [h, decide_true, ↓reduceIte]
      rw [hbv1 b.na (by omega) (b.nb - 1) (by omega) (b.kc - b.nb) (by omega),
          show 5 - (b.nb - 1) - (b.kc - b.nb) = 6 - b.kc by omega]
      ring
    · simp [h]
  have he4 : (if b.nb < b.kc then
        ((iw.s0 : ℤ) - (iw.s1 : ℤ)) * ((iw.w0 * b.cnt.wout0 + iw.w1 * b.cnt.wout1 : ℕ) : ℤ) *
          bv1 b.na b.nb (b.kc - 1 - b.nb) else 0) =
      -(if decide (b.nb < b.kc) = true then
        -(((iw.s0 : ℤ) - (iw.s1 : ℤ)) * ((iw.w0 * b.cnt.wout0 + iw.w1 * b.cnt.wout1 : ℕ) : ℤ)) *
          (basisPoly17 iw.p0 iw.p1 iw.P iw.s0 iw.s1 iw.S b.na (12 - b.na) b.nb (b.kc - 1 - b.nb) (6 - b.kc)).getD m 0 else 0) := by
    by_cases h : b.nb < b.kc
    · simp only [h, decide_true, ↓reduceIte]
      rw [hbv1 b.na (by omega) b.nb (by omega) (b.kc - 1 - b.nb) (by omega),
          show 5 - b.nb - (b.kc - 1 - b.nb) = 6 - b.kc by omega]
      ring
    · simp [h]
  rw [he1, he2, he3, he4]
  ring

private theorem accumNegDModeMatch_get_aux (iw : IntervalWeights) (m : ℕ) (hm : m < 18)
    (bv0 bv1 : ℕ → ℕ → ℕ → ℤ)
    (hbv0 : ∀ a < 12, ∀ c < 7, ∀ d < 7 - c,
      bv0 a c d = (basisPoly17 iw.p0 iw.p1 iw.P iw.s0 iw.s1 iw.S a (11 - a) c d (6 - c - d)).getD m 0)
    (hbv1 : ∀ a < 13, ∀ c < 6, ∀ d < 6 - c,
      bv1 a c d = (basisPoly17 iw.p0 iw.p1 iw.P iw.s0 iw.s1 iw.S a (12 - a) c d (5 - c - d)).getD m 0) :
    ∀ (bs : List AggBucket) (trI : IntDecTrie) (trD : DecTrie (List ℤ)),
      trI.HasDepth 3 → trD.HasDepth 3 →
      (∀ j < 1000, (trD.get j).length = 18 ∧ trI.get j = -((trD.get j).getD m 0)) →
      (∀ b ∈ bs, b.c < 1000 ∧ b.na ≤ 12 ∧ b.nb ≤ b.kc ∧ b.kc ≤ 6) →
      ∀ c < 1000,
        (bs.foldl (fun tr b ↦ tr.add b.c (bucketNegValMatch bv0 bv1 iw b)) trI).get c =
        -(((bs.foldl (fun tr b ↦ polyDecAdd tr b.c (bucketPoly17 iw b.na b.nb b.kc b.cnt)) trD).get c).getD m 0)
  | [], trI, trD, _, _, heq, _, c, hc => (heq c hc).2
  | b :: rest, trI, trD, hdI, hdD, heq, hb, c, hc => by
    simp only [List.foldl_cons]
    have hb0 := hb b (by simp)
    have hrest : ∀ x ∈ rest, x.c < 1000 ∧ x.na ≤ 12 ∧ x.nb ≤ x.kc ∧ x.kc ≤ 6 :=
      fun x hx ↦ hb x (List.mem_cons_of_mem _ hx)
    have hbp_len : (bucketPoly17 iw b.na b.nb b.kc b.cnt).length = 18 :=
      bucketPoly17_length iw _ _ _ _ hb0.2.1 hb0.2.2.1 hb0.2.2.2
    apply accumNegDModeMatch_get_aux iw m hm bv0 bv1 hbv0 hbv1 rest _ _
      (IntDecTrie.hasDepth_add hdI _ _) (polyDecAdd_hasDepth hdD _ _) _ hrest c hc
    intro j hj
    have h103 : (10 : ℕ) ^ 3 = 1000 := by norm_num
    rw [IntDecTrie.get_add hdI (by rw [h103]; exact hb0.1) (by rw [h103]; exact hj),
        polyDecAdd_get hdD (by rw [h103]; exact hb0.1) (by rw [h103]; exact hj)]
    by_cases hbj : b.c = j
    · subst hbj
      simp only [↓reduceIte, addPoly18]
      have hlen1 := (heq b.c hj).1
      have hzlen : (List.zipWith (· + ·) (trD.get b.c) (bucketPoly17 iw b.na b.nb b.kc b.cnt)).length = 18 := by
        simp [hlen1, hbp_len]
      refine ⟨hzlen, ?_⟩
      rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [hzlen]; exact hm),
          Option.getD_some, List.getElem_zipWith]
      have h1 : (trD.get b.c)[m]'(by rw [hlen1]; exact hm) = (trD.get b.c).getD m 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen1]; exact hm), Option.getD_some]
      have h2 : (bucketPoly17 iw b.na b.nb b.kc b.cnt)[m]'(by rw [hbp_len]; exact hm) =
          (bucketPoly17 iw b.na b.nb b.kc b.cnt).getD m 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hbp_len]; exact hm), Option.getD_some]
      rw [h1, h2, (heq b.c hj).2, bucketNegValMatch_eq iw m hm bv0 bv1 hbv0 hbv1 b hb0.2.1 hb0.2.2.1 hb0.2.2.2]
      ring
    · simp only [hbj, ↓reduceIte, add_zero]
      exact heq j hj

/-- Master low-RAM bridge theorem: verify each of the 18 modes independently with its own
direct-match basis lookup functions `bv0_m, bv1_m` and spanning-forest flow `flow_m`. -/
theorem checkIntervalFlows_of_mode_matches {M : ℕ} (hM : M ≤ 1000)
    (iw : IntervalWeights) (buckets : List AggBucket)
    (hbuck_ok : ∀ b ∈ buckets, b.c < M ∧ b.na ≤ 12 ∧ b.nb ≤ b.kc ∧ b.kc ≤ 6)
    (hasseEdges : List (ℕ × ℕ × ℕ)) (hhasse_le : hasseEdges.length ≤ 8192)
    (hhasse_lt : ∀ e ∈ hasseEdges, e.1 < M ∧ e.2.1 < M)
    (hasseDec : DecTrie (ℕ × ℕ))
    (hhasseDec : hasseDec.checkList (hasseEdges.map fun e ↦ (e.1, e.2.1)) = true)
    (bv0s bv1s : Fin 18 → ℕ → ℕ → ℕ → ℤ)
    (hbv0 : ∀ m : Fin 18, ∀ a < 12, ∀ c < 7, ∀ d < 7 - c,
      bv0s m a c d = (basisPoly17 iw.p0 iw.p1 iw.P iw.s0 iw.s1 iw.S a (11 - a) c d (6 - c - d)).getD m.val 0)
    (hbv1 : ∀ m : Fin 18, ∀ a < 13, ∀ c < 6, ∀ d < 6 - c,
      bv1s m a c d = (basisPoly17 iw.p0 iw.p1 iw.P iw.s0 iw.s1 iw.S a (12 - a) c d (5 - c - d)).getD m.val 0)
    (flowModes : List (List (ℕ × ℤ))) (hfm_len : flowModes.length = 18)
    (hflow_ok : ∀ m (hm : m < 18),
      checkSingleModeFlow hasseEdges.length hasseDec
        (accumNegDModeMatch (bv0s ⟨m, hm⟩) (bv1s ⟨m, hm⟩) iw buckets)
        (flowModes[m]'(by omega)) = true) :
    checkIntervalFlows M iw buckets hasseEdges.length
      (BinTrie.ofList (0, 0) 13 (hasseEdges.map fun e ↦ (e.1, e.2.1))) flowModes = true := by
  let dPoly := accumPolysDec iw buckets
  let negDModes := (List.finRange 18).map fun m ↦ accumNegDModeMatch (bv0s m) (bv1s m) iw buckets
  refine checkIntervalFlows_of_fast hM iw buckets hbuck_ok hasseEdges hhasse_le hhasse_lt
    hasseDec hhasseDec dPoly (polyDecBeq_refl dPoly) negDModes (by simp [negDModes]) ?_ ?_
    flowModes hfm_len ?_
  · intro m hm
    simp only [negDModes, List.getElem_map, List.getElem_finRange]
    exact accumNegDModeMatch_hasDepth _ _ iw buckets
  · intro m hm
    simp only [negDModes, List.getElem_map, List.getElem_finRange, checkNegDMode,
      List.all_eq_true, beq_iff_eq]
    intro c hc
    have hcM : c < M := List.mem_range.mp hc
    exact accumNegDModeMatch_get_aux iw m hm (bv0s ⟨m, hm⟩) (bv1s ⟨m, hm⟩)
      (hbv0 ⟨m, hm⟩) (hbv1 ⟨m, hm⟩) buckets (intDecZero 3) (polyDecZero 3)
      (intDecZero_hasDepth 3) (polyDecZero_hasDepth 3)
      (fun j _ ↦ by
        rw [polyDecZero_get, intDecZero_get]
        refine ⟨by simp, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hm]; rfl)
      (fun b hb ↦ let h := hbuck_ok b hb; ⟨by omega, h.2⟩)
      c (by omega)
  · intro m hm
    simp only [negDModes, List.getElem_map, List.getElem_finRange]
    exact hflow_ok m hm

/-- Bool verifier for `bPoly0` against `basisPoly17` over a sub-range of `a ∈ [aLo, aHi)`. -/
def checkBPoly0Range (iw : IntervalWeights) (bp0 : ℕ → ℕ → ℕ → List ℤ) (aLo aHi : ℕ) : Bool :=
  ((List.range 12).extract aLo aHi).all fun a ↦
    (List.range 7).all fun c ↦
      (List.range (7 - c)).all fun d ↦
        bp0 a c d == basisPoly17 iw.p0 iw.p1 iw.P iw.s0 iw.s1 iw.S a (11 - a) c d (6 - c - d)

/-- Bool verifier for `bPoly1` against `basisPoly17` over a sub-range of `a ∈ [aLo, aHi)`. -/
def checkBPoly1Range (iw : IntervalWeights) (bp1 : ℕ → ℕ → ℕ → List ℤ) (aLo aHi : ℕ) : Bool :=
  ((List.range 13).extract aLo aHi).all fun a ↦
    (List.range 6).all fun c ↦
      (List.range (6 - c)).all fun d ↦
        bp1 a c d == basisPoly17 iw.p0 iw.p1 iw.P iw.s0 iw.s1 iw.S a (12 - a) c d (5 - c - d)

theorem checkBPoly0Range_spec {iw : IntervalWeights} {bp0 : ℕ → ℕ → ℕ → List ℤ} {aLo aHi : ℕ}
    (h : checkBPoly0Range iw bp0 aLo aHi = true) (a : ℕ) (ha1 : aLo ≤ a) (ha2 : a < aHi) (ha3 : a < 12)
    (c : ℕ) (hc : c < 7) (d : ℕ) (hd : d < 7 - c) :
    bp0 a c d = basisPoly17 iw.p0 iw.p1 iw.P iw.s0 iw.s1 iw.S a (11 - a) c d (6 - c - d) := by
  simp only [checkBPoly0Range, List.all_eq_true, beq_iff_eq] at h
  have ha_mem : a ∈ (List.range 12).extract aLo aHi := by
    rw [List.mem_iff_getElem]
    refine ⟨a - aLo, ?_, ?_⟩
    · simp only [List.extract_eq_take_drop, List.length_take, List.length_drop, List.length_range]; omega
    · simp only [List.extract_eq_take_drop, List.getElem_take, List.getElem_drop, List.getElem_range]; omega
  exact h a ha_mem c (List.mem_range.mpr hc) d (List.mem_range.mpr hd)

theorem checkBPoly1Range_spec {iw : IntervalWeights} {bp1 : ℕ → ℕ → ℕ → List ℤ} {aLo aHi : ℕ}
    (h : checkBPoly1Range iw bp1 aLo aHi = true) (a : ℕ) (ha1 : aLo ≤ a) (ha2 : a < aHi) (ha3 : a < 13)
    (c : ℕ) (hc : c < 6) (d : ℕ) (hd : d < 6 - c) :
    bp1 a c d = basisPoly17 iw.p0 iw.p1 iw.P iw.s0 iw.s1 iw.S a (12 - a) c d (5 - c - d) := by
  simp only [checkBPoly1Range, List.all_eq_true, beq_iff_eq] at h
  have ha_mem : a ∈ (List.range 13).extract aLo aHi := by
    rw [List.mem_iff_getElem]
    refine ⟨a - aLo, ?_, ?_⟩
    · simp only [List.extract_eq_take_drop, List.length_take, List.length_drop, List.length_range]; omega
    · simp only [List.extract_eq_take_drop, List.getElem_take, List.getElem_drop, List.getElem_range]; omega
  exact h a ha_mem c (List.mem_range.mpr hc) d (List.mem_range.mpr hd)

/-- Fast O(1) verifier that `bv0 a c d == (bp0 a c d).getD m 0` (zero `basisPoly17` calls). -/
def checkBVal0Mode (bp0 : ℕ → ℕ → ℕ → List ℤ) (bv0 : ℕ → ℕ → ℕ → ℤ) (m : ℕ) : Bool :=
  (List.range 12).all fun a ↦
    (List.range 7).all fun c ↦
      (List.range (7 - c)).all fun d ↦ bv0 a c d == (bp0 a c d).getD m 0

def checkBVal1Mode (bp1 : ℕ → ℕ → ℕ → List ℤ) (bv1 : ℕ → ℕ → ℕ → ℤ) (m : ℕ) : Bool :=
  (List.range 13).all fun a ↦
    (List.range 6).all fun c ↦
      (List.range (6 - c)).all fun d ↦ bv1 a c d == (bp1 a c d).getD m 0

theorem checkBVal0Mode_spec {bp0 : ℕ → ℕ → ℕ → List ℤ} {bv0 : ℕ → ℕ → ℕ → ℤ} {m : ℕ}
    (h : checkBVal0Mode bp0 bv0 m = true) (a : ℕ) (ha : a < 12) (c : ℕ) (hc : c < 7) (d : ℕ) (hd : d < 7 - c) :
    bv0 a c d = (bp0 a c d).getD m 0 := by
  simp only [checkBVal0Mode, List.all_eq_true, beq_iff_eq] at h
  exact h a (List.mem_range.mpr ha) c (List.mem_range.mpr hc) d (List.mem_range.mpr hd)

theorem checkBVal1Mode_spec {bp1 : ℕ → ℕ → ℕ → List ℤ} {bv1 : ℕ → ℕ → ℕ → ℤ} {m : ℕ}
    (h : checkBVal1Mode bp1 bv1 m = true) (a : ℕ) (ha : a < 13) (c : ℕ) (hc : c < 6) (d : ℕ) (hd : d < 6 - c) :
    bv1 a c d = (bp1 a c d).getD m 0 := by
  simp only [checkBVal1Mode, List.all_eq_true, beq_iff_eq] at h
  exact h a (List.mem_range.mpr ha) c (List.mem_range.mpr hc) d (List.mem_range.mpr hd)

end SquareSite.Upper.DiffSub
