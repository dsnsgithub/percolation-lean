module

public import SquareSite.Upper.FieldWeights
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Low-Memory Chunked Zero-Tree Orbit Transport Checker

Refactors `OrbitTransport.checkStepCert` to avoid building giant `Tree16K` reduction traces
inside a single `decide +kernel` call:
1. Pre-grouped mask fibers `grp : List (List ℕ)` per orbit, verified once per `TileKind` via
   pigeonhole (strictly increasing within each fiber, all `< 65536`, all mapping to orbit `i`,
   total length `65536`), so `∑_{m ∈ grp[i]} w(m) = ∑_{orb(m) = i} w(m)` with zero tree updates.
2. Source marginals & `partLe` verified directly per 512-orbit chunk by comparing
   `∑_{m ∈ grpS[i]} wS(m) == ∑_{(j, flip, w) ∈ flows[i]} w` with zero tree allocations.
3. Target marginals verified in 512-orbit bands using depth-3 `Tree512` (~1,500–2,200 updates
   per band theorem), keeping kernel RAM under ~200 MB per module.
-/

@[expose] public section

open Classical BigOperators
open SquareSite.Upper.Block4x4 SquareSite.Upper.OrbitTransport SquareSite.Upper.FieldWeights

namespace SquareSite.Upper.ChunkedCert

/-! ### Depth-3 `Tree512` accumulation & equality -/

def Tree512.zero : Tree512 :=
  let z1 := N8.fill (0 : ℕ)
  let z2 := N8.fill z1
  N8.fill z2

def Tree512.addAt (t : Tree512) (i v : ℕ) : Tree512 :=
  N8.modify t (i >>> 6) fun t1 ↦
    N8.modify t1 ((i >>> 3) &&& 7) fun t2 ↦
      N8.modify t2 (i &&& 7) (· + v)

def Tree512.beq (t1 t2 : Tree512) : Bool :=
  N8.all2 (N8.all2 (N8.all2 (· == ·))) t1 t2

private theorem N8_get_fill' {α : Type} (v : α) (i : ℕ) : (N8.fill v).get i = v := by
  unfold N8.fill N8.get; rcases i with _ | _ | _ | _ | _ | _ | _ | _ <;> rfl

private theorem N8_get_modify' {α : Type} (t : N8 α) (i j : ℕ) (hi : i < 8) (hj : j < 8) (f : α → α) :
    (t.modify i f).get j = if i = j then f (t.get j) else t.get j := by
  rcases t with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  interval_cases i <;> interval_cases j <;> rfl

private theorem N8_all2_spec' {α : Type} {p : α → α → Bool} {t1 t2 : N8 α}
    (h : N8.all2 p t1 t2 = true) (i : ℕ) (hi : i < 8) : p (t1.get i) (t2.get i) = true := by
  rcases t1 with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases t2 with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  simp only [N8.all2, Bool.and_eq_true] at h
  interval_cases i <;> simp only [N8.get] <;> tauto

private theorem N8_all2_intro {α : Type} {p : α → α → Bool} {t1 t2 : N8 α}
    (h : ∀ i < 8, p (t1.get i) (t2.get i) = true) : N8.all2 p t1 t2 = true := by
  rcases t1 with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases t2 with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  simp only [N8.all2, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨h 0 (by omega), h 1 (by omega)⟩, h 2 (by omega)⟩, h 3 (by omega)⟩,
    h 4 (by omega)⟩, h 5 (by omega)⟩, h 6 (by omega)⟩, h 7 (by omega)⟩

private theorem N4_all2_intro {α : Type} {p : α → α → Bool} {t1 t2 : N4 α}
    (h : ∀ i < 4, p (t1.get i) (t2.get i) = true) : N4.all2 p t1 t2 = true := by
  rcases t1 with ⟨a0, a1, a2, a3⟩; rcases t2 with ⟨b0, b1, b2, b3⟩
  simp only [N4.all2, Bool.and_eq_true]
  exact ⟨⟨⟨h 0 (by omega), h 1 (by omega)⟩, h 2 (by omega)⟩, h 3 (by omega)⟩

theorem Tree16K.beq_of_get_eq {t1 t2 : Tree16K} (h : ∀ i < 16384, t1.get i = t2.get i) :
    Tree16K.beq t1 t2 = true := by
  unfold Tree16K.beq
  refine N4_all2_intro fun i4 hi4 ↦ N8_all2_intro fun i3 hi3 ↦ N8_all2_intro fun i2 hi2 ↦
    N8_all2_intro fun i1 hi1 ↦ N8_all2_intro fun i0 hi0 ↦ ?_
  let idx := i4 * 4096 + i3 * 512 + i2 * 64 + i1 * 8 + i0
  have hidx : idx < 16384 := by omega
  have heq := h idx hidx
  have hs4 : idx >>> 12 = i4 := by rw [Nat.shiftRight_eq_div_pow]; norm_num; omega
  have hs3 : (idx >>> 9) &&& 7 = i3 := by
    rw [Nat.and_two_pow_sub_one_eq_mod _ 3, Nat.shiftRight_eq_div_pow]; norm_num; omega
  have hs2 : (idx >>> 6) &&& 7 = i2 := by
    rw [Nat.and_two_pow_sub_one_eq_mod _ 3, Nat.shiftRight_eq_div_pow]; norm_num; omega
  have hs1 : (idx >>> 3) &&& 7 = i1 := by
    rw [Nat.and_two_pow_sub_one_eq_mod _ 3, Nat.shiftRight_eq_div_pow]; norm_num; omega
  have hs0 : idx &&& 7 = i0 := by
    rw [Nat.and_two_pow_sub_one_eq_mod _ 3]; norm_num; omega
  unfold Tree16K.get at heq
  rw [hs4, hs3, hs2, hs1, hs0] at heq
  exact beq_iff_eq.mpr heq

theorem Tree512.get_zero (i : ℕ) : Tree512.zero.get i = 0 := by
  unfold Tree512.zero Tree512.get
  simp [N8_get_fill']

theorem Tree512.get_addAt (t : Tree512) (i j v : ℕ) (hi : i < 512) (hj : j < 512) :
    (Tree512.addAt t i v).get j = if i = j then t.get j + v else t.get j := by
  have hi2 : i >>> 6 < 8 := by rw [Nat.shiftRight_eq_div_pow]; norm_num; omega
  have hj2 : j >>> 6 < 8 := by rw [Nat.shiftRight_eq_div_pow]; norm_num; omega
  have hand7 : ∀ x, x &&& 7 < 8 := fun x ↦ by have : x &&& 7 ≤ 7 := Nat.and_le_right; omega
  unfold Tree512.get Tree512.addAt
  rw [N8_get_modify' _ _ _ hi2 hj2]
  by_cases h2 : i >>> 6 = j >>> 6
  · rw [ite_eq_left h2, N8_get_modify' _ _ _ (hand7 _) (hand7 _)]
    by_cases h1 : ((i >>> 3) &&& 7) = ((j >>> 3) &&& 7)
    · rw [ite_eq_left h1, N8_get_modify' _ _ _ (hand7 _) (hand7 _)]
      by_cases h0 : (i &&& 7) = (j &&& 7)
      · have hij : i = j := by
          have hb : ∀ x, x < 512 →
              x = (x >>> 6) * 64 + ((x >>> 3) &&& 7) * 8 + (x &&& 7) := by
            intro x hx
            have hm : ∀ y, y &&& 7 = y % 8 := fun y ↦ by
              simpa using Nat.and_two_pow_sub_one_eq_mod y 3
            simp only [hm, Nat.shiftRight_eq_div_pow]; norm_num; omega
          rw [hb i hi, hb j hj, h2, h1, h0]
        rw [ite_eq_left h0, ite_eq_left hij]
      · have hne : i ≠ j := fun h ↦ h0 (by rw [h])
        rw [ite_eq_right h0, ite_eq_right hne]
    · have hne : i ≠ j := fun h ↦ h1 (by rw [h])
      rw [ite_eq_right h1, ite_eq_right hne]
  · have hne : i ≠ j := fun h ↦ h2 (by rw [h])
    rw [ite_eq_right h2, ite_eq_right hne]

theorem Tree512.eq_of_beq {t1 t2 : Tree512} (h : Tree512.beq t1 t2 = true)
    (i : ℕ) (hi : i < 512) : t1.get i = t2.get i := by
  have hi2 : i >>> 6 < 8 := by rw [Nat.shiftRight_eq_div_pow]; norm_num; omega
  have hand7 : ∀ x, x &&& 7 < 8 := fun x ↦ by have : x &&& 7 ≤ 7 := Nat.and_le_right; omega
  have h1 := N8_all2_spec' h (i >>> 6) hi2
  have h2 := N8_all2_spec' h1 ((i >>> 3) &&& 7) (hand7 _)
  have h3 := N8_all2_spec' h2 (i &&& 7) (hand7 _)
  exact beq_iff_eq.mp h3

/-! ### Orbit mask-fiber partition verification (pigeonhole, zero trees!) -/

/-- Check that a list of masks is strictly increasing, all `< 65536`, and all map to orbit `i`. -/
def checkFiberGo (orbTbl : Tree4K) (i : ℕ) (lb : ℕ) (hasLb : Bool) : List ℕ → Bool
  | [] => true
  | m :: rest =>
    (!hasLb || (lb < m)) && (m < 65536) && (orbLookup orbTbl m == i) &&
      checkFiberGo orbTbl i m true rest

def checkFiber (orbTbl : Tree4K) (i : ℕ) (ms : List ℕ) : Bool :=
  checkFiberGo orbTbl i 0 false ms

/-- Check a chunk of orbit fibers starting at orbit index `start`, returning the total mask count
if all fibers are valid, or `none` on failure. -/
def checkGroupChunk (orbTbl : Tree4K) (start : ℕ) : List (List ℕ) → Option ℕ
  | [] => some 0
  | ms :: rest =>
    if checkFiber orbTbl start ms then
      match checkGroupChunk orbTbl (start + 1) rest with
      | none => none
      | some c => some (ms.length + c)
    else none

private theorem checkFiberGo_spec {orbTbl : Tree4K} {i lb : ℕ} {hasLb : Bool} {ms : List ℕ}
    (h : checkFiberGo orbTbl i lb hasLb ms = true) :
    ms.Nodup ∧ (∀ m ∈ ms, m < 65536 ∧ orbLookup orbTbl m = i ∧ (hasLb = true → lb < m)) := by
  induction ms generalizing lb hasLb with
  | nil => simp
  | cons m rest ih =>
    unfold checkFiberGo at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      beq_iff_eq] at h
    obtain ⟨⟨⟨hlb, hlt⟩, horb⟩, hrest⟩ := h
    obtain ⟨hnodup, hmem⟩ := ih hrest
    refine ⟨List.nodup_cons.mpr ⟨fun hm ↦ ?_, hnodup⟩, ?_⟩
    · have := (hmem m hm).2.2 rfl; omega
    · intro x hx; simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'
      · refine ⟨hlt, horb, fun ht ↦ ?_⟩
        rcases hlb with hf | hlt'
        · rw [ht] at hf; cases hf
        · exact hlt'
      · obtain ⟨hx1, hx2, hx3⟩ := hmem x hx'
        refine ⟨hx1, hx2, fun ht ↦ ?_⟩
        rcases hlb with hf | hlt'
        · rw [ht] at hf; cases hf
        · have := hx3 rfl; omega

private theorem checkGroupChunk_spec {orbTbl : Tree4K} {start : ℕ} {ch : List (List ℕ)} {cnt : ℕ}
    (h : checkGroupChunk orbTbl start ch = some cnt) :
    (∀ k (hk : k < ch.length),
      (ch[k]'hk).Nodup ∧ ∀ m ∈ ch[k]'hk, m < 65536 ∧ orbLookup orbTbl m = start + k) ∧
    (ch.map List.length).sum = cnt := by
  induction ch generalizing start cnt with
  | nil =>
    simp only [checkGroupChunk, Option.some.injEq] at h
    subst h; simp
  | cons ms rest ih =>
    unfold checkGroupChunk at h
    by_cases hf : checkFiber orbTbl start ms = true
    · rw [ite_eq_left hf] at h
      cases hrest : checkGroupChunk orbTbl (start + 1) rest with
      | none => rw [hrest] at h; cases h
      | some c =>
        rw [hrest] at h; cases h
        obtain ⟨h1, h2⟩ := checkFiberGo_spec hf
        obtain ⟨hr1, hr2⟩ := ih hrest
        refine ⟨fun k hk ↦ ?_, by simp [hr2]⟩
        cases k with
        | zero =>
          simp only [List.getElem_cons_zero, Nat.add_zero]
          exact ⟨h1, fun m hm ↦ ⟨(h2 m hm).1, (h2 m hm).2.1⟩⟩
        | succ k' =>
          simp only [List.getElem_cons_succ]
          have := hr1 k' (by simp at hk; omega)
          simpa [show start + 1 + k' = start + (k' + 1) by omega] using this
    · rw [ite_eq_right hf] at h; cases h

/-- Validated partition of `Fin 65536` into orbit fibers `fibers : List (List ℕ)` of length `nOrbs`. -/
structure OrbitFibersValid (nOrbs : ℕ) (orbTbl : Tree4K) (fibers : List (List ℕ)) : Prop where
  len_eq : fibers.length = nOrbs
  fibers_nodup : ∀ i (hi : i < fibers.length), (fibers[i]'hi).Nodup
  fibers_spec : ∀ i (hi : i < fibers.length), ∀ m ∈ fibers[i]'hi, m < 65536 ∧ orbLookup orbTbl m = i
  total_eq : (fibers.map List.length).sum = 65536

private theorem getElem_flatten_512' {α : Type} (chunks : List (List α))
    (hLe : ∀ c (hc : c < chunks.length), (chunks[c]'hc).length ≤ 512)
    (h512 : ∀ c (hc : c + 1 < chunks.length), (chunks[c]'(by omega)).length = 512)
    (i : ℕ) (hi : i < chunks.flatten.length) :
    ∃ (hc : i / 512 < chunks.length) (hr : i % 512 < (chunks[i / 512]'hc).length),
      chunks.flatten[i]'hi = (chunks[i / 512]'hc)[i % 512]'hr := by
  induction chunks generalizing i with
  | nil => simp at hi
  | cons ch rest ih =>
    simp only [List.flatten_cons] at hi ⊢
    by_cases hlt : i < ch.length
    · have hlen : ch.length ≤ 512 := hLe 0 (by simp)
      have hd : i / 512 = 0 := Nat.div_eq_of_lt (by omega)
      have hm : i % 512 = i := Nat.mod_eq_of_lt (by omega)
      have hc0 : i / 512 < (ch :: rest).length := by rw [hd]; simp
      have hr0 : i % 512 < ((ch :: rest)[i / 512]'hc0).length := by
        simp only [hd, List.getElem_cons_zero, hm]; exact hlt
      refine ⟨hc0, hr0, ?_⟩
      rw [List.getElem_append_left hlt]
      simp only [hd, hm, List.getElem_cons_zero]
    · cases rest with
      | nil => simp at hi; omega
      | cons r0 rs =>
        have hch : ch.length = 512 := by have := h512 0 (by simp); simpa using this
        have hi' : i - 512 < (r0 :: rs).flatten.length := by
          rw [List.length_append, hch] at hi; omega
        have hLe' : ∀ c (hc : c < (r0 :: rs).length), ((r0 :: rs)[c]'hc).length ≤ 512 :=
          fun c hc ↦ hLe (c + 1) (by simp at hc ⊢; omega)
        have h512' : ∀ c (hc : c + 1 < (r0 :: rs).length), ((r0 :: rs)[c]'(by omega)).length = 512 :=
          fun c hc ↦ h512 (c + 1) (by simp at hc ⊢; omega)
        obtain ⟨hc', hr', heq⟩ := ih hLe' h512' (i - 512) hi'
        have hd : i / 512 = (i - 512) / 512 + 1 := by omega
        have hm : i % 512 = (i - 512) % 512 := by omega
        have hc_goal : i / 512 < (ch :: r0 :: rs).length := by
          rw [hd]; simp only [List.length_cons] at hc' ⊢; omega
        have hidx1 : (ch :: r0 :: rs)[i / 512]'hc_goal = (r0 :: rs)[(i - 512) / 512]'hc' := by
          simp only [hd, List.getElem_cons_succ]
        have hr_goal : i % 512 < ((ch :: r0 :: rs)[i / 512]'hc_goal).length := by
          rw [hidx1, hm]; exact hr'
        refine ⟨hc_goal, hr_goal, ?_⟩
        rw [List.getElem_append_right (by omega)]
        simp only [hch]
        rw [heq]
        simp only [hd, hm, List.getElem_cons_succ]

/-- Build `OrbitFibersValid` from 512-orbit chunk checks! -/
theorem orbitFibersValid_of_512_chunks {nOrbs : ℕ} {orbTbl : Tree4K}
    {chunks : List (List (List ℕ))} {counts : List ℕ}
    (hlen_eq : chunks.flatten.length = nOrbs)
    (hcnt_len : counts.length = chunks.length)
    (hsum_counts : counts.sum = 65536)
    (hLe : ∀ c (hc : c < chunks.length), (chunks[c]'hc).length ≤ 512)
    (h512 : ∀ c (hc : c + 1 < chunks.length), (chunks[c]'(by omega)).length = 512)
    (hchk : ∀ c (hc : c < chunks.length),
      checkGroupChunk orbTbl (c * 512) (chunks[c]'hc) = some (counts[c]'(hcnt_len ▸ hc))) :
    OrbitFibersValid nOrbs orbTbl chunks.flatten := by
  refine ⟨hlen_eq, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hc, hr, heq⟩ := getElem_flatten_512' chunks hLe h512 i hi
    rw [heq]
    exact ((checkGroupChunk_spec (hchk (i / 512) hc)).1 (i % 512) hr).1
  · intro i hi m hm
    obtain ⟨hc, hr, heq⟩ := getElem_flatten_512' chunks hLe h512 i hi
    rw [heq] at hm
    have := ((checkGroupChunk_spec (hchk (i / 512) hc)).1 (i % 512) hr).2 m hm
    simpa [show i / 512 * 512 + i % 512 = i by omega] using this
  · rw [List.map_flatten, List.sum_flatten]
    have hmap_eq : chunks.map (fun ch ↦ (ch.map List.length).sum) = counts := by
      apply List.ext_getElem (by simp [hcnt_len])
      intro c h1 h2
      simp only [List.getElem_map]
      exact (checkGroupChunk_spec (hchk c (by simpa using h1))).2
    rw [List.map_map]; exact (congrArg List.sum hmap_eq).trans hsum_counts

/-- Pigeonhole theorem: for any validated `OrbitFibersValid` and any weight function `w : ℕ → ℕ`,
the sum of `w` over fiber `i` equals `∑_{m : Fin 65536, orbLookup orbTbl m = i} w m`! -/
theorem fiber_sum_eq_orbit_sum {nOrbs : ℕ} {orbTbl : Tree4K} {fibers : List (List ℕ)}
    (hf : OrbitFibersValid nOrbs orbTbl fibers) (w : ℕ → ℕ) (i : ℕ) (hi : i < nOrbs) :
    ((fibers[i]'(hf.len_eq ▸ hi)).foldl (fun acc m ↦ acc + w m) 0) =
      ∑ m : Fin 65536, if orbLookup orbTbl m.val = i then w m.val else 0 := by
  have hfold : ∀ (l : List ℕ) (init : ℕ), l.foldl (fun acc m ↦ acc + w m) init = init + (l.map w).sum := by
    intro l; induction l with
    | nil => intro init; simp
    | cons x xs ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  rw [hfold, zero_add]
  let S (j : Fin fibers.length) : Finset (Fin 65536) :=
    ((fibers[j.val]'j.isLt).attach.map fun x ↦ ⟨x.val, (hf.fibers_spec j.val j.isLt x.val x.property).1⟩).toFinset
  have hS_mem : ∀ (j : Fin fibers.length) (m : Fin 65536), m ∈ S j ↔ m.val ∈ fibers[j.val]'j.isLt := by
    intro j m
    simp only [S, List.mem_toFinset, List.mem_map, List.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨v, hv, hEq⟩; cases hEq; exact hv
    · intro hm; exact ⟨m.val, hm, Fin.ext rfl⟩
  have hS_card : ∀ j : Fin fibers.length, (S j).card = (fibers[j.val]'j.isLt).length := by
    intro j
    have hnd : ((fibers[j.val]'j.isLt).attach.map
        fun x ↦ (⟨x.val, (hf.fibers_spec j.val j.isLt x.val x.property).1⟩ : Fin 65536)).Nodup := by
      refine List.Nodup.map (fun a b h ↦ Subtype.ext (congrArg Fin.val h)) ?_
      exact (hf.fibers_nodup j.val j.isLt).attach
    rw [List.toFinset_card_of_nodup hnd, List.length_map, List.length_attach]
  have hS_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin fibers.length)) S := by
    intro j1 _ j2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro m hm1 hm2
    have h1 := (hf.fibers_spec j1.val j1.isLt m.val ((hS_mem j1 m).mp hm1)).2
    have h2 := (hf.fibers_spec j2.val j2.isLt m.val ((hS_mem j2 m).mp hm2)).2
    exact hne (Fin.ext (h1.symm.trans h2))
  have hunion_card : (Finset.univ.biUnion S).card = 65536 := by
    rw [Finset.card_biUnion hS_disj]
    simp_rw [hS_card]
    have hsum_len : (∑ j : Fin fibers.length, (fibers[j.val]'j.isLt).length) = (fibers.map List.length).sum := by
      clear S hS_mem hS_card hS_disj hf
      induction fibers with
      | nil => simp
      | cons a rest ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons, Fin.sum_univ_succ,
          Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, ih]
    rw [hsum_len, hf.total_eq]
  have hunion_eq : Finset.univ.biUnion S = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa using hunion_card)
  let iFin : Fin fibers.length := ⟨i, hf.len_eq ▸ hi⟩
  have hS_eq_filter : S iFin = Finset.univ.filter (fun m : Fin 65536 ↦ orbLookup orbTbl m.val = i) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hm; exact (hf.fibers_spec i (hf.len_eq ▸ hi) m.val ((hS_mem iFin m).mp hm)).2
    · intro horb
      have hm_u : m ∈ Finset.univ.biUnion S := by rw [hunion_eq]; exact Finset.mem_univ m
      obtain ⟨j, _, hmj⟩ := Finset.mem_biUnion.mp hm_u
      have hj := (hf.fibers_spec j.val j.isLt m.val ((hS_mem j m).mp hmj)).2
      have hji : j = iFin := Fin.ext (hj.symm.trans horb)
      exact hji ▸ hmj
  rw [← Finset.sum_filter, ← hS_eq_filter]
  have hnd : ((fibers[iFin.val]'iFin.isLt).attach.map
      fun x ↦ (⟨x.val, (hf.fibers_spec iFin.val iFin.isLt x.val x.property).1⟩ : Fin 65536)).Nodup := by
    refine List.Nodup.map (fun a b h ↦ Subtype.ext (congrArg Fin.val h)) ?_
    exact (hf.fibers_nodup iFin.val iFin.isLt).attach
  rw [List.sum_toFinset _ hnd, List.map_map]
  congr 1
  simp [Function.comp_def, iFin]

/-! ### Chunked source-marginal & `partLe` checker + banded `Tree512` target-marginal checker -/

def checkSrcArcs (nT : ℕ) (rS : List ℕ) (repT : PartTree) (massS accW : ℕ) :
    List (ℕ × Bool × ℕ) → Bool
  | [] => accW == massS
  | (j, flip, w) :: rest =>
    if (j < nT) && partLe rS (if flip then tauPart (repT.get j) else repT.get j) then
      checkSrcArcs nT rS repT massS (accW + w) rest
    else false

def checkSrcChunk (nT : ℕ) (repS repT : PartTree) (wS_int : ℕ → ℕ)
    (start : ℕ) : List (List ℕ) → List (List (ℕ × Bool × ℕ)) → Bool
  | [], [] => true
  | fS :: fRest, arcs :: aRest =>
    let rS := repS.get start
    let massS := fS.foldl (fun acc m ↦ acc + wS_int m) 0
    checkSrcArcs nT rS repT massS 0 arcs && checkSrcChunk nT repS repT wS_int (start + 1) fRest aRest
  | _, _ => false

def accumTgtBandArcs (band : ℕ) (tAcc : Tree512) : List (ℕ × Bool × ℕ) → Tree512
  | [] => tAcc
  | (j, _, w) :: rest =>
    if j >>> 9 == band then
      accumTgtBandArcs band (Tree512.addAt tAcc (j &&& 511) w) rest
    else
      accumTgtBandArcs band tAcc rest

def accumTgtBandChunk (band : ℕ) (tAcc : Tree512) : List (List (ℕ × Bool × ℕ)) → Tree512
  | [] => tAcc
  | arcs :: rest => accumTgtBandChunk band (accumTgtBandArcs band tAcc arcs) rest

def accumTgtBandAll (band : ℕ) (tAcc : Tree512) : List (List (List (ℕ × Bool × ℕ))) → Tree512
  | [] => tAcc
  | ch :: rest => accumTgtBandAll band (accumTgtBandChunk band tAcc ch) rest

def buildTgtBandExpected (wT_int : ℕ → ℕ) (idx : ℕ) (acc : Tree512) : List (List ℕ) → Tree512
  | [] => acc
  | fT :: rest =>
    let massT := fT.foldl (fun s m ↦ s + wT_int m) 0
    buildTgtBandExpected wT_int (idx + 1) (Tree512.addAt acc idx massT) rest

def checkTgtBand (band : ℕ) (wT_int : ℕ → ℕ)
    (tgtFiberBand : List (List ℕ)) (allSrcFlowChunks : List (List (List (ℕ × Bool × ℕ)))) : Bool :=
  let got := accumTgtBandAll band Tree512.zero allSrcFlowChunks
  let exp := buildTgtBandExpected wT_int 0 Tree512.zero tgtFiberBand
  Tree512.beq got exp

def flattenGroupedGo (i : ℕ) : List (List (ℕ × Bool × ℕ)) → List (ℕ × ℕ × Bool × ℕ)
  | [] => []
  | arcs :: rest => arcs.map (fun ⟨j, fl, w⟩ ↦ (i, j, fl, w)) ++ flattenGroupedGo (i + 1) rest

def flattenGroupedFlows (chunks : List (List (List (ℕ × Bool × ℕ)))) : List (ℕ × ℕ × Bool × ℕ) :=
  flattenGroupedGo 0 chunks.flatten

/-! ### Algebraic proofs connecting chunked checks to `OrbitTransport.checkStepCert` -/

private theorem checkSrcArcs_spec {nT : ℕ} {rS : List ℕ} {repT : PartTree} {massS accW : ℕ}
    {arcs : List (ℕ × Bool × ℕ)} (h : checkSrcArcs nT rS repT massS accW arcs = true) :
    (∀ a ∈ arcs, a.1 < nT ∧ partLe rS (if a.2.1 then tauPart (repT.get a.1) else repT.get a.1) = true) ∧
    accW + (arcs.map (fun a ↦ a.2.2)).sum = massS := by
  induction arcs generalizing accW with
  | nil => simp [checkSrcArcs] at h; exact ⟨by simp, by simpa using h⟩
  | cons a rest ih =>
    rcases a with ⟨j, fl, w⟩
    unfold checkSrcArcs at h
    by_cases hc : ((decide (j < nT)) && partLe rS (if fl then tauPart (repT.get j) else repT.get j)) = true
    · rw [ite_eq_left hc] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hrest, hsum⟩ := ih h
      refine ⟨fun x hx ↦ ?_, by simp only [List.map_cons, List.sum_cons]; omega⟩
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx'; exact hc; exact hrest x hx'
    · rw [ite_eq_right hc] at h; cases h

private theorem checkSrcChunk_spec {nT : ℕ} {repS repT : PartTree} {wS_int : ℕ → ℕ}
    {start : ℕ} {fs : List (List ℕ)} {as : List (List (ℕ × Bool × ℕ))}
    (h : checkSrcChunk nT repS repT wS_int start fs as = true) :
    fs.length = as.length ∧
    ∀ k (hk : k < fs.length) (hka : k < as.length),
      (∀ a ∈ as[k]'hka, a.1 < nT ∧
        partLe (repS.get (start + k)) (if a.2.1 then tauPart (repT.get a.1) else repT.get a.1) = true) ∧
      ((as[k]'hka).map (fun a ↦ a.2.2)).sum = (fs[k]'hk).foldl (fun acc m ↦ acc + wS_int m) 0 := by
  induction fs generalizing start as with
  | nil =>
    cases as with
    | nil => simp
    | cons _ _ => simp [checkSrcChunk] at h
  | cons fS fRest ih =>
    cases as with
    | nil => simp [checkSrcChunk] at h
    | cons arcs aRest =>
      unfold checkSrcChunk at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨ha1, ha2⟩ := checkSrcArcs_spec h1
      obtain ⟨hlen, hrest⟩ := ih h2
      refine ⟨by simp [hlen], fun k hk hka ↦ ?_⟩
      cases k with
      | zero =>
        simp only [List.getElem_cons_zero, Nat.add_zero]
        exact ⟨ha1, by simpa using ha2⟩
      | succ k' =>
        simp only [List.getElem_cons_succ]
        have := hrest k' (by simp at hk; omega) (by simp at hka; omega)
        simpa [show start + 1 + k' = start + (k' + 1) by omega] using this

private theorem accumTgtBandArcs_get (band : ℕ) (tAcc : Tree512) (arcs : List (ℕ × Bool × ℕ))
    (r : ℕ) (hr : r < 512) :
    (accumTgtBandArcs band tAcc arcs).get r =
      tAcc.get r + (arcs.map (fun a ↦ if a.1 = band * 512 + r then a.2.2 else 0)).sum := by
  induction arcs generalizing tAcc with
  | nil => simp [accumTgtBandArcs]
  | cons a rest ih =>
    rcases a with ⟨j, fl, w⟩
    unfold accumTgtBandArcs
    by_cases hb : (j >>> 9 == band) = true
    · rw [ite_eq_left hb, ih]
      have hband : j / 512 = band := by
        have := beq_iff_eq.mp hb; rw [Nat.shiftRight_eq_div_pow] at this; norm_num at this; exact this
      have hmod : j &&& 511 = j % 512 := by
        simpa using Nat.and_two_pow_sub_one_eq_mod j 9
      have hlt : j &&& 511 < 512 := by rw [hmod]; exact Nat.mod_lt j (by omega)
      rw [Tree512.get_addAt tAcc (j &&& 511) r w hlt hr]
      have hiff : (j &&& 511 = r) ↔ (j = band * 512 + r) := by rw [hmod]; omega
      simp only [List.map_cons, List.sum_cons]
      by_cases he : j = band * 512 + r
      · rw [ite_eq_left (hiff.mpr he), ite_eq_left he]; omega
      · rw [ite_eq_right (fun h ↦ he (hiff.mp h)), ite_eq_right he]; omega
    · rw [ite_eq_right hb, ih]
      have hne : j ≠ band * 512 + r := by
        intro heq; apply hb; rw [beq_iff_eq, Nat.shiftRight_eq_div_pow]; norm_num; omega
      simp only [List.map_cons, List.sum_cons, ite_eq_right hne]; omega

private theorem accumTgtBandChunk_get (band : ℕ) (tAcc : Tree512) (ch : List (List (ℕ × Bool × ℕ)))
    (r : ℕ) (hr : r < 512) :
    (accumTgtBandChunk band tAcc ch).get r =
      tAcc.get r + (ch.flatten.map (fun a ↦ if a.1 = band * 512 + r then a.2.2 else 0)).sum := by
  induction ch generalizing tAcc with
  | nil => simp [accumTgtBandChunk]
  | cons arcs rest ih =>
    unfold accumTgtBandChunk
    rw [ih, accumTgtBandArcs_get band tAcc arcs r hr, List.flatten_cons, List.map_append, List.sum_append]
    omega

private theorem accumTgtBandAll_get (band : ℕ) (tAcc : Tree512)
    (all : List (List (List (ℕ × Bool × ℕ)))) (r : ℕ) (hr : r < 512) :
    (accumTgtBandAll band tAcc all).get r =
      tAcc.get r + (all.flatten.flatten.map (fun a ↦ if a.1 = band * 512 + r then a.2.2 else 0)).sum := by
  induction all generalizing tAcc with
  | nil => simp [accumTgtBandAll]
  | cons ch rest ih =>
    unfold accumTgtBandAll
    rw [ih, accumTgtBandChunk_get band tAcc ch r hr, List.flatten_cons, List.flatten_append,
        List.map_append, List.sum_append]
    omega

private theorem buildTgtBandExpected_get (wT_int : ℕ → ℕ) (idx : ℕ) (acc : Tree512)
    (fs : List (List ℕ)) (hlen : idx + fs.length ≤ 512) (r : ℕ) (hr : r < 512) :
    (buildTgtBandExpected wT_int idx acc fs).get r =
      acc.get r + if h : idx ≤ r ∧ r < idx + fs.length then
        (fs[r - idx]'(by omega)).foldl (fun s m ↦ s + wT_int m) 0
      else 0 := by
  induction fs generalizing idx acc with
  | nil => simp [buildTgtBandExpected]
  | cons fT rest ih =>
    unfold buildTgtBandExpected
    rw [ih (idx + 1) _ (by simp at hlen ⊢; omega)]
    rw [Tree512.get_addAt acc idx r _ (by simp at hlen; omega) hr]
    by_cases hEq : idx = r
    · subst hEq
      have hnot : ¬ (idx + 1 ≤ idx ∧ idx < idx + 1 + rest.length) := by omega
      have hyes : idx ≤ idx ∧ idx < idx + (fT :: rest).length := by simp
      rw [ite_eq_left rfl, dite_eq_right hnot, dite_eq_left hyes]; simp
    · rw [ite_eq_right hEq]
      by_cases hr' : idx + 1 ≤ r ∧ r < idx + 1 + rest.length
      · have hyes : idx ≤ r ∧ r < idx + (fT :: rest).length := by simp; omega
        rw [dite_eq_left hr', dite_eq_left hyes]
        have hsub : r - idx = (r - (idx + 1)) + 1 := by omega
        simp [hsub]
      · have hno : ¬ (idx ≤ r ∧ r < idx + (fT :: rest).length) := by simp; omega
        rw [dite_eq_right hr', dite_eq_right hno]

private theorem checkFlowList_of_valid {nS nT : ℕ} (hnS : nS ≤ 16384) (hnT : nT ≤ 16384)
    {repS repT : PartTree} (srcAcc tgtAcc : Tree16K) (arcs : List (ℕ × ℕ × Bool × ℕ))
    (hvalid : ∀ a ∈ arcs, a.1 < nS ∧ a.2.1 < nT ∧
      partLe (repS.get a.1) (if a.2.2.1 then tauPart (repT.get a.2.1) else repT.get a.2.1) = true) :
    ∃ sOut tOut, checkFlowList nS nT repS repT srcAcc tgtAcc arcs = some (sOut, tOut) ∧
      (∀ i < 16384, sOut.get i = srcAcc.get i + (arcs.map (fun a ↦ if a.1 = i then a.2.2.2 else 0)).sum) ∧
      (∀ j < 16384, tOut.get j = tgtAcc.get j + (arcs.map (fun a ↦ if a.2.1 = j then a.2.2.2 else 0)).sum) := by
  induction arcs generalizing srcAcc tgtAcc with
  | nil => exact ⟨srcAcc, tgtAcc, rfl, by simp, by simp⟩
  | cons a rest ih =>
    rcases a with ⟨ai, aj, afl, aw⟩
    obtain ⟨hai, haj, hple⟩ := hvalid (ai, aj, afl, aw) (by simp)
    dsimp only at hai haj hple
    have hcond : ((decide (ai < nS) && decide (aj < nT)) &&
        partLe (repS.get ai) (if afl then tauPart (repT.get aj) else repT.get aj)) = true := by
      simp [hai, haj, hple]
    obtain ⟨sOut, tOut, hfl, hs, ht⟩ := ih (srcAcc.addAt ai aw) (tgtAcc.addAt aj aw)
      (fun x hx ↦ hvalid x (by simp [hx]))
    refine ⟨sOut, tOut, ?_, ?_, ?_⟩
    · dsimp only [checkFlowList]; rw [ite_eq_left hcond]; exact hfl
    · intro i hi
      rw [hs i hi, Tree16K.get_addAt srcAcc ai i aw (by omega) hi]
      simp only [List.map_cons, List.sum_cons]
      split_ifs <;> omega
    · intro j hj
      rw [ht j hj, Tree16K.get_addAt tgtAcc aj j aw (by omega) hj]
      simp only [List.map_cons, List.sum_cons]
      split_ifs <;> omega

private theorem flattenGroupedGo_src_sum (start : ℕ) (groups : List (List (ℕ × Bool × ℕ))) (i : ℕ) :
    ((flattenGroupedGo start groups).map (fun a ↦ if a.1 = i then a.2.2.2 else 0)).sum =
      if h : start ≤ i ∧ i < start + groups.length then
        ((groups[i - start]'(by omega)).map (fun a ↦ a.2.2)).sum
      else 0 := by
  induction groups generalizing start with
  | nil => simp [flattenGroupedGo]
  | cons arcs rest ih =>
    unfold flattenGroupedGo
    rw [List.map_append, List.sum_append, ih (start + 1), List.map_map]
    by_cases hEq : start = i
    · subst hEq
      have hnot : ¬ (start + 1 ≤ start ∧ start < start + 1 + rest.length) := by omega
      have hyes : start ≤ start ∧ start < start + (arcs :: rest).length := by simp
      rw [dite_eq_right hnot, dite_eq_left hyes, add_zero]
      simp [Function.comp_def]
    · have hzero : (arcs.map (fun a : ℕ × Bool × ℕ ↦ if start = i then a.2.2 else 0)).sum = 0 := by
        simp [hEq]
      change (arcs.map (fun a : ℕ × Bool × ℕ ↦ if start = i then a.2.2 else 0)).sum + _ = _
      rw [hzero, zero_add]
      by_cases hr' : start + 1 ≤ i ∧ i < start + 1 + rest.length
      · have hyes : start ≤ i ∧ i < start + (arcs :: rest).length := by simp; omega
        rw [dite_eq_left hr', dite_eq_left hyes]
        have hsub : i - start = (i - (start + 1)) + 1 := by omega
        simp [hsub]
      · have hno : ¬ (start ≤ i ∧ i < start + (arcs :: rest).length) := by simp; omega
        rw [dite_eq_right hr', dite_eq_right hno]

private theorem flattenGroupedGo_tgt_sum (start : ℕ) (groups : List (List (ℕ × Bool × ℕ))) (j : ℕ) :
    ((flattenGroupedGo start groups).map (fun a ↦ if a.2.1 = j then a.2.2.2 else 0)).sum =
      (groups.flatten.map (fun a ↦ if a.1 = j then a.2.2 else 0)).sum := by
  induction groups generalizing start with
  | nil => simp [flattenGroupedGo]
  | cons arcs rest ih =>
    unfold flattenGroupedGo
    rw [List.map_append, List.sum_append, ih (start + 1), List.flatten_cons, List.map_append,
        List.sum_append, List.map_map]
    rfl

private theorem accumOrbitsGo_get' (orbTbl : Tree4K) (w_int : ℕ → ℕ)
    (hbound : ∀ m < 65536, orbLookup orbTbl m < 16384)
    (m rem : ℕ) (hm : m + rem ≤ 65536) (acc : Tree16K) (i : ℕ) (hi : i < 16384) :
    (accumOrbitsGo orbTbl w_int m rem acc).get i =
      acc.get i + ∑ k ∈ Finset.Ico m (m + rem), if orbLookup orbTbl k = i then w_int k else 0 := by
  induction rem generalizing m acc with
  | zero => simp [accumOrbitsGo]
  | succ r ih =>
    unfold accumOrbitsGo
    rw [ih (m + 1) (by omega) (acc.addAt (orbLookup orbTbl m) (w_int m))]
    rw [Tree16K.get_addAt acc (orbLookup orbTbl m) i (w_int m) (hbound m (by omega)) hi]
    have hico : Finset.Ico m (m + (r + 1)) = insert m (Finset.Ico (m + 1) (m + 1 + r)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hico, Finset.sum_insert (by simp)]
    split_ifs <;> omega

private theorem accumOrbits_get' (orbTbl : Tree4K) (w_int : ℕ → ℕ)
    (hbound : ∀ m < 65536, orbLookup orbTbl m < 16384) (i : ℕ) (hi : i < 16384) :
    (accumOrbits orbTbl w_int).get i =
      ∑ m : Fin 65536, if orbLookup orbTbl m.val = i then w_int m.val else 0 := by
  unfold accumOrbits
  rw [accumOrbitsGo_get' orbTbl w_int hbound 0 65536 (by omega) Tree16K.zero i hi,
      Tree16K.get_zero, zero_add]
  refine Finset.sum_bij (fun k hk ↦ ⟨k, (Finset.mem_Ico.mp hk).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Fin.val h)
    (fun m _ ↦ ⟨m.val, Finset.mem_Ico.mpr ⟨Nat.zero_le _, m.isLt⟩, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- **Low-RAM Reflection Theorem**: lifts chunked zero-tree source checks + banded `Tree512`
target checks directly to `ValidMaskCoupling kS kT wS wT` via `validMaskCoupling_of_cert`. -/
theorem validMaskCoupling_of_chunked
    {kS kT : TileKind} (hmp : ∀ i : Fin 16, isMultiPort kS i = isMultiPort kT i)
    {nS nT : ℕ} (hnS : nS ≤ 16384) (hnT : nT ≤ 16384)
    {orbS orbT : Tree4K} {repS repT : PartTree}
    (hOrbS : OrbitTableValid kS nS orbS repS)
    (hOrbT : OrbitTableValid kT nT orbT repT)
    {fibSChunks fibTChunks : List (List (List ℕ))}
    (hFibS : OrbitFibersValid nS orbS fibSChunks.flatten)
    (hFibT : OrbitFibersValid nT orbT fibTChunks.flatten)
    {D : ℕ} (hD : 0 < D)
    {wS_int wT_int : ℕ → ℕ}
    (hS_tau : ∀ m : Fin 65536, wS_int (tauFin m).val = wS_int m.val)
    (hT_tau : ∀ m : Fin 65536, wT_int (tauFin m).val = wT_int m.val)
    (hS_tot : (∑ m : Fin 65536, wS_int m.val) = D)
    (hT_tot : (∑ m : Fin 65536, wT_int m.val) = D)
    {wS wT : Fin 65536 → ℝ}
    (hwS : ∀ m : Fin 65536, wS m = (wS_int m.val : ℝ) / (D : ℝ))
    (hwT : ∀ m : Fin 65536, wT m = (wT_int m.val : ℝ) / (D : ℝ))
    {flowChunks : List (List (List (ℕ × Bool × ℕ)))}
    (hSrcLen : flowChunks.length = fibSChunks.length)
    (hFibSLen : ∀ c (hc : c < fibSChunks.length), (fibSChunks[c]'hc).length ≤ 512)
    (hFibTLen : ∀ b (hb : b < fibTChunks.length), (fibTChunks[b]'hb).length ≤ 512)
    (hFibS512 : ∀ c (hc : c + 1 < fibSChunks.length), (fibSChunks[c]'(by omega)).length = 512)
    (hFibT512 : ∀ b (hb : b + 1 < fibTChunks.length), (fibTChunks[b]'(by omega)).length = 512)
    (hSrcOk : ∀ c (hc : c < fibSChunks.length),
      checkSrcChunk nT repS repT wS_int (c * 512) (fibSChunks[c]'hc) (flowChunks[c]'(hSrcLen ▸ hc)) = true)
    (hTgtOk : ∀ b (hb : b < fibTChunks.length),
      checkTgtBand b wT_int (fibTChunks[b]'hb) flowChunks = true) :
    ValidMaskCoupling kS kT wS wT := by
  have hflow_ch_len : ∀ c (hc : c < flowChunks.length),
      (flowChunks[c]'hc).length = (fibSChunks[c]'(hSrcLen ▸ hc)).length := fun c hc ↦
    (checkSrcChunk_spec (hSrcOk c (hSrcLen ▸ hc))).1.symm
  have hflow_flat_len : flowChunks.flatten.length = nS := by
    rw [← hFibS.len_eq, List.length_flatten, List.length_flatten]
    apply congrArg List.sum
    apply List.ext_getElem (by simp [hSrcLen])
    intro c h1 h2
    simp only [List.getElem_map]
    exact hflow_ch_len c (by simpa using h1)
  have hflow_le : ∀ c (hc : c < flowChunks.length), (flowChunks[c]'hc).length ≤ 512 := fun c hc ↦ by
    rw [hflow_ch_len c hc]; exact hFibSLen c (hSrcLen ▸ hc)
  have hflow_512 : ∀ c (hc : c + 1 < flowChunks.length), (flowChunks[c]'(by omega)).length = 512 := fun c hc ↦ by
    rw [hflow_ch_len c (by omega)]; exact hFibS512 c (by omega)
  let flatArcs := flattenGroupedFlows flowChunks
  -- 1. Every arc in `flatArcs` is valid
  have harcs_valid : ∀ a ∈ flatArcs, a.1 < nS ∧ a.2.1 < nT ∧
      partLe (repS.get a.1) (if a.2.2.1 then tauPart (repT.get a.2.1) else repT.get a.2.1) = true := by
    have hgo : ∀ (start : ℕ) (gs : List (List (ℕ × Bool × ℕ))),
        (∀ k (hk : k < gs.length), start + k < nS ∧
          ∀ x ∈ gs[k]'hk, x.1 < nT ∧
            partLe (repS.get (start + k)) (if x.2.1 then tauPart (repT.get x.1) else repT.get x.1) = true) →
        ∀ a ∈ flattenGroupedGo start gs, a.1 < nS ∧ a.2.1 < nT ∧
          partLe (repS.get a.1) (if a.2.2.1 then tauPart (repT.get a.2.1) else repT.get a.2.1) = true := by
      intro start gs; induction gs generalizing start with
      | nil => simp [flattenGroupedGo]
      | cons g rest ih =>
        intro h a ha
        unfold flattenGroupedGo at ha
        simp only [List.mem_append, List.mem_map] at ha
        rcases ha with ⟨⟨j, fl, w⟩, hx, rfl⟩ | ha'
        · have h0 := h 0 (by simp)
          exact ⟨by simpa using h0.1, by simpa using h0.2 (j, fl, w) hx⟩
        · exact ih (start + 1) (fun k hk ↦ by
            have := h (k + 1) (by simp; omega)
            simpa [show start + 1 + k = start + (k + 1) by omega] using this) a ha'
    apply hgo 0 flowChunks.flatten
    intro k hk
    have hkS : k < nS := hflow_flat_len ▸ hk
    refine ⟨by omega, ?_⟩
    obtain ⟨hc, hr, heq⟩ := getElem_flatten_512' flowChunks hflow_le hflow_512 k hk
    rw [heq]
    have hsp := (checkSrcChunk_spec (hSrcOk (k / 512) (hSrcLen ▸ hc))).2 (k % 512)
      (by rw [← hflow_ch_len (k / 512) hc]; exact hr) hr
    intro x hx
    simpa [show k / 512 * 512 + k % 512 = k by omega] using hsp.1 x hx
  -- 2. Apply `checkFlowList_of_valid` to construct `(sOut, tOut)`
  obtain ⟨sOut, tOut, hfl, hsOut, htOut⟩ :=
    checkFlowList_of_valid hnS hnT Tree16K.zero Tree16K.zero flatArcs harcs_valid
  -- 3. Prove `checkStepCert ... [flatArcs] = true` algebraically!
  have hboundS : ∀ m < 65536, orbLookup orbS m < 16384 := fun m hm ↦
    lt_of_lt_of_le (hOrbS.2.2 ⟨m, hm⟩).1 hnS
  have hboundT : ∀ m < 65536, orbLookup orbT m < 16384 := fun m hm ↦
    lt_of_lt_of_le (hOrbT.2.2 ⟨m, hm⟩).1 hnT
  have hbeqS : Tree16K.beq sOut (accumOrbits orbS wS_int) = true := by
    apply Tree16K.beq_of_get_eq
    intro i hi
    rw [hsOut i hi, Tree16K.get_zero, zero_add, accumOrbits_get' orbS wS_int hboundS i hi]
    dsimp only [flatArcs, flattenGroupedFlows]
    rw [flattenGroupedGo_src_sum 0 flowChunks.flatten i]
    by_cases hiS : i < nS
    · have hyes : 0 ≤ i ∧ i < 0 + flowChunks.flatten.length := by rw [hflow_flat_len]; omega
      rw [dite_eq_left hyes, ← fiber_sum_eq_orbit_sum hFibS wS_int i hiS]
      simp only [Nat.sub_zero]
      obtain ⟨hcF, hrF, heqF⟩ := getElem_flatten_512' fibSChunks hFibSLen hFibS512 i (hFibS.len_eq ▸ hiS)
      obtain ⟨hcA, hrA, heqA⟩ := getElem_flatten_512' flowChunks hflow_le hflow_512 i (hflow_flat_len ▸ hiS)
      rw [heqF, heqA]
      exact ((checkSrcChunk_spec (hSrcOk (i / 512) hcF)).2 (i % 512) hrF hrA).2
    · have hno : ¬ (0 ≤ i ∧ i < 0 + flowChunks.flatten.length) := by rw [hflow_flat_len]; omega
      rw [dite_eq_right hno]
      symm; apply Finset.sum_eq_zero; intro m _
      have hm_lt := (hOrbS.2.2 m).1
      rw [ite_eq_right (by omega)]
  have hbeqT : Tree16K.beq tOut (accumOrbits orbT wT_int) = true := by
    apply Tree16K.beq_of_get_eq
    intro j hj
    rw [htOut j hj, Tree16K.get_zero, zero_add, accumOrbits_get' orbT wT_int hboundT j hj]
    dsimp only [flatArcs, flattenGroupedFlows]
    rw [flattenGroupedGo_tgt_sum 0 flowChunks.flatten j]
    by_cases hjT : j < nT
    · rw [← fiber_sum_eq_orbit_sum hFibT wT_int j hjT]
      obtain ⟨hb, hr, heqT⟩ := getElem_flatten_512' fibTChunks hFibTLen hFibT512 j (hFibT.len_eq ▸ hjT)
      have hband := Tree512.eq_of_beq (hTgtOk (j / 512) hb) (j % 512) (Nat.mod_lt j (by omega))
      rw [accumTgtBandAll_get (j / 512) Tree512.zero flowChunks (j % 512) (Nat.mod_lt j (by omega)),
          Tree512.get_zero, zero_add,
          buildTgtBandExpected_get wT_int 0 Tree512.zero (fibTChunks[j / 512]'hb)
            (by simpa using hFibTLen (j / 512) hb) (j % 512) (Nat.mod_lt j (by omega)),
          Tree512.get_zero, zero_add] at hband
      have hyes : 0 ≤ j % 512 ∧ j % 512 < 0 + (fibTChunks[j / 512]'hb).length := by omega
      rw [dite_eq_left hyes] at hband
      simp only [Nat.sub_zero] at hband
      rw [heqT, ← hband]
      simp [show j / 512 * 512 + j % 512 = j by omega]
    · -- `j ≥ nT`: every arc has `a.1 < nT` and every mask has `orbLookup orbT m < nT`, so both sides are 0!
      have hL : (flowChunks.flatten.flatten.map (fun a ↦ if a.1 = j then a.2.2 else 0)).sum = 0 := by
        apply List.sum_eq_zero; intro x hx
        simp only [List.mem_map] at hx; obtain ⟨a, ha, rfl⟩ := hx
        have ha_mem : ∃ i, (i, a.1, a.2.1, a.2.2) ∈ flatArcs := by
          have hmem_go : ∀ (st : ℕ) (gs : List (List (ℕ × Bool × ℕ))),
              a ∈ gs.flatten → ∃ i, (i, a.1, a.2.1, a.2.2) ∈ flattenGroupedGo st gs := by
            intro st gs; induction gs generalizing st with
            | nil => simp
            | cons g rest ih =>
              intro hm; simp only [List.flatten_cons, List.mem_append] at hm
              rcases hm with h1 | h2
              · exact ⟨st, by unfold flattenGroupedGo; exact List.mem_append_left _ (List.mem_map.mpr ⟨a, h1, rfl⟩)⟩
              · obtain ⟨i, hi⟩ := ih (st + 1) h2
                exact ⟨i, by unfold flattenGroupedGo; exact List.mem_append_right _ hi⟩
          exact hmem_go 0 flowChunks.flatten ha
        obtain ⟨i, hi_mem⟩ := ha_mem
        have ha_lt := (harcs_valid _ hi_mem).2.1
        dsimp only at ha_lt
        rw [ite_eq_right (by omega)]
      have hR : (∑ m : Fin 65536, if orbLookup orbT m.val = j then wT_int m.val else 0) = 0 := by
        apply Finset.sum_eq_zero; intro m _
        have hm_lt := (hOrbT.2.2 m).1
        rw [ite_eq_right (by omega)]
      rw [hL, hR]
  have hcert : checkStepCert nS nT orbS orbT repS repT wS_int wT_int [flatArcs] = true := by
    unfold checkStepCert checkFlowChunks
    rw [hfl]
    simp only [checkFlowChunks, hbeqS, hbeqT, Bool.and_self]
  exact validMaskCoupling_of_cert hmp hnS hnT hOrbS hOrbT hD hS_tau hT_tau hS_tot hT_tot hwS hwT hcert


/-! ### Packed-`Nat` Fibers & Flows (Low-RAM, GMP-Accelerated Checker)

Packs up to 32 16-bit masks per `Nat` word (`PackedFiber`) and up to 8 flow arcs per `Nat` word
(`PackedArcs`, with a 17-bit `bandMask` in `hdr = bandMask * 16 + cnt` so target-band scans skip
~85–90% of words in O(1)), then reduces directly to `validMaskCoupling_of_chunked` via unpacking.
-/

/-- Packed mask fiber: each `(cnt, word)` encodes `cnt` 16-bit masks in LSB-first order. -/
abbrev PackedFiber := List (ℕ × ℕ)

/-- Packed flow arcs for one source orbit: each `(hdr, word)` encodes `cnt = hdr % 16` arcs
(`j * 2 + flip` in low 16 bits, weight `w` above bit 16, each arc taking `arcMod = 2^arcBits`),
and `bandMask = hdr / 16` has bit `j / 512` set for every arc in `word`. -/
abbrev PackedArcs := List (ℕ × ℕ)

def unpackFiberWord : ℕ → ℕ → List ℕ
  | 0, _ => []
  | cnt + 1, w => Nat.mod w 65536 :: unpackFiberWord cnt (Nat.div w 65536)

def unpackFiber (pf : PackedFiber) : List ℕ :=
  (pf.map fun p ↦ unpackFiberWord p.1 p.2).flatten

def unpackFiberChunk (ch : List PackedFiber) : List (List ℕ) :=
  ch.map unpackFiber

def unpackFiberChunks (chs : List (List PackedFiber)) : List (List (List ℕ)) :=
  chs.map unpackFiberChunk

def unpackArcsWord (arcMod : ℕ) : ℕ → ℕ → List (ℕ × Bool × ℕ)
  | 0, _ => []
  | cnt + 1, word =>
    let arc := Nat.mod word arcMod
    let jf := Nat.mod arc 65536
    (Nat.div jf 2, Nat.beq (Nat.mod jf 2) 1, Nat.div arc 65536) ::
      unpackArcsWord arcMod cnt (Nat.div word arcMod)

def unpackArcs (arcMod : ℕ) (pa : PackedArcs) : List (ℕ × Bool × ℕ) :=
  (pa.map fun p ↦ unpackArcsWord arcMod (Nat.mod p.1 16) p.2).flatten

def unpackFlowChunk (arcMod : ℕ) (ch : List PackedArcs) : List (List (ℕ × Bool × ℕ)) :=
  ch.map (unpackArcs arcMod)

def unpackFlowChunks (arcMod : ℕ) (chs : List (List PackedArcs)) :
    List (List (List (ℕ × Bool × ℕ))) :=
  chs.map (unpackFlowChunk arcMod)

/-! #### Fast packed fiber partition checking -/

def checkFiberWordGo (orbTbl : Tree4K) (i lb : ℕ) (hasLb : Bool) : ℕ → ℕ → Option (ℕ × Bool)
  | 0, _ => some (lb, hasLb)
  | cnt + 1, word =>
    let m := Nat.mod word 65536
    if (!hasLb || Nat.blt lb m) && Nat.beq (orbLookup orbTbl m) i then
      checkFiberWordGo orbTbl i m true cnt (Nat.div word 65536)
    else none

def checkPackedFiberGo (orbTbl : Tree4K) (i lb : ℕ) (hasLb : Bool) (acc : ℕ) : PackedFiber → Option ℕ
  | [] => some acc
  | (cnt, word) :: rest =>
    match checkFiberWordGo orbTbl i lb hasLb cnt word with
    | none => none
    | some (lb', hasLb') =>
      checkPackedFiberGo orbTbl i lb' hasLb' (Nat.add acc cnt) rest

def checkPackedGroupChunkGo (orbTbl : Tree4K) (start acc : ℕ) : List PackedFiber → Option ℕ
  | [] => some acc
  | pf :: rest =>
    match checkPackedFiberGo orbTbl start 0 false 0 pf with
    | none => none
    | some len =>
      checkPackedGroupChunkGo orbTbl (Nat.add start 1) (Nat.add acc len) rest

def checkPackedGroupChunk (orbTbl : Tree4K) (start : ℕ) (ch : List PackedFiber) : Option ℕ :=
  checkPackedGroupChunkGo orbTbl start 0 ch

private theorem unpackFiberWord_length (cnt w : ℕ) : (unpackFiberWord cnt w).length = cnt := by
  induction cnt generalizing w with
  | zero => rfl
  | succ n ih => simp [unpackFiberWord, ih]

private theorem checkFiberWordGo_sound {orbTbl : Tree4K} {i lb lb' : ℕ} {hasLb hasLb' : Bool}
    {cnt word : ℕ} (h : checkFiberWordGo orbTbl i lb hasLb cnt word = some (lb', hasLb')) :
    ∀ rest, checkFiberGo orbTbl i lb' hasLb' rest = true →
      checkFiberGo orbTbl i lb hasLb (unpackFiberWord cnt word ++ rest) = true := by
  induction cnt generalizing lb hasLb word with
  | zero =>
    unfold checkFiberWordGo at h
    injection h with hpair
    cases hpair
    intro rest hrest; simpa [unpackFiberWord] using hrest
  | succ n ih =>
    unfold checkFiberWordGo at h
    dsimp only at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.blt_eq, Nat.beq_eq] at hc
      intro rest hrest
      have hsub := ih h rest hrest
      unfold unpackFiberWord
      rw [List.cons_append]
      unfold checkFiberGo
      have hm_lt : Nat.mod word 65536 < 65536 := Nat.mod_lt word (by omega)
      have hcond1 : (!hasLb || decide (lb < Nat.mod word 65536)) = true := by
        rcases hc.1 with h1 | h2
        · simp [h1]
        · simp [h2]
      simp [hcond1, hm_lt, hc.2, hsub]
    · cases h

private theorem checkPackedFiberGo_sound {orbTbl : Tree4K} {i lb : ℕ} {hasLb : Bool}
    {acc : ℕ} {pf : PackedFiber} {total : ℕ}
    (h : checkPackedFiberGo orbTbl i lb hasLb acc pf = some total) :
    checkFiberGo orbTbl i lb hasLb (unpackFiber pf) = true ∧ acc + (unpackFiber pf).length = total := by
  induction pf generalizing lb hasLb acc with
  | nil =>
    unfold checkPackedFiberGo at h
    injection h with h0; subst h0
    exact ⟨rfl, by simp [unpackFiber]⟩
  | cons p rest ih =>
    rcases p with ⟨cnt, word⟩
    unfold checkPackedFiberGo at h
    cases h1 : checkFiberWordGo orbTbl i lb hasLb cnt word with
    | none => rw [h1] at h; cases h
    | some st =>
      rcases st with ⟨lb', hasLb'⟩
      rw [h1] at h
      dsimp only at h
      obtain ⟨hrest_ok, hrest_len⟩ := ih h
      have hok := checkFiberWordGo_sound h1 (unpackFiber rest) hrest_ok
      refine ⟨?_, ?_⟩
      · simpa [unpackFiber] using hok
      · simp only [unpackFiber, List.map_cons, List.flatten_cons, List.length_append, unpackFiberWord_length]
        change acc + cnt + (List.map (fun p ↦ unpackFiberWord p.1 p.2) rest).flatten.length = total at hrest_len
        omega

private theorem checkPackedGroupChunkGo_sound {orbTbl : Tree4K} {start acc total : ℕ}
    {ch : List PackedFiber}
    (h : checkPackedGroupChunkGo orbTbl start acc ch = some total) :
    ∃ c, checkGroupChunk orbTbl start (unpackFiberChunk ch) = some c ∧ acc + c = total := by
  induction ch generalizing start acc with
  | nil =>
    unfold checkPackedGroupChunkGo at h
    injection h with h0; subst h0
    exact ⟨0, rfl, by omega⟩
  | cons pf rest ih =>
    unfold checkPackedGroupChunkGo at h
    cases h1 : checkPackedFiberGo orbTbl start 0 false 0 pf with
    | none => rw [h1] at h; cases h
    | some len =>
      rw [h1] at h
      dsimp only at h
      obtain ⟨hf_ok, hf_len⟩ := checkPackedFiberGo_sound h1
      obtain ⟨c', hrest_ok, hrest_sum⟩ := ih h
      dsimp only [unpackFiberChunk] at hrest_ok
      refine ⟨len + c', ?_, ?_⟩
      · unfold unpackFiberChunk checkGroupChunk
        simp only [List.map_cons]
        have hcf : checkFiber orbTbl start (unpackFiber pf) = true := hf_ok
        rw [ite_eq_left hcf, show start + 1 = Nat.add start 1 from rfl, hrest_ok]
        have hlen : (unpackFiber pf).length = len := by omega
        rw [hlen]
      · have hadd : Nat.add acc len = acc + len := rfl
        rw [hadd] at hrest_sum
        omega

theorem checkPackedGroupChunk_sound {orbTbl : Tree4K} {start c : ℕ} {ch : List PackedFiber}
    (h : checkPackedGroupChunk orbTbl start ch = some c) :
    checkGroupChunk orbTbl start (unpackFiberChunk ch) = some c := by
  obtain ⟨c', h1, h2⟩ := checkPackedGroupChunkGo_sound h
  have : c' = c := by omega
  rwa [this] at h1

theorem orbitFibersValid_of_packed_512_chunks {nOrbs : ℕ} {orbTbl : Tree4K}
    {chunks : List (List PackedFiber)} {counts : List ℕ}
    (hlen : (chunks.map List.length).sum = nOrbs)
    (hcnt_len : counts.length = chunks.length)
    (hcnt_sum : counts.sum = 65536)
    (hle : ∀ c (hc : c < chunks.length), (chunks[c]'hc).length ≤ 512)
    (h512 : ∀ c (hc : c + 1 < chunks.length), (chunks[c]'(by omega)).length = 512)
    (hchk : ∀ c (hc : c < chunks.length),
      checkPackedGroupChunk orbTbl (c * 512) (chunks[c]'hc) = some (counts[c]'(hcnt_len ▸ hc))) :
    OrbitFibersValid nOrbs orbTbl (unpackFiberChunks chunks).flatten := by
  refine orbitFibersValid_of_512_chunks (counts := counts) ?_ ?_ hcnt_sum ?_ ?_ ?_
  · rw [List.length_flatten, unpackFiberChunks, List.map_map]
    simpa [Function.comp_def, unpackFiberChunk] using hlen
  · simpa [unpackFiberChunks] using hcnt_len
  · intro c hc
    have hc' : c < chunks.length := by simpa [unpackFiberChunks] using hc
    simpa [unpackFiberChunks, unpackFiberChunk] using hle c hc'
  · intro c hc
    have hc' : c + 1 < chunks.length := by simpa [unpackFiberChunks] using hc
    simpa [unpackFiberChunks, unpackFiberChunk] using h512 c hc'
  · intro c hc
    have hc' : c < chunks.length := by simpa [unpackFiberChunks] using hc
    have h1 := checkPackedGroupChunk_sound (hchk c hc')
    simpa [unpackFiberChunks] using h1

/-! #### Fast packed fiber summation & source/target checkers -/

def sumFiberWord (w : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | cnt + 1, word, acc =>
    sumFiberWord w cnt (Nat.div word 65536) (Nat.add acc (w (Nat.mod word 65536)))

def sumPackedFiber (w : ℕ → ℕ) (pf : PackedFiber) : ℕ :=
  pf.foldl (fun acc p ↦ sumFiberWord w p.1 p.2 acc) 0

private theorem sumFiberWord_eq (w1 w2 : ℕ → ℕ) (hw : ∀ m, w1 m = w2 m) (cnt word acc : ℕ) :
    sumFiberWord w1 cnt word acc = (unpackFiberWord cnt word).foldl (fun s m ↦ s + w2 m) acc := by
  induction cnt generalizing word acc with
  | zero => rfl
  | succ n ih =>
    unfold sumFiberWord unpackFiberWord
    rw [List.foldl_cons, ih, hw]
    rfl

private theorem sumPackedFiber_eq (w1 w2 : ℕ → ℕ) (hw : ∀ m, w1 m = w2 m) (pf : PackedFiber) :
    sumPackedFiber w1 pf = (unpackFiber pf).foldl (fun s m ↦ s + w2 m) 0 := by
  unfold sumPackedFiber unpackFiber
  suffices ∀ acc, pf.foldl (fun a p ↦ sumFiberWord w1 p.1 p.2 a) acc =
      ((pf.map fun p ↦ unpackFiberWord p.1 p.2).flatten).foldl (fun s m ↦ s + w2 m) acc from this 0
  induction pf with
  | nil => intro acc; rfl
  | cons p rest ih =>
    intro acc
    simp only [List.foldl_cons, List.map_cons, List.flatten_cons, List.foldl_append]
    rw [sumFiberWord_eq w1 w2 hw, ih]

def checkSrcArcsWord (arcMod nT : ℕ) (repT : PartTree) (rS : List ℕ) (bandMask : ℕ) :
    ℕ → ℕ → ℕ → Option ℕ
  | 0, _, acc => some acc
  | cnt + 1, word, acc =>
    let arc := Nat.mod word arcMod
    let jf := Nat.mod arc 65536
    let j := Nat.div jf 2
    let fl := Nat.beq (Nat.mod jf 2) 1
    let w := Nat.div arc 65536
    if Nat.blt j nT &&
       Nat.beq (Nat.mod (Nat.div bandMask (Nat.pow 2 (Nat.div j 512))) 2) 1 &&
       partLe rS (if fl then tauPart (repT.get j) else repT.get j) then
      checkSrcArcsWord arcMod nT repT rS bandMask cnt (Nat.div word arcMod) (Nat.add acc w)
    else none

def checkSrcArcsPacked (arcMod nT : ℕ) (repT : PartTree) (rS : List ℕ) :
    PackedArcs → ℕ → Option ℕ
  | [], acc => some acc
  | (hdr, word) :: rest, acc =>
    match checkSrcArcsWord arcMod nT repT rS (Nat.div hdr 16) (Nat.mod hdr 16) word acc with
    | none => none
    | some acc' => checkSrcArcsPacked arcMod nT repT rS rest acc'

def checkSrcChunkPacked (arcMod nT : ℕ) (repS repT : PartTree) (wS : ℕ → ℕ)
    (start : ℕ) : List PackedFiber → List PackedArcs → Bool
  | [], [] => true
  | pf :: pfs, pa :: pas =>
    let expected := sumPackedFiber wS pf
    match checkSrcArcsPacked arcMod nT repT (repS.get start) pa 0 with
    | none => false
    | some got =>
      if Nat.beq got expected then
        checkSrcChunkPacked arcMod nT repS repT wS (Nat.add start 1) pfs pas
      else false
  | _, _ => false

/-- Pure `Nat`-primitive version of `Tree512.addAt`. -/
@[inline] def Tree512.addAtFast (t : Tree512) (i v : ℕ) : Tree512 :=
  N8.modify t (Nat.div i 64) fun t1 ↦
    N8.modify t1 (Nat.mod (Nat.div i 8) 8) fun t2 ↦
      N8.modify t2 (Nat.mod i 8) (fun x ↦ Nat.add x v)

private theorem Tree512.addAtFast_eq (t : Tree512) (i v : ℕ) :
    Tree512.addAtFast t i v = Tree512.addAt t i v := by
  unfold Tree512.addAtFast Tree512.addAt
  have h1 : i >>> 6 = Nat.div i 64 := by rw [Nat.shiftRight_eq_div_pow]; norm_num; rfl
  have h2 : (i >>> 3) &&& 7 = Nat.mod (Nat.div i 8) 8 := by
    rw [Nat.and_two_pow_sub_one_eq_mod _ 3, Nat.shiftRight_eq_div_pow]; norm_num; rfl
  have h3 : i &&& 7 = Nat.mod i 8 := by
    rw [Nat.and_two_pow_sub_one_eq_mod _ 3]; norm_num; rfl
  rw [h1, h2, h3]; rfl

def accumTgtBandWord (arcMod band : ℕ) (tAcc : Tree512) : ℕ → ℕ → Tree512
  | 0, _ => tAcc
  | cnt + 1, word =>
    let arc := Nat.mod word arcMod
    let j := Nat.div (Nat.mod arc 65536) 2
    if Nat.beq (Nat.div j 512) band then
      accumTgtBandWord arcMod band (Tree512.addAtFast tAcc (Nat.mod j 512) (Nat.div arc 65536)) cnt (Nat.div word arcMod)
    else
      accumTgtBandWord arcMod band tAcc cnt (Nat.div word arcMod)

def accumTgtBandPackedArcs (arcMod band bandDiv : ℕ) (tAcc : Tree512) : PackedArcs → Tree512
  | [] => tAcc
  | (hdr, word) :: rest =>
    if Nat.beq (Nat.mod (Nat.div hdr bandDiv) 2) 1 then
      accumTgtBandPackedArcs arcMod band bandDiv (accumTgtBandWord arcMod band tAcc (Nat.mod hdr 16) word) rest
    else
      accumTgtBandPackedArcs arcMod band bandDiv tAcc rest

def accumTgtBandPackedChunk (arcMod band bandDiv : ℕ) (tAcc : Tree512) :
    List PackedArcs → Tree512
  | [] => tAcc
  | pa :: rest =>
    accumTgtBandPackedChunk arcMod band bandDiv (accumTgtBandPackedArcs arcMod band bandDiv tAcc pa) rest

def accumTgtBandPackedAll (arcMod band bandDiv : ℕ) (tAcc : Tree512) :
    List (List PackedArcs) → Tree512
  | [] => tAcc
  | ch :: rest =>
    accumTgtBandPackedAll arcMod band bandDiv (accumTgtBandPackedChunk arcMod band bandDiv tAcc ch) rest

def buildTgtBandExpectedPacked (wT : ℕ → ℕ) (idx : ℕ) (acc : Tree512) :
    List PackedFiber → Tree512
  | [] => acc
  | pf :: rest =>
    let massT := sumPackedFiber wT pf
    buildTgtBandExpectedPacked wT (Nat.add idx 1) (Tree512.addAtFast acc idx massT) rest

def checkTgtBandPacked (arcMod band : ℕ) (wT : ℕ → ℕ)
    (tgtFiberBand : List PackedFiber) (allSrcFlowChunks : List (List PackedArcs)) : Bool :=
  let bandDiv := Nat.pow 2 (Nat.add band 4)
  let got := accumTgtBandPackedAll arcMod band bandDiv Tree512.zero allSrcFlowChunks
  let exp := buildTgtBandExpectedPacked wT 0 Tree512.zero tgtFiberBand
  Tree512.beq got exp

/-! #### Soundness bridge from packed checks to `validMaskCoupling_of_chunked` -/

/-- Invariant verified during `checkSrcChunkPacked`: every arc in `(hdr, word)` has its target
band bit `j / 512` set in `hdr / 16`. -/
private def WordBandValid (arcMod hdr word : ℕ) : Prop :=
  ∀ a ∈ unpackArcsWord arcMod (Nat.mod hdr 16) word,
    (Nat.div hdr 16) / 2 ^ (a.1 / 512) % 2 = 1

private def ChunkBandValid (arcMod : ℕ) (ch : List PackedArcs) : Prop :=
  ∀ pa ∈ ch, ∀ p ∈ pa, WordBandValid arcMod p.1 p.2

private theorem checkSrcArcsWord_sound {arcMod nT : ℕ} {repT : PartTree} {rS : List ℕ}
    {bandMask cnt word acc got : ℕ}
    (h : checkSrcArcsWord arcMod nT repT rS bandMask cnt word acc = some got) :
    (∀ a ∈ unpackArcsWord arcMod cnt word,
      a.1 < nT ∧ bandMask / 2 ^ (a.1 / 512) % 2 = 1 ∧
      partLe rS (if a.2.1 then tauPart (repT.get a.1) else repT.get a.1) = true) ∧
    ∀ massS rest, checkSrcArcs nT rS repT massS got rest = true →
      checkSrcArcs nT rS repT massS acc (unpackArcsWord arcMod cnt word ++ rest) = true := by
  induction cnt generalizing word acc with
  | zero =>
    unfold checkSrcArcsWord at h
    injection h with hEq; subst hEq
    exact ⟨by simp [unpackArcsWord], fun _ _ hr ↦ by simpa [unpackArcsWord] using hr⟩
  | succ n ih =>
    unfold checkSrcArcsWord at h
    dsimp only at h
    set arc := Nat.mod word arcMod
    set jf := Nat.mod arc 65536
    set j := Nat.div jf 2
    set fl := Nat.beq (Nat.mod jf 2) 1
    set w := Nat.div arc 65536
    by_cases hc : (Nat.blt j nT &&
        Nat.beq (Nat.mod (Nat.div bandMask (Nat.pow 2 (Nat.div j 512))) 2) 1 &&
        partLe rS (if fl then tauPart (repT.get j) else repT.get j)) = true
    · rw [ite_eq_left hc] at h
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hc
      obtain ⟨hrest_prop, hrest_chk⟩ := ih h
      refine ⟨?_, ?_⟩
      · intro a ha
        unfold unpackArcsWord at ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha'
        · exact ⟨hc.1.1, hc.1.2, hc.2⟩
        · exact hrest_prop a ha'
      · intro massS rest hrest
        unfold unpackArcsWord
        rw [List.cons_append]
        unfold checkSrcArcs
        have hcond : (decide (j < nT) &&
            partLe rS (if fl then tauPart (repT.get j) else repT.get j)) = true := by
          simp [hc.1.1, hc.2]
        change (if (decide (j < nT) &&
            partLe rS (if fl then tauPart (repT.get j) else repT.get j)) = true then
          checkSrcArcs nT rS repT massS (acc + w) (unpackArcsWord arcMod n (Nat.div word arcMod) ++ rest)
          else false) = true
        rw [ite_eq_left hcond]
        exact hrest_chk massS rest hrest
    · rw [ite_eq_right hc] at h; cases h

private theorem checkSrcArcsPacked_sound {arcMod nT : ℕ} {repT : PartTree} {rS : List ℕ}
    {pa : PackedArcs} {acc got : ℕ}
    (h : checkSrcArcsPacked arcMod nT repT rS pa acc = some got) :
    (∀ p ∈ pa, WordBandValid arcMod p.1 p.2) ∧
    checkSrcArcs nT rS repT got acc (unpackArcs arcMod pa) = true := by
  induction pa generalizing acc with
  | nil =>
    unfold checkSrcArcsPacked at h
    injection h with hEq; subst hEq
    exact ⟨by simp, by simp [unpackArcs, checkSrcArcs]⟩
  | cons p rest ih =>
    rcases p with ⟨hdr, word⟩
    unfold checkSrcArcsPacked at h
    cases h1 : checkSrcArcsWord arcMod nT repT rS (Nat.div hdr 16) (Nat.mod hdr 16) word acc with
    | none => rw [h1] at h; cases h
    | some acc' =>
      rw [h1] at h
      dsimp only at h
      obtain ⟨hword_prop, hword_chk⟩ := checkSrcArcsWord_sound h1
      obtain ⟨hrest_band, hrest_chk⟩ := ih h
      refine ⟨?_, ?_⟩
      · intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq'
        · exact fun a ha ↦ (hword_prop a ha).2.1
        · exact hrest_band q hq'
      · unfold unpackArcs
        simp only [List.map_cons, List.flatten_cons]
        exact hword_chk got (unpackArcs arcMod rest) hrest_chk

private theorem checkSrcChunkPacked_sound {arcMod nT : ℕ} {repS repT : PartTree}
    {wS_fast wS_int : ℕ → ℕ} (hwS : ∀ m, wS_fast m = wS_int m)
    {start : ℕ} {pfs : List PackedFiber} {pas : List PackedArcs}
    (h : checkSrcChunkPacked arcMod nT repS repT wS_fast start pfs pas = true) :
    ChunkBandValid arcMod pas ∧
    checkSrcChunk nT repS repT wS_int start (unpackFiberChunk pfs) (unpackFlowChunk arcMod pas) = true := by
  induction pfs generalizing start pas with
  | nil =>
    cases pas with
    | nil => exact ⟨by simp [ChunkBandValid], rfl⟩
    | cons _ _ => simp [checkSrcChunkPacked] at h
  | cons pf pfs' ih =>
    cases pas with
    | nil => simp [checkSrcChunkPacked] at h
    | cons pa pas' =>
      unfold checkSrcChunkPacked at h
      dsimp only at h
      cases h1 : checkSrcArcsPacked arcMod nT repT (repS.get start) pa 0 with
      | none => rw [h1] at h; cases h
      | some got =>
        rw [h1] at h
        dsimp only at h
        by_cases hbeq : Nat.beq got (sumPackedFiber wS_fast pf) = true
        · rw [ite_eq_left hbeq] at h
          have hgot : got = sumPackedFiber wS_fast pf := Nat.beq_eq.mp hbeq
          obtain ⟨hband_pa, hchk_pa⟩ := checkSrcArcsPacked_sound h1
          obtain ⟨hband_rest, hchk_rest⟩ := ih h
          refine ⟨?_, ?_⟩
          · intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx'
            · exact hband_pa
            · exact hband_rest x hx'
          · unfold unpackFiberChunk unpackFlowChunk checkSrcChunk
            simp only [List.map_cons, Bool.and_eq_true]
            have hmass : (unpackFiber pf).foldl (fun acc m ↦ acc + wS_int m) 0 = got := by
              rw [← sumPackedFiber_eq wS_fast wS_int hwS pf, hgot]
            rw [hmass]
            exact ⟨hchk_pa, hchk_rest⟩
        · rw [ite_eq_right hbeq] at h; cases h

private theorem accumTgtBandWord_eq (arcMod band : ℕ) (tAcc : Tree512) (cnt word : ℕ) :
    accumTgtBandWord arcMod band tAcc cnt word =
      accumTgtBandArcs band tAcc (unpackArcsWord arcMod cnt word) := by
  induction cnt generalizing tAcc word with
  | zero => rfl
  | succ n ih =>
    unfold accumTgtBandWord unpackArcsWord accumTgtBandArcs
    dsimp only
    set j := Nat.div (Nat.mod (Nat.mod word arcMod) 65536) 2
    have hdiv : (j >>> 9 == band) = Nat.beq (Nat.div j 512) band := by
      rw [Nat.shiftRight_eq_div_pow]; norm_num; rfl
    have hmod : j &&& 511 = Nat.mod j 512 := by
      rw [Nat.and_two_pow_sub_one_eq_mod _ 9]; norm_num; rfl
    rw [hdiv, hmod, Tree512.addAtFast_eq]
    split_ifs <;> exact ih _ _

private theorem accumTgtBandArcs_append (band : ℕ) (tAcc : Tree512)
    (l1 l2 : List (ℕ × Bool × ℕ)) :
    accumTgtBandArcs band tAcc (l1 ++ l2) =
      accumTgtBandArcs band (accumTgtBandArcs band tAcc l1) l2 := by
  induction l1 generalizing tAcc with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨j, fl, w⟩
    rw [List.cons_append]
    change (if (j >>> 9 == band) = true then accumTgtBandArcs band (Tree512.addAt tAcc (j &&& 511) w) (rest ++ l2) else accumTgtBandArcs band tAcc (rest ++ l2)) =
      accumTgtBandArcs band (if (j >>> 9 == band) = true then accumTgtBandArcs band (Tree512.addAt tAcc (j &&& 511) w) rest else accumTgtBandArcs band tAcc rest) l2
    split_ifs <;> exact ih _

private theorem accumTgtBandArcs_skip (band : ℕ) (tAcc : Tree512) (arcs : List (ℕ × Bool × ℕ))
    (hnone : ∀ a ∈ arcs, a.1 / 512 ≠ band) :
    accumTgtBandArcs band tAcc arcs = tAcc := by
  induction arcs generalizing tAcc with
  | nil => rfl
  | cons a rest ih =>
    rcases a with ⟨j, fl, w⟩
    unfold accumTgtBandArcs
    have hne : j / 512 ≠ band := hnone (j, fl, w) (by simp)
    have hfalse : (j >>> 9 == band) = false := by
      rw [beq_eq_false_iff_ne, Nat.shiftRight_eq_div_pow]; norm_num; exact hne
    rw [hfalse]; exact ih tAcc (fun x hx ↦ hnone x (by simp [hx]))

private theorem accumTgtBandPackedArcs_eq (arcMod band : ℕ) (tAcc : Tree512) (pa : PackedArcs)
    (hvalid : ∀ p ∈ pa, WordBandValid arcMod p.1 p.2) :
    accumTgtBandPackedArcs arcMod band (Nat.pow 2 (Nat.add band 4)) tAcc pa =
      accumTgtBandArcs band tAcc (unpackArcs arcMod pa) := by
  induction pa generalizing tAcc with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨hdr, word⟩
    unfold accumTgtBandPackedArcs unpackArcs
    simp only [List.map_cons, List.flatten_cons]
    rw [accumTgtBandArcs_append]
    have hrest : ∀ q ∈ rest, WordBandValid arcMod q.1 q.2 := fun q hq ↦ hvalid q (by simp [hq])
    by_cases hbit : Nat.beq (Nat.mod (Nat.div hdr (Nat.pow 2 (Nat.add band 4))) 2) 1 = true
    · rw [ite_eq_left hbit, accumTgtBandWord_eq]
      exact ih _ hrest
    · rw [ite_eq_right hbit]
      have hwb := hvalid (hdr, word) (by simp)
      have hbit0 : (Nat.div hdr 16) / 2 ^ band % 2 ≠ 1 := by
        intro h1
        apply hbit
        have hpow : Nat.pow 2 (Nat.add band 4) = 16 * 2 ^ band := by
          change 2 ^ (band + 4) = 16 * 2 ^ band
          rw [pow_add]; norm_num; ring
        have hdiv : Nat.div hdr (Nat.pow 2 (Nat.add band 4)) = (Nat.div hdr 16) / 2 ^ band := by
          rw [hpow]; change hdr / (16 * 2 ^ band) = hdr / 16 / 2 ^ band
          exact (Nat.div_div_eq_div_mul hdr 16 (2 ^ band)).symm
        rw [hdiv]
        exact Nat.beq_eq.mpr h1
      have hskip := accumTgtBandArcs_skip band tAcc (unpackArcsWord arcMod (Nat.mod hdr 16) word)
        (fun a ha heq ↦ hbit0 (by rw [← heq]; exact hwb a ha))
      rw [hskip]
      exact ih tAcc hrest

private theorem accumTgtBandPackedChunk_eq (arcMod band : ℕ) (tAcc : Tree512)
    (ch : List PackedArcs) (hvalid : ChunkBandValid arcMod ch) :
    accumTgtBandPackedChunk arcMod band (Nat.pow 2 (Nat.add band 4)) tAcc ch =
      accumTgtBandChunk band tAcc (unpackFlowChunk arcMod ch) := by
  induction ch generalizing tAcc with
  | nil => rfl
  | cons pa rest ih =>
    unfold accumTgtBandPackedChunk unpackFlowChunk accumTgtBandChunk
    simp only [List.map_cons]
    rw [accumTgtBandPackedArcs_eq arcMod band tAcc pa (hvalid pa (by simp))]
    exact ih _ (fun x hx ↦ hvalid x (by simp [hx]))

private theorem accumTgtBandPackedAll_eq (arcMod band : ℕ) (tAcc : Tree512)
    (all : List (List PackedArcs)) (hvalid : ∀ ch ∈ all, ChunkBandValid arcMod ch) :
    accumTgtBandPackedAll arcMod band (Nat.pow 2 (Nat.add band 4)) tAcc all =
      accumTgtBandAll band tAcc (unpackFlowChunks arcMod all) := by
  induction all generalizing tAcc with
  | nil => rfl
  | cons ch rest ih =>
    unfold accumTgtBandPackedAll unpackFlowChunks accumTgtBandAll
    simp only [List.map_cons]
    rw [accumTgtBandPackedChunk_eq arcMod band tAcc ch (hvalid ch (by simp))]
    exact ih _ (fun x hx ↦ hvalid x (by simp [hx]))

private theorem buildTgtBandExpectedPacked_eq (wT_fast wT_int : ℕ → ℕ)
    (hwT : ∀ m, wT_fast m = wT_int m) (idx : ℕ) (acc : Tree512) (pfs : List PackedFiber) :
    buildTgtBandExpectedPacked wT_fast idx acc pfs =
      buildTgtBandExpected wT_int idx acc (unpackFiberChunk pfs) := by
  induction pfs generalizing idx acc with
  | nil => rfl
  | cons pf rest ih =>
    unfold buildTgtBandExpectedPacked unpackFiberChunk buildTgtBandExpected
    simp only [List.map_cons]
    rw [sumPackedFiber_eq wT_fast wT_int hwT pf, Tree512.addAtFast_eq]
    exact ih _ _

/-- **Packed-`Nat` Low-RAM Reflection Theorem**: lifts packed-fiber & packed-flow checks
(with GMP-accelerated weight functions and O(1) target-band word skipping) directly to
`ValidMaskCoupling kS kT wS wT` via `validMaskCoupling_of_chunked`. -/
theorem validMaskCoupling_of_packed_chunked
    {kS kT : TileKind} (hmp : ∀ i : Fin 16, isMultiPort kS i = isMultiPort kT i)
    {nS nT : ℕ} (hnS : nS ≤ 16384) (hnT : nT ≤ 16384)
    {orbS orbT : Tree4K} {repS repT : PartTree}
    (hOrbS : OrbitTableValid kS nS orbS repS)
    (hOrbT : OrbitTableValid kT nT orbT repT)
    {fibSChunks fibTChunks : List (List PackedFiber)}
    (hFibS : OrbitFibersValid nS orbS (unpackFiberChunks fibSChunks).flatten)
    (hFibT : OrbitFibersValid nT orbT (unpackFiberChunks fibTChunks).flatten)
    {D : ℕ} (hD : 0 < D)
    {wS_int wT_int wS_fast wT_fast : ℕ → ℕ}
    (hwS_fast : ∀ m, wS_fast m = wS_int m)
    (hwT_fast : ∀ m, wT_fast m = wT_int m)
    (hS_tau : ∀ m : Fin 65536, wS_int (tauFin m).val = wS_int m.val)
    (hT_tau : ∀ m : Fin 65536, wT_int (tauFin m).val = wT_int m.val)
    (hS_tot : (∑ m : Fin 65536, wS_int m.val) = D)
    (hT_tot : (∑ m : Fin 65536, wT_int m.val) = D)
    {wS wT : Fin 65536 → ℝ}
    (hwS : ∀ m : Fin 65536, wS m = (wS_int m.val : ℝ) / (D : ℝ))
    (hwT : ∀ m : Fin 65536, wT m = (wT_int m.val : ℝ) / (D : ℝ))
    {arcMod : ℕ}
    {flowChunks : List (List PackedArcs)}
    (hSrcLen : flowChunks.length = fibSChunks.length)
    (hFibSLen : ∀ c (hc : c < fibSChunks.length), (fibSChunks[c]'hc).length ≤ 512)
    (hFibTLen : ∀ b (hb : b < fibTChunks.length), (fibTChunks[b]'hb).length ≤ 512)
    (hFibS512 : ∀ c (hc : c + 1 < fibSChunks.length), (fibSChunks[c]'(by omega)).length = 512)
    (hFibT512 : ∀ b (hb : b + 1 < fibTChunks.length), (fibTChunks[b]'(by omega)).length = 512)
    (hSrcOk : ∀ c (hc : c < fibSChunks.length),
      checkSrcChunkPacked arcMod nT repS repT wS_fast (c * 512)
        (fibSChunks[c]'hc) (flowChunks[c]'(hSrcLen ▸ hc)) = true)
    (hTgtOk : ∀ b (hb : b < fibTChunks.length),
      checkTgtBandPacked arcMod b wT_fast (fibTChunks[b]'hb) flowChunks = true) :
    ValidMaskCoupling kS kT wS wT := by
  have hAllBand : ∀ ch ∈ flowChunks, ChunkBandValid arcMod ch := by
    intro ch hch
    rw [List.mem_iff_getElem] at hch
    obtain ⟨c, hc, rfl⟩ := hch
    exact (checkSrcChunkPacked_sound hwS_fast (hSrcOk c (hSrcLen ▸ hc))).1
  refine validMaskCoupling_of_chunked hmp hnS hnT hOrbS hOrbT hFibS hFibT hD
    hS_tau hT_tau hS_tot hT_tot hwS hwT
    (flowChunks := unpackFlowChunks arcMod flowChunks) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa [unpackFlowChunks, unpackFiberChunks] using hSrcLen
  · intro c hc
    have hc' : c < fibSChunks.length := by simpa [unpackFiberChunks] using hc
    simpa [unpackFiberChunks, unpackFiberChunk] using hFibSLen c hc'
  · intro b hb
    have hb' : b < fibTChunks.length := by simpa [unpackFiberChunks] using hb
    simpa [unpackFiberChunks, unpackFiberChunk] using hFibTLen b hb'
  · intro c hc
    have hc' : c + 1 < fibSChunks.length := by simpa [unpackFiberChunks] using hc
    simpa [unpackFiberChunks, unpackFiberChunk] using hFibS512 c hc'
  · intro b hb
    have hb' : b + 1 < fibTChunks.length := by simpa [unpackFiberChunks] using hb
    simpa [unpackFiberChunks, unpackFiberChunk] using hFibT512 b hb'
  · intro c hc
    have hc' : c < fibSChunks.length := by simpa [unpackFiberChunks] using hc
    have h1 := (checkSrcChunkPacked_sound hwS_fast (hSrcOk c hc')).2
    simpa [unpackFiberChunks, unpackFlowChunks] using h1
  · intro b hb
    have hb' : b < fibTChunks.length := by simpa [unpackFiberChunks] using hb
    have h1 := hTgtOk b hb'
    dsimp only [checkTgtBandPacked] at h1
    rw [accumTgtBandPackedAll_eq arcMod b Tree512.zero flowChunks hAllBand,
        buildTgtBandExpectedPacked_eq wT_fast wT_int hwT_fast 0 Tree512.zero (fibTChunks[b]'hb')] at h1
    simpa [unpackFiberChunks, checkTgtBand] using h1

end SquareSite.Upper.ChunkedCert
