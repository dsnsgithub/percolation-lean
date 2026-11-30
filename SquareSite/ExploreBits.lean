module

public import SquareSite.Explore

/-! Bitmask version of the cluster exploration.

Sites of the domain are indexed by their position in a duplicate-free list `order`. The
explored open and closed sets are natural-number bitmasks, so every step of a kernel
evaluation uses only `Nat.testBit`, `Nat.land`, `Nat.lor` and powers of two, which the kernel
evaluates with GMP arithmetic. The result is proved equal to `animalSum`, hence to
`exitCost`. -/

@[expose] public section

open scoped BigOperators

namespace SquareSite.Bits

/-- Bitmask of the positions in `order` of the neighbours of `z`. -/
def maskOf (order : List Site) (z : Site) : ℕ :=
  ((List.finRange order.length).filter
    (fun i : Fin order.length ↦ decide (order.get i ∈ neighbors z))).foldr
    (fun (i : Fin order.length) (a : ℕ) ↦ a ||| 2 ^ i.val) 0

/-- Sites whose positions are set in the mask. -/
def decode (order : List Site) (K : ℕ) : Finset Site :=
  (((List.finRange order.length).filter
    (fun i : Fin order.length ↦ K.testBit i.val)).map order.get).toFinset

def frontierBit (adj : List ℕ) (K C : ℕ) {m : ℕ} (i : Fin m) : Bool :=
  !K.testBit i && !C.testBit i && (adj.getD i 0 &&& K != 0)

def leafCount (outs : List ℕ) (K : ℕ) : ℕ := (outs.filter (fun o ↦ o &&& K != 0)).length

def bexplore {R : Type*} [CommRing R] (m : ℕ) (adj outs : List ℕ) (p : R) :
    ℕ → ℕ → ℕ → R
  | 0, K, _ => (leafCount outs K : R)
  | n+1, K, C =>
    match (List.finRange m).find? (frontierBit adj K C) with
    | none => (leafCount outs K : R)
    | some i => p * bexplore m adj outs p n (K ||| 2 ^ (i : ℕ)) C +
        (1 - p) * bexplore m adj outs p n K (C ||| 2 ^ (i : ℕ))

/-- Checked side conditions tying the tables `adj` and `outs` to the domain. -/
structure Tables (order ext : List Site) (adj outs : List ℕ) : Prop where
  hNodup : order.Nodup
  hAdj : ∀ i : Fin order.length, adj.getD i 0 = maskOf order (order.get i)
  hExtNodup : ext.Nodup
  hExt : ext.toFinset = exits order.toFinset order.toFinset
  hOuts : outs = ext.map (maskOf order)

private theorem testBit_foldr {m : ℕ} (l : List (Fin m)) (j : ℕ) :
    (l.foldr (fun (i : Fin m) (a : ℕ) ↦ a ||| 2 ^ i.val) 0).testBit j = true ↔
      ∃ i ∈ l, i.val = j := by
  induction l with
  | nil => simp
  | cons i t ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow,
      decide_eq_true_eq]
    simp only [List.mem_cons, exists_eq_or_imp]
    exact or_comm

theorem testBit_maskOf (order : List Site) (z : Site) (j : ℕ) :
    (maskOf order z).testBit j = true ↔
      ∃ i : Fin order.length, (i : ℕ) = j ∧ order.get i ∈ neighbors z := by
  rw [maskOf, testBit_foldr]
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
  tauto

theorem mem_decode (order : List Site) (K : ℕ) (z : Site) :
    z ∈ decode order K ↔ ∃ i : Fin order.length, K.testBit i = true ∧ order.get i = z := by
  simp [decode]

theorem land_ne_zero (a b : ℕ) :
    (a &&& b != 0) = true ↔ ∃ i, a.testBit i = true ∧ b.testBit i = true := by
  simp only [bne_iff_ne, ne_eq]
  constructor
  · intro h
    by_contra hn
    push Not at hn
    apply h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases ha : a.testBit i
    · rfl
    · simpa using hn i ha
  · rintro ⟨i, ha, hb⟩ h
    have := Nat.testBit_and a b i
    rw [h, Nat.zero_testBit, ha, hb] at this
    simp at this

theorem maskOf_land (order : List Site) (z : Site) (K : ℕ) :
    (maskOf order z &&& K != 0) = true ↔ ∃ w ∈ decode order K, w ∈ neighbors z := by
  rw [land_ne_zero]
  simp only [testBit_maskOf, mem_decode]
  constructor
  · rintro ⟨j, ⟨i, rfl, hn⟩, hk⟩
    exact ⟨_, ⟨i, hk, rfl⟩, hn⟩
  · rintro ⟨w, ⟨i, hk, rfl⟩, hn⟩
    exact ⟨i, ⟨i, rfl, hn⟩, hk⟩

theorem decode_or (order : List Site) (K : ℕ) (i : Fin order.length) :
    decode order (K ||| 2 ^ (i : ℕ)) = insert (order.get i) (decode order K) := by
  ext z
  simp only [mem_decode, Finset.mem_insert, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj | hj, rfl⟩
    · exact Or.inr ⟨j, hj, rfl⟩
    · exact Or.inl (by rw [Fin.ext hj.symm])
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨i, Or.inr rfl, rfl⟩
    · exact ⟨j, Or.inl hj, rfl⟩

theorem get_mem_decode {order : List Site} (hnd : order.Nodup) (K : ℕ) (i : Fin order.length) :
    order.get i ∈ decode order K ↔ K.testBit i = true := by
  rw [mem_decode]
  constructor
  · rintro ⟨j, hj, he⟩
    rwa [← List.nodup_iff_injective_get.mp hnd he]
  · intro h
    exact ⟨i, h, rfl⟩

theorem decode_subset (order : List Site) (K : ℕ) : decode order K ⊆ order.toFinset := by
  intro z hz
  obtain ⟨i, _, rfl⟩ := (mem_decode order K z).mp hz
  exact List.mem_toFinset.mpr (List.get_mem _ _)

theorem leafCount_eq {order ext : List Site} {adj outs : List ℕ} (t : Tables order ext adj outs)
    (K : ℕ) : leafCount outs K = (exits order.toFinset (decode order K)).card := by
  have hset : exits order.toFinset (decode order K) =
      (ext.filter fun y ↦ (maskOf order y &&& K != 0)).toFinset := by
    ext y
    rw [List.mem_toFinset, List.mem_filter, ← List.mem_toFinset, t.hExt, maskOf_land]
    simp only [exits, Finset.mem_sdiff, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨w, hw, hn⟩, hd⟩
      exact ⟨⟨⟨w, decode_subset order K hw, hn⟩, hd⟩, w, hw, neighbors_symm hn⟩
    · rintro ⟨⟨_, hd⟩, w, hw, hn⟩
      exact ⟨⟨w, hw, neighbors_symm hn⟩, hd⟩
  rw [hset, List.toFinset_card_of_nodup (t.hExtNodup.filter _), leafCount, t.hOuts, List.filter_map,
    List.length_map]
  rfl

theorem bexplore_eq_animalSum {R : Type*} [CommRing R] {order ext : List Site} {adj outs : List ℕ}
    (t : Tables order ext adj outs) (p : R) (n : ℕ) :
    ∀ K C, ExploreInv order.toFinset (decode order K) (decode order C) →
      (order.toFinset \ (decode order K ∪ decode order C)).card ≤ n →
      bexplore order.length adj outs p n K C =
        animalSum order.toFinset (decode order K) (decode order C) p := by
  have none_case : ∀ K C, ExploreInv order.toFinset (decode order K) (decode order C) →
      (∀ i : Fin order.length, frontierBit adj K C i = false) →
      (leafCount outs K : R) = animalSum order.toFinset (decode order K) (decode order C) p := by
    intro K C inv hf
    rw [animalSum_base p inv, leafCount_eq t]
    intro v hv hvk hvc w hw hvw
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hv)
    have h := hf i
    simp only [frontierBit, Bool.and_eq_false_iff, Bool.not_eq_false', t.hAdj i] at h
    rw [get_mem_decode t.hNodup] at hvk hvc
    rcases h with (h | h) | h
    · exact hvk h
    · exact hvc h
    · have := (maskOf_land order (order.get i) K).mpr ⟨w, hw, neighbors_symm hvw⟩
      rw [this] at h
      exact Bool.false_ne_true h.symm
  induction n with
  | zero =>
    intro K C inv hn
    rw [bexplore]
    apply none_case K C inv
    intro i
    by_contra h
    simp only [frontierBit, Bool.not_eq_false, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hm : order.get i ∈ order.toFinset \ (decode order K ∪ decode order C) := by
      simp only [Finset.mem_sdiff, Finset.mem_union, get_mem_decode t.hNodup, List.mem_toFinset,
        List.get_mem, true_and]
      simp [h.1.1, h.1.2]
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hn)] at hm
    simp at hm
  | succ n ih =>
    intro K C inv hn
    rw [bexplore]
    split
    · rename_i hnone
      apply none_case K C inv
      intro i
      simpa using List.find?_eq_none.mp hnone i (List.mem_finRange i)
    · rename_i i hsome
      have hf := List.find?_some hsome
      simp only [frontierBit, Bool.and_eq_true, Bool.not_eq_true', t.hAdj i, maskOf_land] at hf
      obtain ⟨⟨hk, hc⟩, w, hw, hn'⟩ := hf
      set v := order.get i
      have hvk : v ∉ decode order K := by rw [get_mem_decode t.hNodup]; simp [hk]
      have hvc : v ∉ decode order C := by rw [get_mem_decode t.hNodup]; simp [hc]
      have hv : v ∈ order.toFinset := List.mem_toFinset.mpr (List.get_mem _ _)
      have hvw : v ∈ neighbors w := neighbors_symm hn'
      have hmem : v ∈ order.toFinset \ (decode order K ∪ decode order C) := by simp_all
      have hcard (s : Finset Site) (hs : order.toFinset \ s =
          (order.toFinset \ (decode order K ∪ decode order C)).erase v) :
          (order.toFinset \ s).card ≤ n := by
        rw [hs, Finset.card_erase_of_mem hmem]
        omega
      have e1 := ih (K ||| 2 ^ i.val) C (by rw [decode_or]; exact inv_open inv hv hvc hw hvw)
        (hcard _ (by rw [decode_or]; ext; simp [v]; tauto))
      have e2 := ih K (C ||| 2 ^ i.val) (by rw [decode_or]; exact inv_closed inv hv hvk hw hvw)
        (hcard _ (by rw [decode_or]; ext; simp [v]; tauto))
      rw [e1, e2, decode_or, decode_or, animalSum_step p inv hv hvk hvc hw hvw]

/-- The exit polynomial evaluated by the bitmask exploration. The first entry of `order`
must be the origin. -/
theorem exitCost_eq_bexplore {R : Type*} [CommRing R] {order ext : List Site} {adj outs : List ℕ}
    (t : Tables order ext adj outs) (h0 : order.head? = some (0,0)) (p : R) :
    exitCost order.toFinset p = p * bexplore order.length adj outs p order.length 1 0 := by
  have hpos : 0 < order.length := by
    cases order with
    | nil => simp at h0
    | cons _ _ => simp
  let i0 : Fin order.length := ⟨0, hpos⟩
  have hi0 : order.get i0 = (0,0) := by
    cases order with
    | nil => simp at h0
    | cons a l => simpa [i0] using h0
  have d1 : decode order 1 = {(0,0)} := by
    ext z
    rw [mem_decode, Finset.mem_singleton]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have : (i : ℕ) = 0 := by
        by_contra h
        rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow] at hi
        simp only [decide_eq_true_eq] at hi
        exact h hi.symm
      rw [← hi0]
      exact congrArg order.get (Fin.ext this)
    · rintro rfl
      exact ⟨i0, by simp [i0, Nat.testBit_zero], hi0⟩
  have d0 : decode order 0 = ∅ := by
    ext z
    simp [mem_decode]
  have hd : ((0,0) : Site) ∈ order.toFinset := by
    rw [← hi0]
    exact List.mem_toFinset.mpr (List.get_mem _ _)
  have inv : ExploreInv order.toFinset (decode order 1) (decode order 0) := by
    rw [d1, d0]
    exact ⟨singleton_rootedAnimal hd, Finset.empty_subset _⟩
  have fuel : (order.toFinset \ (decode order 1 ∪ decode order 0)).card ≤ order.length :=
    (Finset.card_le_card Finset.sdiff_subset).trans (List.toFinset_card_le _)
  rw [bexplore_eq_animalSum t p _ _ _ inv fuel, d1, d0, exitCost_eq_animalSum]

end SquareSite.Bits
