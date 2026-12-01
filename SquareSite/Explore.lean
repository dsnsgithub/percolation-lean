module

public import SquareSite.ExitGeometry

/-! A kernel-efficient evaluation of `exitCost`.

`exitCost d p` is defined as a sum over `rootedAnimals d`, a filter of `d.powerset`, so a
direct kernel evaluation costs `2 ^ d.card` cluster searches. Here the same polynomial is
computed by exploring the open cluster of the origin one boundary site at a time: each
step picks an undecided site of `d` adjacent to the current cluster and branches on it
being open (weight `p`) or closed (weight `1 - p`). The leaves are in bijection with the
rooted animals of `d`, so the cost is proportional to the number of animals times
`d.card`, not to `2 ^ d.card`. -/

@[expose] public section

open scoped BigOperators

namespace SquareSite

/-- Is `v` an undecided site adjacent to the current open cluster `k`? -/
def frontierTest (k c : Finset Site) (v : Site) : Bool :=
  decide (v ∉ k) && decide (v ∉ c) && decide (∃ w ∈ neighbors v, w ∈ k)

/-- Explore the origin cluster inside `order.toFinset`: `k` holds explored open sites,
`c` explored closed sites, and the fuel bounds the number of further branchings. -/
def explore {R : Type*} [CommRing R] (order : List Site) (p : R) :
    ℕ → Finset Site → Finset Site → R
  | 0, k, _ => ((exits order.toFinset k).card : R)
  | n+1, k, c =>
    match order.find? (frontierTest k c) with
    | none => ((exits order.toFinset k).card : R)
    | some v => p * explore order p n (insert v k) c + (1 - p) * explore order p n k (insert v c)

/-- The value computed by `explore` from the open origin. -/
def exploreCost {R : Type*} [CommRing R] (order : List Site) (p : R) : R :=
  p * explore order p order.length {(0,0)} ∅

end SquareSite

namespace SquareSite

/-- Closed sites of `d` adjacent to the animal `k`. -/
def boundaryIn (d k : Finset Site) : Finset Site := exposedSites d k \ k

/-- The part of the animal polynomial consistent with `k0` explored open and `c0` explored
closed, with the explored weights removed. -/
def animalSum {R : Type*} [CommRing R] (d k0 c0 : Finset Site) (p : R) : R :=
  ∑ k ∈ (rootedAnimals d).filter (fun k ↦ k0 ⊆ k ∧ Disjoint k c0),
    ((exits d k).card : R) * (p ^ (k.card - k0.card) * (1-p) ^ ((boundaryIn d k).card - c0.card))

theorem neighbors_symm {v w : Site} (h : w ∈ neighbors v) : v ∈ neighbors w := by
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at h ⊢
  omega

theorem mem_boundaryIn {d k : Finset Site} {b : Site} :
    b ∈ boundaryIn d k ↔ b ∈ d ∧ b ∉ k ∧ ∃ w ∈ k, b ∈ neighbors w := by
  simp only [boundaryIn, exposedSites, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter,
    Finset.mem_biUnion]
  constructor
  · rintro ⟨h | ⟨h, hd⟩, hk⟩
    · exact absurd h hk
    · exact ⟨hd, hk, h⟩
  · rintro ⟨hd, hk, h⟩
    exact ⟨Or.inr ⟨h, hd⟩, hk⟩

/-- Explored state: an honest rooted animal with closed sites on its boundary. -/
structure ExploreInv (d k c : Finset Site) : Prop where
  animal : k ∈ rootedAnimals d
  closed : c ⊆ boundaryIn d k

theorem animal_parts {d k : Finset Site} (hk : k ∈ rootedAnimals d) :
    k ⊆ d ∧ (0,0) ∈ k ∧ insideCluster k (fun _ ↦ true) = k := by
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp hk
  exact ⟨Finset.mem_powerset.mp h1, h2, h3⟩

private theorem animal_reach {k : Finset Site} (hk : insideCluster k (fun _ ↦ true) = k)
    {z : Site} (hz : z ∈ k) : BReach (fun v ↦ decide (v ∈ k) && true) z :=
  (insideCluster_iff k _ z).mp (hk.symm ▸ hz)

private theorem animal_of_reach {d k : Finset Site} (hkd : k ⊆ d) (h0 : (0,0) ∈ k)
    (hr : ∀ z ∈ k, BReach (fun v ↦ decide (v ∈ k) && true) z) : k ∈ rootedAnimals d := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hkd, h0, ?_⟩
  apply Finset.Subset.antisymm (insideCluster_subset _ _)
  exact fun z hz ↦ (insideCluster_iff k _ z).mpr (hr z hz)

private theorem insert_animal {d k : Finset Site} {v w : Site} (hk : k ∈ rootedAnimals d)
    (hv : v ∈ d) (hw : w ∈ k) (hvw : v ∈ neighbors w) : insert v k ∈ rootedAnimals d := by
  obtain ⟨hkd, h0, hcl⟩ := animal_parts hk
  have mono : ∀ z, (decide (z ∈ k) && true) = true → (decide (z ∈ insert v k) && true) = true := by
    intro z hz
    simp only [Bool.and_true, decide_eq_true_eq] at hz ⊢
    exact Finset.mem_insert_of_mem hz
  apply animal_of_reach (Finset.insert_subset hv hkd) (Finset.mem_insert_of_mem h0)
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact .step ((animal_reach hcl hw).mono_occupied mono) hvw (by simp)
  · exact (animal_reach hcl hz).mono_occupied mono

/-- With no undecided site adjacent to `k`, the only consistent animal is `k` itself. -/
private theorem filter_eq_singleton {d k c : Finset Site} (inv : ExploreInv d k c)
    (hnone : ∀ v ∈ d, v ∉ k → v ∉ c → ∀ w ∈ k, v ∉ neighbors w) :
    (rootedAnimals d).filter (fun l ↦ k ⊆ l ∧ Disjoint l c) = {k} ∧
      boundaryIn d k = c := by
  have hbd : boundaryIn d k = c := by
    apply Finset.Subset.antisymm _ inv.closed
    intro b hb
    obtain ⟨hd, hk, w, hw, hn⟩ := mem_boundaryIn.mp hb
    by_contra hc
    exact hnone b hd hk hc w hw hn
  refine ⟨?_, hbd⟩
  ext l
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hl, hkl, hdis⟩
    obtain ⟨hld, _, hcl⟩ := animal_parts hl
    apply Finset.Subset.antisymm _ hkl
    intro z hz
    have hr := animal_reach hcl hz
    induction hr with
    | origin _ => exact (animal_parts inv.animal).2.1
    | @step u z path he ho ih =>
      have hzl : z ∈ l := by simpa using ho
      have hul : u ∈ l := by simpa using path.isOpen
      have hu := ih hul
      by_contra hzk
      have hzc : z ∉ c := fun h ↦ Finset.disjoint_left.mp hdis hzl h
      exact hnone z (hld hzl) hzk hzc u hu he
  · rintro rfl
    refine ⟨inv.animal, subset_rfl, ?_⟩
    apply Finset.disjoint_left.mpr
    intro z hz hzc
    exact (mem_boundaryIn.mp (inv.closed hzc)).2.1 hz

theorem animalSum_base {R : Type*} [CommRing R] {d k c : Finset Site} (p : R)
    (inv : ExploreInv d k c)
    (hnone : ∀ v ∈ d, v ∉ k → v ∉ c → ∀ w ∈ k, v ∉ neighbors w) :
    animalSum d k c p = ((exits d k).card : R) := by
  obtain ⟨hf, hb⟩ := filter_eq_singleton inv hnone
  rw [animalSum, hf, Finset.sum_singleton, hb]
  simp

theorem animalSum_step {R : Type*} [CommRing R] {d k c : Finset Site} (p : R)
    (inv : ExploreInv d k c) {v w : Site} (hv : v ∈ d) (hvk : v ∉ k) (hvc : v ∉ c)
    (hw : w ∈ k) (hvw : v ∈ neighbors w) :
    animalSum d k c p = p * animalSum d (insert v k) c p + (1-p) * animalSum d k (insert v c) p := by
  unfold animalSum
  rw [Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun l ↦ v ∈ l), Finset.filter_filter,
    Finset.filter_filter]
  congr 1
  · apply Finset.sum_congr
    · ext l
      simp only [Finset.mem_filter, Finset.insert_subset_iff]
      tauto
    · intro l hl
      obtain ⟨_, hikl, _⟩ := Finset.mem_filter.mp hl
      obtain ⟨hvl, hkl⟩ := Finset.insert_subset_iff.mp hikl
      have hcard : (insert v k).card = k.card + 1 := Finset.card_insert_of_notMem hvk
      have hle : k.card + 1 ≤ l.card := hcard ▸ Finset.card_le_card (Finset.insert_subset hvl hkl)
      rw [hcard, show l.card - k.card = (l.card - (k.card + 1)) + 1 by omega, pow_succ]
      ring
  · apply Finset.sum_congr
    · ext l
      simp only [Finset.mem_filter, Finset.disjoint_insert_right]
      tauto
    · intro l hl
      obtain ⟨_, hkl, hdis'⟩ := Finset.mem_filter.mp hl
      obtain ⟨hvl, hdis⟩ := Finset.disjoint_insert_right.mp hdis'
      have hcard : (insert v c).card = c.card + 1 := Finset.card_insert_of_notMem hvc
      have hsub : insert v c ⊆ boundaryIn d l := by
        apply Finset.insert_subset
        · exact mem_boundaryIn.mpr ⟨hv, hvl, w, hkl hw, hvw⟩
        · intro b hb
          obtain ⟨hbd, _, u, hu, hn⟩ := mem_boundaryIn.mp (inv.closed hb)
          exact mem_boundaryIn.mpr ⟨hbd, fun h ↦ Finset.disjoint_left.mp hdis h hb, u, hkl hu, hn⟩
      have hle := hcard ▸ Finset.card_le_card hsub
      rw [hcard, show (boundaryIn d l).card - c.card =
        ((boundaryIn d l).card - (c.card + 1)) + 1 by omega, pow_succ]
      ring

theorem inv_open {d k c : Finset Site} (inv : ExploreInv d k c) {v w : Site}
    (hv : v ∈ d) (hvc : v ∉ c) (hw : w ∈ k) (hvw : v ∈ neighbors w) :
    ExploreInv d (insert v k) c where
  animal := insert_animal inv.animal hv hw hvw
  closed := by
    intro b hb
    obtain ⟨hbd, hbk, u, hu, hn⟩ := mem_boundaryIn.mp (inv.closed hb)
    refine mem_boundaryIn.mpr ⟨hbd, ?_, u, Finset.mem_insert_of_mem hu, hn⟩
    rw [Finset.mem_insert]
    rintro (rfl | h)
    · exact hvc hb
    · exact hbk h

theorem inv_closed {d k c : Finset Site} (inv : ExploreInv d k c) {v w : Site}
    (hv : v ∈ d) (hvk : v ∉ k) (hw : w ∈ k) (hvw : v ∈ neighbors w) :
    ExploreInv d k (insert v c) where
  animal := inv.animal
  closed := Finset.insert_subset (mem_boundaryIn.mpr ⟨hv, hvk, w, hw, hvw⟩) inv.closed

private theorem frontierTest_eq_true {k c : Finset Site} {v : Site} :
    frontierTest k c v = true ↔ v ∉ k ∧ v ∉ c ∧ ∃ w ∈ k, v ∈ neighbors w := by
  simp only [frontierTest, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hk, hc⟩, w, hw, hwk⟩
    exact ⟨hk, hc, w, hwk, neighbors_symm hw⟩
  · rintro ⟨hk, hc, w, hwk, hw⟩
    exact ⟨⟨hk, hc⟩, w, neighbors_symm hw, hwk⟩

theorem explore_eq_animalSum {R : Type*} [CommRing R] (order : List Site) (p : R) (n : ℕ) :
    ∀ k c, ExploreInv order.toFinset k c → (order.toFinset \ (k ∪ c)).card ≤ n →
      explore order p n k c = animalSum order.toFinset k c p := by
  induction n with
  | zero =>
    intro k c inv hn
    rw [explore, animalSum_base p inv]
    intro v hv hvk hvc w hw hvw
    have : v ∈ order.toFinset \ (k ∪ c) := by simp_all
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hn)] at this
    simp at this
  | succ n ih =>
    intro k c inv hn
    rw [explore]
    split
    · rename_i hnone
      rw [animalSum_base p inv]
      intro v hv hvk hvc w hw hvw
      have hf := List.find?_eq_none.mp hnone v (List.mem_toFinset.mp hv)
      exact hf (frontierTest_eq_true.mpr ⟨hvk, hvc, w, hw, hvw⟩)
    · rename_i v hsome
      have hvo := List.mem_toFinset.mpr (List.mem_of_find?_eq_some hsome)
      obtain ⟨hvk, hvc, w, hw, hvw⟩ := frontierTest_eq_true.mp (List.find?_some hsome)
      have hmem : v ∈ order.toFinset \ (k ∪ c) := by simp_all
      have hcard (s : Finset Site) (hs : order.toFinset \ s = (order.toFinset \ (k ∪ c)).erase v) :
          (order.toFinset \ s).card ≤ n := by
        rw [hs, Finset.card_erase_of_mem hmem]
        omega
      rw [animalSum_step p inv hvo hvk hvc hw hvw,
        ih _ _ (inv_open inv hvo hvc hw hvw) (hcard _ (by ext; simp; tauto)),
        ih _ _ (inv_closed inv hvo hvk hw hvw) (hcard _ (by ext; simp; tauto))]

theorem singleton_rootedAnimal {d : Finset Site} (hd : ((0,0) : Site) ∈ d) :
    ({(0,0)} : Finset Site) ∈ rootedAnimals d := by
  refine Finset.mem_filter.mpr ⟨by simpa using hd, by simp, ?_⟩
  decide +kernel

/-- The animal polynomial factors through the exploration started at the open origin. -/
theorem exitCost_eq_animalSum {R : Type*} [CommRing R] (d : Finset Site) (p : R) :
    exitCost d p = p * animalSum d {(0,0)} ∅ p := by
  rw [animalSum, exitCost, Finset.mul_sum]
  apply Finset.sum_congr
  · symm
    apply Finset.filter_true_of_mem
    intro k hk
    exact ⟨Finset.singleton_subset_iff.mpr (animal_parts hk).2.1, Finset.disjoint_empty_right _⟩
  · intro k hk
    have h1 : 1 ≤ k.card := Finset.card_pos.mpr ⟨_, (animal_parts (Finset.mem_filter.mp hk).1).2.1⟩
    rw [Finset.card_singleton, Finset.card_empty, Nat.sub_zero, boundaryIn,
      show k.card = (k.card - 1) + 1 by omega, pow_succ]
    simp only [Nat.add_sub_cancel]
    ring

theorem exploreCost_eq_exitCost {R : Type*} [CommRing R] (order : List Site)
    (h0 : ((0,0) : Site) ∈ order) (p : R) :
    exploreCost order p = exitCost order.toFinset p := by
  have hd : ((0,0) : Site) ∈ order.toFinset := List.mem_toFinset.mpr h0
  have inv : ExploreInv order.toFinset {(0,0)} ∅ :=
    ⟨singleton_rootedAnimal hd, Finset.empty_subset _⟩
  have fuel : (order.toFinset \ ({(0,0)} ∪ ∅)).card ≤ order.length :=
    (Finset.card_le_card Finset.sdiff_subset).trans (List.toFinset_card_le _)
  rw [exploreCost, explore_eq_animalSum order p _ _ _ inv fuel, exitCost_eq_animalSum]

end SquareSite
