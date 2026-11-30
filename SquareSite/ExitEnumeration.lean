module

public import SquareSite.ExitCriterion
public import Mathlib.Data.Nat.Bitwise

/-! A verified exploration algorithm for the finite-domain exit test.

The animal sum defining `exitCost d p` ranges over a filtered powerset of `d`, which is far
too large to evaluate directly for domains with more than about a dozen sites. Here we prove
that the sum can be computed by exploring the origin cluster site by site: at each step
one frontier site is declared open or closed. Every leaf of the exploration tree is exactly
one rooted animal together with its closed inner boundary.

The exploration is implemented on bitmasks over `ℕ`, whose bitwise operations the Lean
kernel evaluates with GMP, and is proved correct for every finite domain. -/

@[expose] public section

open scoped BigOperators

namespace SquareSite

/-! ### Splitting the animal sum -/

/-- Rooted animals in `d` that contain `C` and avoid `Z`. -/
def animalsWith (d C Z : Finset Site) : Finset (Finset Site) :=
  (rootedAnimals d).filter fun k ↦ C ⊆ k ∧ Disjoint k Z

/-- The contribution of one rooted animal to `exitCost`. -/
def animalWeight (d : Finset Site) (p : ℝ) (k : Finset Site) : ℝ :=
  (exits d k).card * (p ^ k.card * (1-p) ^ (exposedSites d k \ k).card)

theorem origin_mem_of_rootedAnimal {d k : Finset Site} (hk : k ∈ rootedAnimals d) :
    (0,0) ∈ k := (Finset.mem_filter.mp hk).2.1

theorem subset_of_rootedAnimal {d k : Finset Site} (hk : k ∈ rootedAnimals d) : k ⊆ d :=
  Finset.mem_powerset.mp (Finset.mem_filter.mp hk).1

theorem exitCost_eq_animalsWith (d : Finset Site) (p : ℝ) :
    exitCost d p = ∑ k ∈ animalsWith d {(0,0)} ∅, animalWeight d p k := by
  unfold exitCost animalsWith animalWeight
  rw [Finset.filter_true_of_mem]
  intro k hk
  exact ⟨Finset.singleton_subset_iff.mpr (origin_mem_of_rootedAnimal hk), Finset.disjoint_empty_right _⟩

theorem sum_animalsWith_split (d C Z : Finset Site) (s : Site) (f : Finset Site → ℝ) :
    ∑ k ∈ animalsWith d C Z, f k =
      ∑ k ∈ animalsWith d (insert s C) Z, f k + ∑ k ∈ animalsWith d C (insert s Z), f k := by
  rw [← Finset.sum_filter_add_sum_filter_not (animalsWith d C Z) (fun k ↦ s ∈ k)]
  congr 1
  · apply Finset.sum_congr _ (fun _ _ ↦ rfl)
    ext k
    simp only [animalsWith, Finset.mem_filter, Finset.insert_subset_iff]
    tauto
  · apply Finset.sum_congr _ (fun _ _ ↦ rfl)
    ext k
    simp only [animalsWith, Finset.mem_filter, Finset.disjoint_insert_right]
    tauto

/-- If every neighbour of `C` inside `d` is decided, `C` is the only compatible animal. -/
theorem animalsWith_leaf {d C Z : Finset Site} (hC : C ∈ rootedAnimals d) (hCZ : Disjoint C Z)
    (hclosed : ∀ v ∈ C, ∀ w ∈ neighbors v, w ∈ d → w ∈ C ∨ w ∈ Z) :
    animalsWith d C Z = {C} := by
  ext k
  simp only [animalsWith, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hk, hCk, hkZ⟩
    apply Finset.Subset.antisymm _ hCk
    intro z hz
    have hfix := (Finset.mem_filter.mp hk).2.2
    rw [← hfix, insideCluster_iff] at hz
    induction hz with
    | origin _ => exact origin_mem_of_rootedAnimal hC
    | @step u v _ he ho ih =>
      have hvk : v ∈ k := of_decide_eq_true (Bool.and_eq_true_iff.mp ho).1
      rcases hclosed u ih v he (subset_of_rootedAnimal hk hvk) with h | h
      · exact h
      · exact absurd h (Finset.disjoint_left.mp hkZ hvk)
  · rintro rfl
    exact ⟨hC, subset_rfl, hCZ⟩

theorem singleton_rootedAnimal {d : Finset Site} (hd : (0,0) ∈ d) :
    ({(0,0)} : Finset Site) ∈ rootedAnimals d := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hd),
    Finset.mem_singleton_self _, Finset.Subset.antisymm (insideCluster_subset _ _) ?_⟩
  intro z hz
  rw [Finset.mem_singleton.mp hz, insideCluster_iff]
  exact .origin (by simp)

theorem insert_rootedAnimal {d C : Finset Site} {s v : Site} (hC : C ∈ rootedAnimals d)
    (hs : s ∈ d) (hv : v ∈ C) (hsv : s ∈ neighbors v) : insert s C ∈ rootedAnimals d := by
  have hfix := (Finset.mem_filter.mp hC).2.2
  have reachC {z : Site} (hz : z ∈ C) :
      Reach (fun w ↦ decide (w ∈ insert s C) && true) z := by
    rw [← hfix, insideCluster_iff] at hz
    apply Reach.mono_occupied _ hz
    intro w hw
    simp only [Bool.and_true, decide_eq_true_eq] at hw ⊢
    exact Finset.mem_insert_of_mem hw
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (Finset.insert_subset hs (subset_of_rootedAnimal hC)),
    Finset.mem_insert_of_mem (origin_mem_of_rootedAnimal hC),
    Finset.Subset.antisymm (insideCluster_subset _ _) ?_⟩
  intro z hz
  rw [insideCluster_iff]
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact .step (reachC hv) hsv (by simp)
  · exact reachC hz

/-! ### Bitmask exploration -/

/-- Neighbour mask of the `i`-th cell, read from a table packed into one natural number. -/
def tblAt (T W i : ℕ) : ℕ := (T >>> (i * W)) &&& (2 ^ W - 1)

/-- Number of set bits among the lowest `f` bits. -/
def popc (f : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ) (fun _ ↦ 0) (fun _ ih x ↦ x % 2 + ih (x / 2)) f

/-- One exploration step. `c` and `z` are the open and closed explored cells, `nbm` is the
neighbour mask of `c`, and `a`, `b` count the open and closed cells. At a leaf the weight
`e * m^a * (N-m)^b * N^(n-a-b)` is `N^n` times the probability weight at `p = m/N`. -/
def exploreStep (T W n m N : ℕ) (ih : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (c z nbm a b : ℕ) : ℕ :=
  let t := nbm &&& (2 ^ n - 1)
  let F := t ^^^ (t &&& (c ||| z))
  if F = 0 then popc (W - n) (nbm >>> n) * m ^ a * (N - m) ^ b * N ^ (n - a - b)
  else
    let i := Nat.log2 F
    ih (c ||| 2 ^ i) z (nbm ||| tblAt T W i) (a + 1) b + ih c (z ||| 2 ^ i) nbm a (b + 1)

/-- The exploration with `f` steps of fuel. -/
def explore (T W n m N f : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (fun _ _ _ _ _ ↦ 0)
    (fun _ ih ↦ exploreStep T W n m N ih) f

theorem explore_succ (T W n m N f c z nbm a b : ℕ) :
    explore T W n m N (f + 1) c z nbm a b = exploreStep T W n m N (explore T W n m N f) c z nbm a b :=
  rfl

theorem popc_eq (f x : ℕ) : popc f x = ((Finset.range f).filter fun j ↦ x.testBit j = true).card := by
  induction f generalizing x with
  | zero => rfl
  | succ f ih =>
    change x % 2 + popc f (x / 2) = _
    rw [ih, Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
    simp only [Nat.testBit_div_two, Nat.testBit_zero, decide_eq_true_eq]
    rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h, add_comm]

/-- The sites indexed by the set bits of a mask (indices below `W`). -/
def maskSites (pos : ℕ → Site) (W m : ℕ) : Finset Site :=
  ((Finset.range W).filter fun i ↦ m.testBit i = true).image pos

theorem mem_maskSites {pos : ℕ → Site} {W m : ℕ} {s : Site} :
    s ∈ maskSites pos W m ↔ ∃ i < W, m.testBit i = true ∧ pos i = s := by
  simp [maskSites, and_assoc]

/-- The finite facts about one indexed domain that the kernel checks by evaluation. -/
structure DomainData (pos : ℕ → Site) (T W n : ℕ) : Prop where
  pos_zero : pos 0 = (0,0)
  n_pos : 0 < n
  n_le : n ≤ W
  inj : ∀ i < W, ∀ j < W, pos i = pos j → i = j
  tbl : ∀ i < n, ∀ j < W, (tblAt T W i).testBit j = true ↔ pos j ∈ neighbors (pos i)
  cover : ∀ i < n, ∀ w ∈ neighbors (pos i), ∃ j < W, pos j = w

/-- The domain indexed by the first `n` cells. -/
def indexedDomain (pos : ℕ → Site) (n : ℕ) : Finset Site := (Finset.range n).image pos

section Correctness

variable {pos : ℕ → Site} {T W n : ℕ}

theorem pos_mem_maskSites (h : DomainData pos T W n) {i m : ℕ} (hi : i < W) :
    pos i ∈ maskSites pos W m ↔ m.testBit i = true := by
  rw [mem_maskSites]
  constructor
  · rintro ⟨j, hj, hm, he⟩
    rwa [h.inj j hj i hi he] at hm
  · exact fun hm ↦ ⟨i, hi, hm, rfl⟩

theorem pos_mem_indexedDomain (h : DomainData pos T W n) {j : ℕ} (hj : j < W) :
    pos j ∈ indexedDomain pos n ↔ j < n := by
  simp only [indexedDomain, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨k, hk, he⟩
    rwa [h.inj k (hk.trans_le h.n_le) j hj he] at hk
  · exact fun hj ↦ ⟨j, hj, rfl⟩

theorem maskSites_lor (m m' : ℕ) :
    maskSites pos W (m ||| m') = maskSites pos W m ∪ maskSites pos W m' := by
  ext s
  simp only [Finset.mem_union, mem_maskSites, Nat.testBit_lor, Bool.or_eq_true]
  constructor
  · rintro ⟨i, hi, hm | hm, rfl⟩
    · exact Or.inl ⟨i, hi, hm, rfl⟩
    · exact Or.inr ⟨i, hi, hm, rfl⟩
  · rintro (⟨i, hi, hm, rfl⟩ | ⟨i, hi, hm, rfl⟩)
    · exact ⟨i, hi, Or.inl hm, rfl⟩
    · exact ⟨i, hi, Or.inr hm, rfl⟩

theorem maskSites_two_pow {i : ℕ} (hi : i < W) : maskSites pos W (2 ^ i) = {pos i} := by
  ext s
  simp only [mem_maskSites, Nat.testBit_two_pow, decide_eq_true_eq, Finset.mem_singleton]
  constructor
  · rintro ⟨j, _, rfl, rfl⟩
    rfl
  · rintro rfl
    exact ⟨i, hi, rfl, rfl⟩

theorem maskSites_zero : maskSites pos W 0 = ∅ := by
  ext s
  simp [mem_maskSites]

theorem maskSites_subset (h : DomainData pos T W n) {m : ℕ} (hm : ∀ i, m.testBit i = true → i < n) :
    maskSites pos W m ⊆ indexedDomain pos n := by
  intro s hs
  obtain ⟨i, hi, hb, rfl⟩ := mem_maskSites.mp hs
  exact (pos_mem_indexedDomain h hi).mpr (hm i hb)

/-- Invariant of an exploration state. -/
structure ExploreInv (pos : ℕ → Site) (T W n : ℕ) (c z nbm a b : ℕ) : Prop where
  c_lt : ∀ i, c.testBit i = true → i < n
  z_lt : ∀ i, z.testBit i = true → i < n
  disj : ∀ i, c.testBit i = true → z.testBit i = false
  nbm_iff : ∀ j < W, nbm.testBit j = true ↔ ∃ i, c.testBit i = true ∧ pos j ∈ neighbors (pos i)
  a_eq : a = (maskSites pos W c).card
  b_eq : b = (maskSites pos W z).card
  animal : maskSites pos W c ∈ rootedAnimals (indexedDomain pos n)
  z_adj : ∀ i, z.testBit i = true → ∃ i', c.testBit i' = true ∧ pos i ∈ neighbors (pos i')

theorem testBit_frontier (nbm c z n i : ℕ) :
    ((nbm &&& (2 ^ n - 1)) ^^^ ((nbm &&& (2 ^ n - 1)) &&& (c ||| z))).testBit i =
      (nbm.testBit i && decide (i < n) && !(c.testBit i || z.testBit i)) := by
  simp only [Nat.testBit_xor, Nat.testBit_land, Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
  cases nbm.testBit i <;> cases decide (i < n) <;> cases c.testBit i <;> cases z.testBit i <;> rfl

theorem ExploreInv.disjoint (h : DomainData pos T W n) {c z nbm a b : ℕ}
    (hI : ExploreInv pos T W n c z nbm a b) : Disjoint (maskSites pos W c) (maskSites pos W z) := by
  rw [Finset.disjoint_left]
  intro s hc hz
  obtain ⟨i, hi, hb, rfl⟩ := mem_maskSites.mp hc
  have := hI.disj i hb
  rw [(pos_mem_maskSites h hi).mp hz] at this
  exact Bool.true_eq_false.mp this |>.elim

theorem ExploreInv.card_le (h : DomainData pos T W n) {c z nbm a b : ℕ}
    (hI : ExploreInv pos T W n c z nbm a b) {s : Site} (hs : s ∈ indexedDomain pos n)
    (hsc : s ∉ maskSites pos W c) (hsz : s ∉ maskSites pos W z) : a + b + 1 ≤ n := by
  have hsub : maskSites pos W c ∪ maskSites pos W z ⊆ (indexedDomain pos n).erase s := by
    intro x hx
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · rintro rfl
      rcases Finset.mem_union.mp hx with hx | hx <;> contradiction
    · rcases Finset.mem_union.mp hx with hx | hx
      · exact maskSites_subset h hI.c_lt hx
      · exact maskSites_subset h hI.z_lt hx
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint (hI.disjoint h), Finset.card_erase_of_mem hs] at h1
  have h2 : (indexedDomain pos n).card ≤ n := (Finset.card_image_le).trans (by simp)
  have h3 : 0 < (indexedDomain pos n).card := Finset.card_pos.mpr ⟨s, hs⟩
  rw [hI.a_eq, hI.b_eq]
  omega

theorem ExploreInv.card_le' (h : DomainData pos T W n) {c z nbm a b : ℕ}
    (hI : ExploreInv pos T W n c z nbm a b) : a + b ≤ n := by
  have hsub : maskSites pos W c ∪ maskSites pos W z ⊆ indexedDomain pos n :=
    Finset.union_subset (maskSites_subset h hI.c_lt) (maskSites_subset h hI.z_lt)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint (hI.disjoint h)] at h1
  have h2 : (indexedDomain pos n).card ≤ n := (Finset.card_image_le).trans (by simp)
  rw [hI.a_eq, hI.b_eq]
  omega

theorem maskSites_insert {i : ℕ} (hi : i < W) (c : ℕ) :
    maskSites pos W (c ||| 2 ^ i) = insert (pos i) (maskSites pos W c) := by
  rw [maskSites_lor, maskSites_two_pow hi, Finset.union_comm, ← Finset.insert_eq]

theorem leaf_weight (e a b n m N : ℕ) (hab : a + b ≤ n) (hmN : m ≤ N) (hN : 0 < N) :
    ((e * m ^ a * (N - m) ^ b * N ^ (n - a - b) : ℕ) : ℝ) =
      (N : ℝ) ^ n * (e * (((m : ℝ) / N) ^ a * (1 - (m : ℝ) / N) ^ b)) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = a + b + r := ⟨n - a - b, by omega⟩
  rw [show a + b + r - a - b = r by omega]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [one_sub_div hN', div_pow, div_pow, pow_add, pow_add]
  push_cast [Nat.cast_sub hmN]
  field_simp

/-- Correctness of the bitmask exploration: it computes `N^n` times the part of the animal
sum compatible with the explored cells. -/
theorem explore_correct (h : DomainData pos T W n) {m N : ℕ} (hmN : m ≤ N) (hN : 0 < N) :
    ∀ f c z nbm a b, ExploreInv pos T W n c z nbm a b → n - (a + b) < f →
    (explore T W n m N f c z nbm a b : ℝ) = (N : ℝ) ^ n *
      ∑ k ∈ animalsWith (indexedDomain pos n) (maskSites pos W c) (maskSites pos W z),
        animalWeight (indexedDomain pos n) ((m : ℝ) / N) k := by
  intro f
  induction f with
  | zero => intro c z nbm a b _ hf; omega
  | succ f ih =>
    intro c z nbm a b hI hf
    have hlt (i : ℕ) (hi : i < n) : i < W := hi.trans_le h.n_le
    rw [explore_succ]
    unfold exploreStep
    simp only []
    split_ifs with hF
    · -- every neighbour of the explored cluster inside the domain is decided
      have hfront (j : ℕ) (hj : nbm.testBit j = true) (hjn : j < n) :
          c.testBit j = true ∨ z.testBit j = true := by
        have := congrArg (fun x ↦ x.testBit j) hF
        simp only [testBit_frontier, Nat.zero_testBit, hj, decide_eq_true hjn,
          Bool.true_and] at this
        revert this
        cases c.testBit j <;> cases z.testBit j <;> simp
      have hclosed : ∀ v ∈ maskSites pos W c, ∀ w ∈ neighbors v, w ∈ indexedDomain pos n →
          w ∈ maskSites pos W c ∨ w ∈ maskSites pos W z := by
        intro v hv w hwv hwd
        obtain ⟨i, _, hci, rfl⟩ := mem_maskSites.mp hv
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hwd
        have hj' := Finset.mem_range.mp hj
        have hnbj := ((hI.nbm_iff j (hlt j hj')).mpr ⟨i, hci, hwv⟩)
        rcases hfront j hnbj hj' with hc | hz
        · exact Or.inl ((pos_mem_maskSites h (hlt j hj')).mpr hc)
        · exact Or.inr ((pos_mem_maskSites h (hlt j hj')).mpr hz)
      rw [animalsWith_leaf hI.animal (hI.disjoint h) hclosed, Finset.sum_singleton]
      have hexp : exposedSites (indexedDomain pos n) (maskSites pos W c) \ maskSites pos W c =
          maskSites pos W z := by
        ext w
        simp only [exposedSites, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter,
          Finset.mem_biUnion]
        constructor
        · rintro ⟨hw | ⟨⟨v, hv, hwv⟩, hwd⟩, hwC⟩
          · exact absurd hw hwC
          · exact (hclosed v hv w hwv hwd).resolve_left hwC
        · intro hwZ
          obtain ⟨i, _, hzi, rfl⟩ := mem_maskSites.mp hwZ
          obtain ⟨i', hci', hadj⟩ := hI.z_adj i hzi
          refine ⟨Or.inr ⟨⟨pos i', (pos_mem_maskSites h (hlt i' (hI.c_lt i' hci'))).mpr hci', hadj⟩,
            maskSites_subset h hI.z_lt hwZ⟩, fun hC ↦ ?_⟩
          exact Finset.disjoint_left.mp (hI.disjoint h) hC hwZ
      have hex : (exits (indexedDomain pos n) (maskSites pos W c)).card =
          popc (W - n) (nbm >>> n) := by
        rw [popc_eq]
        have hset : exits (indexedDomain pos n) (maskSites pos W c) =
            ((Finset.range (W - n)).filter fun j ↦ (nbm >>> n).testBit j = true).image
              (fun j ↦ pos (n + j)) := by
          ext w
          simp only [exits, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_image,
            Finset.mem_filter, Finset.mem_range, Nat.testBit_shiftRight]
          constructor
          · rintro ⟨⟨v, hv, hwv⟩, hwd⟩
            obtain ⟨i, _, hci, rfl⟩ := mem_maskSites.mp hv
            obtain ⟨j, hj, rfl⟩ := h.cover i (hI.c_lt i hci) w hwv
            have hjn : ¬ j < n := fun hjn ↦ hwd ((pos_mem_indexedDomain h hj).mpr hjn)
            refine ⟨j - n, ⟨by omega, ?_⟩, by rw [show n + (j - n) = j by omega]⟩
            rw [show n + (j - n) = j by omega]
            exact (hI.nbm_iff j hj).mpr ⟨i, hci, hwv⟩
          · rintro ⟨j, ⟨hj, hb⟩, rfl⟩
            obtain ⟨i, hci, hadj⟩ := (hI.nbm_iff (n + j) (by omega)).mp hb
            refine ⟨⟨pos i, (pos_mem_maskSites h (hlt i (hI.c_lt i hci))).mpr hci, hadj⟩, ?_⟩
            rw [pos_mem_indexedDomain h (by omega)]
            omega
        rw [hset, Finset.card_image_of_injOn]
        intro j₁ hj₁ j₂ hj₂ he
        simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj₁ hj₂
        have := h.inj (n + j₁) (by omega) (n + j₂) (by omega) he
        omega
      unfold animalWeight
      rw [hexp, hex, ← hI.a_eq, ← hI.b_eq]
      exact leaf_weight _ a b n m N (hI.card_le' h) hmN hN
    · -- branch on the highest frontier cell
      have hbit := Nat.testBit_log2 hF
      rw [testBit_frontier] at hbit
      set i := Nat.log2 ((nbm &&& (2 ^ n - 1)) ^^^ ((nbm &&& (2 ^ n - 1)) &&& (c ||| z)))
        with hi_def
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.or_eq_false_iff]
        at hbit
      obtain ⟨⟨hnbi, hin⟩, hci, hzi⟩ := hbit
      have hiW := hlt i hin
      obtain ⟨i', hci', hadj⟩ := (hI.nbm_iff i hiW).mp hnbi
      have hsC : pos i ∉ maskSites pos W c := by
        rw [pos_mem_maskSites h hiW, hci]; simp
      have hsZ : pos i ∉ maskSites pos W z := by
        rw [pos_mem_maskSites h hiW, hzi]; simp
      have hsd : pos i ∈ indexedDomain pos n := (pos_mem_indexedDomain h hiW).mpr hin
      have hcard := hI.card_le h hsd hsC hsZ
      rw [sum_animalsWith_split _ _ _ (pos i), mul_add, Nat.cast_add]
      congr 1
      · rw [← maskSites_insert hiW]
        apply ih
        · refine ⟨?_, hI.z_lt, ?_, ?_, ?_, hI.b_eq, ?_, ?_⟩
          · intro j hj
            rw [Nat.testBit_lor, Nat.testBit_two_pow] at hj
            rcases Bool.or_eq_true_iff.mp hj with hj | hj
            · exact hI.c_lt j hj
            · rw [← of_decide_eq_true hj]; exact hin
          · intro j hj
            rw [Nat.testBit_lor, Nat.testBit_two_pow] at hj
            rcases Bool.or_eq_true_iff.mp hj with hj | hj
            · exact hI.disj j hj
            · rw [← of_decide_eq_true hj]; exact hzi
          · intro j hj
            rw [Nat.testBit_lor, Bool.or_eq_true, hI.nbm_iff j hj, h.tbl i hin j hj]
            constructor
            · rintro (⟨k, hk, hadj'⟩ | hadj')
              · exact ⟨k, by rw [Nat.testBit_lor, hk, Bool.true_or], hadj'⟩
              · exact ⟨i, by rw [Nat.testBit_lor, Nat.testBit_two_pow]; simp, hadj'⟩
            · rintro ⟨k, hk, hadj'⟩
              rw [Nat.testBit_lor, Nat.testBit_two_pow] at hk
              rcases Bool.or_eq_true_iff.mp hk with hk | hk
              · exact Or.inl ⟨k, hk, hadj'⟩
              · rw [← of_decide_eq_true hk] at hadj'; exact Or.inr hadj'
          · rw [maskSites_insert hiW, Finset.card_insert_of_notMem hsC, hI.a_eq]
          · rw [maskSites_insert hiW]
            exact insert_rootedAnimal hI.animal hsd
              ((pos_mem_maskSites h (hlt i' (hI.c_lt i' hci'))).mpr hci') hadj
          · intro j hj
            obtain ⟨k, hk, hadj'⟩ := hI.z_adj j hj
            exact ⟨k, by rw [Nat.testBit_lor, hk, Bool.true_or], hadj'⟩
        · omega
      · rw [← maskSites_insert hiW]
        apply ih
        · refine ⟨hI.c_lt, ?_, ?_, hI.nbm_iff, hI.a_eq, ?_, hI.animal, ?_⟩
          · intro j hj
            rw [Nat.testBit_lor, Nat.testBit_two_pow] at hj
            rcases Bool.or_eq_true_iff.mp hj with hj | hj
            · exact hI.z_lt j hj
            · rw [← of_decide_eq_true hj]; exact hin
          · intro j hj
            rw [Nat.testBit_lor, Nat.testBit_two_pow, hI.disj j hj, Bool.false_or]
            apply decide_eq_false
            rintro rfl
            rw [hci] at hj
            exact Bool.false_ne_true hj
          · rw [maskSites_insert hiW, Finset.card_insert_of_notMem hsZ, hI.b_eq]
          · intro j hj
            rw [Nat.testBit_lor, Nat.testBit_two_pow] at hj
            rcases Bool.or_eq_true_iff.mp hj with hj | hj
            · exact hI.z_adj j hj
            · rw [← of_decide_eq_true hj]; exact ⟨i', hci', hadj⟩
        · omega

/-- The exit cost of an indexed domain at `p = m/N`, computed by the exploration. -/
theorem exitCost_eq_explore (h : DomainData pos T W n) {m N : ℕ} (hmN : m ≤ N) (hN : 0 < N) :
    exitCost (indexedDomain pos n) ((m : ℝ) / N) * (N : ℝ) ^ n =
      explore T W n m N (n + 1) 1 0 (tblAt T W 0) 1 0 := by
  have hW : 0 < W := h.n_pos.trans_le h.n_le
  have hd : (0,0) ∈ indexedDomain pos n := h.pos_zero ▸ (pos_mem_indexedDomain h hW).mpr h.n_pos
  have h1 : maskSites pos W 1 = {(0,0)} := by
    rw [show (1 : ℕ) = 2 ^ 0 from rfl, maskSites_two_pow hW, h.pos_zero]
  have hI : ExploreInv pos T W n 1 0 (tblAt T W 0) 1 0 := by
    have hb1 (i : ℕ) : (1 : ℕ).testBit i = true ↔ i = 0 := by
      rw [show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow, decide_eq_true_eq, eq_comm]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi; rw [(hb1 i).mp hi]; exact h.n_pos
    · intro i hi; simp at hi
    · intro i _; simp
    · intro j hj
      rw [h.tbl 0 h.n_pos j hj]
      constructor
      · exact fun hadj ↦ ⟨0, (hb1 0).mpr rfl, hadj⟩
      · rintro ⟨i, hi, hadj⟩; rwa [(hb1 i).mp hi] at hadj
    · rw [h1]; rfl
    · rw [maskSites_zero]; rfl
    · rw [h1]; exact singleton_rootedAnimal hd
    · intro i hi; simp at hi
  rw [explore_correct h hmN hN (n + 1) 1 0 (tblAt T W 0) 1 0 hI (by omega), h1, maskSites_zero,
    exitCost_eq_animalsWith, mul_comm]

/-- A rational lower bound on `p_c` from a successful run of the exploration. -/
theorem lower_bound_of_explore (h : DomainData pos T W n) {m N : ℕ} (hmN : m ≤ N) (hN : 0 < N)
    (hrun : explore T W n m N (n + 1) 1 0 (tblAt T W 0) 1 0 < N ^ n) :
    exitCost (indexedDomain pos n) ((m : ℝ) / N) < 1 ∧
      ((m : ℝ) / N) ≤ (criticalProbability : ℝ) := by
  have hW : 0 < W := h.n_pos.trans_le h.n_le
  have hd : (0,0) ∈ indexedDomain pos n := h.pos_zero ▸ (pos_mem_indexedDomain h hW).mpr h.n_pos
  have hNr : (0 : ℝ) < (N : ℝ) ^ n := by positivity
  have hcost : exitCost (indexedDomain pos n) ((m : ℝ) / N) < 1 := by
    have := exitCost_eq_explore h hmN hN
    have hr : (explore T W n m N (n + 1) 1 0 (tblAt T W 0) 1 0 : ℝ) < (N : ℝ) ^ n := by
      exact_mod_cast hrun
    rw [← this] at hr
    exact (mul_lt_iff_lt_one_left hNr).mp hr
  refine ⟨hcost, ?_⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let q : unitInterval := ⟨(m : ℝ) / N, div_nonneg (Nat.cast_nonneg _) hN'.le,
    (div_le_one hN').mpr (by exact_mod_cast hmN)⟩
  exact (finite_exit_criterion _ hd q hcost).2

end Correctness

end SquareSite
