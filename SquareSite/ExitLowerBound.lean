module

public import Statements
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite-domain exit lower bound on `SquareSite.criticalProbability`

Proves `35518486/100000000 ≤ (criticalProbability : ℝ)` directly against the
`Statements.lean` specification via the exact 13-site radius-two diamond exit test.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators unitInterval

namespace SquareSite.ExitLowerBound

private abbrev Ranks := Site → unitInterval

private instance : IsProbabilityMeasure marks := by
  unfold marks
  infer_instance

private def neighbors (z : Site) : Finset Site :=
  {(z.1 + 1, z.2), (z.1 - 1, z.2), (z.1, z.2 + 1), (z.1, z.2 - 1)}

private theorem mem_neighbors_iff_adj (a b : Site) : b ∈ neighbors a ↔ Adj a b := by
  rcases a with ⟨x, y⟩
  rcases b with ⟨u, v⟩
  simp only [neighbors, Adj, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      norm_num
  · intro h
    rcases le_or_gt 0 (x - u) with hx | hx <;> rcases le_or_gt 0 (y - v) with hy | hy
    · rw [abs_of_nonneg hx, abs_of_nonneg hy] at h; omega
    · rw [abs_of_nonneg hx, abs_of_neg hy] at h; omega
    · rw [abs_of_neg hx, abs_of_nonneg hy] at h; omega
    · rw [abs_of_neg hx, abs_of_neg hy] at h; omega

private noncomputable def occupiedAt (p : unitInterval) (u : Ranks) (z : Site) : Bool :=
  decide (u z ≤ p)

private def percolates (p : unitInterval) : Set Ranks :=
  {u | Set.Infinite {z | Reach (fun w ↦ u w ≤ p) z}}

private theorem reach_mono {P Q : Site → Prop} (h : ∀ w, P w → Q w) {z : Site}
    (hr : Reach P z) : Reach Q z := by
  rcases hr with ⟨h0, hpath⟩
  refine ⟨h (0, 0) h0, ?_⟩
  induction hpath with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail ⟨hstep.1, h _ hstep.2⟩

private theorem reach_isOpen {P : Site → Prop} {z : Site} (hr : Reach P z) : P z := by
  rcases Relation.ReflTransGen.cases_tail hr.2 with rfl | ⟨_, _, _, hz⟩
  · exact hr.1
  · exact hz

private theorem reach_occupied_iff (p : unitInterval) (u : Ranks) (z : Site) :
    Reach (fun w ↦ u w ≤ p) z ↔ Reach (fun w ↦ occupiedAt p u w = true) z := by
  simp [occupiedAt]

private def reached (o : Site → Bool) : ℕ → Finset Site
  | 0 => if o (0, 0) then {(0, 0)} else ∅
  | n + 1 =>
    let r := reached o n
    r ∪ (r.biUnion neighbors).filter (fun z ↦ o z = true)

private def ball (n : ℕ) : Finset Site :=
  reached (fun _ ↦ true) n

private def stops (o : Site → Bool) (n : ℕ) : Prop :=
  reached o (n + 1) = reached o n

private theorem reached_subset_succ (o : Site → Bool) (n : ℕ) :
    reached o n ⊆ reached o (n + 1) :=
  Finset.subset_union_left

private theorem reached_mono_time (o : Site → Bool) : Monotone (reached o) :=
  monotone_nat_of_le_succ (reached_subset_succ o)

private theorem mem_reached_succ {o : Site → Bool} {z : Site} {n : ℕ} :
    z ∈ reached o (n + 1) ↔
      z ∈ reached o n ∨ (∃ u ∈ reached o n, z ∈ neighbors u) ∧ o z = true := by
  simp [reached]

private theorem reached_mono_sites {o o' : Site → Bool} (h : ∀ u, o u = true → o' u = true)
    (n : ℕ) : reached o n ⊆ reached o' n := by
  induction n with
  | zero =>
    intro z hz
    by_cases ho : o (0, 0) = true
    · simpa [reached, ho, h _ ho] using hz
    · simp [reached, ho] at hz
  | succ n ih =>
    intro z hz
    rw [mem_reached_succ] at hz ⊢
    rcases hz with hz | ⟨⟨u, hu, he⟩, ho⟩
    · exact Or.inl (ih hz)
    · exact Or.inr ⟨⟨u, ih hu, he⟩, h z ho⟩

private theorem reached_subset_ball (o : Site → Bool) (n : ℕ) : reached o n ⊆ ball n :=
  reached_mono_sites (fun _ _ ↦ rfl) n

private theorem reached_congr {o o' : Site → Bool} {n : ℕ} (h : ∀ u ∈ ball n, o u = o' u) :
    reached o n = reached o' n := by
  induction n with
  | zero => simp [reached, h (0, 0) (by simp [ball, reached])]
  | succ n ih =>
    have prev := ih (fun u hu ↦ h u (reached_subset_succ _ n hu))
    ext z
    simp only [mem_reached_succ, prev]
    by_cases he : ∃ u ∈ reached o' n, z ∈ neighbors u
    · have hz : z ∈ ball (n + 1) := by
        obtain ⟨u, hu, edge⟩ := he
        exact mem_reached_succ.mpr (Or.inr ⟨⟨u, reached_subset_ball o' n hu, edge⟩, rfl⟩)
      rw [h z hz]
    · simp [he]

private theorem reach_iff_mem_reached {o : Site → Bool} {z : Site} :
    Reach (fun w ↦ o w = true) z ↔ ∃ n, z ∈ reached o n := by
  constructor
  · rintro ⟨h0, hpath⟩
    induction hpath with
    | refl => exact ⟨0, by simp [reached, h0]⟩
    | tail _ edge ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, mem_reached_succ.mpr
        (Or.inr ⟨⟨_, hn, (mem_neighbors_iff_adj _ _).mpr edge.1⟩, edge.2⟩)⟩
  · rintro ⟨n, hn⟩
    induction n generalizing z with
    | zero =>
      by_cases h : o (0, 0) = true
      · simp [reached, h] at hn
        subst hn
        exact ⟨h, .refl⟩
      · simp [reached, h] at hn
    | succ n ih =>
      rcases mem_reached_succ.mp hn with hn | ⟨⟨u, hu, edge⟩, h⟩
      · exact ih hn
      · have hiu := ih hu
        exact ⟨hiu.1, hiu.2.tail ⟨(mem_neighbors_iff_adj u z).mp edge, h⟩⟩

private theorem stops_succ {o : Site → Bool} {n : ℕ} (h : stops o n) : stops o (n + 1) := by
  change reached o (n + 2) = reached o (n + 1)
  unfold reached
  rw [show reached o (n + 1) = reached o n from h]

private theorem reached_eq_of_stops {o : Site → Bool} {n : ℕ} (hn : stops o n) (k : ℕ) :
    reached o (n + k) = reached o n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change reached o (n + k + 1) = reached o n
    calc
      _ = reached o (n + 1) := by simp only [reached, ih]
      _ = _ := hn

private theorem mem_reached_of_stops {o : Site → Bool} {n : ℕ} {z : Site}
    (hn : stops o n) (hz : Reach (fun w ↦ o w = true) z) : z ∈ reached o n := by
  obtain ⟨m, hm⟩ := reach_iff_mem_reached.mp hz
  exact reached_eq_of_stops hn m ▸ (reached_mono_time o (Nat.le_add_left m n) hm)

private theorem card_reached_of_not_stops {o : Site → Bool} {n : ℕ} (h : ¬ stops o n) :
    n + 1 ≤ (reached o n).card := by
  induction n with
  | zero =>
    by_cases ho : o (0, 0) = true
    · simp [reached, ho]
    · exact False.elim (h (by simp [stops, reached, ho]))
  | succ n ih =>
    have hn : ¬ stops o n := fun hs ↦ h (stops_succ hs)
    have hlt := Finset.card_lt_card ((reached_subset_succ o n).ssubset_of_ne (Ne.symm hn))
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hn) hlt)

private theorem cluster_larger_iff {o : Site → Bool} (n : ℕ) :
    (∃ s : Finset Site, n < s.card ∧ ∀ z ∈ s, Reach (fun w ↦ o w = true) z) ↔
      n < (reached o n).card := by
  constructor
  · rintro ⟨s, hs, hr⟩
    by_cases h : stops o n
    · exact lt_of_lt_of_le hs (Finset.card_le_card (fun z hz ↦ mem_reached_of_stops h (hr z hz)))
    · exact card_reached_of_not_stops h
  · intro h
    exact ⟨_, h, fun _ hz ↦ reach_iff_mem_reached.mpr ⟨n, hz⟩⟩

private def pattern (p : unitInterval) (s a : Finset Site) : Set Ranks :=
  (s : Set Site).pi fun z ↦ if z ∈ a then Iic p else Ioi p

private theorem pattern_mem {p : unitInterval} {s a : Finset Site} {u : Ranks} :
    u ∈ pattern p s a ↔ ∀ z ∈ s, occupiedAt p u z = decide (z ∈ a) := by
  simp only [pattern, Set.mem_pi, Finset.mem_coe]
  apply forall₂_congr
  intro z _
  by_cases h : z ∈ a <;> simp [h, occupiedAt]

private theorem pattern_measurable (p : unitInterval) (s a : Finset Site) :
    MeasurableSet (pattern p s a) := by
  apply MeasurableSet.pi s.countable_toSet
  intro z _
  split <;> measurability

private theorem pattern_mass (p : unitInterval) {s a : Finset Site} (ha : a ⊆ s) :
    marks.real (pattern p s a) = (p : ℝ) ^ a.card * (1 - p : ℝ) ^ (s \ a).card := by
  rw [measureReal_def, marks, pattern, Measure.infinitePi_pi]
  · simp only [apply_ite volume, unitInterval.volume_Iic, unitInterval.volume_Ioi]
    rw [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr ha,
      ← Finset.sdiff_eq_filter]
    simp [ENNReal.toReal_ofReal p.2.1, ENNReal.toReal_ofReal (sub_nonneg.mpr p.2.2)]
  · intro z _
    split <;> measurability

private theorem measure_pattern_family (p : unitInterval) (s : Finset Site)
    (family : Finset (Finset Site)) (hs : ∀ a ∈ family, a ⊆ s) :
    marks.real (⋃ a ∈ family, pattern p s a) =
      ∑ a ∈ family, (p : ℝ) ^ a.card * (1 - p : ℝ) ^ (s \ a).card := by
  rw [measureReal_biUnion_finset]
  · exact Finset.sum_congr rfl fun a ha ↦ pattern_mass p (hs a ha)
  · intro a ha b hb hab
    apply Set.disjoint_left.mpr
    intro u hua hub
    apply hab
    ext z
    by_cases hz : z ∈ s
    · simpa using (pattern_mem.mp hua z hz).symm.trans (pattern_mem.mp hub z hz)
    · exact iff_of_false (fun h ↦ hz (hs a ha h)) (fun h ↦ hz (hs b hb h))
  · exact fun a _ ↦ pattern_measurable p _ a

private def clusterSizeEvent (p : unitInterval) (n : ℕ) : Set Ranks :=
  {u | ∃ s : Finset Site, n < s.card ∧ ∀ z ∈ s, Reach (fun w ↦ u w ≤ p) z}

private def clusterSizeMasks (n : ℕ) : Finset (Finset Site) :=
  (ball n).powerset.filter fun a ↦ n < (reached (fun z ↦ decide (z ∈ a)) n).card

private theorem clusterSizeEvent_decomposition (p : unitInterval) (n : ℕ) :
    clusterSizeEvent p n = ⋃ a ∈ clusterSizeMasks n, pattern p (ball n) a := by
  ext u
  change (∃ s : Finset Site, n < s.card ∧ ∀ z ∈ s, Reach (fun w ↦ u w ≤ p) z) ↔ _
  simp_rw [reach_occupied_iff]
  rw [cluster_larger_iff]
  simp only [mem_iUnion]
  constructor
  · intro h
    let a := (ball n).filter fun z ↦ occupiedAt p u z = true
    have ha : u ∈ pattern p (ball n) a := pattern_mem.mpr fun z hz ↦ by simp [a, hz]
    rw [reached_congr (pattern_mem.mp ha)] at h
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset ..), h⟩, ha⟩
  · rintro ⟨a, ha, hu⟩
    rw [reached_congr (pattern_mem.mp hu)]
    exact (Finset.mem_filter.mp ha).2

private theorem clusterSizeEvent_measurable (p : unitInterval) (n : ℕ) :
    MeasurableSet (clusterSizeEvent p n) := by
  rw [clusterSizeEvent_decomposition]
  exact (clusterSizeMasks n).measurableSet_biUnion (fun a _ ↦ pattern_measurable p _ a)

private theorem clusterSize_inter (p : unitInterval) : ⋂ n, clusterSizeEvent p n = percolates p := by
  ext u
  simp only [mem_iInter, clusterSizeEvent, percolates, mem_ofPred_eq]
  constructor
  · intro h hf
    obtain ⟨s, hs, hr⟩ := h hf.toFinset.card
    exact hs.not_ge (Finset.card_le_card (fun z hz ↦ hf.mem_toFinset.mpr (hr z hz)))
  · intro h n
    obtain ⟨s, hs, hc⟩ := Set.Infinite.exists_subset_card_eq h (n + 1)
    exact ⟨s, by omega, fun _ hz ↦ hs hz⟩

private theorem percolates_measurable (p : unitInterval) : MeasurableSet (percolates p) := by
  rw [← clusterSize_inter]
  exact MeasurableSet.iInter (clusterSizeEvent_measurable p)

private theorem theta_mono : Monotone theta := by
  intro p q hpq
  apply measureReal_mono (h₂ := measure_ne_top _ _)
  intro u hu
  exact hu.mono fun z hz ↦ reach_mono (fun _ h ↦ le_trans h hpq) hz

private def insideCluster (d : Finset Site) (o : Site → Bool) : Finset Site :=
  reached (fun z ↦ decide (z ∈ d) && o z) d.card

private def rootedAnimals (d : Finset Site) : Finset (Finset Site) :=
  d.powerset.filter fun k ↦ (0, 0) ∈ k ∧ insideCluster k (fun _ ↦ true) = k

private def exits (d k : Finset Site) : Finset Site :=
  k.biUnion neighbors \ d

private def exposedSites (d k : Finset Site) : Finset Site :=
  k ∪ (k.biUnion neighbors ∩ d)

private def exitCost {R : Type*} [CommRing R] (d : Finset Site) (p : R) : R :=
  ∑ k ∈ rootedAnimals d, (exits d k).card * (p ^ k.card * (1 - p) ^ (exposedSites d k \ k).card)

private theorem insideCluster_iff (d : Finset Site) (o : Site → Bool) (z : Site) :
    z ∈ insideCluster d o ↔ Reach (fun v ↦ (decide (v ∈ d) && o v) = true) z := by
  let r := fun v ↦ decide (v ∈ d) && o v
  have hsub : reached r d.card ⊆ d := by
    intro v hv
    have h := reach_isOpen (reach_iff_mem_reached.mpr ⟨_, hv⟩)
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  have hs : stops r d.card := by
    by_contra hn
    have hg := card_reached_of_not_stops hn
    have hl := Finset.card_le_card hsub
    omega
  exact ⟨fun hz ↦ reach_iff_mem_reached.mpr ⟨_, hz⟩, mem_reached_of_stops hs⟩

private theorem insideCluster_open {d : Finset Site} {o : Site → Bool} {v : Site}
    (hv : v ∈ insideCluster d o) : v ∈ d ∧ o v = true := by
  have h := reach_isOpen ((insideCluster_iff d o v).mp hv)
  simpa using h

private theorem insideCluster_subset (d : Finset Site) (o : Site → Bool) :
    insideCluster d o ⊆ d :=
  fun _ hz ↦ (insideCluster_open hz).1

private theorem actual_rootedAnimal {d : Finset Site} {o : Site → Bool}
    (h0 : (0, 0) ∈ d) (ho : o (0, 0) = true) : insideCluster d o ∈ rootedAnimals d := by
  let k := insideCluster d o
  have hk {z : Site} : z ∈ k ↔ Reach (fun v ↦ (decide (v ∈ d) && o v) = true) z :=
    insideCluster_iff d o z
  have walk {z : Site} (h : Reach (fun v ↦ (decide (v ∈ d) && o v) = true) z) :
      Reach (fun v ↦ (decide (v ∈ k) && true) = true) z := by
    have h0' : (0, 0) ∈ k := hk.mpr ⟨h.1, .refl⟩
    refine ⟨by simp [h0'], ?_⟩
    rcases h with ⟨h0'', hp⟩
    induction hp with
    | refl => exact .refl
    | @tail b c hbc hstep ih =>
      exact ih.tail ⟨hstep.1, by simp [hk.mpr ⟨h0'', hbc.tail hstep⟩]⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr (fun z h ↦ (insideCluster_open h).1), ?_, ?_⟩
  · exact hk.mpr ⟨by simp [h0, ho], .refl⟩
  · apply Finset.Subset.antisymm (fun z h ↦ (insideCluster_open h).1)
    exact fun z h ↦ (insideCluster_iff k _ z).mpr (walk (hk.mp h))

private theorem actual_exposure {d : Finset Site} {o : Site → Bool} {z : Site}
    (hz : z ∈ exposedSites d (insideCluster d o)) :
    o z = decide (z ∈ insideCluster d o) := by
  by_cases hk : z ∈ insideCluster d o
  · simpa [hk] using (insideCluster_open hk).2
  · simp only [exposedSites, Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion] at hz
    obtain ⟨⟨v, hv, he⟩, hd⟩ := hz.resolve_left hk
    have hn : o z ≠ true := fun ho ↦ hk ((insideCluster_iff d o z).mpr
      (let hv' := (insideCluster_iff d o v).mp hv
       ⟨hv'.1, hv'.2.tail ⟨(mem_neighbors_iff_adj v z).mp he, by simp [hd, ho]⟩⟩))
    simpa [hk] using Bool.eq_false_iff.mpr hn

private theorem actual_pattern (d : Finset Site) (p : unitInterval) (u : Ranks) :
    u ∈ pattern p (exposedSites d (insideCluster d (occupiedAt p u)))
      (insideCluster d (occupiedAt p u)) :=
  pattern_mem.mpr fun _ h ↦ actual_exposure h

private theorem exits_mono (d : Finset Site) {k l : Finset Site} (h : k ⊆ l) :
    exits d k ⊆ exits d l := by
  intro x hx
  obtain ⟨hb, hd⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨v, hv, he⟩ := Finset.mem_biUnion.mp hb
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨v, h hv, he⟩, hd⟩

private theorem insideCluster_of_pattern {d k : Finset Site} (hk : k ∈ rootedAnimals d)
    {p : unitInterval} {u : Ranks} (hobs : u ∈ pattern p (exposedSites d k) k) :
    insideCluster d (occupiedAt p u) = k := by
  have ha := Finset.mem_filter.mp hk
  have hkd := Finset.mem_powerset.mp ha.1
  have obs := pattern_mem.mp hobs
  apply Finset.Subset.antisymm
  · intro z hz
    rw [insideCluster_iff] at hz
    rcases hz with ⟨_, hpath⟩
    induction hpath with
    | refl => exact ha.2.1
    | @tail v w _ hstep ih =>
      obtain ⟨hd, hopen⟩ := Bool.and_eq_true_iff.mp hstep.2
      have hf := Finset.mem_union_right k (Finset.mem_inter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨v, ih, (mem_neighbors_iff_adj v w).mpr hstep.1⟩,
          of_decide_eq_true hd⟩)
      exact of_decide_eq_true ((obs _ hf).symm.trans hopen)
  · intro z hz
    have hr := (insideCluster_iff k (fun _ ↦ true) z).mp (ha.2.2.symm ▸ hz)
    apply (insideCluster_iff _ _ _).mpr (reach_mono _ hr)
    intro v hv
    have hvk : v ∈ k := of_decide_eq_true (Bool.and_eq_true_iff.mp hv).1
    simp [hkd hvk, obs v (Finset.mem_union_left _ hvk), hvk]

private def remainder (o : Site → Bool) (f : Finset Site) (x : Site) : Set Site :=
  {v | Reach (fun w ↦ (decide (x + w ∉ f) && o (x + w)) = true) v}

private theorem neighbors_sub {v w : Site} (x : Site) (h : w ∈ neighbors v) :
    w - x ∈ neighbors (v - x) := by
  rcases v with ⟨a, b⟩
  rcases x with ⟨c, d⟩
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton] at h ⊢
  rcases h with rfl | rfl | rfl | rfl
  · left; exact Prod.ext (by dsimp; omega) rfl
  · right; left; exact Prod.ext (by dsimp; omega) rfl
  · right; right; left; exact Prod.ext rfl (by dsimp; omega)
  · right; right; right; exact Prod.ext rfl (by dsimp; omega)

private theorem reached_after_exit {d : Finset Site} {o : Site → Bool} (h0 : (0, 0) ∈ d)
    {z : Site} (hr : Reach (fun w ↦ o w = true) z) :
    let k := insideCluster d o
    z ∈ k ∨ ∃ x ∈ exits d k, z - x ∈ remainder o (exposedSites d k) x := by
  let k := insideCluster d o
  change z ∈ k ∨ ∃ x ∈ exits d k, z - x ∈ remainder o (exposedSites d k) x
  rcases hr with ⟨ho0, hpath⟩
  induction hpath with
  | refl => exact Or.inl ((insideCluster_iff d o _).mpr ⟨by simp [h0, ho0], .refl⟩)
  | @tail v w _ hstep ih =>
    have he : w ∈ neighbors v := (mem_neighbors_iff_adj v w).mpr hstep.1
    have ho : o w = true := hstep.2
    by_cases hw : w ∈ k
    · exact Or.inl hw
    · have hf : w ∉ exposedSites d k := fun h ↦ hw (by simpa [ho] using actual_exposure h)
      rcases ih with hv | ⟨x, hx, hreach⟩
      · have hb := Finset.mem_biUnion.mpr ⟨v, hv, he⟩
        have hout : w ∉ d := fun hd ↦ hf (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hb, hd⟩))
        refine Or.inr ⟨w, Finset.mem_sdiff.mpr ⟨hb, hout⟩, ?_⟩
        change Reach (fun v ↦ (decide (w + v ∉ exposedSites d k) && o (w + v)) = true) (w - w)
        rw [sub_self]
        refine ⟨?_, .refl⟩
        simpa [show w + (0, 0) = w from Prod.ext (add_zero _) (add_zero _)] using And.intro hf ho
      · refine Or.inr ⟨x, hx, hreach.1, hreach.2.tail
          ⟨(mem_neighbors_iff_adj _ _).mp (neighbors_sub x he), ?_⟩⟩
        simpa [add_comm x] using And.intro hf ho

private theorem infinite_remainder {d : Finset Site} {o : Site → Bool} (h0 : (0, 0) ∈ d)
    (h : (Set.ofPred (Reach (fun w ↦ o w = true))).Infinite) :
    o (0, 0) = true ∧ ∃ x ∈ exits d (insideCluster d o),
      (remainder o (exposedSites d (insideCluster d o)) x).Infinite := by
  obtain ⟨y, hy⟩ := h.nonempty
  refine ⟨(show Reach (fun w ↦ o w = true) y from hy).1, ?_⟩
  let k := insideCluster d o
  by_contra! hfin
  apply h
  have fin : (⋃ x ∈ exits d k, (fun v : Site ↦ v + x) '' remainder o (exposedSites d k) x).Finite :=
    (exits d k).finite_toSet.biUnion (fun x hx ↦ (hfin x hx).image _)
  apply (k.finite_toSet.union fin).subset
  intro z hz
  rcases reached_after_exit h0 hz with hz | ⟨x, hx, hr⟩
  · exact Or.inl hz
  · exact Or.inr (mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨hx, z - x, hr, sub_add_cancel z x⟩⟩)

private def exteriorRanks (f : Finset Site) (x : Site)
    (r : ({z : Site // z ∉ f} → unitInterval)) : Ranks :=
  fun v ↦ if h : x + v ∈ f then 1 else r ⟨x + v, h⟩

private theorem exteriorRanks_measurable (f : Finset Site) (x : Site) :
    Measurable (exteriorRanks f x) := by
  apply Measurable.of_eval
  intro v
  unfold exteriorRanks
  split
  · exact measurable_const
  · exact measurable_pi_apply _

private def exteriorEvent (p : unitInterval) (f : Finset Site) (x : Site) : Set Ranks :=
  (fun (u : Ranks) (v : {z : Site // z ∉ f}) ↦ u v) ⁻¹' (exteriorRanks f x ⁻¹' percolates p)

private theorem residual_subset_exterior (p : unitInterval) (f : Finset Site) (x : Site) :
    {u : Ranks | (remainder (occupiedAt p u) f x).Infinite} ⊆ exteriorEvent p f x := by
  intro u hu
  apply hu.mono
  intro z hz
  dsimp only [remainder, Set.mem_ofPred_eq] at hz
  dsimp only [exteriorEvent, Set.mem_preimage, percolates, Set.mem_ofPred_eq]
  exact reach_mono (fun v hv ↦ by
    obtain ⟨hf, ho⟩ := Bool.and_eq_true_iff.mp hv
    simpa [occupiedAt, exteriorRanks, of_decide_eq_true hf] using ho) hz

private theorem exterior_mass_le (p : unitInterval) (f : Finset Site) (x : Site) :
    marks.real (exteriorEvent p f x) ≤ theta p := by
  let shift := fun (u : Ranks) (v : Site) ↦ u (x + v)
  have sub : exteriorEvent p f x ⊆ shift ⁻¹' percolates p := by
    intro u hu
    apply hu.mono
    intro z hz
    dsimp only [exteriorEvent, Set.mem_preimage, percolates, Set.mem_ofPred_eq] at hz ⊢
    exact reach_mono (fun v hv ↦ by
      change u (x + v) ≤ p
      by_cases hmem : x + v ∈ f
      · have h1 : (1 : unitInterval) ≤ p := by simpa [exteriorRanks, hmem] using hv
        exact (unitInterval.le_one _).trans h1
      · simpa [exteriorRanks, hmem] using hv) hz
  have hmap : marks.map shift = marks := Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Site ↦ (volume : Measure unitInterval)) (f := fun v ↦ x + v)
    (fun _ _ h ↦ add_left_cancel h)
  calc
    _ ≤ marks.real (shift ⁻¹' percolates p) := measureReal_mono sub (measure_ne_top _ _)
    _ = theta p := by
      have mp : MeasurePreserving shift marks marks :=
        ⟨Measurable.of_eval fun v ↦ measurable_pi_apply _, hmap⟩
      exact mp.measureReal_preimage (percolates_measurable p).nullMeasurableSet

private theorem exposed_exit_mass (p : unitInterval) (f k : Finset Site) (x : Site) :
    marks.real (pattern p f k ∩ exteriorEvent p f x) ≤ marks.real (pattern p f k) * theta p := by
  let obs : Set (f → unitInterval) := univ.pi (fun z ↦ if z.val ∈ k then Iic p else Ioi p)
  have ho : MeasurableSet obs := MeasurableSet.univ_pi fun z ↦ by
    split <;> measurability
  have eq : (fun (u : Ranks) (z : (f : Set Site)) ↦ u z) ⁻¹' obs = pattern p f k := by
    ext u
    simp [obs, pattern, Set.mem_pi]
  have ind : iIndepFun (fun (i : Site) (u : Ranks) ↦ u i) marks :=
    iIndepFun_infinitePi (P := fun _ : Site ↦ (volume : Measure unitInterval))
      (X := fun _ v ↦ v) (fun _ ↦ measurable_id)
  have hi := iIndepFun.indepFun_set (f : Set Site) (f : Set Site)ᶜ disjoint_compl_right ind
    (fun i ↦ measurable_pi_apply i)
  have h := hi.measure_inter_preimage_eq_mul obs (exteriorRanks f x ⁻¹' percolates p) ho
    ((percolates_measurable p).preimage (exteriorRanks_measurable f x))
  rw [eq] at h
  change marks (pattern p f k ∩ exteriorEvent p f x) =
    marks (pattern p f k) * marks (exteriorEvent p f x) at h
  rw [measureReal_def, h, ENNReal.toReal_mul]
  exact mul_le_mul_of_nonneg_left (exterior_mass_le p f x) ENNReal.toReal_nonneg

private theorem theta_le_exitCost_mul (d : Finset Site) (hd : (0, 0) ∈ d) (p : unitInterval) :
    theta p ≤ exitCost d (p : ℝ) * theta p := by
  let event := fun (k : Finset Site) (x : Site) ↦
    pattern p (exposedSites d k) k ∩ exteriorEvent p (exposedSites d k) x
  have cover : percolates p ⊆ ⋃ k ∈ rootedAnimals d, ⋃ x ∈ exits d k, event k x := by
    intro u hu
    have hu' : (Set.ofPred (Reach (fun w ↦ occupiedAt p u w = true))).Infinite := by
      simpa [percolates, occupiedAt] using hu
    obtain ⟨ho, x, hx, hinf⟩ := infinite_remainder hd hu'
    simp only [mem_iUnion]
    exact ⟨insideCluster d (occupiedAt p u), actual_rootedAnimal hd ho, x, hx,
      actual_pattern d p u, residual_subset_exterior p _ x hinf⟩
  calc
    theta p ≤ marks.real (⋃ k ∈ rootedAnimals d, ⋃ x ∈ exits d k, event k x) :=
      measureReal_mono cover (measure_ne_top _ _)
    _ ≤ ∑ k ∈ rootedAnimals d, marks.real (⋃ x ∈ exits d k, event k x) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ rootedAnimals d, ∑ x ∈ exits d k, marks.real (event k x) :=
      Finset.sum_le_sum fun k _ ↦ measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ rootedAnimals d, ∑ _x ∈ exits d k,
        marks.real (pattern p (exposedSites d k) k) * theta p :=
      Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun x _ ↦ exposed_exit_mass p _ k x
    _ = exitCost d (p : ℝ) * theta p := by
      rw [exitCost, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [pattern_mass p (show k ⊆ exposedSites d k from Finset.subset_union_left)]
      simp [mul_assoc]

private theorem finite_exit_criterion (d : Finset Site) (hd : (0, 0) ∈ d) (p : unitInterval)
    (hcost : exitCost d (p : ℝ) < 1) : theta p = 0 ∧ p ≤ criticalProbability := by
  have hz : theta p = 0 := by
    apply le_antisymm _ measureReal_nonneg
    by_contra! hpos
    have hpos' : 0 < theta p := hpos
    exact (theta_le_exitCost_mul d hd p).not_gt (by simpa using mul_lt_mul_of_pos_right hcost hpos')
  refine ⟨hz, le_sInf (fun q hq ↦ ?_)⟩
  by_contra! hqp
  exact (show 0 < theta q from hq).not_ge (hz ▸ theta_mono hqp.le)

private def exitEvent (d : Finset Site) (p : unitInterval) (x : Site) : Set Ranks :=
  {u | x ∈ exits d (insideCluster d (occupiedAt p u))}

private theorem exitEvent_decomposition {d : Finset Site} (hd : (0, 0) ∈ d)
    (p : unitInterval) (x : Site) :
    exitEvent d p x = ⋃ k ∈ (rootedAnimals d).filter (fun k ↦ x ∈ exits d k),
      pattern p (exposedSites d k) k := by
  ext u
  simp only [mem_iUnion, exitEvent, mem_ofPred_eq]
  constructor
  · intro hx
    obtain ⟨v, hv, _⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hx).1
    have hr := ((insideCluster_iff _ _ _).mp hv).1
    exact ⟨_, Finset.mem_filter.mpr ⟨actual_rootedAnimal hd (Bool.and_eq_true_iff.mp hr).2, hx⟩,
      actual_pattern d p u⟩
  · rintro ⟨k, hk, hu⟩
    rw [insideCluster_of_pattern (Finset.mem_filter.mp hk).1 hu]
    exact (Finset.mem_filter.mp hk).2

private theorem exitCost_eq_sum (d : Finset Site) (hd : (0, 0) ∈ d) (p : unitInterval) :
    exitCost d (p : ℝ) = ∑ x ∈ exits d d, marks.real (exitEvent d p x) := by
  have mass (x : Site) : marks.real (exitEvent d p x) =
      ∑ k ∈ rootedAnimals d, if x ∈ exits d k then
        (p : ℝ) ^ k.card * (1 - p : ℝ) ^ (exposedSites d k \ k).card else 0 := by
    rw [exitEvent_decomposition hd, measureReal_biUnion_finset]
    · rw [← Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ ↦ pattern_mass _ Finset.subset_union_left
    · intro a ha b hb hab
      apply Set.disjoint_left.mpr
      intro u hua hub
      exact hab ((insideCluster_of_pattern (Finset.mem_filter.mp ha).1 hua).symm.trans
        (insideCluster_of_pattern (Finset.mem_filter.mp hb).1 hub))
    · exact fun k _ ↦ pattern_measurable p _ k
  simp_rw [mass]
  rw [Finset.sum_comm, exitCost]
  apply Finset.sum_congr rfl
  intro k hk
  have hsub := exits_mono d (Finset.mem_powerset.mp (Finset.mem_filter.mp hk).1)
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
  simp

private def pathsToExit (x : Site) : Finset (Finset Site) :=
  (neighbors (0, 0)).biUnion fun a ↦ ((neighbors a).filter fun b ↦ x ∈ neighbors b).image
    fun b ↦ {(0, 0), a, b}

private def support (x : Site) : Finset Site :=
  (pathsToExit x).biUnion id

private def pathMasks (x : Site) : Finset (Finset Site) :=
  (support x).powerset.filter fun a ↦ ∃ w ∈ pathsToExit x, w ⊆ a

private theorem diamond_geometry : ∀ v ∈ ball 2, ∀ x ∈ neighbors v, x ∉ ball 2 →
    v ≠ (0, 0) ∧ ∀ w ∈ ball 2, v ∈ neighbors w → w ∈ neighbors (0, 0) := by decide +kernel

private theorem two_steps_inside : ∀ a ∈ neighbors (0, 0), a ∈ ball 2 ∧
    ∀ b ∈ neighbors a, b ∈ ball 2 := by decide +kernel

private theorem exit_iff_open_path (o : Site → Bool) {x : Site} (hx : x ∉ ball 2) :
    x ∈ exits (ball 2) (insideCluster (ball 2) o) ↔
      ∃ w ∈ pathsToExit x, ∀ z ∈ w, o z = true := by
  constructor
  · intro he
    obtain ⟨v, hv, hve⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp he).1
    have geom := diamond_geometry v (insideCluster_subset _ _ hv) x hve hx
    have hr := (insideCluster_iff _ _ _).mp hv
    have ho := (Bool.and_eq_true_iff.mp hr.1).2
    rcases Relation.ReflTransGen.cases_tail hr.2 with hv0 | ⟨a, path, edge, hb⟩
    · exact False.elim (geom.1 hv0)
    · have ha_open := reach_isOpen ⟨hr.1, path⟩
      obtain ⟨ha, hopen⟩ := Bool.and_eq_true_iff.mp ha_open
      have hadj : v ∈ neighbors a := (mem_neighbors_iff_adj a v).mpr edge
      have ha0 := geom.2 a (of_decide_eq_true ha) hadj
      refine ⟨{(0, 0), a, v}, Finset.mem_biUnion.mpr ⟨a, ha0, Finset.mem_image.mpr
        ⟨v, Finset.mem_filter.mpr ⟨hadj, hve⟩, rfl⟩⟩, ?_⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact ho
      · exact hopen
      · exact (Bool.and_eq_true_iff.mp hb).2
  · rintro ⟨w, hw, hopen⟩
    obtain ⟨a, ha, hpath⟩ := Finset.mem_biUnion.mp hw
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hpath
    obtain ⟨hab, hbx⟩ := Finset.mem_filter.mp hb
    obtain ⟨had, hbd⟩ := two_steps_inside a ha
    have hd0 : ((0, 0) : Site) ∈ ball 2 := by decide +kernel
    have h0 := hopen (0, 0) (by simp)
    have hoa := hopen a (by simp)
    have hob := hopen b (by simp)
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨b, (insideCluster_iff _ _ _).mpr ?_, hbx⟩, hx⟩
    refine ⟨by simp [hd0, h0], ?_⟩
    exact Relation.ReflTransGen.refl.tail
      ⟨(mem_neighbors_iff_adj (0, 0) a).mp ha, by simp [had, hoa]⟩
      |>.tail ⟨(mem_neighbors_iff_adj a b).mp hab, by simp [hbd b hab, hob]⟩

private theorem exit_mask_event (p : unitInterval) {x : Site} (hx : x ∉ ball 2) :
    exitEvent (ball 2) p x = ⋃ a ∈ pathMasks x, pattern p (support x) a := by
  ext u
  change x ∈ exits (ball 2) (insideCluster _ _) ↔ _
  rw [exit_iff_open_path _ hx]
  simp only [mem_iUnion]
  have sub {w} (hw : w ∈ pathsToExit x) : w ⊆ support x :=
    fun _ hz ↦ Finset.mem_biUnion.mpr ⟨w, hw, hz⟩
  constructor
  · rintro ⟨w, hw, ho⟩
    let a := (support x).filter fun z ↦ occupiedAt p u z = true
    have ha : u ∈ pattern p (support x) a := pattern_mem.mpr fun z hz ↦ by simp [a, hz]
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset ..),
      w, hw, fun z hz ↦ Finset.mem_filter.mpr ⟨sub hw hz, ho z hz⟩⟩, ha⟩
  · rintro ⟨a, ha, hu⟩
    obtain ⟨w, hw, hwsub⟩ := (Finset.mem_filter.mp ha).2
    exact ⟨w, hw, fun z hz ↦ (pattern_mem.mp hu z (sub hw hz)).trans (decide_eq_true (hwsub hz))⟩

private def profile (x : Site) : Multiset (ℕ × ℕ) :=
  (pathMasks x).val.map fun a ↦ (a.card, (support x \ a).card)

private theorem diamond_profile : (∑ x ∈ exits (ball 2) (ball 2), profile x) =
    4 • {(3, 0)} + 24 • {(3, 2)} + 32 • {(4, 1)} + 8 • {(5, 0)} := by decide +kernel

private noncomputable def evaluate (p : ℝ) : Multiset (ℕ × ℕ) →+ ℝ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun i ↦ p ^ i.1 * (1 - p) ^ i.2)

private theorem evaluate_single (p : ℝ) (i j : ℕ) :
    evaluate p {(i, j)} = p ^ i * (1 - p) ^ j := by
  simp [evaluate]

private theorem diamond_cost (p : unitInterval) :
    exitCost (ball 2) (p : ℝ) = 28 * (p : ℝ) ^ 3 - 16 * (p : ℝ) ^ 4 := by
  rw [exitCost_eq_sum _ (by decide +kernel)]
  have term (x : Site) (hx : x ∈ exits (ball 2) (ball 2)) :
      marks.real (exitEvent (ball 2) p x) = evaluate p (profile x) := by
    rw [exit_mask_event p (Finset.mem_sdiff.mp hx).2, measure_pattern_family p (support x) (pathMasks x)
      (fun a ha ↦ Finset.mem_powerset.mp (Finset.mem_filter.mp ha).1)]
    change _ = (((pathMasks x).val.map _).map _).sum
    rw [Multiset.map_map]
    rfl
  rw [Finset.sum_congr rfl term, ← map_sum, diamond_profile]
  simp only [map_add, map_nsmul, evaluate_single, nsmul_eq_mul, pow_zero, mul_one]
  ring

/-- Rigorous lower bound `0.35518486 ≤ p_c` from the exact radius-two diamond exit test. -/
theorem radius_two_lower_bound :
    (35518486 / 100000000 : ℝ) ≤ (criticalProbability : ℝ) := by
  let p : unitInterval := ⟨35518486 / 100000000, by norm_num, by norm_num⟩
  have hcost : exitCost (ball 2) (p : ℝ) < 1 := by
    rw [diamond_cost]
    norm_num [p]
  exact (finite_exit_criterion (ball 2) (by decide +kernel) p hcost).2

end SquareSite.ExitLowerBound
