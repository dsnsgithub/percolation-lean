module

public import SquareSite.Upper.JRectangle
public import SquareSite.FiniteRange.Tail
public import SquareSite.FiniteRange.Infinite
public import SquareSite.Duality.Probability
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Sharpness and self-duality for `J`: `p_c(J) ≤ 1/2`

Using `FiniteRange.certificate_of_extinction` together with `JAut` vertex-transitivity of `J`
and the `(J, J*)` planar duality dichotomy (`jCrossing_dichotomy`), we prove that every
parameter strictly above `1/2` has positive percolation probability in `J`:
`∀ P : unitInterval, (1/2 : ℝ) < P → 0 < jTheta P`.
-/

@[expose] public section

open Set MeasureTheory Filter Classical
open scoped Topology unitInterval BigOperators

namespace SquareSite.Upper

open SquareSite.Duality SquareSite.Comparison

noncomputable def jTheta (p : unitInterval) : ℝ :=
  marks.real (FiniteRange.infiniteEvent jNeighbors p)

noncomputable def jCritical : unitInterval :=
  sInf {p | 0 < jTheta p}

theorem jTheta_mono : Monotone jTheta := by
  intro p q hpq
  apply measureReal_mono _ (measure_ne_top _ _)
  intro u hu
  apply Set.Infinite.mono _ hu
  intro z hz
  exact FiniteRange.Path.mono (fun v hv ↦ decide_eq_true ((of_decide_eq_true hv).trans hpq)) hz

/-- A bijection on `Site` induces a measure-preserving map on `marks`. -/
theorem perm_preserving (f : Site → Site) (hf : Function.Injective f) :
    MeasurePreserving (fun (u : Ranks) z ↦ u (f z)) marks marks := by
  refine ⟨Measurable.of_eval fun z ↦ measurable_pi_apply _, ?_⟩
  unfold marks
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Site ↦ (volume : Measure unitInterval)) hf

/-- Horizontal sign flip `sflip false = id`, `sflip true (x, y) = (-x, y)`. -/
def sflip (b : Bool) (z : Site) : Site :=
  (if b then -z.1 else z.1, z.2)

theorem sflip_injective (b : Bool) : Function.Injective (sflip b) := by
  intro ⟨x1, y1⟩ ⟨x2, y2⟩ h
  cases b <;> simp [sflip] at h <;> ext <;> omega

theorem jAut_inv_eq (x v : Site) :
    (JAut.toOrigin x).inv.apply v = x + sflip (JAut.toOrigin x).flip v := by
  rcases x with ⟨x1, x2⟩; rcases v with ⟨v1, v2⟩
  unfold JAut.toOrigin
  split_ifs <;> simp [JAut.inv, JAut.apply, sflip] <;> omega

/-- Path decomposition after last exit from `inside jNeighbors d o`, using `JAut.toOrigin x`. -/
private theorem j_reached_after_exit {d : Finset Site} {o : Site → Bool} (h0 : (0, 0) ∈ d)
    {z : Site} (hr : FiniteRange.Path jNeighbors o z) :
    let k := FiniteRange.inside jNeighbors d o
    z ∈ k ∨ ∃ x ∈ FiniteRange.exits jNeighbors d k,
      FiniteRange.Path jNeighbors
        (fun v ↦ decide (x + sflip (JAut.toOrigin x).flip v ∉ FiniteRange.exposed jNeighbors d k) &&
          o (x + sflip (JAut.toOrigin x).flip v))
        ((JAut.toOrigin x).apply z) := by
  let k := FiniteRange.inside jNeighbors d o
  change z ∈ k ∨ ∃ x ∈ FiniteRange.exits jNeighbors d k, _
  induction hr with
  | origin ho => exact Or.inl ((FiniteRange.inside_iff d o _).mpr (.origin (by simp [h0, ho])))
  | @step v w _ he ho ih =>
    by_cases hw : w ∈ k
    · exact Or.inl hw
    · have hf : w ∉ FiniteRange.exposed jNeighbors d k := by
        intro hexp
        rcases Finset.mem_union.mp hexp with hwk | hbd
        · exact hw hwk
        · rcases Finset.mem_inter.mp hbd with ⟨hnb, hwd⟩
          rcases Finset.mem_biUnion.mp hnb with ⟨u, huk, hwu⟩
          have hu := (FiniteRange.inside_iff d o u).mp huk
          exact hw ((FiniteRange.inside_iff d o w).mpr (.step hu hwu (by simp [hwd, ho])))
      rcases ih with hv | ⟨x, hx, hreach⟩
      · have hb := Finset.mem_biUnion.mpr ⟨v, hv, he⟩
        have hout : w ∉ d :=
          fun hd ↦ hf (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hb, hd⟩))
        refine Or.inr ⟨w, Finset.mem_sdiff.mpr ⟨hb, hout⟩, ?_⟩
        rw [JAut.toOrigin_self]
        refine .origin ?_
        have hzero : w + sflip (JAut.toOrigin w).flip (0, 0) = w := by
          cases (JAut.toOrigin w).flip <;> simp [sflip]
        rw [hzero]; exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hf, ho⟩
      · refine Or.inr ⟨x, hx, .step hreach ((JAut.toOrigin x).apply_jNeighbors.mp he) ?_⟩
        rw [← jAut_inv_eq, JAut.inv_apply]
        exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true hf, ho⟩

/-- Group-invariant version of `translated_sum_bound` over `JAut`. -/
private theorem jAut_sum_bound (τ : Site → ℝ) (hτ : ∀ z, τ z ≤ 1)
    (d : Finset Site) (keys : Finset (Finset Site)) (E : Finset Site → Finset Site)
    (w : Finset Site → ℝ) (nonneg : ∀ k, 0 ≤ w k) (φ : ℝ)
    (cost : φ = ∑ k ∈ keys, (E k).card * w k) (hcost : φ < 1)
    (recurrence : ∀ z, τ z ≤ (if z ∈ d then 1 else 0) +
      ∑ k ∈ keys, ∑ x ∈ E k, w k * τ ((JAut.toOrigin x).apply z))
    (s : Finset Site) : ∑ z ∈ s, τ z ≤ d.card / (1 - φ) := by
  classical
  let mass := fun g : JAut ↦ ∑ z ∈ s, τ (g.apply z)
  let M := ⨆ g : JAut, mass g
  have bdd : BddAbove (range mass) := by
    refine ⟨(s.card : ℝ), ?_⟩
    rintro _ ⟨g, rfl⟩
    calc mass g ≤ ∑ _z ∈ s, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ hτ _
      _ = _ := by simp
  have leM (g : JAut) : mass g ≤ M := le_ciSup bdd g
  have est (g : JAut) : mass g ≤ d.card + φ * M := by
    have inside : (∑ z ∈ s, if g.apply z ∈ d then (1 : ℝ) else 0) ≤ d.card := by
      let t := s.filter fun z ↦ g.apply z ∈ d
      have sub : t.image g.apply ⊆ d := by
        intro y hy
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        exact (Finset.mem_filter.mp hz).2
      have hc := Finset.card_le_card sub
      rw [Finset.card_image_of_injective _ g.apply_injective] at hc
      rw [← Finset.sum_filter]; simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hc
    have reorganize :
        (∑ z ∈ s, ∑ k ∈ keys, ∑ x ∈ E k, w k * τ ((JAut.toOrigin x).apply (g.apply z))) =
        ∑ k ∈ keys, ∑ x ∈ E k, w k * mass ((JAut.toOrigin x).comp g) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro z _
      rw [JAut.apply_comp]
    have tail :
        (∑ z ∈ s, ∑ k ∈ keys, ∑ x ∈ E k, w k * τ ((JAut.toOrigin x).apply (g.apply z))) ≤ φ * M := by
      rw [reorganize, cost, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro k _
      calc ∑ x ∈ E k, w k * mass ((JAut.toOrigin x).comp g)
          ≤ ∑ _x ∈ E k, w k * M := Finset.sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left (leM _) (nonneg k)
        _ = (E k).card * w k * M := by simp [mul_assoc]
    calc mass g
        ≤ ∑ z ∈ s, ((if g.apply z ∈ d then (1 : ℝ) else 0) +
            ∑ k ∈ keys, ∑ x ∈ E k, w k * τ ((JAut.toOrigin x).apply (g.apply z))) :=
          Finset.sum_le_sum fun z _ ↦ recurrence (g.apply z)
      _ = (∑ z ∈ s, if g.apply z ∈ d then (1 : ℝ) else 0) +
            (∑ z ∈ s, ∑ k ∈ keys, ∑ x ∈ E k, w k * τ ((JAut.toOrigin x).apply (g.apply z))) :=
          Finset.sum_add_distrib
      _ ≤ d.card + φ * M := add_le_add inside tail
  have hM : M ≤ d.card + φ * M := by
    have : Nonempty JAut := ⟨JAut.toOrigin (0, 0)⟩
    exact ciSup_le est
  let idG : JAut := ⟨false, (0, 0), by simp⟩
  have hid : mass idG = ∑ z ∈ s, τ z := by
    apply Finset.sum_congr rfl
    intro ⟨x, y⟩ _
    simp [idG, JAut.apply]
  rw [← hid]
  have hle : mass idG ≤ M := leM idG
  have hpos : 0 < 1 - φ := sub_pos.mpr hcost
  rw [le_div_iff₀ hpos]
  nlinarith

private theorem j_connection_exit_bound (d : Finset Site) (hd : (0, 0) ∈ d) (p : unitInterval) (z : Site) :
    FiniteRange.connectivity jNeighbors p z ≤ (if z ∈ d then 1 else 0) +
      ∑ k ∈ FiniteRange.animals jNeighbors d, ∑ x ∈ FiniteRange.exits jNeighbors d k,
        marks.real (pattern p (FiniteRange.exposed jNeighbors d k) k) *
          FiniteRange.connectivity jNeighbors p ((JAut.toOrigin x).apply z) := by
  by_cases hzd : z ∈ d
  · rw [ite_eq_left hzd]
    apply (show FiniteRange.connectivity jNeighbors p z ≤ 1 from measureReal_le_one).trans
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg measureReal_nonneg measureReal_nonneg)
  rw [ite_eq_right hzd, zero_add]
  let G := fun (x : Site) (o : Site → Bool) ↦
    FiniteRange.Path jNeighbors (fun v ↦ o (sflip (JAut.toOrigin x).flip v)) ((JAut.toOrigin x).apply z)
  let event := fun (k : Finset Site) (x : Site) ↦
    pattern p (FiniteRange.exposed jNeighbors d k) k ∩
      {u : Ranks | G x (fun v ↦ decide (x + v ∉ FiniteRange.exposed jNeighbors d k) &&
        occupiedAt p u (x + v))}
  have cover : {u | FiniteRange.Path jNeighbors (occupiedAt p u) z} ⊆
      ⋃ k ∈ FiniteRange.animals jNeighbors d, ⋃ x ∈ FiniteRange.exits jNeighbors d k, event k x := by
    intro u hu
    obtain h | ⟨x, hx, hrem⟩ := j_reached_after_exit hd hu
    · exact False.elim (hzd (FiniteRange.inside_subset _ _ h))
    · simp only [mem_iUnion]
      exact ⟨_, FiniteRange.actual_rootedAnimal hd hu.origin_open, x, hx,
        FiniteRange.actual_pattern d p u, hrem⟩
  have hG_eq (x : Site) :
      marks.real {u : Ranks | G x (occupiedAt p u)} =
        FiniteRange.connectivity jNeighbors p ((JAut.toOrigin x).apply z) := by
    have hset : {u : Ranks | G x (occupiedAt p u)} =
        (fun (u : Ranks) v ↦ u (sflip (JAut.toOrigin x).flip v)) ⁻¹'
          {u : Ranks | FiniteRange.Path jNeighbors (occupiedAt p u) ((JAut.toOrigin x).apply z)} := by
      ext u; rfl
    rw [hset]
    exact (perm_preserving _ (sflip_injective _)).measureReal_preimage
      (FiniteRange.path_event_measurable jNeighbors p _).nullMeasurableSet
  have hG_meas (x : Site) : MeasurableSet {u : Ranks | G x (occupiedAt p u)} := by
    have hset : {u : Ranks | G x (occupiedAt p u)} =
        (fun (u : Ranks) v ↦ u (sflip (JAut.toOrigin x).flip v)) ⁻¹'
          {u : Ranks | FiniteRange.Path jNeighbors (occupiedAt p u) ((JAut.toOrigin x).apply z)} := by
      ext u; rfl
    rw [hset]
    exact (FiniteRange.path_event_measurable jNeighbors p _).preimage
      (perm_preserving _ (sflip_injective _)).measurable
  calc
    _ ≤ marks.real (⋃ k ∈ FiniteRange.animals jNeighbors d,
          ⋃ x ∈ FiniteRange.exits jNeighbors d k, event k x) :=
        measureReal_mono cover (measure_ne_top _ _)
    _ ≤ ∑ k ∈ FiniteRange.animals jNeighbors d,
          marks.real (⋃ x ∈ FiniteRange.exits jNeighbors d k, event k x) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ FiniteRange.animals jNeighbors d,
          ∑ x ∈ FiniteRange.exits jNeighbors d k, marks.real (event k x) :=
        Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _
    _ ≤ _ := by
        apply Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun x _ ↦ ?_
        rw [← hG_eq x]
        exact pattern_residual_bound p _ k x (G x)
          (fun h hreach ↦ FiniteRange.Path.mono (fun v hv ↦ h _ hv) hreach)
          (hG_meas x)

theorem j_summable_connectivity (d : Finset Site) (hd : (0, 0) ∈ d) (p : unitInterval)
    (hcost : FiniteRange.potential jNeighbors d p < 1) :
    Summable (FiniteRange.connectivity jNeighbors p) := by
  apply summable_of_sum_le (c := d.card / (1 - FiniteRange.potential jNeighbors d p))
    (fun _ ↦ measureReal_nonneg)
  exact jAut_sum_bound (FiniteRange.connectivity jNeighbors p) (fun _ ↦ measureReal_le_one) d
    (FiniteRange.animals jNeighbors d) (FiniteRange.exits jNeighbors d)
    (fun k ↦ marks.real (pattern p (FiniteRange.exposed jNeighbors d k) k))
    (fun _ ↦ measureReal_nonneg) _ (FiniteRange.potential_by_clusters d hd p) hcost
    (j_connection_exit_bound d hd p)

theorem j_scaled_tail (q : unitInterval) (hq : q < jCritical) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * marks.real (FiniteRange.largeCluster jNeighbors q n))
      atTop (𝓝 0) := by
  obtain ⟨t, hqt, ht⟩ := exists_between hq
  have hz : jTheta t = 0 := le_antisymm (le_of_not_gt (fun h ↦
    ht.not_ge (sInf_le (s := {s | 0 < jTheta s}) h))) measureReal_nonneg
  obtain ⟨d, hd, hw⟩ := FiniteRange.certificate_of_extinction hqt
    (lt_of_lt_of_le (show (t : ℝ) < jCritical from ht) jCritical.2.2) hz
  exact FiniteRange.scaled_largeCluster jNeighbors q (j_summable_connectivity d hd q hw)

/-- Each `J`-step changes the first coordinate by at most 1, so a path visits every column. -/
private theorem jPath_columns {R : Site → Site → Prop} (hR : ∀ a b, R a b → b ∈ jNeighbors a)
    {a b : Site} (h : Relation.ReflTransGen R a b) :
    ∀ x, a.1 ≤ x → x ≤ b.1 → ∃ z, Relation.ReflTransGen R a z ∧ z.1 = x := by
  induction h with
  | refl => exact fun x h1 h2 ↦ ⟨_, .refl, le_antisymm h1 h2⟩
  | @tail v w _ he ih =>
    intro x hax hxw
    by_cases h : x ≤ v.1
    · exact ih x hax h
    · have lim := (abs_le.mp (jNeighbors_step_le (hR v w he)).1).2
      exact ⟨w, ‹Relation.ReflTransGen R a v›.tail he, by omega⟩

/-- Each `J*`-step changes the second coordinate by at most 1, so a path visits every row. -/
private theorem jDualPath_rows {R : Site → Site → Prop} (hR : ∀ a b, R a b → b ∈ jDualNeighbors a)
    {a b : Site} (h : Relation.ReflTransGen R a b) :
    ∀ y, a.2 ≤ y → y ≤ b.2 → ∃ z, Relation.ReflTransGen R a z ∧ z.2 = y := by
  induction h with
  | refl => exact fun y h1 h2 ↦ ⟨_, .refl, le_antisymm h1 h2⟩
  | @tail v w _ he ih =>
    intro y hay hyw
    by_cases h : y ≤ v.2
    · exact ih y hay h
    · have lim := (abs_le.mp (jDualNeighbors_step_le (hR v w he)).2).2
      exact ⟨w, ‹Relation.ReflTransGen R a v›.tail he, by omega⟩

private theorem jLR_cover (p : unitInterval) (n : ℕ) :
    {u : Ranks | jOpenCrossingLR (occupiedAt p u) n n} ⊆
      ⋃ y ∈ Finset.Icc (0 : ℤ) n,
        (fun (u : Ranks) z ↦ u ((JAut.toOrigin (0, y)).inv.apply z)) ⁻¹'
          FiniteRange.largeCluster jNeighbors p n := by
  rintro u ⟨a, b, ha, ha0, hao, hb, hr⟩
  obtain ⟨ax, ay⟩ := a
  dsimp only at ha0
  subst ax
  let start : Site := (0, ay)
  have cols := jPath_columns (fun _ _ (he : jOpenStep _ n n _ _) ↦ he.1) hr
  let rng := Finset.Icc (0 : ℤ) n
  have pick (i : ℤ) : ∃ w : Site, i ∈ rng →
      Relation.ReflTransGen (jOpenStep (occupiedAt p u) n n) start w ∧ w.1 = i := by
    by_cases hi : i ∈ rng
    · obtain ⟨w, hw⟩ := cols i (Finset.mem_Icc.mp hi).1 (hb ▸ (Finset.mem_Icc.mp hi).2)
      exact ⟨w, fun _ ↦ hw⟩
    · exact ⟨start, fun h ↦ (hi h).elim⟩
  choose W hW using pick
  simp only [mem_iUnion]
  refine ⟨ay, Finset.mem_Icc.mpr ⟨ha.2.2.1, ha.2.2.2⟩,
    rng.image (fun i ↦ (JAut.toOrigin start).apply (W i)), ?_, ?_⟩
  · have inj : Set.InjOn (fun i ↦ (JAut.toOrigin start).apply (W i)) (rng : Set ℤ) := by
      intro i hi j hj he
      have hW' := (JAut.toOrigin start).apply_injective he
      rw [← (hW i hi).2, ← (hW j hj).2, hW']
    rw [Finset.card_image_of_injOn inj]
    simp [rng, Int.card_Icc]
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    have hpath := (hW i hi).1
    have lift : ∀ w, Relation.ReflTransGen (jOpenStep (occupiedAt p u) n n) start w →
        FiniteRange.Path jNeighbors
          (occupiedAt p (fun v ↦ u ((JAut.toOrigin start).inv.apply v)))
          ((JAut.toOrigin start).apply w) := by
      intro w hw
      induction hw with
      | refl =>
        rw [JAut.toOrigin_self]
        refine .origin ?_
        have h0 : (JAut.toOrigin start).inv.apply (0, 0) = start := by
          rw [← JAut.toOrigin_self start, JAut.inv_apply]
        simpa [occupiedAt, h0] using hao
      | @tail v₁ v₂ _ hstep ih =>
        refine .step ih ((JAut.toOrigin start).apply_jNeighbors.mp hstep.1) ?_
        simpa [occupiedAt, JAut.inv_apply] using hstep.2.2
    exact lift (W i) hpath

private theorem jDualBT_cover (p : unitInterval) (n : ℕ) :
    {u : Ranks | jDualClosedCrossingBT (occupiedAt p u) n n} ⊆
      ⋃ x ∈ Finset.Icc (0 : ℤ) n,
        (fun (u : Ranks) z ↦ σ (u (
          let w := (JAut.toOrigin (x + 1, 0)).inv.apply z
          (w.1 - 1, w.2)))) ⁻¹'
          FiniteRange.largeCluster jNeighbors (σ p) n := by
  rintro u ⟨a, b, ha, ha0, hac, hb, hr⟩
  obtain ⟨ax, ay⟩ := a
  dsimp only at ha0
  subst ay
  let start : Site := (ax, 0)
  have rows := jDualPath_rows (fun _ _ (he : jDualClosedStep _ n n _ _) ↦ he.1) hr
  let rng := Finset.Icc (0 : ℤ) n
  have pick (i : ℤ) : ∃ w : Site, i ∈ rng →
      Relation.ReflTransGen (jDualClosedStep (occupiedAt p u) n n) start w ∧ w.2 = i := by
    by_cases hi : i ∈ rng
    · obtain ⟨w, hw⟩ := rows i (Finset.mem_Icc.mp hi).1 (hb ▸ (Finset.mem_Icc.mp hi).2)
      exact ⟨w, fun _ ↦ hw⟩
    · exact ⟨start, fun h ↦ (hi h).elim⟩
  choose W hW using pick
  simp only [mem_iUnion]
  let g := JAut.toOrigin (ax + 1, 0)
  refine ⟨ax, Finset.mem_Icc.mpr ⟨ha.1, ha.2.1⟩,
    rng.image (fun i ↦ g.apply ((W i).1 + 1, (W i).2)), ?_, ?_⟩
  · have inj : Set.InjOn (fun i ↦ g.apply ((W i).1 + 1, (W i).2)) (rng : Set ℤ) := by
      intro i hi j hj he
      have h1 := g.apply_injective he
      have h2 : (W i).2 = (W j).2 := (Prod.mk.inj h1).2
      rw [← (hW i hi).2, ← (hW j hj).2, h2]
    rw [Finset.card_image_of_injOn inj]
    simp [rng, Int.card_Icc]
  · intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    have hclosed_open : ∀ w, occupiedAt p u w = false →
        occupiedAt (σ p) (fun v ↦ σ (u v)) w = true := by
      intro w hw
      simp only [occupiedAt, decide_eq_false_iff_not, not_le] at hw
      simp only [occupiedAt, decide_eq_true_eq]
      exact (unitInterval.symm_le_symm).mpr hw.le
    have lift : ∀ w, Relation.ReflTransGen (jDualClosedStep (occupiedAt p u) n n) start w →
        FiniteRange.Path jNeighbors
          (occupiedAt (σ p) (fun v ↦ σ (u (let t := g.inv.apply v; (t.1 - 1, t.2)))))
          (g.apply (w.1 + 1, w.2)) := by
      intro w hw
      induction hw with
      | refl =>
        change FiniteRange.Path jNeighbors _ (g.apply (ax + 1, 0))
        rw [JAut.toOrigin_self]
        refine .origin ?_
        have h0 : g.inv.apply (0, 0) = (ax + 1, 0) := by
          rw [← JAut.toOrigin_self (ax + 1, 0)]
          exact JAut.inv_apply g _
        have h1 : (let t := g.inv.apply (0, 0); (t.1 - 1, t.2)) = start := by
          rw [h0]; simp [start]
        simpa [occupiedAt, h1] using hclosed_open start hac
      | @tail v₁ v₂ _ hstep ih =>
        have hnb : g.apply (v₂.1 + 1, v₂.2) ∈ jNeighbors (g.apply (v₁.1 + 1, v₁.2)) :=
          g.apply_jNeighbors.mp (jNeighbors_shift_dual.mp hstep.1)
        refine .step ih hnb ?_
        have h1 : (let t := g.inv.apply (g.apply (v₂.1 + 1, v₂.2)); (t.1 - 1, t.2)) = v₂ := by
          rw [JAut.inv_apply]; ext <;> simp
        simpa [occupiedAt, h1] using hclosed_open v₂ hstep.2.2
    exact lift (W i) (hW i hi).1

private theorem j_half_crossing_bound (n : ℕ) :
    (1 : ℝ) ≤ 2 * (n + 1 : ℝ) *
      marks.real (FiniteRange.largeCluster jNeighbors ⟨1 / 2, by norm_num⟩ n) := by
  let half : unitInterval := ⟨1 / 2, by norm_num⟩
  have hsymm : σ half = half := by ext; simp [half, unitInterval.symm]; norm_num
  have hcover : (Set.univ : Set Ranks) ⊆
      {u | jOpenCrossingLR (occupiedAt half u) n n} ∪
      {u | jDualClosedCrossingBT (occupiedAt half u) n n} := fun u _ ↦
    jCrossing_dichotomy (occupiedAt half u) n n
  have hLR : marks.real {u | jOpenCrossingLR (occupiedAt half u) n n} ≤
      (n + 1 : ℝ) * marks.real (FiniteRange.largeCluster jNeighbors half n) := by
    calc _ ≤ marks.real (⋃ y ∈ Finset.Icc (0 : ℤ) n,
            (fun (u : Ranks) z ↦ u ((JAut.toOrigin (0, y)).inv.apply z)) ⁻¹'
              FiniteRange.largeCluster jNeighbors half n) :=
          measureReal_mono (jLR_cover half n) (measure_ne_top _ _)
      _ ≤ ∑ y ∈ Finset.Icc (0 : ℤ) n,
            marks.real ((fun (u : Ranks) z ↦ u ((JAut.toOrigin (0, y)).inv.apply z)) ⁻¹'
              FiniteRange.largeCluster jNeighbors half n) :=
          measureReal_biUnion_finset_le _ _
      _ = ∑ _y ∈ Finset.Icc (0 : ℤ) n,
            marks.real (FiniteRange.largeCluster jNeighbors half n) := by
          apply Finset.sum_congr rfl
          intro y _
          exact (perm_preserving _ (JAut.apply_injective _)).measureReal_preimage
            (FiniteRange.largeCluster_measurable jNeighbors half n).nullMeasurableSet
      _ = _ := by simp [Int.card_Icc]
  have hBT : marks.real {u | jDualClosedCrossingBT (occupiedAt half u) n n} ≤
      (n + 1 : ℝ) * marks.real (FiniteRange.largeCluster jNeighbors half n) := by
    have hmp_symm := Duality.reflect_preserving
    calc _ ≤ marks.real (⋃ x ∈ Finset.Icc (0 : ℤ) n,
            (fun (u : Ranks) z ↦ σ (u (
              let w := (JAut.toOrigin (x + 1, 0)).inv.apply z
              (w.1 - 1, w.2)))) ⁻¹'
              FiniteRange.largeCluster jNeighbors (σ half) n) :=
          measureReal_mono (jDualBT_cover half n) (measure_ne_top _ _)
      _ ≤ ∑ x ∈ Finset.Icc (0 : ℤ) n,
            marks.real ((fun (u : Ranks) z ↦ σ (u (
              let w := (JAut.toOrigin (x + 1, 0)).inv.apply z
              (w.1 - 1, w.2)))) ⁻¹'
              FiniteRange.largeCluster jNeighbors (σ half) n) :=
          measureReal_biUnion_finset_le _ _
      _ = ∑ _x ∈ Finset.Icc (0 : ℤ) n,
            marks.real (FiniteRange.largeCluster jNeighbors half n) := by
          apply Finset.sum_congr rfl
          intro x _
          let f : Site → Site := fun z ↦
            let w := (JAut.toOrigin (x + 1, 0)).inv.apply z
            (w.1 - 1, w.2)
          have hf : Function.Injective f := by
            intro z1 z2 h
            have h1 : (JAut.toOrigin (x + 1, 0)).inv.apply z1 =
                (JAut.toOrigin (x + 1, 0)).inv.apply z2 := by
              have hx := congrArg Prod.fst h
              have hy := congrArg Prod.snd h
              ext <;> dsimp [f] at hx hy <;> omega
            exact (JAut.apply_injective _) h1
          have hmp := (perm_preserving f hf).comp hmp_symm
          rw [hsymm]
          exact hmp.measureReal_preimage
            (FiniteRange.largeCluster_measurable jNeighbors half n).nullMeasurableSet
      _ = _ := by simp [Int.card_Icc]
  have huniv : (1 : ℝ) = marks.real (Set.univ : Set Ranks) := by simp
  calc (1 : ℝ) = marks.real (Set.univ : Set Ranks) := huniv
    _ ≤ marks.real ({u | jOpenCrossingLR (occupiedAt half u) n n} ∪
          {u | jDualClosedCrossingBT (occupiedAt half u) n n}) :=
        measureReal_mono hcover (measure_ne_top _ _)
    _ ≤ marks.real {u | jOpenCrossingLR (occupiedAt half u) n n} +
          marks.real {u | jDualClosedCrossingBT (occupiedAt half u) n n} :=
        measureReal_union_le _ _
    _ ≤ (n + 1 : ℝ) * marks.real (FiniteRange.largeCluster jNeighbors half n) +
          (n + 1 : ℝ) * marks.real (FiniteRange.largeCluster jNeighbors half n) :=
        add_le_add hLR hBT
    _ = 2 * (n + 1 : ℝ) * marks.real (FiniteRange.largeCluster jNeighbors half n) := by ring

/-- **Kesten-type upper bound on `J`**: `p_c(J) ≤ 1/2`. -/
theorem jCritical_le_half : (jCritical : ℝ) ≤ 1 / 2 := by
  by_contra! h
  let half : unitInterval := ⟨1 / 2, by norm_num⟩
  have hlt : half < jCritical := h
  have hlim := j_scaled_tail half hlt
  have hT : Tendsto (fun n : ℕ ↦ marks.real (FiniteRange.largeCluster jNeighbors half n))
      atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun _ ↦ measureReal_nonneg)) _ hlim
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact le_mul_of_one_le_left measureReal_nonneg (by exact_mod_cast hn)
  have h2 : Tendsto (fun n : ℕ ↦
      2 * ((n : ℝ) + 1) * marks.real (FiniteRange.largeCluster jNeighbors half n))
      atTop (𝓝 0) := by
    have hsum : Tendsto (fun n : ℕ ↦
        (n : ℝ) * marks.real (FiniteRange.largeCluster jNeighbors half n) +
          marks.real (FiniteRange.largeCluster jNeighbors half n)) atTop (𝓝 0) := by
      simpa only [add_zero] using hlim.add hT
    have hmul := hsum.const_mul 2
    rw [mul_zero] at hmul
    refine hmul.congr fun n ↦ ?_
    ring
  have hge : (1 : ℝ) ≤ 0 :=
    ge_of_tendsto h2 (Eventually.of_forall fun n ↦ j_half_crossing_bound n)
  linarith

/-- For every parameter `P > 1/2`, `J` percolates with positive probability. -/
theorem jTheta_pos_of_gt_half (P : unitInterval) (hP : (1 / 2 : ℝ) < P) : 0 < jTheta P := by
  have hlt : jCritical < P := Subtype.coe_lt_coe.mp (lt_of_le_of_lt jCritical_le_half hP)
  by_contra! hle
  have hle' : jTheta P ≤ 0 := hle
  have hle_sInf : P ≤ jCritical := by
    apply le_sInf
    intro r hr
    by_contra! hPr
    exact (show 0 < jTheta r from hr).not_ge ((jTheta_mono hPr.le).trans hle')
  exact hlt.not_ge hle_sInf

end SquareSite.Upper
