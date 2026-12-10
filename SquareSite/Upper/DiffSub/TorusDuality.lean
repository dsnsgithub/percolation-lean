module

public import SquareSite.Upper.DiffSub.SwitchRect
public import SquareSite.Upper.DiffSub.SwitchModel
public import SquareSite.Duality.SubcriticalCrossing
public import SquareSite.Upper.Susceptibility
public import SquareSite.Core.Bernoulli
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Torus self-duality, translation invariance, and subcritical decay

On the discrete torus `Torus n := ZMod n × ZMod n` (`n ≥ 6`), we define the event
`torusCycle n a b`: the periodic lift of `(a, b)` to `ℤ²` contains a non-null-homotopic open
path (an `adjSw`-open path between two distinct lifts `u ≠ v` of the same torus vertex).

We prove:
1. **Self-duality at `(1/2, 1/2)`** (`half_le_switchMean_torusCycle`):
   `1/2 ≤ switchMean univ univ (1/2) (1/2) (torusCycleInd n)`.
2. **Translation invariance** (`dSite_torusCycle_eq`, `dSwitch_torusCycle_eq`):
   every site `v` has the same `dSite` and every switch `q` has the same `dSwitch`.
3. **Subcritical upper bound at `s = 0`** (`switchMean_torusCycle_zero_le`):
   `switchMean univ univ p 0 (torusCycleInd n) ≤ 2 * n * clusterTail (n / 3) p`.
4. **Master upper bound** (`criticalProbability_le_of_torusCycle`):
   if `1/2 ≤ switchMean univ univ p 0 (torusCycleInd n)` for all sufficiently large `n`, then
   `(criticalProbability : ℝ) ≤ p`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology unitInterval

namespace SquareSite.Upper.DiffSub

open SquareSite.Comparison SquareSite.Duality Finset

/-! ### 1. Torus definitions and periodic lift -/

abbrev Torus (n : ℕ) := ZMod n × ZMod n

/-- Projection from `ℤ²` to `Torus n = ZMod n × ZMod n`. -/
def modN (n : ℕ) (z : Site) : Torus n := ((z.1 : ZMod n), (z.2 : ZMod n))

theorem modN_add (n : ℕ) (u v : Site) : modN n (u + v) = modN n u + modN n v := by
  ext <;> simp [modN]

theorem modN_sub (n : ℕ) (u v : Site) : modN n (u - v) = modN n u - modN n v := by
  ext <;> simp [modN]

theorem modN_eq_iff (n : ℕ) (u v : Site) :
    modN n u = modN n v ↔ ((n : ℤ) ∣ (v.1 - u.1)) ∧ ((n : ℤ) ∣ (v.2 - u.2)) := by
  simp only [modN, Prod.mk.injEq, ZMod.intCast_eq_intCast_iff_dvd_sub]

/-- Periodic lift of a torus site subset `a` to `ℤ²`. -/
def liftCol {n : ℕ} (a : Finset (Torus n)) (z : Site) : Bool := decide (modN n z ∈ a)

/-- Periodic lift of a torus switch subset `b` to `ℤ²`. -/
def liftSw {n : ℕ} (b : Finset (Torus n)) (z : Site) : Bool := decide (modN n z ∈ b)

/-- A non-null-homotopic open path on `Torus n`: an `adjSw`-open path in `ℤ²` connecting two
distinct lifts `u ≠ v` of the same torus vertex. -/
def torusCycle (n : ℕ) (a b : Finset (Torus n)) : Prop :=
  ∃ u v : Site, modN n u = modN n v ∧ u ≠ v ∧ liftCol a u = true ∧
    Relation.ReflTransGen (fun x y ↦ adjSw (liftSw b) x y ∧ liftCol a y = true) u v

noncomputable def torusCycleInd (n : ℕ) (a b : Finset (Torus n)) : ℝ :=
  by classical exact if torusCycle n a b then 1 else 0

theorem torusCycleInd_nonneg (n : ℕ) (a b : Finset (Torus n)) : 0 ≤ torusCycleInd n a b := by
  classical unfold torusCycleInd; split_ifs <;> norm_num

/-! ### 2. Self-duality via switched-cell rectangle crossing + Pigeonhole -/

theorem path_columns_sw {R : Site → Site → Prop} (hR : ∀ u v, R u v → |v.1 - u.1| ≤ 1)
    {a b : Site} (h : Relation.ReflTransGen R a b) :
    ∀ x : ℤ, a.1 ≤ x → x ≤ b.1 → ∃ w, Relation.ReflTransGen R a w ∧
      Relation.ReflTransGen R w b ∧ w.1 = x := by
  induction h with
  | refl => exact fun x h1 h2 ↦ ⟨a, .refl, .refl, le_antisymm h1 h2⟩
  | @tail u v hau huv ih =>
    intro x h1 h2
    by_cases hx : x ≤ u.1
    · obtain ⟨w, haw, hwu, hwx⟩ := ih x h1 hx
      exact ⟨w, haw, hwu.tail huv, hwx⟩
    · refine ⟨v, hau.tail huv, .refl, ?_⟩
      have hd := abs_le.mp (hR u v huv)
      omega

theorem path_rows_sw {R : Site → Site → Prop} (hR : ∀ u v, R u v → |v.2 - u.2| ≤ 1)
    {a b : Site} (h : Relation.ReflTransGen R a b) :
    ∀ y : ℤ, a.2 ≤ y → y ≤ b.2 → ∃ w, Relation.ReflTransGen R a w ∧
      Relation.ReflTransGen R w b ∧ w.2 = y := by
  induction h with
  | refl => exact fun y h1 h2 ↦ ⟨a, .refl, .refl, le_antisymm h1 h2⟩
  | @tail u v hau huv ih =>
    intro y h1 h2
    by_cases hy : y ≤ u.2
    · obtain ⟨w, haw, hwu, hwy⟩ := ih y h1 hy
      exact ⟨w, haw, hwu.tail huv, hwy⟩
    · refine ⟨v, hau.tail huv, .refl, ?_⟩
      have hd := abs_le.mp (hR u v huv)
      omega

/-- Every configuration `(a, b)` on `Torus n` (`n ≥ 1`) satisfies either `torusCycle n a b`
or its complement `torusCycle n (univ \ a) (univ \ b)`. -/
theorem torusCycle_dichotomy {n : ℕ} [NeZero n] (a b : Finset (Torus n)) :
    torusCycle n a b ∨ torusCycle n (Finset.univ \ a) (Finset.univ \ b) := by
  have hn : 0 < n := NeZero.pos n
  rcases switch_crossing_dichotomy (liftCol a) (liftSw b) (n * n) (n * n) with hopen | hclosed
  · left
    obtain ⟨s, t, -, hs0, hsc, ht, hpath⟩ := hopen
    have hcols := path_columns_sw (R := openStepSw (liftCol a) (liftSw b) (n * n) (n * n))
      (fun _ _ h ↦ (adjSw_dx_dy h.1).1) hpath
    have hex : ∀ k : Fin (n + 1), ∃ w : Site,
        Relation.ReflTransGen (openStepSw (liftCol a) (liftSw b) (n * n) (n * n)) s w ∧
        w.1 = (k.val : ℤ) * (n : ℤ) := by
      intro k
      have hk1 : s.1 ≤ (k.val : ℤ) * (n : ℤ) := by rw [hs0]; positivity
      have hk2 : (k.val : ℤ) * (n : ℤ) ≤ t.1 := by
        rw [ht]; push_cast; nlinarith [k.isLt]
      obtain ⟨w, hsw, -, hwx⟩ := hcols ((k.val : ℤ) * n) hk1 hk2
      exact ⟨w, hsw, hwx⟩
    choose W hWpath hWx using hex
    have hcard : Fintype.card (ZMod n) < Fintype.card (Fin (n + 1)) := by
      rw [ZMod.card, Fintype.card_fin]; omega
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (n + 1) ↦ (modN n (W k)).2) hcard
    -- We need a path from W i to W j; ensure i < j or j < i, and pick the earlier vertex along the path!
    -- Even simpler: use `Relation.ReflTransGen.symm` on open steps!
    have hsymm : ∀ x y, openStepSw (liftCol a) (liftSw b) (n * n) (n * n) x y →
        liftCol a x = true →
        adjSw (liftSw b) y x ∧ liftCol a x = true :=
      fun _ _ h hx ↦ ⟨adjSw_symm h.1, hx⟩
    have hlift : ∀ {x y},
        Relation.ReflTransGen (openStepSw (liftCol a) (liftSw b) (n * n) (n * n)) x y →
        liftCol a x = true →
        Relation.ReflTransGen (fun p q ↦ adjSw (liftSw b) p q ∧ liftCol a q = true) x y ∧
        Relation.ReflTransGen (fun p q ↦ adjSw (liftSw b) p q ∧ liftCol a q = true) y x ∧
        liftCol a y = true := by
      intro x y h hx
      induction h with
      | refl => exact ⟨.refl, .refl, hx⟩
      | @tail p q _ hpq ih =>
        obtain ⟨h1, h2, hp⟩ := ih
        exact ⟨h1.tail ⟨hpq.1, hpq.2.2⟩,
          Relation.ReflTransGen.head ⟨adjSw_symm hpq.1, hp⟩ h2, hpq.2.2⟩
    obtain ⟨-, hWs_i, hWi_col⟩ := hlift (hWpath i) hsc
    obtain ⟨hWs_j, -, -⟩ := hlift (hWpath j) hsc
    refine ⟨W i, W j, ?_, ?_, hWi_col, hWs_i.trans hWs_j⟩
    · ext
      · simp [modN, hWx i, hWx j]
      · exact heq
    · intro heqW
      have hx : (W i).1 = (W j).1 := congrArg Prod.fst heqW
      rw [hWx i, hWx j] at hx
      have hn0 : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne n)
      have : (i.val : ℤ) = (j.val : ℤ) := mul_right_cancel₀ hn0 hx
      exact hij (Fin.ext (Int.ofNat.inj this))
  · right
    obtain ⟨s, t, -, hs0, hsc, ht, hpath⟩ := hclosed
    have hcol_eq : ∀ z, liftCol (Finset.univ \ a) z = !liftCol a z := by
      intro z; simp [liftCol]
    have hsw_eq : ∀ z, liftSw (Finset.univ \ b) z = !liftSw b z := by
      intro z; simp [liftSw]
    have hrows := path_rows_sw (R := closedStepSw (liftCol a) (liftSw b) (n * n) (n * n))
      (fun _ _ h ↦ (adjSw_dx_dy h.1).2) hpath
    have hex : ∀ k : Fin (n + 1), ∃ w : Site,
        Relation.ReflTransGen (closedStepSw (liftCol a) (liftSw b) (n * n) (n * n)) s w ∧
        w.2 = (k.val : ℤ) * (n : ℤ) := by
      intro k
      have hk1 : s.2 ≤ (k.val : ℤ) * (n : ℤ) := by rw [hs0]; positivity
      have hk2 : (k.val : ℤ) * (n : ℤ) ≤ t.2 := by
        rw [ht]; push_cast; nlinarith [k.isLt]
      obtain ⟨w, hsw, -, hwy⟩ := hrows ((k.val : ℤ) * n) hk1 hk2
      exact ⟨w, hsw, hwy⟩
    choose W hWpath hWy using hex
    have hcard : Fintype.card (ZMod n) < Fintype.card (Fin (n + 1)) := by
      rw [ZMod.card, Fintype.card_fin]; omega
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (n + 1) ↦ (modN n (W k)).1) hcard
    have hlift : ∀ {x y},
        Relation.ReflTransGen (closedStepSw (liftCol a) (liftSw b) (n * n) (n * n)) x y →
        liftCol a x = false →
        Relation.ReflTransGen (fun p q ↦ adjSw (liftSw (Finset.univ \ b)) p q ∧
          liftCol (Finset.univ \ a) q = true) x y ∧
        Relation.ReflTransGen (fun p q ↦ adjSw (liftSw (Finset.univ \ b)) p q ∧
          liftCol (Finset.univ \ a) q = true) y x ∧
        liftCol a y = false := by
      intro x y h hx
      induction h with
      | refl => exact ⟨.refl, .refl, hx⟩
      | @tail p q _ hpq ih =>
        obtain ⟨h1, h2, hp⟩ := ih
        have hadj' : adjSw (liftSw (Finset.univ \ b)) p q := by
          have := hpq.1; rwa [show (fun c ↦ !liftSw b c) = liftSw (Finset.univ \ b) from
            funext fun c ↦ (hsw_eq c).symm] at this
        have hq' : liftCol (Finset.univ \ a) q = true := by rw [hcol_eq, hpq.2.2]; rfl
        have hp' : liftCol (Finset.univ \ a) p = true := by rw [hcol_eq, hp]; rfl
        exact ⟨h1.tail ⟨hadj', hq'⟩,
          Relation.ReflTransGen.head ⟨adjSw_symm hadj', hp'⟩ h2, hpq.2.2⟩
    obtain ⟨-, hWs_i, hWi_col⟩ := hlift (hWpath i) hsc
    obtain ⟨hWs_j, -, -⟩ := hlift (hWpath j) hsc
    refine ⟨W i, W j, ?_, ?_, by rw [hcol_eq, hWi_col]; rfl, hWs_i.trans hWs_j⟩
    · ext
      · exact heq
      · simp [modN, hWy i, hWy j]
    · intro heqW
      have hy : (W i).2 = (W j).2 := congrArg Prod.snd heqW
      rw [hWy i, hWy j] at hy
      have hn0 : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne n)
      have : (i.val : ℤ) = (j.val : ℤ) := mul_right_cancel₀ hn0 hy
      exact hij (Fin.ext (Int.ofNat.inj this))

theorem prodMean_compl_half {α : Type*} [DecidableEq α] (V : Finset α) (f : Finset α → ℝ) :
    prodMean V (1 / 2 : ℝ) (fun a ↦ f (V \ a)) = prodMean V (1 / 2 : ℝ) f := by
  unfold prodMean
  refine Finset.sum_bij (fun a _ ↦ V \ a) ?_ ?_ ?_ ?_
  · intro a _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
  · intro a₁ ha₁ a₂ ha₂ h
    have h1 := Finset.mem_powerset.mp ha₁
    have h2 := Finset.mem_powerset.mp ha₂
    rw [← Finset.sdiff_sdiff_eq_self h1, ← Finset.sdiff_sdiff_eq_self h2, h]
  · intro b hb
    refine ⟨V \ b, Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hb)⟩
  · intro a ha
    have h1 := Finset.mem_powerset.mp ha
    rw [Finset.sdiff_sdiff_eq_self h1]
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hhalf, ← pow_add, ← pow_add, add_comm a.card]

theorem switchMean_compl_half {α β : Type*} [DecidableEq α] [DecidableEq β]
    (V : Finset α) (Q : Finset β) (f : Finset α → Finset β → ℝ) :
    switchMean V Q (1 / 2 : ℝ) (1 / 2 : ℝ) (fun a b ↦ f (V \ a) (Q \ b)) =
      switchMean V Q (1 / 2 : ℝ) (1 / 2 : ℝ) f := by
  unfold switchMean
  rw [prodMean_compl_half V (fun a ↦ prodMean Q (1 / 2 : ℝ) (fun b ↦ f a (Q \ b)))]
  congr 1; ext a
  exact prodMean_compl_half Q (fun b ↦ f a b)

/-- **Self-duality at `(1/2, 1/2)`**: the torus cycle probability is at least `1/2`. -/
theorem half_le_switchMean_torusCycle {n : ℕ} [NeZero n] :
    (1 / 2 : ℝ) ≤ switchMean (Finset.univ : Finset (Torus n)) Finset.univ
      (1 / 2 : ℝ) (1 / 2 : ℝ) (torusCycleInd n) := by
  classical
  have hpoint : ∀ a b : Finset (Torus n),
      (1 : ℝ) ≤ torusCycleInd n a b + torusCycleInd n (Finset.univ \ a) (Finset.univ \ b) := by
    intro a b
    unfold torusCycleInd
    rcases torusCycle_dichotomy a b with h | h <;> simp [h] <;> split_ifs <;> norm_num
  have hsum : (1 : ℝ) ≤
      switchMean (Finset.univ : Finset (Torus n)) Finset.univ (1 / 2) (1 / 2)
        (fun a b ↦ torusCycleInd n a b + torusCycleInd n (Finset.univ \ a) (Finset.univ \ b)) := by
    have h1 : switchMean (Finset.univ : Finset (Torus n)) (Finset.univ : Finset (Torus n)) (1 / 2) (1 / 2)
        (fun _ _ ↦ (1 : ℝ)) = 1 := by
      unfold switchMean
      have hinner : (fun _ : Finset (Torus n) ↦
          prodMean (Finset.univ : Finset (Torus n)) (1 / 2 : ℝ) (fun _ ↦ (1 : ℝ))) = fun _ ↦ (1 : ℝ) :=
        funext fun _ ↦ prodMean_const (Finset.univ : Finset (Torus n)) (1 / 2 : ℝ) (1 : ℝ)
      rw [hinner]
      exact prodMean_const (Finset.univ : Finset (Torus n)) (1 / 2 : ℝ) (1 : ℝ)
    calc (1 : ℝ)
        = switchMean (Finset.univ : Finset (Torus n)) (Finset.univ : Finset (Torus n)) (1 / 2) (1 / 2)
            (fun _ _ ↦ (1 : ℝ)) := h1.symm
      _ ≤ _ := by
          unfold switchMean prodMean
          apply Finset.sum_le_sum; intro a _
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Finset.sum_le_sum; intro b _
          exact mul_le_mul_of_nonneg_left (hpoint a b) (by positivity)
  have hadd : switchMean (Finset.univ : Finset (Torus n)) Finset.univ (1 / 2) (1 / 2)
      (fun a b ↦ torusCycleInd n a b + torusCycleInd n (Finset.univ \ a) (Finset.univ \ b)) =
      switchMean (Finset.univ : Finset (Torus n)) Finset.univ (1 / 2) (1 / 2) (torusCycleInd n) +
      switchMean (Finset.univ : Finset (Torus n)) Finset.univ (1 / 2) (1 / 2)
        (fun a b ↦ torusCycleInd n (Finset.univ \ a) (Finset.univ \ b)) := by
    unfold switchMean prodMean
    simp_rw [mul_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
  rw [hadd, switchMean_compl_half] at hsum
  linarith

/-! ### 3. Translation invariance of `torusCycle` -/

theorem adjSw_shift (sw : Site → Bool) (t u v : Site) :
    adjSw sw u v ↔ adjSw (fun z ↦ sw (z - t)) (u + t) (v + t) := by
  constructor
  · rintro (h | ⟨c, hsw, k, rfl, rfl⟩)
    · left
      obtain ⟨x, y⟩ := u; obtain ⟨z, w⟩ := v; obtain ⟨tx, ty⟩ := t
      simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
        Prod.mk_add_mk] at h ⊢
      omega
    · right
      refine ⟨c + t, by simpa using hsw, k, ?_, ?_⟩
      · obtain ⟨cx, cy⟩ := c; obtain ⟨tx, ty⟩ := t
        fin_cases k <;> simp [corner, Prod.mk_add_mk] <;> omega
      · obtain ⟨cx, cy⟩ := c; obtain ⟨tx, ty⟩ := t
        fin_cases k <;> simp [corner, Prod.mk_add_mk] <;> omega
  · rintro (h | ⟨c, hsw, k, h1, h2⟩)
    · left
      obtain ⟨x, y⟩ := u; obtain ⟨z, w⟩ := v; obtain ⟨tx, ty⟩ := t
      simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
        Prod.mk_add_mk] at h ⊢
      omega
    · right
      refine ⟨c - t, hsw, k, ?_, ?_⟩
      · obtain ⟨cx, cy⟩ := c; obtain ⟨tx, ty⟩ := t; obtain ⟨ux, uy⟩ := u
        fin_cases k <;> simp [corner, Prod.mk_add_mk, Prod.mk_sub_mk] at h1 ⊢ <;> omega
      · obtain ⟨cx, cy⟩ := c; obtain ⟨tx, ty⟩ := t; obtain ⟨vx, vy⟩ := v
        fin_cases k <;> simp [corner, Prod.mk_add_mk, Prod.mk_sub_mk] at h2 ⊢ <;> omega

theorem torusCycle_shift {n : ℕ} [NeZero n] (t : Torus n) (a b : Finset (Torus n)) :
    torusCycle n (a.image (· + t)) (b.image (· + t)) ↔ torusCycle n a b := by
  -- Pick an integer lift `T : Site` of `t`
  let T : Site := ((t.1.val : ℤ), (t.2.val : ℤ))
  have hT : modN n T = t := by
    ext <;> simp [modN, T]
  have hcol : ∀ z, liftCol (a.image (· + t)) (z + T) = liftCol a z := by
    intro z
    simp only [liftCol, modN_add, hT, Finset.mem_image]
    congr 1; apply propext
    exact ⟨fun ⟨x, hx, h⟩ ↦ (add_right_cancel h) ▸ hx, fun h ↦ ⟨modN n z, h, rfl⟩⟩
  have hsw : ∀ z, liftSw (b.image (· + t)) (z + T) = liftSw b z := by
    intro z
    simp only [liftSw, modN_add, hT, Finset.mem_image]
    congr 1; apply propext
    exact ⟨fun ⟨x, hx, h⟩ ↦ (add_right_cancel h) ▸ hx, fun h ↦ ⟨modN n z, h, rfl⟩⟩
  constructor
  · rintro ⟨u, v, huv, hne, hu, hpath⟩
    refine ⟨u - T, v - T, by simp [modN_sub, huv], fun h ↦ hne (sub_left_inj.mp h), ?_, ?_⟩
    · rw [← hcol (u - T), sub_add_cancel]; exact hu
    · refine Relation.ReflTransGen.lift (· - T) ?_ u v hpath
      intro x y ⟨hadj, hy⟩
      refine ⟨?_, by rw [← hcol (y - T), sub_add_cancel]; exact hy⟩
      rw [adjSw_shift (liftSw b) T (x - T) (y - T), sub_add_cancel, sub_add_cancel]
      convert hadj using 2
      rename_i z; rw [← hsw (z - T), sub_add_cancel]
  · rintro ⟨u, v, huv, hne, hu, hpath⟩
    refine ⟨u + T, v + T, by simp [modN_add, huv], fun h ↦ hne (add_right_cancel h), ?_, ?_⟩
    · rw [hcol]; exact hu
    · refine Relation.ReflTransGen.lift (· + T) ?_ u v hpath
      intro x y ⟨hadj, hy⟩
      refine ⟨?_, by rw [hcol]; exact hy⟩
      have := (adjSw_shift (liftSw b) T x y).mp hadj
      convert this using 2
      rename_i z; rw [← hsw (z - T), sub_add_cancel]

/-- Translation invariance of `prodMean` under a bijection of the finite universe. -/
theorem prodMean_equiv {α : Type*} [DecidableEq α] [Fintype α]
    (e : α ≃ α) (p : ℝ) (f : Finset α → ℝ) :
    prodMean Finset.univ p (fun a ↦ f (a.image e)) = prodMean Finset.univ p f := by
  unfold prodMean
  refine Finset.sum_bij (fun a _ ↦ a.image e) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_powerset.mpr (Finset.subset_univ _)
  · intro a₁ _ a₂ _ h
    exact Finset.image_injective e.injective h
  · intro b _
    refine ⟨b.image e.symm, Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    ext x; simp
  · intro a _
    have hcard : (a.image e).card = a.card := Finset.card_image_of_injective a e.injective
    have hsdiff : (Finset.univ \ a.image e).card = (Finset.univ \ a).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_sdiff_of_subset (Finset.subset_univ _), hcard]
    rw [hcard, hsdiff]

/-- `dSite` of `torusCycleInd` is independent of the site `v`. -/
theorem dSite_torusCycle_eq {n : ℕ} [NeZero n] (v : Torus n) (p s : ℝ) :
    dSite (Finset.univ : Finset (Torus n)) Finset.univ v p s (torusCycleInd n) =
      dSite (Finset.univ : Finset (Torus n)) Finset.univ (0, 0) p s (torusCycleInd n) := by
  classical
  let e : Torus n ≃ Torus n := Equiv.addRight v
  have hshift : ∀ a b, torusCycleInd n (a.image e) (b.image e) = torusCycleInd n a b := by
    intro a b; unfold torusCycleInd; simp only [e, Equiv.coe_addRight, torusCycle_shift]
  unfold dSite coordDeriv
  have hinner : ∀ a : Finset (Torus n),
      prodMean Finset.univ s (torusCycleInd n (insert v (a.image e))) -
      prodMean Finset.univ s (torusCycleInd n (a.image e)) =
      prodMean Finset.univ s (torusCycleInd n (insert (0, 0) a)) -
      prodMean Finset.univ s (torusCycleInd n a) := by
    intro a
    congr 1
    · rw [← prodMean_equiv e s (torusCycleInd n (insert v (a.image e)))]
      congr 1; ext b
      have h0 : insert v (a.image e) = (insert (0, 0) a).image e := by
        ext x; simp [e, show ((0, 0) : Torus n) + v = v from zero_add v]
      rw [h0, hshift]
    · rw [← prodMean_equiv e s (torusCycleInd n (a.image e))]
      congr 1; ext b; exact hshift a b
  refine (Finset.sum_bij (fun a _ ↦ a.image e) ?_ ?_ ?_ ?_).symm
  · intro a ha
    rw [Finset.mem_powerset] at ha ⊢
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hy' := ha hy
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hy' ⊢
    intro h
    apply hy'
    have : y + v = (0, 0) + v := by simpa [e, show ((0, 0) : Torus n) = 0 from rfl] using h
    exact add_right_cancel this
  · intro a₁ _ a₂ _ h; exact Finset.image_injective e.injective h
  · intro b hb
    refine ⟨b.image e.symm, ?_, by rw [Finset.image_image]; simp⟩
    rw [Finset.mem_powerset] at hb ⊢
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hy' := hb hy
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hy' ⊢
    intro h; apply hy'
    have : y = v := by
      have h1 : y + -v = (0, 0) := by simpa [e] using h
      exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, show ((0, 0) : Torus n) = 0 from rfl] using h1)
    exact this
  · intro a ha
    have hcard : (a.image e).card = a.card := Finset.card_image_of_injective a e.injective
    have ha_sub : a ⊆ Finset.univ.erase (0, 0) := Finset.mem_powerset.mp ha
    have ha'_sub : a.image e ⊆ Finset.univ.erase v := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have hy' := ha_sub hy
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hy' ⊢
      intro h; apply hy'
      have : y + v = (0, 0) + v := by simpa [e, show ((0, 0) : Torus n) = 0 from rfl] using h
      exact add_right_cancel this
    have hsdiff : ((Finset.univ.erase v) \ a.image e).card = ((Finset.univ.erase (0, 0)) \ a).card := by
      rw [Finset.card_sdiff_of_subset ha'_sub, Finset.card_sdiff_of_subset ha_sub,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_erase_of_mem (Finset.mem_univ _), hcard]
    dsimp only; rw [hcard, hsdiff, hinner a]

/-- `dSwitch` of `torusCycleInd` is independent of the switch `q`. -/
theorem dSwitch_torusCycle_eq {n : ℕ} [NeZero n] (q : Torus n) (p s : ℝ) :
    dSwitch (Finset.univ : Finset (Torus n)) Finset.univ q p s (torusCycleInd n) =
      dSwitch (Finset.univ : Finset (Torus n)) Finset.univ (0, 0) p s (torusCycleInd n) := by
  classical
  let e : Torus n ≃ Torus n := Equiv.addRight q
  have hshift : ∀ a b, torusCycleInd n (a.image e) (b.image e) = torusCycleInd n a b := by
    intro a b; unfold torusCycleInd; simp only [e, Equiv.coe_addRight, torusCycle_shift]
  unfold dSwitch
  rw [← prodMean_equiv e p (fun a ↦ coordDeriv Finset.univ q s (torusCycleInd n a))]
  congr 1; ext a
  unfold coordDeriv
  refine (Finset.sum_bij (fun b _ ↦ b.image e) ?_ ?_ ?_ ?_).symm
  · intro b hb
    rw [Finset.mem_powerset] at hb ⊢
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hy' := hb hy
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hy' ⊢
    intro h; apply hy'
    have : y + q = (0, 0) + q := by simpa [e, show ((0, 0) : Torus n) = 0 from rfl] using h
    exact add_right_cancel this
  · intro b₁ _ b₂ _ h; exact Finset.image_injective e.injective h
  · intro c hc
    refine ⟨c.image e.symm, ?_, by rw [Finset.image_image]; simp⟩
    rw [Finset.mem_powerset] at hc ⊢
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hy' := hc hy
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hy' ⊢
    intro h; apply hy'
    have : y = q := by
      have h1 : y + -q = (0, 0) := by simpa [e] using h
      exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, show ((0, 0) : Torus n) = 0 from rfl] using h1)
    exact this
  · intro b hb
    have hcard : (b.image e).card = b.card := Finset.card_image_of_injective b e.injective
    have hb_sub : b ⊆ Finset.univ.erase (0, 0) := Finset.mem_powerset.mp hb
    have hb'_sub : b.image e ⊆ Finset.univ.erase q := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      have hy' := hb_sub hy
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hy' ⊢
      intro h; apply hy'
      have : y + q = (0, 0) + q := by simpa [e, show ((0, 0) : Torus n) = 0 from rfl] using h
      exact add_right_cancel this
    have hsdiff : ((Finset.univ.erase q) \ b.image e).card = ((Finset.univ.erase (0, 0)) \ b).card := by
      rw [Finset.card_sdiff_of_subset hb'_sub, Finset.card_sdiff_of_subset hb_sub,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_erase_of_mem (Finset.mem_univ _), hcard]
    have h0 : insert q (b.image e) = (insert (0, 0) b).image e := by
      ext x; simp [e, show ((0, 0) : Torus n) + q = q from zero_add q]
    dsimp only; rw [hcard, hsdiff, h0, hshift, hshift]

/-! ### 4. Subcritical upper bound at `s = 0` -/

/-- The local `L∞`-box of radius `r` centered at `w0`. -/
def localBox (w0 : Site) (r : ℕ) : Finset Site :=
  Finset.Icc (w0.1 - r) (w0.1 + r) ×ˢ Finset.Icc (w0.2 - r) (w0.2 + r)

theorem modN_injOn_localBox {n r : ℕ} (hr : 2 * r + 1 ≤ n) (w0 : Site) :
    Set.InjOn (modN n) (localBox w0 r : Set Site) := by
  intro u hu v hv h
  simp only [Finset.mem_coe, localBox, Finset.mem_product, Finset.mem_Icc] at hu hv
  rw [modN_eq_iff] at h
  obtain ⟨⟨k1, hk1⟩, ⟨k2, hk2⟩⟩ := h
  have h1 : |v.1 - u.1| ≤ 2 * (r : ℤ) := by rw [abs_le]; omega
  have h2 : |v.2 - u.2| ≤ 2 * (r : ℤ) := by rw [abs_le]; omega
  have hk10 : k1 = 0 := by
    by_contra hk
    have : (n : ℤ) ≤ |v.1 - u.1| := by
      rw [hk1, abs_mul, abs_of_nonneg (Int.natCast_nonneg n)]
      have : (1 : ℤ) ≤ |k1| := Int.one_le_abs hk
      nlinarith
    omega
  have hk20 : k2 = 0 := by
    by_contra hk
    have : (n : ℤ) ≤ |v.2 - u.2| := by
      rw [hk2, abs_mul, abs_of_nonneg (Int.natCast_nonneg n)]
      have : (1 : ℤ) ≤ |k2| := Int.one_le_abs hk
      nlinarith
    omega
  subst hk10; subst hk20
  ext <;> omega

/-- Event on a subset `a ⊆ localBox w0 r`: `w0` has a nearest-neighbor open cluster of size `> r`
contained inside `localBox w0 r`. -/
def localBigCluster (w0 : Site) (r : ℕ) (a : Finset Site) : Prop :=
  ∃ S : Finset Site, r < S.card ∧ S ⊆ localBox w0 r ∧ w0 ∈ a ∧
    ∀ z ∈ S, Relation.ReflTransGen (fun x y ↦ y ∈ neighbors x ∧ y ∈ a) w0 z

/-- Nearest-neighbor path from `w0` to some `v` with `|v.1 - w0.1| ≥ r ∨ |v.2 - w0.2| ≥ r`
implies `localBigCluster w0 r`. -/
theorem localBigCluster_of_reach {w0 v : Site} {r : ℕ} {col : Site → Bool}
    (hw0 : col w0 = true)
    (hpath : Relation.ReflTransGen (fun x y ↦ y ∈ neighbors x ∧ col y = true) w0 v)
    (hfar : (r : ℤ) ≤ |v.1 - w0.1| ∨ (r : ℤ) ≤ |v.2 - w0.2|) :
    localBigCluster w0 r ((localBox w0 r).filter (fun z ↦ col z = true)) := by
  classical
  -- Induct on the path to find the first prefix whose endpoint reaches L∞ distance r
  suffices H : ∀ u, Relation.ReflTransGen (fun x y ↦ y ∈ neighbors x ∧ col y = true) w0 u →
      ((r : ℤ) ≤ |u.1 - w0.1| ∨ (r : ℤ) ≤ |u.2 - w0.2|) →
      ∃ z, z ∈ localBox w0 r ∧
        (|z.1 - w0.1| = (r : ℤ) ∨ |z.2 - w0.2| = (r : ℤ)) ∧
        Relation.ReflTransGen (fun x y ↦ y ∈ neighbors x ∧ y ∈ localBox w0 r ∧ col y = true) w0 z by
    obtain ⟨z, -, hzdist, hzp⟩ := H v hpath hfar
    let a := (localBox w0 r).filter (fun q ↦ col q = true)
    have hstep_a : ∀ {x y},
        Relation.ReflTransGen (fun p q ↦ q ∈ neighbors p ∧ q ∈ localBox w0 r ∧ col q = true) x y →
        Relation.ReflTransGen (fun p q ↦ q ∈ neighbors p ∧ q ∈ a) x y :=
      fun h ↦ Relation.ReflTransGen.mono (fun _ _ hs ↦ ⟨hs.1, Finset.mem_filter.mpr ⟨hs.2.1, hs.2.2⟩⟩) _ _ h
    have hw0_box : w0 ∈ localBox w0 r := by
      simp only [localBox, Finset.mem_product, Finset.mem_Icc]; omega
    have hw0_a : w0 ∈ a := Finset.mem_filter.mpr ⟨hw0_box, hw0⟩
    -- Build r + 1 distinct vertices along the path using intermediate values of x or y
    rcases hzdist with hdx | hdy
    · have hcases : z.1 = w0.1 + r ∨ z.1 = w0.1 - r := by
        rcases (abs_eq (Int.natCast_nonneg r)).mp hdx with h | h <;> omega
      rcases hcases with hzx | hzx
      · have hcols := path_columns_sw
          (R := fun p q ↦ q ∈ neighbors p ∧ q ∈ localBox w0 r ∧ col q = true)
          (fun _ _ h ↦ (adjSw_dx_dy (sw := fun _ ↦ false) (Or.inl h.1)).1) hzp
        have hex : ∀ k : Fin (r + 1), ∃ q,
            Relation.ReflTransGen (fun p q ↦ q ∈ neighbors p ∧ q ∈ localBox w0 r ∧ col q = true) w0 q ∧
            q.1 = w0.1 + k.val := fun k ↦ by
          obtain ⟨q, hq, -, hqx⟩ := hcols (w0.1 + k.val) (by omega) (by omega)
          exact ⟨q, hq, hqx⟩
        choose Q hQp hQx using hex
        refine ⟨Finset.univ.image Q, ?_, ?_, hw0_a, ?_⟩
        · rw [Finset.card_image_of_injective _ (fun i j hij ↦ by
            have := congrArg Prod.fst hij; rw [hQx i, hQx j] at this; exact Fin.ext (by omega))]
          simp
        · intro q hq
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hq
          cases hQp k with
          | refl => exact hw0_box
          | tail _ hs => exact hs.2.1
        · intro q hq
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hq
          exact hstep_a (hQp k)
      · -- z.1 = w0.1 - r
        have hex : ∀ k : Fin (r + 1), ∃ q,
            Relation.ReflTransGen (fun p q ↦ q ∈ neighbors p ∧ q ∈ localBox w0 r ∧ col q = true) w0 q ∧
            q.1 = w0.1 - k.val := by
          intro k
          have hdown : ∀ u, Relation.ReflTransGen (fun p q ↦ q ∈ neighbors p ∧ q ∈ localBox w0 r ∧ col q = true) w0 u →
              u.1 ≤ w0.1 - k.val → ∃ q,
              Relation.ReflTransGen (fun p q ↦ q ∈ neighbors p ∧ q ∈ localBox w0 r ∧ col q = true) w0 q ∧
              q.1 = w0.1 - k.val := by
            intro u hu
            induction hu with
            | refl => intro hle; exact ⟨w0, .refl, by omega⟩
            | @tail p q hwp hpq ih =>
              intro hle
              by_cases hp : p.1 ≤ w0.1 - k.val
              · exact ih hp
              · refine ⟨q, hwp.tail hpq, ?_⟩
                have hd := abs_le.mp (adjSw_dx_dy (sw := fun _ ↦ false) (Or.inl hpq.1)).1
                omega
          exact hdown z hzp (by omega)
        choose Q hQp hQx using hex
        refine ⟨Finset.univ.image Q, ?_, ?_, hw0_a, ?_⟩
        · rw [Finset.card_image_of_injective _ (fun i j hij ↦ by
            have := congrArg Prod.fst hij; rw [hQx i, hQx j] at this; exact Fin.ext (by omega))]
          simp
        · intro q hq
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hq
          cases hQp k with
          | refl => exact hw0_box
          | tail _ hs => exact hs.2.1
        · intro q hq
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hq
          exact hstep_a (hQp k)
    · have hcases : z.2 = w0.2 + r ∨ z.2 = w0.2 - r := by
        rcases (abs_eq (Int.natCast_nonneg r)).mp hdy with h | h <;> omega
      rcases hcases with hzy | hzy
      · have hrows := path_rows_sw
          (R := fun p q ↦ q ∈ neighbors p ∧ q ∈ localBox w0 r ∧ col q = true)
          (fun _ _ h ↦ (adjSw_dx_dy (sw := fun _ ↦ false) (Or.inl h.1)).2) hzp
        have hex : ∀ k : Fin (r + 1), ∃ q,
            Relation.ReflTransGen (fun p q ↦ q ∈ neighbors p ∧ q ∈ localBox w0 r ∧ col q = true) w0 q ∧
            q.2 = w0.2 + k.val := fun k ↦ by
          obtain ⟨q, hq, -, hqy⟩ := hrows (w0.2 + k.val) (by omega) (by omega)
          exact ⟨q, hq, hqy⟩
        choose Q hQp hQy using hex
        refine ⟨Finset.univ.image Q, ?_, ?_, hw0_a, ?_⟩
        · rw [Finset.card_image_of_injective _ (fun i j hij ↦ by
            have := congrArg Prod.snd hij; rw [hQy i, hQy j] at this; exact Fin.ext (by omega))]
          simp
        · intro q hq
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hq
          cases hQp k with
          | refl => exact hw0_box
          | tail _ hs => exact hs.2.1
        · intro q hq
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hq
          exact hstep_a (hQp k)
      · have hex : ∀ k : Fin (r + 1), ∃ q,
            Relation.ReflTransGen (fun p q ↦ q ∈ neighbors p ∧ q ∈ localBox w0 r ∧ col q = true) w0 q ∧
            q.2 = w0.2 - k.val := by
          intro k
          have hdown : ∀ u, Relation.ReflTransGen (fun p q ↦ q ∈ neighbors p ∧ q ∈ localBox w0 r ∧ col q = true) w0 u →
              u.2 ≤ w0.2 - k.val → ∃ q,
              Relation.ReflTransGen (fun p q ↦ q ∈ neighbors p ∧ q ∈ localBox w0 r ∧ col q = true) w0 q ∧
              q.2 = w0.2 - k.val := by
            intro u hu
            induction hu with
            | refl => intro hle; exact ⟨w0, .refl, by omega⟩
            | @tail p q hwp hpq ih =>
              intro hle
              by_cases hp : p.2 ≤ w0.2 - k.val
              · exact ih hp
              · refine ⟨q, hwp.tail hpq, ?_⟩
                have hd := abs_le.mp (adjSw_dx_dy (sw := fun _ ↦ false) (Or.inl hpq.1)).2
                omega
          exact hdown z hzp (by omega)
        choose Q hQp hQy using hex
        refine ⟨Finset.univ.image Q, ?_, ?_, hw0_a, ?_⟩
        · rw [Finset.card_image_of_injective _ (fun i j hij ↦ by
            have := congrArg Prod.snd hij; rw [hQy i, hQy j] at this; exact Fin.ext (by omega))]
          simp
        · intro q hq
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hq
          cases hQp k with
          | refl => exact hw0_box
          | tail _ hs => exact hs.2.1
        · intro q hq
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hq
          exact hstep_a (hQp k)
  -- Proof of H by induction on the path
  intro u hu
  induction hu with
  | refl =>
    intro hf
    have hr0 : r = 0 := by simp at hf; omega
    subst hr0
    exact ⟨w0, by simp [localBox], Or.inl (by simp), .refl⟩
  | @tail p q hwp hpq ih =>
    intro hfarq
    by_cases hfp : (r : ℤ) ≤ |p.1 - w0.1| ∨ (r : ℤ) ≤ |p.2 - w0.2|
    · exact ih hfp
    · push Not at hfp
      -- Every vertex along hwp has L∞ distance < r from w0; in particular lies in localBox w0 r!
      -- Wait: hfp only says p has L∞ distance < r; if any earlier vertex had distance ≥ r, we'd
      -- have caught it earlier! So let's use strong induction on path length or a clean predicate:
      -- Actually, even simpler: prove H directly with `∀ x` via `by_cases` on whether the prefix
      -- already satisfies H!
      have hprefix : (∃ z, z ∈ localBox w0 r ∧
          (|z.1 - w0.1| = (r : ℤ) ∨ |z.2 - w0.2| = (r : ℤ)) ∧
          Relation.ReflTransGen (fun x y ↦ y ∈ neighbors x ∧ y ∈ localBox w0 r ∧ col y = true) w0 z) ∨
          Relation.ReflTransGen (fun x y ↦ y ∈ neighbors x ∧ y ∈ localBox w0 r ∧ col y = true) w0 p := by
        clear ih hfarq hfp hpq q
        induction hwp with
        | refl => exact Or.inr .refl
        | @tail a b hwa hab iha =>
          rcases iha with hdone | hboxa
          · exact Or.inl hdone
          · by_cases hb : b ∈ localBox w0 r
            · by_cases hbd : |b.1 - w0.1| = (r : ℤ) ∨ |b.2 - w0.2| = (r : ℤ)
              · exact Or.inl ⟨b, hb, hbd, hboxa.tail ⟨hab.1, hb, hab.2⟩⟩
              · exact Or.inr (hboxa.tail ⟨hab.1, hb, hab.2⟩)
            · -- Since a ∈ localBox w0 r and b ∉ localBox w0 r, a already had |a - w0| = r!
              have ha_box : a ∈ localBox w0 r := by
                cases hboxa with
                | refl => simp [localBox]
                | tail _ hs => exact hs.2.1
              have hdx := abs_le.mp (adjSw_dx_dy (sw := fun _ ↦ false) (Or.inl hab.1)).1
              have hdy := abs_le.mp (adjSw_dx_dy (sw := fun _ ↦ false) (Or.inl hab.1)).2
              have ha_box' := ha_box
              simp only [localBox, Finset.mem_product, Finset.mem_Icc] at ha_box' hb
              have had : |a.1 - w0.1| = (r : ℤ) ∨ |a.2 - w0.2| = (r : ℤ) := by
                rcases lt_or_ge a.1 (w0.1 + r) with h1 | h1 <;>
                rcases lt_or_ge (w0.1 - r) a.1 with h2 | h2 <;>
                rcases lt_or_ge a.2 (w0.2 + r) with h3 | h3 <;>
                rcases lt_or_ge (w0.2 - r) a.2 with h4 | h4
                · exfalso; apply hb; omega
                · right; rw [abs_of_nonpos (by omega)]; omega
                · right; rw [abs_of_nonneg (by omega)]; omega
                · right; rw [abs_of_nonpos (by omega)]; omega
                · left; rw [abs_of_nonpos (by omega)]; omega
                · left; rw [abs_of_nonpos (by omega)]; omega
                · left; rw [abs_of_nonpos (by omega)]; omega
                · left; rw [abs_of_nonpos (by omega)]; omega
                · left; rw [abs_of_nonneg (by omega)]; omega
                · left; rw [abs_of_nonneg (by omega)]; omega
                · left; rw [abs_of_nonneg (by omega)]; omega
                · left; rw [abs_of_nonneg (by omega)]; omega
                · left; rw [abs_of_nonneg (by omega)]; omega
                · left; rw [abs_of_nonneg (by omega)]; omega
                · left; rw [abs_of_nonneg (by omega)]; omega
                · left; rw [abs_of_nonneg (by omega)]; omega
              exact Or.inl ⟨a, ha_box, had, hboxa⟩
      rcases hprefix with hdone | hboxp
      · exact hdone
      · have hdx := abs_le.mp (adjSw_dx_dy (sw := fun _ ↦ false) (Or.inl hpq.1)).1
        have hdy := abs_le.mp (adjSw_dx_dy (sw := fun _ ↦ false) (Or.inl hpq.1)).2
        have hpx := abs_lt.mp hfp.1
        have hpy := abs_lt.mp hfp.2
        have hqbox : q ∈ localBox w0 r := by
          simp only [localBox, Finset.mem_product, Finset.mem_Icc]; omega
        have hqdist : |q.1 - w0.1| = (r : ℤ) ∨ |q.2 - w0.2| = (r : ℤ) := by
          rcases hfarq with hx | hy
          · left; have := abs_le.mpr (show -(r : ℤ) ≤ q.1 - w0.1 ∧ q.1 - w0.1 ≤ r by omega); omega
          · right; have := abs_le.mpr (show -(r : ℤ) ≤ q.2 - w0.2 ∧ q.2 - w0.2 ≤ r by omega); omega
        exact ⟨q, hqbox, hqdist, hboxp.tail ⟨hpq.1, hqbox, hpq.2⟩⟩

/-- The `2n` boundary-axis starting sites `({0} × [0, n-1]) ∪ ([0, n-1] × {0})`. -/
def axisSites (n : ℕ) : Finset Site :=
  ((Finset.range n).image fun y : ℕ ↦ ((0 : ℤ), (y : ℤ))) ∪
  ((Finset.range n).image fun x : ℕ ↦ ((x : ℤ), (0 : ℤ)))

theorem axisSites_card_le (n : ℕ) : (axisSites n).card ≤ 2 * n := by
  calc (axisSites n).card
      ≤ ((Finset.range n).image fun y : ℕ ↦ ((0 : ℤ), (y : ℤ))).card +
        ((Finset.range n).image fun x : ℕ ↦ ((x : ℤ), (0 : ℤ))).card := Finset.card_union_le _ _
    _ ≤ (Finset.range n).card + (Finset.range n).card := add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * n := by simp [two_mul]

/-- Any `torusCycle n a ∅` (`n ≥ 6`) triggers `localBigCluster w0 (n / 3)` at some `w0 ∈ axisSites n`. -/
theorem torusCycle_empty_subset {n : ℕ} (hn : 6 ≤ n) (a : Finset (Torus n))
    (h : torusCycle n a ∅) :
    ∃ w0 ∈ axisSites n, localBigCluster w0 (n / 3)
      ((localBox w0 (n / 3)).filter fun z ↦ liftCol a z = true) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨u, v, huv, hne, hu, hpath⟩ := h
  have hstep_nn : ∀ {x y},
      Relation.ReflTransGen (fun p q ↦ adjSw (liftSw (∅ : Finset (Torus n))) p q ∧ liftCol a q = true) x y →
      Relation.ReflTransGen (fun p q ↦ q ∈ neighbors p ∧ liftCol a q = true) x y := by
    intro x y hxy
    refine Relation.ReflTransGen.mono (fun p q hpq ↦ ?_) x y hxy
    refine ⟨?_, hpq.2⟩
    have hsw0 : liftSw (∅ : Finset (Torus n)) = fun _ ↦ false := by funext z; simp [liftSw]
    rw [hsw0, adjSw_false_iff] at hpq
    exact hpq.1
  have hnn := hstep_nn hpath
  have hrev : ∀ {x y}, liftCol a x = true →
      Relation.ReflTransGen (fun p q ↦ q ∈ neighbors p ∧ liftCol a q = true) x y →
      Relation.ReflTransGen (fun p q ↦ q ∈ neighbors p ∧ liftCol a q = true) y x := by
    intro x y hx hp
    induction hp with
    | refl => exact .refl
    | @tail p q _ hpq ih =>
      have hp' : liftCol a p = true := by
        cases ‹Relation.ReflTransGen _ x p› with
        | refl => exact hx
        | tail _ hs => exact hs.2
      exact Relation.ReflTransGen.head ⟨(adjSw_false_iff _ _).mp (adjSw_symm ((adjSw_false_iff _ _).mpr hpq.1)), hp'⟩ ih
  rw [modN_eq_iff] at huv
  obtain ⟨⟨kx, hkx⟩, ⟨ky, hky⟩⟩ := huv
  have hne_k : kx ≠ 0 ∨ ky ≠ 0 := by
    by_contra hc; push Not at hc
    obtain ⟨rfl, rfl⟩ := hc
    simp at hkx hky
    apply hne; ext <;> omega
  rcases hne_k with hkx0 | hky0
  · -- Horizontal winding: |v.1 - u.1| ≥ n. Ensure u'.1 < v'.1 by reversing if needed.
    have hex_uv : ∃ u' v' : Site, (n : ℤ) ≤ v'.1 - u'.1 ∧ liftCol a u' = true ∧
        Relation.ReflTransGen (fun p q ↦ q ∈ neighbors p ∧ liftCol a q = true) u' v' := by
      rcases lt_or_gt_of_ne hkx0 with hlt | hgt
      · refine ⟨v, u, by nlinarith, ?_, hrev hu hnn⟩
        cases hnn with
        | refl => exact hu
        | tail _ hs => exact hs.2
      · exact ⟨u, v, by nlinarith, hu, hnn⟩
    obtain ⟨u', v', hspan, hu', hnn'⟩ := hex_uv
    -- There is a multiple of n in [u'.1, v'.1]
    let m : ℤ := (u'.1 / (n : ℤ) + 1) * (n : ℤ)
    have hm1 : u'.1 ≤ m := by
      have := Int.emod_add_mul_ediv u'.1 (n : ℤ)
      have := Int.emod_lt_of_pos u'.1 (by omega : (0 : ℤ) < n)
      dsimp [m]; nlinarith
    have hm2 : m ≤ v'.1 := by
      have := Int.emod_add_mul_ediv u'.1 (n : ℤ)
      have := Int.emod_nonneg u'.1 (by omega : (n : ℤ) ≠ 0)
      dsimp [m]; nlinarith
    obtain ⟨w, huw, hwv, hwx⟩ := path_columns_sw (fun _ _ h ↦ (adjSw_dx_dy (sw := fun _ ↦ false) (Or.inl h.1)).1) hnn' m hm1 hm2
    have hw_col : liftCol a w = true := by
      cases huw with
      | refl => exact hu'
      | tail _ hs => exact hs.2
    -- Shift by (-m, -(w.2 / n) * n) which is a multiple of n in both coords!
    let shift : Site := (-m, -(w.2 / (n : ℤ)) * (n : ℤ))
    have hshift_col : ∀ z, liftCol a (z + shift) = liftCol a z := by
      intro z
      simp only [liftCol, modN_add]
      have hms : modN n shift = 0 := by
        ext
        · simp [modN, shift, m]
        · simp [modN, shift]
      rw [hms, add_zero]
    let w0 : Site := w + shift
    have hw0_eq : w0 = ((0 : ℤ), ((w.2 % (n : ℤ)).toNat : ℤ)) := by
      have hmod := Int.emod_add_mul_ediv w.2 (n : ℤ)
      have hmod0 := Int.emod_nonneg w.2 (by omega : (n : ℤ) ≠ 0)
      ext
      · simp [w0, shift, hwx]
      · simp only [w0, shift, Prod.snd_add]
        have : ((w.2 % (n : ℤ)).toNat : ℤ) = w.2 % (n : ℤ) := Int.toNat_of_nonneg hmod0
        linarith
    have hw0_mem : w0 ∈ axisSites n := by
      rw [hw0_eq]
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(w.2 % (n : ℤ)).toNat, ?_, rfl⟩)
      rw [Finset.mem_range]
      have hlt := Int.emod_lt_of_pos w.2 (by omega : (0 : ℤ) < n)
      omega
    have hshift_path : ∀ {x y},
        Relation.ReflTransGen (fun p q ↦ q ∈ neighbors p ∧ liftCol a q = true) x y →
        Relation.ReflTransGen (fun p q ↦ q ∈ neighbors p ∧ liftCol a q = true) (x + shift) (y + shift) := by
      intro x y hxy
      exact Relation.ReflTransGen.lift (· + shift) (fun p q h ↦
        ⟨by simpa using neighbors_shift (t := -shift).mp h.1, by rw [hshift_col]; exact h.2⟩) x y hxy
    -- Either v'.1 - w.1 ≥ n / 3 or w.1 - u'.1 ≥ n / 3
    by_cases hright : ((n / 3 : ℕ) : ℤ) ≤ v'.1 - w.1
    · refine ⟨w0, hw0_mem, localBigCluster_of_reach (by rw [hshift_col]; exact hw_col)
        (hshift_path hwv) (Or.inl ?_)⟩
      have : (v' + shift).1 - w0.1 = v'.1 - w.1 := by simp [w0]
      rw [this, abs_of_nonneg (by omega)]; exact hright
    · refine ⟨w0, hw0_mem, localBigCluster_of_reach (by rw [hshift_col]; exact hw_col)
        (hshift_path (hrev hu' huw)) (Or.inl ?_)⟩
      have : (u' + shift).1 - w0.1 = u'.1 - w.1 := by simp [w0]
      rw [this, abs_of_nonpos (by omega)]; omega
  · -- Vertical winding: symmetric!
    have hex_uv : ∃ u' v' : Site, (n : ℤ) ≤ v'.2 - u'.2 ∧ liftCol a u' = true ∧
        Relation.ReflTransGen (fun p q ↦ q ∈ neighbors p ∧ liftCol a q = true) u' v' := by
      rcases lt_or_gt_of_ne hky0 with hlt | hgt
      · refine ⟨v, u, by nlinarith, ?_, hrev hu hnn⟩
        cases hnn with
        | refl => exact hu
        | tail _ hs => exact hs.2
      · exact ⟨u, v, by nlinarith, hu, hnn⟩
    obtain ⟨u', v', hspan, hu', hnn'⟩ := hex_uv
    let m : ℤ := (u'.2 / (n : ℤ) + 1) * (n : ℤ)
    have hm1 : u'.2 ≤ m := by
      have := Int.emod_add_mul_ediv u'.2 (n : ℤ)
      have := Int.emod_lt_of_pos u'.2 (by omega : (0 : ℤ) < n)
      dsimp [m]; nlinarith
    have hm2 : m ≤ v'.2 := by
      have := Int.emod_add_mul_ediv u'.2 (n : ℤ)
      have := Int.emod_nonneg u'.2 (by omega : (n : ℤ) ≠ 0)
      dsimp [m]; nlinarith
    obtain ⟨w, huw, hwv, hwy⟩ := path_rows_sw (fun _ _ h ↦ (adjSw_dx_dy (sw := fun _ ↦ false) (Or.inl h.1)).2) hnn' m hm1 hm2
    have hw_col : liftCol a w = true := by
      cases huw with
      | refl => exact hu'
      | tail _ hs => exact hs.2
    let shift : Site := (-(w.1 / (n : ℤ)) * (n : ℤ), -m)
    have hshift_col : ∀ z, liftCol a (z + shift) = liftCol a z := by
      intro z
      simp only [liftCol, modN_add]
      have hms : modN n shift = 0 := by
        ext
        · simp [modN, shift]
        · simp [modN, shift, m]
      rw [hms, add_zero]
    let w0 : Site := w + shift
    have hw0_eq : w0 = (((w.1 % (n : ℤ)).toNat : ℤ), (0 : ℤ)) := by
      have hmod := Int.emod_add_mul_ediv w.1 (n : ℤ)
      have hmod0 := Int.emod_nonneg w.1 (by omega : (n : ℤ) ≠ 0)
      ext
      · simp only [w0, shift, Prod.fst_add]
        have : ((w.1 % (n : ℤ)).toNat : ℤ) = w.1 % (n : ℤ) := Int.toNat_of_nonneg hmod0
        linarith
      · simp [w0, shift, hwy]
    have hw0_mem : w0 ∈ axisSites n := by
      rw [hw0_eq]
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(w.1 % (n : ℤ)).toNat, ?_, rfl⟩)
      rw [Finset.mem_range]
      have hlt := Int.emod_lt_of_pos w.1 (by omega : (0 : ℤ) < n)
      omega
    have hshift_path : ∀ {x y},
        Relation.ReflTransGen (fun p q ↦ q ∈ neighbors p ∧ liftCol a q = true) x y →
        Relation.ReflTransGen (fun p q ↦ q ∈ neighbors p ∧ liftCol a q = true) (x + shift) (y + shift) := by
      intro x y hxy
      exact Relation.ReflTransGen.lift (· + shift) (fun p q h ↦
        ⟨by simpa using neighbors_shift (t := -shift).mp h.1, by rw [hshift_col]; exact h.2⟩) x y hxy
    by_cases hright : ((n / 3 : ℕ) : ℤ) ≤ v'.2 - w.2
    · refine ⟨w0, hw0_mem, localBigCluster_of_reach (by rw [hshift_col]; exact hw_col)
        (hshift_path hwv) (Or.inr ?_)⟩
      have : (v' + shift).2 - w0.2 = v'.2 - w.2 := by simp [w0]
      rw [this, abs_of_nonneg (by omega)]; exact hright
    · refine ⟨w0, hw0_mem, localBigCluster_of_reach (by rw [hshift_col]; exact hw_col)
        (hshift_path (hrev hu' huw)) (Or.inr ?_)⟩
      have : (u' + shift).2 - w0.2 = u'.2 - w.2 := by simp [w0]
      rw [this, abs_of_nonpos (by omega)]; omega

/-- Pushing `prodMean` along an injective map `ι : d → V`: if `g` depends only on `a ∩ ι(d)`,
its expectation on `V` equals the expectation on `d`. -/
theorem prodMean_pullback_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    (d : Finset α) (V : Finset β) (ι : α → β)
    (hmaps : ∀ x ∈ d, ι x ∈ V) (hinj : Set.InjOn ι (d : Set α))
    (p : ℝ) (f : Finset α → ℝ) :
    prodMean V p (fun a ↦ f (d.filter fun x ↦ ι x ∈ a)) = prodMean d p f := by
  let D : Finset β := d.image ι
  have hDsub : D ⊆ V := by
    intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact hmaps x hx
  have hsplit := prodMean_split hDsub p (fun a ↦ f (d.filter fun x ↦ ι x ∈ a))
  rw [hsplit]
  have hconst : ∀ b ∈ (V \ D).powerset,
      prodMean D p (fun a ↦ f (d.filter fun x ↦ ι x ∈ a ∪ b)) =
        prodMean D p (fun a ↦ f (d.filter fun x ↦ ι x ∈ a)) := by
    intro b hb
    unfold prodMean
    apply Finset.sum_congr rfl; intro a _
    have heq : d.filter (fun x ↦ ι x ∈ a ∪ b) = d.filter (fun x ↦ ι x ∈ a) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hx, hxa | hxb⟩
        · exact ⟨hx, hxa⟩
        · exfalso
          have h1 : ι x ∈ D := Finset.mem_image.mpr ⟨x, hx, rfl⟩
          have h2 := Finset.mem_powerset.mp hb hxb
          exact (Finset.mem_sdiff.mp h2).2 h1
      · rintro ⟨hx, hxa⟩; exact ⟨hx, Or.inl hxa⟩
    dsimp only; rw [heq]
  have hD : prodMean (V \ D) p (fun b ↦ prodMean D p (fun a ↦ f (d.filter fun x ↦ ι x ∈ a ∪ b))) =
      prodMean D p (fun a ↦ f (d.filter fun x ↦ ι x ∈ a)) := by
    calc prodMean (V \ D) p (fun b ↦ prodMean D p (fun a ↦ f (d.filter fun x ↦ ι x ∈ a ∪ b)))
        = prodMean (V \ D) p (fun _ ↦ prodMean D p (fun a ↦ f (d.filter fun x ↦ ι x ∈ a))) := by
          change ∑ b ∈ (V \ D).powerset, _ = ∑ b ∈ (V \ D).powerset, _
          apply Finset.sum_congr rfl; intro b hb; dsimp only; rw [hconst b hb]
      _ = prodMean D p (fun a ↦ f (d.filter fun x ↦ ι x ∈ a)) := prodMean_const _ _ _
  rw [hD]
  unfold prodMean
  refine (Finset.sum_bij (fun s _ ↦ s.image ι) ?_ ?_ ?_ ?_).symm
  · intro s hs
    exact Finset.mem_powerset.mpr (Finset.image_subset_image (Finset.mem_powerset.mp hs))
  · intro s₁ hs₁ s₂ hs₂ h
    ext x
    have hs1 := Finset.mem_powerset.mp hs₁
    have hs2 := Finset.mem_powerset.mp hs₂
    constructor
    · intro hx
      have : ι x ∈ s₂.image ι := h ▸ Finset.mem_image_of_mem ι hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
      have := hinj (hs2 hy) (hs1 hx) hyx
      exact this ▸ hy
    · intro hx
      have : ι x ∈ s₁.image ι := h.symm ▸ Finset.mem_image_of_mem ι hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp this
      have := hinj (hs1 hy) (hs2 hx) hyx
      exact this ▸ hy
  · intro a ha
    refine ⟨d.filter fun x ↦ ι x ∈ a, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    ext y
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨_, hxa⟩, rfl⟩; exact hxa
    · intro hya
      have hyD : y ∈ D := Finset.mem_powerset.mp ha hya
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyD
      exact ⟨x, ⟨hx, hya⟩, rfl⟩
  · intro s hs
    have hssub := Finset.mem_powerset.mp hs
    have hcard : (s.image ι).card = s.card := Finset.card_image_of_injOn (hinj.mono hssub)
    have hDcard : D.card = d.card := Finset.card_image_of_injOn hinj
    have hsdiff : (D \ s.image ι).card = (d \ s).card := by
      rw [Finset.card_sdiff_of_subset (Finset.image_subset_image hssub), Finset.card_sdiff_of_subset hssub, hDcard, hcard]
    have hfilt : d.filter (fun x ↦ ι x ∈ s.image ι) = s := by
      ext x; simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨hx, y, hy, hyx⟩
        exact (hinj (hssub hy) hx hyx) ▸ hy
      · intro hx; exact ⟨hssub hx, x, hx, rfl⟩
    dsimp only; rw [hcard, hsdiff, hfilt]

/-- At `s = 0`, `switchMean` evaluates only at `b = ∅`. -/
theorem switchMean_zero_s {α β : Type*} [DecidableEq α] [DecidableEq β]
    (V : Finset α) (Q : Finset β) (p : ℝ) (f : Finset α → Finset β → ℝ) :
    switchMean V Q p 0 f = prodMean V p (fun a ↦ f a ∅) := by
  unfold switchMean
  congr 1; ext a
  unfold prodMean
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro b _ hb
    have hpos : 0 < b.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hb)
    simp [zero_pow (Nat.ne_of_gt hpos)]
  · intro h; exact absurd (Finset.empty_mem_powerset Q) h

/-- **Subcritical upper bound at `s = 0`**:
`switchMean univ univ p 0 (torusCycleInd n) ≤ 2 * n * clusterTail (n / 3) p`. -/
theorem switchMean_torusCycle_zero_le {n : ℕ} [NeZero n] (hn : 6 ≤ n) (p : unitInterval) :
    switchMean (Finset.univ : Finset (Torus n)) Finset.univ (p : ℝ) 0 (torusCycleInd n) ≤
      2 * (n : ℝ) * clusterTail (n / 3) p := by
  classical
  have : NeZero n := ⟨by omega⟩
  rw [switchMean_zero_s]
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := p.2.1
  have hp1 : (0 : ℝ) ≤ 1 - (p : ℝ) := by linarith [p.2.2]
  have hpoint : ∀ a : Finset (Torus n),
      torusCycleInd n a ∅ ≤
        ∑ w0 ∈ axisSites n,
          if localBigCluster w0 (n / 3) ((localBox w0 (n / 3)).filter fun z ↦ modN n z ∈ a)
          then (1 : ℝ) else 0 := by
    intro a
    unfold torusCycleInd
    split_ifs with h
    · obtain ⟨w0, hw0, hloc⟩ := torusCycle_empty_subset hn a h
      have hloc' : localBigCluster w0 (n / 3) ((localBox w0 (n / 3)).filter fun z ↦ modN n z ∈ a) := by
        simpa [liftCol] using hloc
      calc (1 : ℝ) = if localBigCluster w0 (n / 3) ((localBox w0 (n / 3)).filter fun z ↦ modN n z ∈ a)
            then (1 : ℝ) else 0 := by simp [hloc']
        _ ≤ ∑ w ∈ axisSites n,
            if localBigCluster w (n / 3) ((localBox w (n / 3)).filter fun z ↦ modN n z ∈ a)
            then (1 : ℝ) else 0 := by
          refine Finset.single_le_sum (f := fun w ↦ if localBigCluster w (n / 3)
            ((localBox w (n / 3)).filter fun z ↦ modN n z ∈ a) then (1 : ℝ) else 0)
            (fun w _ ↦ by split_ifs <;> norm_num) hw0
    · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  have hsum_le : prodMean (Finset.univ : Finset (Torus n)) (p : ℝ) (fun a ↦ torusCycleInd n a ∅) ≤
      ∑ w0 ∈ axisSites n,
        prodMean (Finset.univ : Finset (Torus n)) (p : ℝ)
          (fun a ↦ if localBigCluster w0 (n / 3) ((localBox w0 (n / 3)).filter fun z ↦ modN n z ∈ a)
            then (1 : ℝ) else 0) := by
    calc prodMean Finset.univ (p : ℝ) (fun a ↦ torusCycleInd n a ∅)
        ≤ prodMean Finset.univ (p : ℝ) (fun a ↦ ∑ w0 ∈ axisSites n,
            if localBigCluster w0 (n / 3) ((localBox w0 (n / 3)).filter fun z ↦ modN n z ∈ a)
            then (1 : ℝ) else 0) := by
          unfold prodMean
          apply Finset.sum_le_sum; intro a _
          exact mul_le_mul_of_nonneg_left (hpoint a) (mul_nonneg (pow_nonneg hp0 _) (pow_nonneg hp1 _))
      _ = _ := by
          unfold prodMean
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
  have hterm : ∀ w0 ∈ axisSites n,
      prodMean (Finset.univ : Finset (Torus n)) (p : ℝ)
        (fun a ↦ if localBigCluster w0 (n / 3) ((localBox w0 (n / 3)).filter fun z ↦ modN n z ∈ a)
          then (1 : ℝ) else 0) ≤ clusterTail (n / 3) p := by
    intro w0 _
    have hinj := modN_injOn_localBox (n := n) (r := n / 3) (by omega) w0
    rw [prodMean_pullback_inj (localBox w0 (n / 3)) Finset.univ (modN n)
      (fun _ _ ↦ Finset.mem_univ _) hinj (p : ℝ)
      (fun s ↦ if localBigCluster w0 (n / 3) s then (1 : ℝ) else 0)]
    have heq : prodMean (localBox w0 (n / 3)) (p : ℝ)
        (fun s ↦ if localBigCluster w0 (n / 3) s then (1 : ℝ) else 0) =
        SquareSite.maskMean (localBox w0 (n / 3)) p
          (fun s ↦ if localBigCluster w0 (n / 3) s then (1 : ℝ) else 0) := by
      unfold prodMean SquareSite.maskMean
      apply Finset.sum_congr rfl; intro s _; ring
    rw [heq, SquareSite.maskMean_event]
    calc marks.real {u | localBigCluster w0 (n / 3)
          ((localBox w0 (n / 3)).filter fun z ↦ occupiedAt p u z = true)}
        ≤ marks.real (bigClusterAt p (n / 3) w0) := by
          apply measureReal_mono _ (measure_ne_top _ _)
          rintro u ⟨S, hScard, -, hw0, hreach⟩
          refine ⟨S, hScard, fun z hz ↦ ?_⟩
          refine ⟨(Finset.mem_filter.mp hw0).2, ?_⟩
          exact Relation.ReflTransGen.mono (fun _ _ h ↦ ⟨h.1, (Finset.mem_filter.mp h.2).2⟩) _ _ (hreach z hz)
      _ ≤ clusterTail (n / 3) p := bigClusterAt_le p (n / 3) w0
  calc prodMean Finset.univ (p : ℝ) (fun a ↦ torusCycleInd n a ∅)
      ≤ ∑ w0 ∈ axisSites n, clusterTail (n / 3) p := le_trans hsum_le (Finset.sum_le_sum hterm)
    _ = ((axisSites n).card : ℝ) * clusterTail (n / 3) p := by simp
    _ ≤ (2 * (n : ℝ)) * clusterTail (n / 3) p := by
        have hct0 : 0 ≤ clusterTail (n / 3) p := by
          rw [clusterTail_eq_measure]; exact ENNReal.toReal_nonneg
        have hcard : ((axisSites n).card : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast axisSites_card_le n
        exact mul_le_mul_of_nonneg_right hcard hct0

/-! ### 5. Master upper bound on `SquareSite.criticalProbability` -/

/-- If `switchMean univ univ p 0 (torusCycleInd n) ≥ 1/2` for all `n ≥ N₀`, then
`(SquareSite.criticalProbability : ℝ) ≤ p`. -/
theorem criticalProbability_le_of_torusCycle (p : unitInterval) (N₀ : ℕ)
    (hge : ∀ (n : ℕ) [NeZero n], N₀ ≤ n → (1 / 2 : ℝ) ≤
      switchMean (Finset.univ : Finset (Torus n)) Finset.univ (p : ℝ) 0 (torusCycleInd n)) :
    (SquareSite.criticalProbability : ℝ) ≤ (p : ℝ) := by
  by_contra hlt
  push Not at hlt
  have hsub := SquareSite.subcritical_scaled_tail p (by exact_mod_cast hlt)
  -- For k ≥ max N₀ 2, take n = 3 * k ≥ 6, so n / 3 = k and 2 * n * clusterTail k p = 6 * (k * clusterTail k p) → 0
  have htend : Tendsto (fun k : ℕ ↦ 6 * ((k : ℝ) * clusterTail k p)) atTop (𝓝 0) := by
    simpa using hsub.const_mul 6
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨K, hK⟩ := htend (1 / 2) (by norm_num)
  let k : ℕ := max K (max N₀ 2)
  have hkK : K ≤ k := le_max_left _ _
  have hkN : N₀ ≤ 3 * k := by omega
  have hk6 : 6 ≤ 3 * k := by omega
  have : NeZero (3 * k) := ⟨by omega⟩
  have h1 := hge (3 * k) hkN
  have h2 := switchMean_torusCycle_zero_le hk6 p
  have hdiv : (3 * k) / 3 = k := by omega
  rw [hdiv] at h2
  have h3 : (1 / 2 : ℝ) ≤ 6 * ((k : ℝ) * clusterTail k p) := by
    have : 2 * ((3 * k : ℕ) : ℝ) * clusterTail k p = 6 * ((k : ℝ) * clusterTail k p) := by
      push_cast; ring
    linarith
  have h4 := hK k hkK
  rw [Real.dist_eq, sub_zero] at h4
  have hnonneg : 0 ≤ 6 * ((k : ℝ) * clusterTail k p) := by
    have hct : 0 ≤ clusterTail k p := by rw [clusterTail_eq_measure]; exact ENNReal.toReal_nonneg
    positivity
  rw [abs_of_nonneg hnonneg] at h4
  linarith

end SquareSite.Upper.DiffSub
