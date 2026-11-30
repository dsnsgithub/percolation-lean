module

public import SquareSite.Duality.Crossing

/-! # Planar duality on rectangles (exclusion half)

An open nearest-neighbour left-right crossing and a closed `*`-crossing from the bottom row
to the top row of the same board cannot coexist.

Proof by a discrete ray-crossing parity. Extend the open crossing `γ` by one step into the
columns `-1` and `m+1`. For a site `w = (x,y)` let `h w` be the parity of the number of steps
of `γ` that cross between columns `x` and `x+1` at a height `> y` (a vertical ray starting
just right of `w`). It is odd at the bottom row (`γ` crosses each column gap an odd number of
times, by telescoping) and even at the top row. Two local identities, both telescoping
sums along `γ`, show that `h` does not change along a `*`-step between two sites off `γ`.
So the `*`-crossing must meet `γ`; but its sites are closed and those of `γ` are open. -/

@[expose] public section

namespace SquareSite.Duality

open SquareSite.Comparison

/-- A list `l` is a walk from `a` whose steps satisfy `R`. -/
def IsWalk (R : Site → Site → Prop) : Site → List Site → Prop
  | _, [] => True
  | a, v :: l => R a v ∧ IsWalk R v l

def lastOf : Site → List Site → Site
  | a, [] => a
  | _, v :: l => lastOf v l

/-- Parity (xor) of a step functional along a walk. -/
def sx (f : Site → Site → Bool) : Site → List Site → Bool
  | _, [] => false
  | a, v :: l => xor (f a v) (sx f v l)

theorem exists_walk {R : Site → Site → Prop} {a b : Site} (h : Relation.ReflTransGen R a b) :
    ∃ l, IsWalk R a l ∧ lastOf a l = b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], trivial, rfl⟩
  | head hac _ ih =>
    obtain ⟨l, hl, hb⟩ := ih
    exact ⟨_ :: l, ⟨hac, hl⟩, hb⟩

theorem sx_telescope {R : Site → Site → Prop} {K : Site → Prop} {f : Site → Site → Bool}
    {g : Site → Bool} (hK : ∀ u v, K u → R u v → K v)
    (hf : ∀ u v, K u → R u v → f u v = xor (g u) (g v)) :
    ∀ (a : Site) (l : List Site), K a → IsWalk R a l → sx f a l = xor (g a) (g (lastOf a l))
  | a, [], _, _ => by simp [sx, lastOf]
  | a, v :: l, ha, ⟨hav, hl⟩ => by
    have ih := sx_telescope hK hf v l (hK a v ha hav) hl
    simp only [sx, lastOf, ih, hf a v ha hav]
    cases g a <;> cases g v <;> cases g (lastOf v l) <;> rfl

theorem sx_congr {f f' : Site → Site → Bool} (h : ∀ u v, f u v = f' u v) :
    ∀ (a : Site) (l : List Site), sx f a l = sx f' a l
  | a, [] => rfl
  | a, v :: l => by simp only [sx, h a v, sx_congr h v l]

theorem sx_xor (f f' : Site → Site → Bool) :
    ∀ (a : Site) (l : List Site), sx (fun u v ↦ xor (f u v) (f' u v)) a l = xor (sx f a l) (sx f' a l)
  | a, [] => rfl
  | a, v :: l => by
    simp only [sx, sx_xor f f' v l]
    cases f a v <;> cases f' a v <;> cases sx f v l <;> cases sx f' v l <;> rfl

theorem sx_zero {f : Site → Site → Bool} {z : Site} (hf : ∀ u v, f u v = true → u = z ∨ v = z) :
    ∀ (a : Site) (l : List Site), a ≠ z → z ∉ l → sx f a l = false
  | a, [], _, _ => rfl
  | a, v :: l, ha, hz => by
    have hv : v ≠ z := fun e ↦ hz (e ▸ List.mem_cons_self ..)
    have hz' : z ∉ l := fun e ↦ hz (List.mem_cons_of_mem _ e)
    simp only [sx, sx_zero hf v l hv hz', Bool.xor_false]
    cases h : f a v
    · rfl
    · rcases hf a v h with e | e
      · exact absurd e ha
      · exact absurd e hv

theorem walk_forall {R : Site → Site → Prop} {P : Site → Prop} (hR : ∀ u v, R u v → P v) :
    ∀ (a : Site) (l : List Site), IsWalk R a l → ∀ z ∈ l, P z
  | _, [], _, _, hz => absurd hz (List.not_mem_nil)
  | a, v :: l, ⟨hav, hl⟩, z, hz => by
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hR _ _ hav
    · exact walk_forall hR v l hl z hz

/-- Step `u → v` is horizontal between columns `x` and `x+1`, at a height `> y`. -/
def cross (x y : ℤ) (u v : Site) : Bool :=
  decide (((u.1 = x ∧ v.1 = x+1) ∨ (u.1 = x+1 ∧ v.1 = x)) ∧ u.2 = v.2 ∧ y < u.2)

/-- Step `u → v` runs along the horizontal edge `(a,b)–(a+1,b)`. -/
def hedge (a b : ℤ) (u v : Site) : Bool :=
  decide (((u.1 = a ∧ v.1 = a+1) ∨ (u.1 = a+1 ∧ v.1 = a)) ∧ u.2 = b ∧ v.2 = b)

/-- Step `u → v` runs along the vertical edge `(a,b)–(a,b+1)`. -/
def vedge (a b : ℤ) (u v : Site) : Bool :=
  decide (u.1 = a ∧ v.1 = a ∧ ((u.2 = b ∧ v.2 = b+1) ∨ (u.2 = b+1 ∧ v.2 = b)))

theorem cross_split (x y : ℤ) (u v : Site) :
    cross x y u v = xor (cross x (y+1) u v) (hedge x (y+1) u v) := by
  obtain ⟨p, q⟩ := u
  obtain ⟨r, s⟩ := v
  cases h1 : cross x y (p, q) (r, s) <;> cases h2 : cross x (y+1) (p, q) (r, s) <;>
    cases h3 : hedge x (y+1) (p, q) (r, s) <;>
    simp only [cross, hedge, decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2 h3 <;>
    simp <;> omega

theorem hedge_ends {a b : ℤ} {u v : Site} (h : hedge a b u v = true) :
    (u = (a, b) ∨ v = (a, b)) ∧ (u = (a+1, b) ∨ v = (a+1, b)) := by
  obtain ⟨x, y⟩ := u
  obtain ⟨z, w⟩ := v
  simp only [hedge, decide_eq_true_eq] at h
  simp only [Prod.mk.injEq]
  omega

theorem vedge_ends {a b : ℤ} {u v : Site} (h : vedge a b u v = true) :
    (u = (a, b) ∨ v = (a, b)) ∧ (u = (a, b+1) ∨ v = (a, b+1)) := by
  obtain ⟨x, y⟩ := u
  obtain ⟨z, w⟩ := v
  simp only [vedge, decide_eq_true_eq] at h
  simp only [Prod.mk.injEq]
  omega

/-- Local identity behind moving the ray one column to the right. -/
theorem shift_identity (x y : ℤ) {u v : Site} (h : v ∈ neighbors u) :
    xor (xor (cross x y u v) (cross (x+1) y u v)) (vedge (x+1) y u v) =
      xor (decide (u.1 = x+1 ∧ y < u.2)) (decide (v.1 = x+1 ∧ y < v.2)) := by
  obtain ⟨p, q⟩ := u
  obtain ⟨r, s⟩ := v
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  cases h1 : cross x y (p, q) (r, s) <;> cases h2 : cross (x+1) y (p, q) (r, s) <;>
    cases h3 : vedge (x+1) y (p, q) (r, s) <;> cases h4 : decide (p = x+1 ∧ y < q) <;>
    cases h5 : decide (r = x+1 ∧ y < s) <;>
    simp only [cross, vedge, decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2 h3 h4 h5 <;>
    simp <;> omega

theorem cross_total (x : ℤ) {u v : Site} (h : v ∈ neighbors u) (hu : 0 ≤ u.2) :
    cross x (-1) u v = xor (decide (u.1 ≤ x)) (decide (v.1 ≤ x)) := by
  obtain ⟨p, q⟩ := u
  obtain ⟨r, s⟩ := v
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
  simp only at hu
  cases h1 : cross x (-1) (p, q) (r, s) <;> cases h4 : decide (p ≤ x) <;>
    cases h5 : decide (r ≤ x) <;>
    simp only [cross, decide_eq_true_eq, decide_eq_false_iff_not] at h1 h4 h5 <;>
    simp <;> omega

theorem cross_top (x : ℤ) (n : ℕ) {u v : Site} (hu : u.2 ≤ n) :
    cross x n u v = xor false false := by
  cases h1 : cross x n u v
  · rfl
  · simp only [cross, decide_eq_true_eq] at h1
    omega

/-- **Planar duality on rectangles (exclusion half).** -/
theorem crossing_exclusion (c : Site → Bool) (m n : ℕ) :
    ¬ (openCrossingLR c m n ∧ closedStarCrossingBT c m n) := by
  rintro ⟨⟨a, b, ha, ha0, hac, hbm, hab⟩, ⟨a', b', ha', ha'0, ha'c, hb'n, hab'⟩⟩
  -- the extended open path
  let Q : Site → Prop := fun v ↦ (inBoard m n v ∧ c v = true) ∨ v = ((m : ℤ)+1, b.2)
  let R : Site → Site → Prop := fun u v ↦ v ∈ neighbors u ∧ Q v
  have hbB : inBoard m n b := by
    induction hab with
    | refl => exact ha
    | tail _ hs _ => exact hs.2.1
  let s : Site := (-1, a.2)
  have hpath : Relation.ReflTransGen R s ((m : ℤ)+1, b.2) := by
    refine Relation.ReflTransGen.head (b := a) ⟨?_, .inl ⟨ha, hac⟩⟩ ?_
    · obtain ⟨x, y⟩ := a
      simp only at ha0; subst ha0
      simp [s, neighbors]
    refine Relation.ReflTransGen.tail (b := b) ?_ ⟨?_, .inr rfl⟩
    · exact Relation.ReflTransGen.mono (fun u v h ↦ ⟨h.1, .inl ⟨h.2.1, h.2.2⟩⟩) _ _ hab
    · obtain ⟨x, y⟩ := b
      simp only at hbm; subst hbm
      simp [neighbors]
  obtain ⟨l, hl, hlast⟩ := exists_walk hpath
  have hQ := walk_forall (P := Q) (fun _ _ h ↦ h.2) s l hl
  -- region invariant for telescoping
  let K : Site → Prop := fun v ↦ 0 ≤ v.2 ∧ v.2 ≤ n
  have hK : ∀ u v, K u → R u v → K v := by
    intro u v _ huv
    rcases huv.2 with ⟨hv, -⟩ | hv
    · exact ⟨hv.2.2.1, hv.2.2.2⟩
    · rw [hv]; exact ⟨hbB.2.2.1, hbB.2.2.2⟩
  have hKs : K s := ⟨ha.2.2.1, ha.2.2.2⟩
  -- closed board sites are off the extended path
  have off : ∀ w, inBoard m n w → c w = false → w ≠ s ∧ w ∉ l := by
    intro w hw hc
    refine ⟨fun e ↦ by rw [e] at hw; exact absurd hw.1 (by simp [s]), fun hm ↦ ?_⟩
    rcases hQ w hm with ⟨-, h⟩ | e
    · rw [hc] at h; exact absurd h (by decide)
    · rw [e] at hw; exact absurd hw.2.1 (by simp)
  let h : Site → Bool := fun w ↦ sx (cross w.1 w.2) s l
  have vmove : ∀ x y : ℤ, h (x, y) = xor (h (x, y+1)) (sx (hedge x (y+1)) s l) := by
    intro x y
    simp only [h]
    rw [← sx_xor]
    exact sx_congr (fun u v ↦ cross_split x y u v) s l
  have hmove : ∀ x y : ℤ, 0 ≤ x → x+1 ≤ (m : ℤ) →
      h (x, y) = xor (h (x+1, y)) (sx (vedge (x+1) y) s l) := by
    intro x y hx hx'
    have key := sx_telescope (R := R) (K := K)
      (f := fun u v ↦ xor (xor (cross x y u v) (cross (x+1) y u v)) (vedge (x+1) y u v))
      (g := fun z ↦ decide (z.1 = x+1 ∧ y < z.2)) hK
      (fun u v _ huv ↦ shift_identity x y huv.1) s l hKs hl
    rw [hlast, sx_xor, sx_xor] at key
    have e1 : decide (s.1 = x+1 ∧ y < s.2) = false := by
      simp only [s, decide_eq_false_iff_not]; omega
    have e2 : decide (((m : ℤ)+1, b.2).1 = x+1 ∧ y < ((m : ℤ)+1, b.2).2) = false := by
      simp only [decide_eq_false_iff_not]; omega
    rw [e1, e2] at key
    simp only [h]
    revert key
    cases sx (cross x y) s l <;> cases sx (cross (x+1) y) s l <;> cases sx (vedge (x+1) y) s l <;>
      decide
  have hedge_zero : ∀ (x y : ℤ) (z : Site), (z = (x, y) ∨ z = (x+1, y)) → inBoard m n z → c z = false →
      sx (hedge x y) s l = false := by
    intro x y z hz hb hc
    obtain ⟨h1, h2⟩ := off z hb hc
    rcases hz with rfl | rfl
    · exact sx_zero (fun u v e ↦ (hedge_ends e).1) s l (Ne.symm h1) h2
    · exact sx_zero (fun u v e ↦ (hedge_ends e).2) s l (Ne.symm h1) h2
  have vedge_zero : ∀ (x y : ℤ) (z : Site), (z = (x, y) ∨ z = (x, y+1)) → inBoard m n z → c z = false →
      sx (vedge x y) s l = false := by
    intro x y z hz hb hc
    obtain ⟨h1, h2⟩ := off z hb hc
    rcases hz with rfl | rfl
    · exact sx_zero (fun u v e ↦ (vedge_ends e).1) s l (Ne.symm h1) h2
    · exact sx_zero (fun u v e ↦ (vedge_ends e).2) s l (Ne.symm h1) h2
  -- invariance along forward star steps
  have fwd : ∀ u v : Site, inBoard m n u → c u = false → inBoard m n v → c v = false →
      ((v.1 = u.1+1 ∧ (v.2 = u.2 ∨ v.2 = u.2+1 ∨ v.2 = u.2-1)) ∨ (v.1 = u.1 ∧ v.2 = u.2+1)) →
      h u = h v := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ hu hcu hv hcv hd
    simp only [inBoard] at hu hv
    simp only at hd
    rcases hd with ⟨h1, h2 | h2 | h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hv hcv <;> rw [h1, h2]
    · rw [hmove x y hu.1 hv.2.1, vedge_zero _ _ (x+1, y) (.inl rfl) hv hcv, Bool.xor_false]
    · rw [hmove x y hu.1 hv.2.1, vedge_zero _ _ (x+1, y+1) (.inr rfl) hv hcv, Bool.xor_false,
        vmove (x+1) y, hedge_zero _ _ (x+1, y+1) (.inl rfl) hv hcv, Bool.xor_false]
    · have e1 := vmove x (y-1)
      rw [sub_add_cancel, hedge_zero _ _ (x, y) (.inl rfl) hu hcu, Bool.xor_false] at e1
      rw [← e1, hmove x (y-1) hu.1 hv.2.1, vedge_zero _ _ (x+1, y-1) (.inl rfl) hv hcv,
        Bool.xor_false]
    · rw [vmove x y, hedge_zero _ _ (x, y+1) (.inl rfl) hv hcv, Bool.xor_false]
  have step : ∀ u v : Site, inBoard m n u → c u = false → closedStarStep c m n u v →
      h u = h v := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ hu hcu ⟨hadj, hv, hcv⟩
    simp only [matchingAdjacent, ne_eq, Prod.mk.injEq] at hadj
    by_cases hf : (x' = x+1 ∧ (y' = y ∨ y' = y+1 ∨ y' = y-1)) ∨ (x' = x ∧ y' = y+1)
    · exact fwd _ _ hu hcu hv hcv hf
    · exact (fwd _ _ hv hcv hu hcu (by simp only; omega)).symm
  -- bottom and top values
  have bottom : h a' = true := by
    obtain ⟨x, y⟩ := a'
    simp only at ha'0; subst ha'0
    have e1 := vmove x (-1)
    rw [show (-1 : ℤ) + 1 = 0 by norm_num, hedge_zero _ _ (x, 0) (.inl rfl) ha' ha'c,
      Bool.xor_false] at e1
    rw [← e1]
    have key := sx_telescope (R := R) (K := K) (f := cross x (-1))
      (g := fun z ↦ decide (z.1 ≤ x)) hK (fun u v hu huv ↦ cross_total x huv.1 hu.1) s l hKs hl
    rw [hlast] at key
    simp only [h, key, s]
    simp only [inBoard] at ha'
    have : ¬ ((m : ℤ)+1 ≤ x) := by omega
    simp [this]; omega
  have top : h b' = false := by
    obtain ⟨x, y⟩ := b'
    simp only at hb'n; subst hb'n
    have key := sx_telescope (R := R) (K := K) (f := cross x n)
      (g := fun _ ↦ false) hK (fun u v hu _ ↦ cross_top x n hu.2) s l hKs hl
    simpa [h] using key
  have hconst : ∀ w, Relation.ReflTransGen (closedStarStep c m n) a' w →
      inBoard m n w ∧ c w = false ∧ h w = true := by
    intro w hw
    induction hw with
    | refl => exact ⟨ha', ha'c, bottom⟩
    | tail _ hst ih =>
      exact ⟨hst.2.1, hst.2.2, (step _ _ ih.1 ih.2.1 hst) ▸ ih.2.2⟩
  have := (hconst b' hab').2.2
  rw [top] at this
  exact absurd this (by decide)

end SquareSite.Duality
