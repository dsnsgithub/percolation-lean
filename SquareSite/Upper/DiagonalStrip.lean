module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Relation

/-! # Diagonal cylinder `D_{n,m}` and local pivotal combinatorics

We work on the finite diagonal cylinder `DVert n m = Fin (2 * m - 1) × Fin n` (`n ≥ 2`, `m ≥ 2`),
where layer `s : Fin (2 * m - 1)` is a `B`-layer when `s` is even and an `A`-layer when `s` is odd.
Both boundaries (`s = 0` and `s = 2 * m - 2`) consist exclusively of `B`-sites, so every `A`-site
is strictly interior with degree exactly 4 and all 4 neighbors in `B`.

This eliminates all boundary error terms in the local discharging inequality while keeping the
crossing event strictly two-terminal (`S = {s = 0}` to `T = {s = 2 * m - 2}`), so `L(ω, a)` and
`R(ω, a)` are unconditionally disjoint without any topological argument.
-/

@[expose] public section

open Classical

namespace SquareSite.Upper.Checkerboard

/-- Vertices of the diagonal cylinder `D_{n,m}`: `(s, k)` with `0 ≤ s ≤ 2m - 2` and `k ∈ ℤ/nℤ`. -/
abbrev DVert (n m : ℕ) := Fin (2 * m - 1) × Fin n

/-- `isA v` holds iff `v` lies on an odd layer (`A`-sublattice). -/
def isA {n m : ℕ} (v : DVert n m) : Bool :=
  v.1.val % 2 == 1

/-- Symmetric adjacency on `DVert n m`: an `A`-site `(2i+1, k)` is adjacent to
`(2i, k)`, `(2i, k+1)`, `(2i+2, k)`, `(2i+2, k+1)` (second coordinate mod `n`). -/
def dAdj {n m : ℕ} (u v : DVert n m) : Prop :=
  (isA u = true ∧ isA v = false ∧
    (v.1.val + 1 = u.1.val ∨ v.1.val = u.1.val + 1) ∧
    (v.2.val = u.2.val ∨ v.2.val = (u.2.val + 1) % n)) ∨
  (isA v = true ∧ isA u = false ∧
    (u.1.val + 1 = v.1.val ∨ u.1.val = v.1.val + 1) ∧
    (u.2.val = v.2.val ∨ u.2.val = (v.2.val + 1) % n))

theorem dAdj_symm {n m : ℕ} {u v : DVert n m} (h : dAdj u v) : dAdj v u :=
  h.symm

theorem dAdj_irrefl {n m : ℕ} (u : DVert n m) : ¬ dAdj u u := by
  rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> simp [h1] at h2

theorem dAdj_bipartite {n m : ℕ} {u v : DVert n m} (h : dAdj u v) : isA u ≠ isA v := by
  rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> simp [h1, h2]

theorem isB_of_adj_isA {n m : ℕ} {a b : DVert n m} (ha : isA a = true) (h : dAdj a b) :
    isA b = false := by
  have hne := dAdj_bipartite h
  cases hb : isA b
  · rfl
  · exact absurd (ha.trans hb.symm) hne

/-- The `Finset` of neighbors of `u` in `DVert n m`. -/
noncomputable def dNbrs {n m : ℕ} (u : DVert n m) : Finset (DVert n m) :=
  Finset.univ.filter (fun v ↦ dAdj u v)

theorem mem_dNbrs {n m : ℕ} {u v : DVert n m} : v ∈ dNbrs u ↔ dAdj u v := by
  simp [dNbrs]

theorem isA_interior {n m : ℕ} (hm : 2 ≤ m) {a : DVert n m} (ha : isA a = true) :
    0 < a.1.val ∧ a.1.val + 1 < 2 * m - 1 := by
  have hodd : a.1.val % 2 = 1 := by simpa [isA] using ha
  have hlt := a.1.isLt
  omega

theorem dNbrs_of_isA {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {a : DVert n m} (ha : isA a = true) :
    (dNbrs a).card = 4 := by
  have ⟨hlo, hhi⟩ := isA_interior hm ha
  let s := a.1.val
  let k := a.2
  let k1 : Fin n := ⟨(k.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  let v1 : DVert n m := (⟨s - 1, by omega⟩, k)
  let v2 : DVert n m := (⟨s - 1, by omega⟩, k1)
  let v3 : DVert n m := (⟨s + 1, hhi⟩, k)
  let v4 : DVert n m := (⟨s + 1, hhi⟩, k1)
  have hodd : s % 2 = 1 := by simpa [isA, s] using ha
  have hne_k : k ≠ k1 := by
    intro heq
    have hv : k.val = (k.val + 1) % n := congrArg Fin.val heq
    have hklt := k.isLt
    by_cases h : k.val + 1 < n
    · rw [Nat.mod_eq_of_lt h] at hv; omega
    · have : k.val + 1 = n := by omega
      rw [this, Nat.mod_self] at hv; omega
  have heq_set : dNbrs a = {v1, v2, v3, v4} := by
    ext v
    simp only [mem_dNbrs, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hadj
      rcases hadj with ⟨_, _, hs, hk⟩ | ⟨_, hfa, _⟩
      · rcases hs with hs | hs <;> rcases hk with hk | hk
        · left; ext <;> [exact (by simp [v1, s]; omega); exact hk]
        · right; left; ext <;> [exact (by simp [v2, s]; omega); exact hk]
        · right; right; left; ext <;> [exact (by simp [v3, s]; omega); exact hk]
        · right; right; right; ext <;> [exact (by simp [v4, s]; omega); exact hk]
      · simp [ha] at hfa
    · rintro (rfl | rfl | rfl | rfl)
      · left; refine ⟨ha, by simp [isA, v1]; omega, Or.inl (by simp [v1, s]; omega), Or.inl rfl⟩
      · left; refine ⟨ha, by simp [isA, v2]; omega, Or.inl (by simp [v2, s]; omega), Or.inr rfl⟩
      · left; refine ⟨ha, by simp [isA, v3]; omega, Or.inr (by simp [v3, s]), Or.inl rfl⟩
      · left; refine ⟨ha, by simp [isA, v4]; omega, Or.inr (by simp [v4, s]), Or.inr rfl⟩
  rw [heq_set]
  have h12 : v1 ≠ v2 := fun h ↦ hne_k (congrArg Prod.snd h)
  have h13 : v1 ≠ v3 := fun h ↦ by have := congrArg (fun x ↦ x.1.val) h; dsimp [v1, v3] at this; omega
  have h14 : v1 ≠ v4 := fun h ↦ by have := congrArg (fun x ↦ x.1.val) h; dsimp [v1, v4] at this; omega
  have h23 : v2 ≠ v3 := fun h ↦ by have := congrArg (fun x ↦ x.1.val) h; dsimp [v2, v3] at this; omega
  have h24 : v2 ≠ v4 := fun h ↦ by have := congrArg (fun x ↦ x.1.val) h; dsimp [v2, v4] at this; omega
  have h34 : v3 ≠ v4 := fun h ↦ hne_k (congrArg Prod.snd h)
  rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]),
      Finset.card_insert_of_notMem (by simp [h34]),
      Finset.card_singleton]

/-! ### Horizontal reflection symmetry `σ(s, k) = (2m - 2 - s, k)` -/

/-- Horizontal reflection of `DVert n m` preserving `A`/`B` parity and swapping `S ↔ T`. -/
def dRefl {n m : ℕ} (v : DVert n m) : DVert n m :=
  (⟨2 * m - 2 - v.1.val, by have := v.1.isLt; omega⟩, v.2)

theorem dRefl_involutive {n m : ℕ} (v : DVert n m) : dRefl (dRefl v) = v := by
  ext
  · simp only [dRefl]; have := v.1.isLt; omega
  · rfl

theorem dRefl_bijective {n m : ℕ} : Function.Bijective (@dRefl n m) :=
  Function.Involutive.bijective dRefl_involutive

theorem dRefl_isA {n m : ℕ} (v : DVert n m) : isA (dRefl v) = isA v := by
  simp only [isA, dRefl]
  have := v.1.isLt
  have : (2 * m - 2 - v.1.val) % 2 = v.1.val % 2 := by omega
  rw [this]

theorem dRefl_adj {n m : ℕ} {u v : DVert n m} : dAdj (dRefl u) (dRefl v) ↔ dAdj u v := by
  have hstep : ∀ x y : DVert n m, dAdj x y → dAdj (dRefl x) (dRefl y) := by
    intro x y h
    have hx := x.1.isLt; have hy := y.1.isLt
    rcases h with ⟨h1, h2, hs, hk⟩ | ⟨h1, h2, hs, hk⟩
    · left
      refine ⟨by rwa [dRefl_isA], by rwa [dRefl_isA], ?_, hk⟩
      simp only [dRefl]; omega
    · right
      refine ⟨by rwa [dRefl_isA], by rwa [dRefl_isA], ?_, hk⟩
      simp only [dRefl]; omega
  exact ⟨fun h ↦ by simpa [dRefl_involutive] using hstep _ _ h, hstep u v⟩

theorem dRefl_left_iff {n m : ℕ} (v : DVert n m) :
    (dRefl v).1.val = 0 ↔ v.1.val = 2 * m - 2 := by
  simp only [dRefl]; have := v.1.isLt; omega

theorem dRefl_right_iff {n m : ℕ} (v : DVert n m) :
    (dRefl v).1.val = 2 * m - 2 ↔ v.1.val = 0 := by
  simp only [dRefl]; have := v.1.isLt; omega

/-! ### Open connectivity, `hasLR`, and open pivotals -/

/-- One open adjacency step in `ω` on `DVert n m`. -/
def openStep {n m : ℕ} (ω : DVert n m → Bool) (u v : DVert n m) : Prop :=
  dAdj u v ∧ ω u = true ∧ ω v = true

/-- Open connectivity `u ↔ v` in `ω` (requires `ω u = true` and `ω v = true`). -/
def openConn {n m : ℕ} (ω : DVert n m → Bool) (u v : DVert n m) : Prop :=
  ω u = true ∧ Relation.ReflTransGen (openStep ω) u v

/-- Length-indexed open walk predicate for shortest-path inductions. -/
def openConnN {n m : ℕ} (ω : DVert n m → Bool) : ℕ → DVert n m → DVert n m → Prop
  | 0, u, v => u = v ∧ ω u = true
  | k + 1, u, v => ∃ w, openConnN ω k u w ∧ openStep ω w v

theorem openConn_iff_exists_N {n m : ℕ} {ω : DVert n m → Bool} {u v : DVert n m} :
    openConn ω u v ↔ ∃ k, openConnN ω k u v := by
  constructor
  · rintro ⟨hu, hp⟩
    induction hp with
    | refl => exact ⟨0, rfl, hu⟩
    | tail _ hstep ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, _, hk, hstep⟩
  · rintro ⟨k, hk⟩
    induction k generalizing v with
    | zero => obtain ⟨rfl, hu⟩ := hk; exact ⟨hu, .refl⟩
    | succ k ih =>
      obtain ⟨w, hw, hstep⟩ := hk
      obtain ⟨hu, hpw⟩ := ih hw
      exact ⟨hu, hpw.tail hstep⟩

theorem openConn_refl {n m : ℕ} {ω : DVert n m → Bool} {u : DVert n m} (hu : ω u = true) :
    openConn ω u u := ⟨hu, .refl⟩

theorem openConn_end_open {n m : ℕ} {ω : DVert n m → Bool} {u v : DVert n m}
    (h : openConn ω u v) : ω v = true := by
  rcases h with ⟨hu, hp⟩
  cases hp with
  | refl => exact hu
  | tail _ hstep => exact hstep.2.2

theorem openConn_symm {n m : ℕ} {ω : DVert n m → Bool} {u v : DVert n m}
    (h : openConn ω u v) : openConn ω v u := by
  have hv := openConn_end_open h
  rcases h with ⟨_, hp⟩
  refine ⟨hv, ?_⟩
  induction hp with
  | refl => exact .refl
  | tail _ hstep ih => exact Relation.ReflTransGen.head ⟨dAdj_symm hstep.1, hstep.2.2, hstep.2.1⟩ (ih hstep.2.1)

theorem openConn_trans {n m : ℕ} {ω : DVert n m → Bool} {u v w : DVert n m}
    (h1 : openConn ω u v) (h2 : openConn ω v w) : openConn ω u w :=
  ⟨h1.1, h1.2.trans h2.2⟩

theorem openConn_mono {n m : ℕ} {ω₁ ω₂ : DVert n m → Bool}
    (hle : ∀ x, ω₁ x = true → ω₂ x = true) {u v : DVert n m} (h : openConn ω₁ u v) :
    openConn ω₂ u v :=
  ⟨hle u h.1, Relation.ReflTransGen.mono (fun _ _ s ↦ ⟨s.1, hle _ s.2.1, hle _ s.2.2⟩) u v h.2⟩

/-- `v` is connected in `ω` to the left boundary `S = {s = 0}`. -/
def connS {n m : ℕ} (ω : DVert n m → Bool) (v : DVert n m) : Prop :=
  ∃ s : DVert n m, s.1.val = 0 ∧ openConn ω s v

/-- `v` is connected in `ω` to the right boundary `T = {s = 2m - 2}`. -/
def connT {n m : ℕ} (ω : DVert n m → Bool) (v : DVert n m) : Prop :=
  ∃ t : DVert n m, t.1.val = 2 * m - 2 ∧ openConn ω v t

/-- Left-to-right open crossing event on `DVert n m`. -/
def hasLR {n m : ℕ} (ω : DVert n m → Bool) : Prop :=
  ∃ s t : DVert n m, s.1.val = 0 ∧ t.1.val = 2 * m - 2 ∧ openConn ω s t

theorem hasLR_mono {n m : ℕ} {ω₁ ω₂ : DVert n m → Bool}
    (hle : ∀ x, ω₁ x = true → ω₂ x = true) (h : hasLR ω₁) : hasLR ω₂ := by
  obtain ⟨s, t, hs, ht, hc⟩ := h
  exact ⟨s, t, hs, ht, openConn_mono hle hc⟩

/-- Close site `v` in `ω`. -/
def closeSite {n m : ℕ} (ω : DVert n m → Bool) (v : DVert n m) : DVert n m → Bool :=
  Function.update ω v false

/-- Open site `v` in `ω`. -/
def openSite {n m : ℕ} (ω : DVert n m → Bool) (v : DVert n m) : DVert n m → Bool :=
  Function.update ω v true

theorem closeSite_le {n m : ℕ} (ω : DVert n m → Bool) (v : DVert n m) :
    ∀ x, closeSite ω v x = true → ω x = true := by
  intro x hx
  by_cases hxv : x = v
  · subst hxv; simp [closeSite] at hx
  · simpa [closeSite, hxv] using hx

theorem openSite_closeSite {n m : ℕ} {ω : DVert n m → Bool} {v : DVert n m} (hv : ω v = true) :
    openSite (closeSite ω v) v = ω := by
  funext x
  by_cases hxv : x = v
  · subst hxv; simp [openSite, hv]
  · simp [openSite, closeSite, hxv]

theorem closeSite_openSite {n m : ℕ} {ω : DVert n m → Bool} {v : DVert n m} (hv : ω v = false) :
    closeSite (openSite ω v) v = ω := by
  funext x
  by_cases hxv : x = v
  · subst hxv; simp [closeSite, hv]
  · simp [closeSite, openSite, hxv]

theorem closeSite_comm {n m : ℕ} (ω : DVert n m → Bool) (u v : DVert n m) :
    closeSite (closeSite ω u) v = closeSite (closeSite ω v) u := by
  funext x
  by_cases hxu : x = u <;> by_cases hxv : x = v
  · subst hxu; subst hxv; simp [closeSite]
  · subst hxu; simp [closeSite, hxv]
  · subst hxv; simp [closeSite, hxu]
  · simp [closeSite, hxu, hxv]

theorem split_at_cut_left {n m : ℕ} {ω : DVert n m → Bool} {a u v : DVert n m}
    (h : openConn ω u v) (hnot : ¬ openConn (closeSite ω a) u v) :
    u = a ∨ ∃ b, dAdj a b ∧ openConn (closeSite ω a) u b := by
  by_cases hua : u = a
  · exact Or.inl hua
  · right
    have hu' : closeSite ω a u = true := by simp [closeSite, hua, h.1]
    have hrec : ∀ w, Relation.ReflTransGen (openStep ω) u w →
        openConn (closeSite ω a) u w ∨ ∃ b, dAdj a b ∧ openConn (closeSite ω a) u b := by
      intro w hp
      induction hp with
      | refl => exact Or.inl (openConn_refl hu')
      | @tail x y _ hxy ih =>
        rcases ih with hux | hex
        · by_cases hya : y = a
          · subst hya
            exact Or.inr ⟨x, dAdj_symm hxy.1, hux⟩
          · have hx' : closeSite ω a x = true := openConn_end_open hux
            have hy' : closeSite ω a y = true := by simp [closeSite, hya, hxy.2.2]
            exact Or.inl ⟨hux.1, hux.2.tail ⟨hxy.1, hx', hy'⟩⟩
        · exact Or.inr hex
    rcases hrec v h.2 with hok | hex
    · exact absurd hok hnot
    · exact hex

theorem split_at_cut_right {n m : ℕ} {ω : DVert n m → Bool} {a u v : DVert n m}
    (h : openConn ω u v) (hnot : ¬ openConn (closeSite ω a) u v) :
    v = a ∨ ∃ b, dAdj a b ∧ openConn (closeSite ω a) b v := by
  have h1 := split_at_cut_left (openConn_symm h) (fun hc ↦ hnot (openConn_symm hc))
  rcases h1 with rfl | ⟨b, hadj, hc⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨b, hadj, openConn_symm hc⟩

/-- If an open walk of length `k` from `u` to `v ≠ c` cannot avoid `c`, then a strictly
shorter prefix of length `j < k` reaches `c`. -/
theorem prefix_hits_cut {n m : ℕ} {ω : DVert n m → Bool} {c u : DVert n m} :
    ∀ {k : ℕ} {v : DVert n m}, openConnN ω k u v → v ≠ c →
      ¬ openConn (closeSite ω c) u v → ∃ j < k, openConnN ω j u c := by
  intro k
  induction k with
  | zero =>
    intro v h0 hvc hnot
    obtain ⟨rfl, hu⟩ := h0
    exact absurd (openConn_refl (by simp [closeSite, hvc, hu])) hnot
  | succ k ih =>
    intro v hstep hvc hnot
    obtain ⟨w, hw, hst⟩ := hstep
    by_cases hwc : w = c
    · subst hwc; exact ⟨k, Nat.lt_succ_self k, hw⟩
    · by_cases hconn : openConn (closeSite ω c) u w
      · exfalso
        have hv' : closeSite ω c v = true := by simp [closeSite, hvc, hst.2.2]
        exact hnot ⟨hconn.1, hconn.2.tail ⟨hst.1, openConn_end_open hconn, hv'⟩⟩
      · obtain ⟨j, hj, hjc⟩ := ih hw hwc hconn
        exact ⟨j, Nat.lt_succ_of_lt hj, hjc⟩

/-- Open pivotal predicate on `DVert n m`. -/
def isPiv {n m : ℕ} (ω : DVert n m → Bool) (v : DVert n m) : Prop :=
  hasLR ω ∧ ω v = true ∧ ¬ hasLR (closeSite ω v)

/-! ### Local neighbor partition `(L, R, D, C)` at an `A`-site -/

noncomputable def Lset {n m : ℕ} (ω : DVert n m → Bool) (a : DVert n m) : Finset (DVert n m) :=
  (dNbrs a).filter (fun b ↦ connS (closeSite ω a) b)

noncomputable def Rset {n m : ℕ} (ω : DVert n m → Bool) (a : DVert n m) : Finset (DVert n m) :=
  (dNbrs a).filter (fun b ↦ connT (closeSite ω a) b)

noncomputable def Dset {n m : ℕ} (ω : DVert n m → Bool) (a : DVert n m) : Finset (DVert n m) :=
  (dNbrs a).filter (fun b ↦ ω b = true ∧ ¬ connS (closeSite ω a) b ∧ ¬ connT (closeSite ω a) b)

noncomputable def Cset {n m : ℕ} (ω : DVert n m → Bool) (a : DVert n m) : Finset (DVert n m) :=
  (dNbrs a).filter (fun b ↦ ω b = false)

theorem mem_Lset {n m : ℕ} {ω : DVert n m → Bool} {a b : DVert n m} :
    b ∈ Lset ω a ↔ dAdj a b ∧ connS (closeSite ω a) b := by
  simp [Lset, mem_dNbrs]

theorem mem_Rset {n m : ℕ} {ω : DVert n m → Bool} {a b : DVert n m} :
    b ∈ Rset ω a ↔ dAdj a b ∧ connT (closeSite ω a) b := by
  simp [Rset, mem_dNbrs]

theorem mem_Dset {n m : ℕ} {ω : DVert n m → Bool} {a b : DVert n m} :
    b ∈ Dset ω a ↔ dAdj a b ∧ ω b = true ∧ ¬ connS (closeSite ω a) b ∧ ¬ connT (closeSite ω a) b := by
  simp [Dset, mem_dNbrs]

theorem mem_Cset {n m : ℕ} {ω : DVert n m → Bool} {a b : DVert n m} :
    b ∈ Cset ω a ↔ dAdj a b ∧ ω b = false := by
  simp [Cset, mem_dNbrs]

theorem Lset_open {n m : ℕ} {ω : DVert n m → Bool} {a b : DVert n m} (hb : b ∈ Lset ω a) :
    ω b = true := by
  obtain ⟨_, _, _, hc⟩ := mem_Lset.mp hb
  exact closeSite_le ω a b (openConn_end_open hc)

theorem Rset_open {n m : ℕ} {ω : DVert n m → Bool} {a b : DVert n m} (hb : b ∈ Rset ω a) :
    ω b = true := by
  obtain ⟨_, _, _, hc⟩ := mem_Rset.mp hb
  exact closeSite_le ω a b hc.1

theorem Lset_disjoint_Rset {n m : ℕ} {ω : DVert n m → Bool} {a : DVert n m}
    (hpiv : isPiv ω a) : Disjoint (Lset ω a) (Rset ω a) := by
  rw [Finset.disjoint_left]
  intro b hL hR
  obtain ⟨_, s, hs, hsb⟩ := mem_Lset.mp hL
  obtain ⟨_, t, ht, hbt⟩ := mem_Rset.mp hR
  exact hpiv.2.2 ⟨s, t, hs, ht, openConn_trans hsb hbt⟩

theorem Lset_nonempty {n m : ℕ} (hm : 2 ≤ m) {ω : DVert n m → Bool} {a : DVert n m}
    (ha : isA a = true) (hpiv : isPiv ω a) : (Lset ω a).Nonempty := by
  obtain ⟨s, t, hs, ht, hst⟩ := hpiv.1
  have hnot : ¬ openConn (closeSite ω a) s t := fun hc ↦ hpiv.2.2 ⟨s, t, hs, ht, hc⟩
  rcases split_at_cut_left hst hnot with rfl | ⟨b, hadj, hsb⟩
  · have := (isA_interior hm ha).1; omega
  · exact ⟨b, mem_Lset.mpr ⟨hadj, s, hs, hsb⟩⟩

theorem Rset_nonempty {n m : ℕ} (hm : 2 ≤ m) {ω : DVert n m → Bool} {a : DVert n m}
    (ha : isA a = true) (hpiv : isPiv ω a) : (Rset ω a).Nonempty := by
  obtain ⟨s, t, hs, ht, hst⟩ := hpiv.1
  have hnot : ¬ openConn (closeSite ω a) s t := fun hc ↦ hpiv.2.2 ⟨s, t, hs, ht, hc⟩
  rcases split_at_cut_right hst hnot with rfl | ⟨b, hadj, hbt⟩
  · have := (isA_interior hm ha).2; omega
  · exact ⟨b, mem_Rset.mpr ⟨hadj, t, ht, hbt⟩⟩

theorem card_partition {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) {ω : DVert n m → Bool}
    {a : DVert n m} (ha : isA a = true) (hpiv : isPiv ω a) :
    (Lset ω a).card + (Rset ω a).card + (Dset ω a).card + (Cset ω a).card = 4 := by
  have hLR : Disjoint (Lset ω a) (Rset ω a) := Lset_disjoint_Rset hpiv
  have hLRD : Disjoint (Lset ω a ∪ Rset ω a) (Dset ω a) := by
    rw [Finset.disjoint_left]
    intro b hb hD
    have hD' := mem_Dset.mp hD
    rcases Finset.mem_union.mp hb with hL | hR
    · exact hD'.2.2.1 (mem_Lset.mp hL).2
    · exact hD'.2.2.2 (mem_Rset.mp hR).2
  have hLRDC : Disjoint (Lset ω a ∪ Rset ω a ∪ Dset ω a) (Cset ω a) := by
    rw [Finset.disjoint_left]
    intro b hb hC
    have hCf := (mem_Cset.mp hC).2
    rcases Finset.mem_union.mp hb with hLR' | hD
    · rcases Finset.mem_union.mp hLR' with hL | hR
      · rw [Lset_open hL] at hCf; cases hCf
      · rw [Rset_open hR] at hCf; cases hCf
    · rw [(mem_Dset.mp hD).2.1] at hCf; cases hCf
  have hunion : Lset ω a ∪ Rset ω a ∪ Dset ω a ∪ Cset ω a = dNbrs a := by
    ext b
    simp only [Finset.mem_union, mem_Lset, mem_Rset, mem_Dset, mem_Cset, mem_dNbrs]
    constructor
    · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h
      cases hω : ω b
      · exact Or.inr ⟨h, rfl⟩
      · by_cases hS : connS (closeSite ω a) b
        · exact Or.inl (Or.inl (Or.inl ⟨h, hS⟩))
        · by_cases hT : connT (closeSite ω a) b
          · exact Or.inl (Or.inl (Or.inr ⟨h, hT⟩))
          · exact Or.inl (Or.inr ⟨h, rfl, hS, hT⟩)
  rw [← dNbrs_of_isA hn hm ha, ← hunion,
      Finset.card_union_of_disjoint hLRDC,
      Finset.card_union_of_disjoint hLRD,
      Finset.card_union_of_disjoint hLR]

/-! ### `AA_R`, `AA_L`, and `AB` without needing a global linear order -/

/-- `a ∈ P ∩ A` with at least one pivotal neighbor in `R(ω, a)`. -/
def isAB {n m : ℕ} (ω : DVert n m → Bool) (a : DVert n m) : Prop :=
  isA a = true ∧ isPiv ω a ∧ ∃ b ∈ Rset ω a, isPiv ω b

/-- `a ∈ P ∩ A` with NO pivotal neighbor in `R(ω, a)`. -/
def isAAR {n m : ℕ} (ω : DVert n m → Bool) (a : DVert n m) : Prop :=
  isA a = true ∧ isPiv ω a ∧ ∀ b ∈ Rset ω a, ¬ isPiv ω b

/-- `a ∈ P ∩ A` with NO pivotal neighbor in `L(ω, a)`. -/
def isAAL {n m : ℕ} (ω : DVert n m → Bool) (a : DVert n m) : Prop :=
  isA a = true ∧ isPiv ω a ∧ ∀ b ∈ Lset ω a, ¬ isPiv ω b

theorem piv_of_Rset_singleton {n m : ℕ} (hm : 2 ≤ m) {ω : DVert n m → Bool}
    {a b : DVert n m} (ha : isA a = true) (hpiv : isPiv ω a) (hR : Rset ω a = {b}) :
    isPiv ω b := by
  have hbR : b ∈ Rset ω a := by rw [hR]; simp
  refine ⟨hpiv.1, Rset_open hbR, ?_⟩
  rintro ⟨s, t, hs, ht, hst⟩
  have hnot_a : ¬ openConn (closeSite ω a) s t := fun hc ↦ hpiv.2.2 ⟨s, t, hs, ht, hc⟩
  have hnot_ab : ¬ openConn (closeSite (closeSite ω b) a) s t := by
    intro hc
    exact hnot_a (openConn_mono (fun x hx ↦ by
      by_cases hxa : x = a
      · subst hxa; simp [closeSite] at hx
      · simp only [closeSite, Function.update_of_ne hxa] at hx ⊢
        exact closeSite_le ω b x hx) hc)
  rcases split_at_cut_right hst hnot_ab with rfl | ⟨c, hadj, hct⟩
  · have := (isA_interior hm ha).2; omega
  · have hcR : c ∈ Rset ω a := by
      refine mem_Rset.mpr ⟨hadj, t, ht, openConn_mono (fun x hx ↦ ?_) hct⟩
      by_cases hxa : x = a
      · subst hxa; simp [closeSite] at hx
      · simp only [closeSite, Function.update_of_ne hxa] at hx ⊢
        exact closeSite_le ω b x hx
    rw [hR, Finset.mem_singleton] at hcR
    subst hcR
    have hc_open := hct.1
    have hca : c ≠ a := fun h ↦ dAdj_irrefl a (h ▸ hadj)
    simp [closeSite, hca] at hc_open

theorem isAB_of_Rset_card_one {n m : ℕ} (hm : 2 ≤ m) {ω : DVert n m → Bool}
    {a : DVert n m} (ha : isA a = true) (hpiv : isPiv ω a) (hcard : (Rset ω a).card = 1) :
    isAB ω a := by
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard
  exact ⟨ha, hpiv, b, by rw [hb]; simp, piv_of_Rset_singleton hm ha hpiv hb⟩

theorem card_Rset_ge_two_of_isAAR {n m : ℕ} (hm : 2 ≤ m) {ω : DVert n m → Bool}
    {a : DVert n m} (h : isAAR ω a) : 2 ≤ (Rset ω a).card := by
  have hpos : 1 ≤ (Rset ω a).card := Finset.one_le_card.mpr (Rset_nonempty hm h.1 h.2.1)
  by_contra hlt
  have h1 : (Rset ω a).card = 1 := by omega
  obtain ⟨_, _, b, hbR, hbpiv⟩ := isAB_of_Rset_card_one hm h.1 h.2.1 h1
  exact h.2.2 b hbR hbpiv

theorem connS_closeSite_of_Rset {n m : ℕ} (hm : 2 ≤ m) {ω : DVert n m → Bool}
    {a b : DVert n m} (ha : isA a = true) (hpiv : isPiv ω a) (hbR : b ∈ Rset ω a) :
    connS (closeSite ω b) a := by
  obtain ⟨l, hl⟩ := Lset_nonempty hm ha hpiv
  obtain ⟨hal, s, hs, hsl⟩ := mem_Lset.mp hl
  have hba : b ≠ a := fun h ↦ dAdj_irrefl a (h ▸ (mem_Rset.mp hbR).1)
  have hsl_no_b : openConn (closeSite (closeSite ω a) b) s l := by
    by_contra hnot
    rcases split_at_cut_left hsl hnot with rfl | ⟨c, hbc, hsc⟩
    · have hbL : s ∈ Lset ω a := mem_Lset.mpr ⟨(mem_Rset.mp hbR).1, s, hs, openConn_refl hsl.1⟩
      exact Finset.disjoint_left.mp (Lset_disjoint_Rset hpiv) hbL hbR
    · have hsb : openConn (closeSite ω a) s b := by
        have h1 := openConn_mono (closeSite_le (closeSite ω a) b) hsc
        have hb_open : closeSite ω a b = true := by simp [closeSite, hba, Rset_open hbR]
        exact ⟨h1.1, h1.2.tail ⟨dAdj_symm hbc, openConn_end_open h1, hb_open⟩⟩
      have hbL : b ∈ Lset ω a := mem_Lset.mpr ⟨(mem_Rset.mp hbR).1, s, hs, hsb⟩
      exact Finset.disjoint_left.mp (Lset_disjoint_Rset hpiv) hbL hbR
  have hsl_b : openConn (closeSite ω b) s l :=
    openConn_mono (fun x hx ↦ by
      by_cases hxb : x = b
      · subst hxb; simp [closeSite] at hx
      · simp only [closeSite, Function.update_of_ne hxb] at hx ⊢
        exact closeSite_le ω a x hx) hsl_no_b
  have ha_open : closeSite ω b a = true := by simp [closeSite, hba.symm, hpiv.2.1]
  exact ⟨s, hs, hsl_b.1, hsl_b.2.tail ⟨dAdj_symm hal, openConn_end_open hsl_b, ha_open⟩⟩

/-- Key injection: two distinct `A`-pivotals cannot share the same neighbor `b ∈ R(ω, a₁) ∩ R(ω, a₂)`. -/
theorem AB_unique_parent {n m : ℕ} (hm : 2 ≤ m) {ω : DVert n m → Bool}
    {a₁ a₂ b : DVert n m} (ha₁ : isA a₁ = true) (hp₁ : isPiv ω a₁) (hb₁ : b ∈ Rset ω a₁)
    (hp₂ : isPiv ω a₂) (hb₂ : b ∈ Rset ω a₂) :
    a₁ = a₂ := by
  by_contra hne
  have hnot_a₂ : ¬ connS (closeSite ω a₁) a₂ := by
    rintro ⟨s, hs, hsa₂⟩
    obtain ⟨_, t, ht, hbt⟩ := mem_Rset.mp hb₁
    have hba₂ : dAdj a₂ b := (mem_Rset.mp hb₂).1
    have hst : openConn (closeSite ω a₁) s t :=
      openConn_trans ⟨hsa₂.1, hsa₂.2.tail ⟨hba₂, openConn_end_open hsa₂, hbt.1⟩⟩ hbt
    exact hp₁.2.2 ⟨s, t, hs, ht, hst⟩
  have hnot_a₁ : ¬ connS (closeSite ω a₂) a₁ := by
    rintro ⟨s, hs, hsa₁⟩
    obtain ⟨_, t, ht, hbt⟩ := mem_Rset.mp hb₂
    have hba₁ : dAdj a₁ b := (mem_Rset.mp hb₁).1
    have hst : openConn (closeSite ω a₂) s t :=
      openConn_trans ⟨hsa₁.1, hsa₁.2.tail ⟨hba₁, openConn_end_open hsa₁, hbt.1⟩⟩ hbt
    exact hp₂.2.2 ⟨s, t, hs, ht, hst⟩
  have himp : ∀ k : ℕ, ∀ s v, s.1.val = 0 → openConnN ω k s v → (v = a₁ ∨ v = a₂) → False := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro s v hs hpow hv
      rcases hv with rfl | rfl
      · obtain ⟨j, hj, hja₂⟩ := prefix_hits_cut hpow hne (fun hc ↦ hnot_a₁ ⟨s, hs, hc⟩)
        exact ih j hj s a₂ hs hja₂ (Or.inr rfl)
      · obtain ⟨j, hj, hja₁⟩ := prefix_hits_cut hpow (Ne.symm hne) (fun hc ↦ hnot_a₂ ⟨s, hs, hc⟩)
        exact ih j hj s a₁ hs hja₁ (Or.inl rfl)
  obtain ⟨s, hs, hconn⟩ := connS_closeSite_of_Rset hm ha₁ hp₁ hb₁
  obtain ⟨k, hk⟩ := openConn_iff_exists_N.mp (openConn_mono (closeSite_le ω b) hconn)
  exact himp k s a₁ hs hk (Or.inl rfl)

/-! ### Reflection transport for `openConn`, `hasLR`, `isPiv`, `Lset`, `Rset`, `Dset`, `Cset` -/

theorem openConn_comp_dRefl {n m : ℕ} {ω : DVert n m → Bool} {u v : DVert n m} :
    openConn (ω ∘ dRefl) (dRefl u) (dRefl v) ↔ openConn ω u v := by
  have hfwd : ∀ (ω' : DVert n m → Bool) (x y : DVert n m),
      openConn ω' x y → openConn (ω' ∘ dRefl) (dRefl x) (dRefl y) := by
    intro ω' x y ⟨hx, hp⟩
    refine ⟨by simpa [dRefl_involutive] using hx, ?_⟩
    induction hp with
    | refl => exact .refl
    | tail _ hstep ih =>
      exact ih.tail ⟨dRefl_adj.mpr hstep.1, by simpa [dRefl_involutive] using hstep.2.1,
        by simpa [dRefl_involutive] using hstep.2.2⟩
  constructor
  · intro h
    have h' := hfwd (ω ∘ dRefl) (dRefl u) (dRefl v) h
    have hcomp : (ω ∘ dRefl) ∘ dRefl = ω := by funext x; simp [dRefl_involutive]
    simpa [hcomp, dRefl_involutive] using h'
  · exact hfwd ω u v

theorem hasLR_comp_dRefl {n m : ℕ} {ω : DVert n m → Bool} :
    hasLR (ω ∘ dRefl) ↔ hasLR ω := by
  constructor
  · rintro ⟨s, t, hs, ht, hst⟩
    refine ⟨dRefl t, dRefl s, (dRefl_left_iff t).mpr ht, (dRefl_right_iff s).mpr hs, ?_⟩
    exact openConn_symm (openConn_comp_dRefl.mp (by simpa [dRefl_involutive] using hst))
  · rintro ⟨s, t, hs, ht, hst⟩
    refine ⟨dRefl t, dRefl s, (dRefl_left_iff t).mpr ht, (dRefl_right_iff s).mpr hs, ?_⟩
    exact openConn_symm (openConn_comp_dRefl.mpr hst)

theorem closeSite_comp_dRefl {n m : ℕ} (ω : DVert n m → Bool) (v : DVert n m) :
    closeSite (ω ∘ dRefl) (dRefl v) = closeSite ω v ∘ dRefl := by
  funext x
  by_cases h : x = dRefl v
  · subst h; simp [closeSite, dRefl_involutive]
  · have h' : dRefl x ≠ v := fun heq ↦ h (by rw [← heq, dRefl_involutive])
    simp [closeSite, h, h']

theorem isPiv_comp_dRefl {n m : ℕ} {ω : DVert n m → Bool} {v : DVert n m} :
    isPiv (ω ∘ dRefl) (dRefl v) ↔ isPiv ω v := by
  simp only [isPiv, hasLR_comp_dRefl, Function.comp_apply, dRefl_involutive, closeSite_comp_dRefl]

theorem Lset_comp_dRefl {n m : ℕ} (ω : DVert n m → Bool) (a : DVert n m) :
    Lset (ω ∘ dRefl) (dRefl a) = (Rset ω a).image dRefl := by
  ext b
  simp only [mem_Lset, Finset.mem_image, mem_Rset]
  constructor
  · rintro ⟨hadj, s, hs, hsb⟩
    refine ⟨dRefl b, ⟨?_, dRefl s, (dRefl_right_iff s).mpr hs, ?_⟩, dRefl_involutive b⟩
    · exact dRefl_adj.mp (by simpa [dRefl_involutive] using hadj)
    · rw [closeSite_comp_dRefl] at hsb
      have h' : openConn (closeSite ω a) (dRefl s) (dRefl b) :=
        openConn_comp_dRefl.mp (by simpa [dRefl_involutive] using hsb)
      exact openConn_symm h'
  · rintro ⟨b', ⟨hadj, t, ht, hbt⟩, rfl⟩
    refine ⟨dRefl_adj.mpr hadj, dRefl t, (dRefl_left_iff t).mpr ht, ?_⟩
    rw [closeSite_comp_dRefl]
    exact openConn_comp_dRefl.mpr (openConn_symm hbt)

theorem Rset_comp_dRefl {n m : ℕ} (ω : DVert n m → Bool) (a : DVert n m) :
    Rset (ω ∘ dRefl) (dRefl a) = (Lset ω a).image dRefl := by
  have h := Lset_comp_dRefl (ω ∘ dRefl) (dRefl a)
  have hcomp : (ω ∘ dRefl) ∘ dRefl = ω := by funext x; simp [dRefl_involutive]
  rw [hcomp, dRefl_involutive] at h
  ext b
  constructor
  · intro hb
    refine Finset.mem_image.mpr ⟨dRefl b, ?_, dRefl_involutive b⟩
    rw [h]
    exact Finset.mem_image_of_mem dRefl hb
  · intro hb
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
    rw [h] at hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx
    simpa [← hyx, dRefl_involutive] using hy

theorem Dset_comp_dRefl {n m : ℕ} (ω : DVert n m → Bool) (a : DVert n m) :
    Dset (ω ∘ dRefl) (dRefl a) = (Dset ω a).image dRefl := by
  ext b
  simp only [mem_Dset, Finset.mem_image]
  constructor
  · rintro ⟨hadj, hopen, hnotS, hnotT⟩
    refine ⟨dRefl b, ⟨dRefl_adj.mp (by simpa [dRefl_involutive] using hadj),
      by simpa using hopen, ?_, ?_⟩, dRefl_involutive b⟩
    · intro hS
      apply hnotT
      obtain ⟨s, hs, hsb⟩ := hS
      refine ⟨dRefl s, (dRefl_right_iff s).mpr hs, ?_⟩
      rw [closeSite_comp_dRefl]
      simpa [dRefl_involutive] using openConn_comp_dRefl.mpr (openConn_symm hsb)
    · intro hT
      apply hnotS
      obtain ⟨t, ht, hbt⟩ := hT
      refine ⟨dRefl t, (dRefl_left_iff t).mpr ht, ?_⟩
      rw [closeSite_comp_dRefl]
      simpa [dRefl_involutive] using openConn_comp_dRefl.mpr (openConn_symm hbt)
  · rintro ⟨b', ⟨hadj, hopen, hnotS, hnotT⟩, rfl⟩
    refine ⟨dRefl_adj.mpr hadj, by simpa [dRefl_involutive] using hopen, ?_, ?_⟩
    · intro hS
      apply hnotT
      obtain ⟨s, hs, hsb⟩ := hS
      rw [closeSite_comp_dRefl] at hsb
      exact ⟨dRefl s, (dRefl_right_iff s).mpr hs,
        openConn_symm (openConn_comp_dRefl.mp (by simpa [dRefl_involutive] using hsb))⟩
    · intro hT
      apply hnotS
      obtain ⟨t, ht, hbt⟩ := hT
      rw [closeSite_comp_dRefl] at hbt
      exact ⟨dRefl t, (dRefl_left_iff t).mpr ht,
        openConn_symm (openConn_comp_dRefl.mp (by simpa [dRefl_involutive] using hbt))⟩

theorem card_Lset_comp_dRefl {n m : ℕ} (ω : DVert n m → Bool) (a : DVert n m) :
    (Lset (ω ∘ dRefl) (dRefl a)).card = (Rset ω a).card := by
  rw [Lset_comp_dRefl, Finset.card_image_of_injective _ dRefl_bijective.injective]

theorem card_Rset_comp_dRefl {n m : ℕ} (ω : DVert n m → Bool) (a : DVert n m) :
    (Rset (ω ∘ dRefl) (dRefl a)).card = (Lset ω a).card := by
  rw [Rset_comp_dRefl, Finset.card_image_of_injective _ dRefl_bijective.injective]

theorem card_Dset_comp_dRefl {n m : ℕ} (ω : DVert n m → Bool) (a : DVert n m) :
    (Dset (ω ∘ dRefl) (dRefl a)).card = (Dset ω a).card := by
  rw [Dset_comp_dRefl, Finset.card_image_of_injective _ dRefl_bijective.injective]

theorem isAAR_comp_dRefl {n m : ℕ} {ω : DVert n m → Bool} {a : DVert n m} :
    isAAR (ω ∘ dRefl) (dRefl a) ↔ isAAL ω a := by
  simp only [isAAR, isAAL, dRefl_isA, isPiv_comp_dRefl, Rset_comp_dRefl, Finset.mem_image]
  constructor
  · rintro ⟨ha, hp, hall⟩
    exact ⟨ha, hp, fun b hb hbp ↦ hall (dRefl b) ⟨b, hb, rfl⟩ (isPiv_comp_dRefl.mpr hbp)⟩
  · rintro ⟨ha, hp, hall⟩
    refine ⟨ha, hp, fun b' ⟨b, hb, hbe⟩ hbp ↦ ?_⟩
    subst hbe
    exact hall b hb (isPiv_comp_dRefl.mp hbp)

/-! ### Closing a non-pivotal neighbor `b ∈ R(ω, a)` or `b ∈ L(ω, a)` -/

theorem close_R_spec {n m : ℕ} (hm : 2 ≤ m) {ω : DVert n m → Bool} {a b : DVert n m}
    (hAAR : isAAR ω a) (hbR : b ∈ Rset ω a) :
    let ω' := closeSite ω b
    isPiv ω' a ∧
    Lset ω' a = Lset ω a ∧
    Rset ω' a ⊆ (Rset ω a).erase b ∧
    (Rset ω' a).Nonempty ∧
    (Dset ω' a).card + (Rset ω' a).card = (Dset ω a).card + (Rset ω a).card - 1 := by
  intro ω'
  have hpiv : isPiv ω a := hAAR.2.1
  have hba : b ≠ a := fun h ↦ dAdj_irrefl a (h ▸ (mem_Rset.mp hbR).1)
  have hLR' : hasLR ω' := by
    by_contra hnot
    exact hAAR.2.2 b hbR ⟨hpiv.1, Rset_open hbR, hnot⟩
  have hpiv' : isPiv ω' a := by
    refine ⟨hLR', by simp [ω', closeSite, hba.symm, hpiv.2.1], ?_⟩
    intro hc
    exact hpiv.2.2 (hasLR_mono (fun x hx ↦ by
      by_cases hxa : x = a
      · subst hxa; simp [closeSite] at hx
      · simp only [closeSite, Function.update_of_ne hxa] at hx ⊢
        exact closeSite_le ω b x hx) hc)
  have hL_eq : Lset ω' a = Lset ω a := by
    ext l
    simp only [mem_Lset]
    constructor
    · rintro ⟨hadj, s, hs, hsl⟩
      refine ⟨hadj, s, hs, openConn_mono (fun x hx ↦ ?_) hsl⟩
      by_cases hxa : x = a
      · subst hxa; simp [closeSite] at hx
      · simp only [closeSite, Function.update_of_ne hxa] at hx ⊢
        exact closeSite_le ω b x hx
    · rintro ⟨hadj, s, hs, hsl⟩
      refine ⟨hadj, s, hs, ?_⟩
      -- `hsl` in `closeSite ω a` cannot visit `b`, otherwise `b ∈ Lset ω a` contradicting `L ∩ R = ∅`.
      rw [show closeSite ω' a = closeSite (closeSite ω a) b from closeSite_comm ω b a]
      by_contra hnot
      rcases split_at_cut_left hsl hnot with rfl | ⟨c, hbc, hsc⟩
      · have hbL : s ∈ Lset ω a := mem_Lset.mpr ⟨(mem_Rset.mp hbR).1, s, hs, openConn_refl hsl.1⟩
        exact Finset.disjoint_left.mp (Lset_disjoint_Rset hpiv) hbL hbR
      · have hsb : openConn (closeSite ω a) s b := by
          have h1 := openConn_mono (closeSite_le (closeSite ω a) b) hsc
          have hb_open : closeSite ω a b = true := by simp [closeSite, hba, Rset_open hbR]
          exact ⟨h1.1, h1.2.tail ⟨dAdj_symm hbc, openConn_end_open h1, hb_open⟩⟩
        have hbL : b ∈ Lset ω a := mem_Lset.mpr ⟨(mem_Rset.mp hbR).1, s, hs, hsb⟩
        exact Finset.disjoint_left.mp (Lset_disjoint_Rset hpiv) hbL hbR
  have hR_sub : Rset ω' a ⊆ (Rset ω a).erase b := by
    intro r hr
    obtain ⟨hadj, t, ht, hrt⟩ := mem_Rset.mp hr
    have hrb : r ≠ b := by
      intro h; subst h
      have := hrt.1
      rw [closeSite_comm] at this
      simp [closeSite] at this
    refine Finset.mem_erase.mpr ⟨hrb, mem_Rset.mpr ⟨hadj, t, ht, openConn_mono (fun x hx ↦ ?_) hrt⟩⟩
    by_cases hxa : x = a
    · subst hxa; simp [closeSite] at hx
    · simp only [closeSite, Function.update_of_ne hxa] at hx ⊢
      exact closeSite_le ω b x hx
  have hR_ne : (Rset ω' a).Nonempty := Rset_nonempty hm hAAR.1 hpiv'
  -- For the cardinality sum: `Cset ω' a = insert b (Cset ω a)` with `b ∉ Cset ω a`.
  have hC_eq : Cset ω' a = insert b (Cset ω a) := by
    ext x
    simp only [mem_Cset, Finset.mem_insert]
    by_cases hxb : x = b
    · subst hxb; simp [ω', closeSite, (mem_Rset.mp hbR).1]
    · simp [ω', closeSite, hxb]
  have hb_notC : b ∉ Cset ω a := by
    intro hC
    have := (mem_Cset.mp hC).2
    rw [Rset_open hbR] at this; cases this
  have hC_card : (Cset ω' a).card = (Cset ω a).card + 1 := by
    rw [hC_eq, Finset.card_insert_of_notMem hb_notC]
  -- Also `card_partition` requires `hn : 2 ≤ n`, or we can prove directly that
  -- `Dset ω' a ∪ Rset ω' a = Dset ω a ∪ (Rset ω a).erase b`!
  have hDR_eq : Dset ω' a ∪ Rset ω' a = Dset ω a ∪ (Rset ω a).erase b := by
    ext x
    simp only [Finset.mem_union, mem_Dset, mem_Rset, Finset.mem_erase]
    constructor
    · rintro (⟨hadj, hxopen, hnotS, hnotT⟩ | ⟨hadj, hT⟩)
      · have hxb : x ≠ b := by intro h; subst h; simp [ω', closeSite] at hxopen
        have hxopen0 : ω x = true := closeSite_le ω b x hxopen
        have hnotS0 : ¬ connS (closeSite ω a) x := fun hS ↦
          hnotS (mem_Lset.mp (hL_eq.symm ▸ mem_Lset.mpr ⟨hadj, hS⟩)).2
        by_cases hT0 : connT (closeSite ω a) x
        · exact Or.inr ⟨hxb, hadj, hT0⟩
        · exact Or.inl ⟨hadj, hxopen0, hnotS0, hT0⟩
      · have hxr := hR_sub (mem_Rset.mpr ⟨hadj, hT⟩)
        exact Or.inr (by simpa [mem_Rset] using Finset.mem_erase.mp hxr)
    · rintro (⟨hadj, hxopen, hnotS, hnotT⟩ | ⟨hxb, hadj, hT0⟩)
      · have hxb : x ≠ b := by
          intro h; subst h; exact hnotT (mem_Rset.mp hbR).2
        have hxopen' : ω' x = true := by simp [ω', closeSite, hxb, hxopen]
        have hnotS' : ¬ connS (closeSite ω' a) x := fun hS ↦
          hnotS (mem_Lset.mp (hL_eq ▸ mem_Lset.mpr ⟨hadj, hS⟩)).2
        have hnotT' : ¬ connT (closeSite ω' a) x := by
          rintro ⟨t, ht, hxt⟩
          exact hnotT ⟨t, ht, openConn_mono (fun y hy ↦ by
            by_cases hya : y = a
            · subst hya; simp [closeSite] at hy
            · simp only [closeSite, Function.update_of_ne hya] at hy ⊢
              exact closeSite_le ω b y hy) hxt⟩
        exact Or.inl ⟨hadj, hxopen', hnotS', hnotT'⟩
      · by_cases hT' : connT (closeSite ω' a) x
        · exact Or.inr ⟨hadj, hT'⟩
        · have hxopen' : ω' x = true := by
            simp [ω', closeSite, hxb, Rset_open (mem_Rset.mpr ⟨hadj, hT0⟩)]
          have hnotS' : ¬ connS (closeSite ω' a) x := by
            intro hS
            have hxL : x ∈ Lset ω a := hL_eq ▸ mem_Lset.mpr ⟨hadj, hS⟩
            exact Finset.disjoint_left.mp (Lset_disjoint_Rset hpiv) hxL (mem_Rset.mpr ⟨hadj, hT0⟩)
          exact Or.inl ⟨hadj, hxopen', hnotS', hT'⟩
  have hdisj' : Disjoint (Dset ω' a) (Rset ω' a) := by
    rw [Finset.disjoint_left]
    intro x hD hR
    exact (mem_Dset.mp hD).2.2.2 (mem_Rset.mp hR).2
  have hdisj0 : Disjoint (Dset ω a) ((Rset ω a).erase b) := by
    rw [Finset.disjoint_left]
    intro x hD hR
    exact (mem_Dset.mp hD).2.2.2 (mem_Rset.mp (Finset.mem_of_mem_erase hR)).2
  have hsum_card : (Dset ω' a).card + (Rset ω' a).card = (Dset ω a).card + (Rset ω a).card - 1 := by
    have h1 := congrArg Finset.card hDR_eq
    rw [Finset.card_union_of_disjoint hdisj', Finset.card_union_of_disjoint hdisj0,
        Finset.card_erase_of_mem hbR] at h1
    have hRpos : 1 ≤ (Rset ω a).card := Finset.one_le_card.mpr ⟨b, hbR⟩
    omega
  exact ⟨hpiv', hL_eq, hR_sub, hR_ne, hsum_card⟩

theorem close_L_spec {n m : ℕ} (hm : 2 ≤ m) {ω : DVert n m → Bool} {a b : DVert n m}
    (hAAL : isAAL ω a) (hbL : b ∈ Lset ω a) :
    let ω' := closeSite ω b
    isPiv ω' a ∧
    Rset ω' a = Rset ω a ∧
    Lset ω' a ⊆ (Lset ω a).erase b ∧
    (Lset ω' a).Nonempty ∧
    (Dset ω' a).card + (Lset ω' a).card = (Dset ω a).card + (Lset ω a).card - 1 := by
  intro ω'
  have hAAR_r : isAAR (ω ∘ dRefl) (dRefl a) := isAAR_comp_dRefl.mpr hAAL
  have hbR_r : dRefl b ∈ Rset (ω ∘ dRefl) (dRefl a) := by
    rw [Rset_comp_dRefl]; exact Finset.mem_image_of_mem dRefl hbL
  have hspec := close_R_spec hm hAAR_r hbR_r
  have hupd : closeSite (ω ∘ dRefl) (dRefl b) = ω' ∘ dRefl := closeSite_comp_dRefl ω b
  rw [hupd] at hspec
  rcases hspec with ⟨hpiv_r, hL_r, hR_sub_r, hR_ne_r, hcard_r⟩
  refine ⟨isPiv_comp_dRefl.mp hpiv_r, ?_, ?_, ?_, ?_⟩
  · -- `Rset ω' a = Rset ω a`
    rw [Lset_comp_dRefl, Lset_comp_dRefl] at hL_r
    exact Finset.image_injective dRefl_bijective.injective hL_r
  · -- `Lset ω' a ⊆ (Lset ω a).erase b`
    rw [Rset_comp_dRefl, Rset_comp_dRefl] at hR_sub_r
    intro x hx
    have hx' := hR_sub_r (Finset.mem_image_of_mem dRefl hx)
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx'
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hmem
    have hxy : y = x := dRefl_bijective.injective hyx
    subst hxy
    exact Finset.mem_erase.mpr ⟨fun h ↦ hne (congrArg dRefl h), hy⟩
  · -- `(Lset ω' a).Nonempty`
    rw [Rset_comp_dRefl] at hR_ne_r
    exact Finset.image_nonempty.mp hR_ne_r
  · -- cardinality sum
    rw [card_Dset_comp_dRefl, card_Rset_comp_dRefl, card_Dset_comp_dRefl, card_Rset_comp_dRefl] at hcard_r
    exact hcard_r

end SquareSite.Upper.Checkerboard
