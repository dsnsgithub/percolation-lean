module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # 2-parameter Bernoulli product expectations and Russo's formula

For finite index sets `V` (sites) and `Q` (unit-square diagonal switches), `switchMean V Q p s f`
is the expectation of `f a b` when sites in `V` are open i.i.d. `Bernoulli(p)` and switches in `Q`
are open i.i.d. `Bernoulli(s)`.

We prove:
1. Exact coordinatewise partial derivatives `dSite` and `dSwitch` (polynomial in `p, s`, valid at
   `s = 0` and `s = 1` with no division by zero).
2. The chain-rule derivative of `t ↦ switchMean V Q (p t) (s t) f`.
3. Fubini / conditioning factorization on any sub-tile `T ⊆ V`, `QT ⊆ Q`.
-/

@[expose] public section

namespace SquareSite.Upper.DiffSub

open Finset

section SingleParam

variable {α : Type*} [DecidableEq α]

/-- Finite Bernoulli product expectation over `d : Finset α`. -/
def prodMean (d : Finset α) (p : ℝ) (f : Finset α → ℝ) : ℝ :=
  ∑ a ∈ d.powerset, (p ^ a.card * (1 - p) ^ (d \ a).card) * f a

theorem prodMean_congr {d : Finset α} {p : ℝ} {f g : Finset α → ℝ}
    (h : ∀ a ⊆ d, f a = g a) : prodMean d p f = prodMean d p g :=
  Finset.sum_congr rfl fun a ha ↦ congrArg (_ * ·) (h a (Finset.mem_powerset.mp ha))

@[simp] theorem prodMean_empty (p : ℝ) (f : Finset α → ℝ) : prodMean (∅ : Finset α) p f = f ∅ := by
  simp [prodMean]

theorem prodMean_add (d : Finset α) (p : ℝ) (f g : Finset α → ℝ) :
    prodMean d p (fun a ↦ f a + g a) = prodMean d p f + prodMean d p g := by
  simp [prodMean, mul_add, Finset.sum_add_distrib]

theorem prodMean_sub (d : Finset α) (p : ℝ) (f g : Finset α → ℝ) :
    prodMean d p (fun a ↦ f a - g a) = prodMean d p f - prodMean d p g := by
  simp [prodMean, mul_sub, Finset.sum_sub_distrib]

theorem prodMean_const_mul (d : Finset α) (p c : ℝ) (f : Finset α → ℝ) :
    prodMean d p (fun a ↦ c * f a) = c * prodMean d p f := by
  simp only [prodMean, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem prodMean_sum {ι : Type*} (I : Finset ι) (d : Finset α) (p : ℝ) (f : ι → Finset α → ℝ) :
    prodMean d p (fun a ↦ ∑ i ∈ I, f i a) = ∑ i ∈ I, prodMean d p (f i) := by
  simp only [prodMean, Finset.mul_sum]
  exact Finset.sum_comm

theorem prodMean_mono {d : Finset α} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {f g : Finset α → ℝ} (h : ∀ a ⊆ d, f a ≤ g a) : prodMean d p f ≤ prodMean d p g :=
  Finset.sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left (h a (Finset.mem_powerset.mp ha))
    (mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _))

theorem prodMean_insert {d : Finset α} {z : α} (hz : z ∉ d) (p : ℝ) (f : Finset α → ℝ) :
    prodMean (insert z d) p f =
      (1 - p) * prodMean d p f + p * prodMean d p (fun a ↦ f (insert z a)) := by
  unfold prodMean
  rw [Finset.sum_powerset_insert hz, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro a ha
    have hza : z ∉ a := fun h ↦ hz (Finset.mem_powerset.mp ha h)
    have hzd : z ∉ d \ a := fun h ↦ hz (Finset.mem_sdiff.mp h).1
    rw [Finset.insert_sdiff_of_notMem _ hza, Finset.card_insert_of_notMem hzd, pow_succ]
    ring
  · apply Finset.sum_congr rfl
    intro a ha
    have hza : z ∉ a := fun h ↦ hz (Finset.mem_powerset.mp ha h)
    have hd : insert z d \ insert z a = d \ a := by
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hx, hnx⟩
        · exact absurd (Or.inl rfl) hnx
        · exact ⟨hx, fun h ↦ hnx (Or.inr h)⟩
      · rintro ⟨hx, hnx⟩
        exact ⟨Or.inr hx, fun h ↦ h.elim (fun hxz ↦ hz (hxz ▸ hx)) hnx⟩
    rw [hd, Finset.card_insert_of_notMem hza, pow_succ]
    ring

@[simp] theorem prodMean_const (d : Finset α) (p c : ℝ) :
    prodMean d p (fun _ ↦ c) = c := by
  induction d using Finset.induction_on with
  | empty => simp
  | insert z d hz ih => rw [prodMean_insert hz, ih]; ring

/-- Fubini factorization: split `d` into disjoint `t` and `d \ t`. -/
theorem prodMean_split {d t : Finset α} (ht : t ⊆ d) (p : ℝ) (f : Finset α → ℝ) :
    prodMean d p f = prodMean (d \ t) p (fun b ↦ prodMean t p (fun a ↦ f (a ∪ b))) := by
  induction t using Finset.induction_on generalizing d f with
  | empty =>
    simp only [Finset.sdiff_empty, prodMean_empty, Finset.empty_union]
  | insert z t hz ih =>
    have hzd : z ∈ d := ht (Finset.mem_insert_self z t)
    have ht_sub : t ⊆ d.erase z := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun hxz ↦ hz (hxz ▸ hx), ht (Finset.mem_insert_of_mem hx)⟩
    have hd_eq : d = insert z (d.erase z) := (Finset.insert_erase hzd).symm
    have hze : z ∉ d.erase z := Finset.notMem_erase z d
    have hsdiff : d \ insert z t = d.erase z \ t := by
      ext x; simp [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
    rw [hsdiff]
    conv_lhs => rw [hd_eq, prodMean_insert hze]
    rw [ih ht_sub f, ih ht_sub (fun a ↦ f (insert z a))]
    rw [← prodMean_const_mul, ← prodMean_const_mul, ← prodMean_add]
    apply prodMean_congr
    intro b _
    rw [prodMean_insert hz]
    congr 1
    apply congrArg (p * ·)
    apply prodMean_congr
    intro a _
    rw [Finset.insert_union]

/-- Exact coordinatewise partial derivative of `prodMean d p f` at coordinate `z ∈ d`
(equals `E[f(a ∪ {z}) - f(a \ {z})]` with `z` erased). -/
def coordDeriv (d : Finset α) (z : α) (p : ℝ) (f : Finset α → ℝ) : ℝ :=
  prodMean (d.erase z) p (fun a ↦ f (insert z a) - f a)

theorem hasDerivAt_prodMean (d : Finset α) (f : Finset α → ℝ) (p : ℝ) :
    HasDerivAt (fun t ↦ prodMean d t f) (∑ w ∈ d, coordDeriv d w p f) p := by
  induction d using Finset.induction_on generalizing f with
  | empty =>
    simpa using (hasDerivAt_const p (f ∅))
  | insert x s hx ih =>
    have hfun : (fun t ↦ prodMean (insert x s) t f) =
        fun t ↦ (1 - t) * prodMean s t f + t * prodMean s t (fun a ↦ f (insert x a)) := by
      ext t; exact prodMean_insert hx t f
    rw [hfun]
    have h1 := ih f
    have h2 := ih (fun a ↦ f (insert x a))
    have hd := (((hasDerivAt_const p (1 : ℝ)).fun_sub (hasDerivAt_id' p)).fun_mul h1).fun_add
      ((hasDerivAt_id' p).fun_mul h2)
    have hval : ((0 - 1) * prodMean s p f + (1 - p) * ∑ w ∈ s, coordDeriv s w p f +
        (1 * prodMean s p (fun a ↦ f (insert x a)) +
          p * ∑ w ∈ s, coordDeriv s w p (fun a ↦ f (insert x a)))) =
        ∑ w ∈ insert x s, coordDeriv (insert x s) w p f := by
      rw [Finset.sum_insert hx]
      have hx_er : (insert x s).erase x = s := Finset.erase_insert hx
      have hterm_x : coordDeriv (insert x s) x p f =
          prodMean s p (fun a ↦ f (insert x a)) - prodMean s p f := by
        unfold coordDeriv; rw [hx_er, prodMean_sub]
      have hsum_s : ∑ w ∈ s, coordDeriv (insert x s) w p f =
          (1 - p) * ∑ w ∈ s, coordDeriv s w p f +
          p * ∑ w ∈ s, coordDeriv s w p (fun a ↦ f (insert x a)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro w hw
        have hwx : w ≠ x := fun h ↦ hx (h ▸ hw)
        have her : (insert x s).erase w = insert x (s.erase w) := by
          ext u; simp only [Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨huw, rfl | hus⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨huw, hus⟩
          · rintro (rfl | ⟨huw, hus⟩)
            · exact ⟨hwx.symm, Or.inl rfl⟩
            · exact ⟨huw, Or.inr hus⟩
        have hx_not : x ∉ s.erase w := fun h ↦ hx (Finset.mem_of_mem_erase h)
        unfold coordDeriv
        rw [her, prodMean_insert hx_not]
        congr 1
        apply congrArg (p * ·)
        apply prodMean_congr
        intro a _
        simp only [Finset.insert_comm w x]
      rw [hterm_x, hsum_s]; ring
    simpa only [hval] using hd

/-- Conditioning of a coordinate derivative onto a sub-tile `t ⊆ d` containing `z`. -/
theorem coordDeriv_split {d t : Finset α} {z : α} (ht : t ⊆ d) (hz : z ∈ t)
    (p : ℝ) (f : Finset α → ℝ) :
    coordDeriv d z p f =
      prodMean (d \ t) p (fun b ↦ coordDeriv t z p (fun a ↦ f (a ∪ b))) := by
  unfold coordDeriv
  have ht' : t.erase z ⊆ d.erase z := Finset.erase_subset_erase z ht
  have hsdiff : d.erase z \ t.erase z = d \ t := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hxz, hxd⟩, hnt⟩
      exact ⟨hxd, fun hxt ↦ hnt ⟨hxz, hxt⟩⟩
    · rintro ⟨hxd, hnt⟩
      exact ⟨⟨fun hxz ↦ hnt (hxz ▸ hz), hxd⟩, fun h ↦ hnt h.2⟩
  rw [prodMean_split ht', hsdiff]
  apply prodMean_congr
  intro b _
  apply prodMean_congr
  intro a _
  simp only [Finset.insert_union]

end SingleParam

section TwoParam

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- 2-parameter Bernoulli product expectation over sites `V` (prob `p`) and switches `Q` (prob `s`). -/
def switchMean (V : Finset α) (Q : Finset β) (p s : ℝ) (f : Finset α → Finset β → ℝ) : ℝ :=
  prodMean V p (fun a ↦ prodMean Q s (fun b ↦ f a b))

theorem switchMean_swap (V : Finset α) (Q : Finset β) (p s : ℝ) (f : Finset α → Finset β → ℝ) :
    switchMean V Q p s f = prodMean Q s (fun b ↦ prodMean V p (fun a ↦ f a b)) := by
  unfold switchMean prodMean
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  apply Finset.sum_congr rfl; intro a _
  ring

/-- Partial derivative with respect to site `v ∈ V`. -/
def dSite (V : Finset α) (Q : Finset β) (v : α) (p s : ℝ) (f : Finset α → Finset β → ℝ) : ℝ :=
  coordDeriv V v p (fun a ↦ prodMean Q s (fun b ↦ f a b))

/-- Partial derivative with respect to switch `q ∈ Q`. -/
def dSwitch (V : Finset α) (Q : Finset β) (q : β) (p s : ℝ) (f : Finset α → Finset β → ℝ) : ℝ :=
  prodMean V p (fun a ↦ coordDeriv Q q s (fun b ↦ f a b))

theorem dSite_split {V T : Finset α} {Q QT : Finset β} {v : α}
    (hT : T ⊆ V) (hQT : QT ⊆ Q) (hv : v ∈ T) (p s : ℝ) (f : Finset α → Finset β → ℝ) :
    dSite V Q v p s f =
      switchMean (V \ T) (Q \ QT) p s (fun aOut bOut ↦
        dSite T QT v p s (fun aIn bIn ↦ f (aIn ∪ aOut) (bIn ∪ bOut))) := by
  unfold dSite switchMean
  rw [coordDeriv_split hT hv]
  apply prodMean_congr; intro aOut _
  unfold coordDeriv
  have h1 : ∀ a ∈ (T.erase v).powerset,
      prodMean Q s (fun b ↦ f (insert v a ∪ aOut) b) - prodMean Q s (fun b ↦ f (a ∪ aOut) b) =
      prodMean (Q \ QT) s (fun bOut ↦
        prodMean QT s (fun bIn ↦ f (insert v a ∪ aOut) (bIn ∪ bOut)) -
        prodMean QT s (fun bIn ↦ f (a ∪ aOut) (bIn ∪ bOut))) := by
    intro a _
    rw [prodMean_split hQT s (fun b ↦ f (insert v a ∪ aOut) b),
        prodMean_split hQT s (fun b ↦ f (a ∪ aOut) b), ← prodMean_sub]
  rw [prodMean_congr (fun a ha ↦ h1 a (Finset.mem_powerset.mpr ha))]
  unfold prodMean
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro bOut _
  apply Finset.sum_congr rfl; intro a _
  ring

theorem dSwitch_split {V T : Finset α} {Q QT : Finset β} {q : β}
    (hT : T ⊆ V) (hQT : QT ⊆ Q) (hq : q ∈ QT) (p s : ℝ) (f : Finset α → Finset β → ℝ) :
    dSwitch V Q q p s f =
      switchMean (V \ T) (Q \ QT) p s (fun aOut bOut ↦
        dSwitch T QT q p s (fun aIn bIn ↦ f (aIn ∪ aOut) (bIn ∪ bOut))) := by
  unfold dSwitch switchMean
  rw [prodMean_split hT]
  apply prodMean_congr; intro aOut _
  have h1 : ∀ aIn ⊆ T,
      coordDeriv Q q s (fun b ↦ f (aIn ∪ aOut) b) =
      prodMean (Q \ QT) s (fun bOut ↦ coordDeriv QT q s (fun bIn ↦ f (aIn ∪ aOut) (bIn ∪ bOut))) := by
    intro aIn _
    exact coordDeriv_split hQT hq s (fun b ↦ f (aIn ∪ aOut) b)
  rw [prodMean_congr h1]
  unfold prodMean
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro bOut _
  apply Finset.sum_congr rfl; intro aIn _
  ring

/-- Chain-rule derivative along a smooth curve `t ↦ (p t, s t)`. -/
theorem hasDerivAt_switchMean (V : Finset α) (Q : Finset β) (f : Finset α → Finset β → ℝ)
    {p s : ℝ → ℝ} {t p' s' : ℝ}
    (hp : HasDerivAt p p' t) (hs : HasDerivAt s s' t) :
    HasDerivAt (fun τ ↦ switchMean V Q (p τ) (s τ) f)
      (p' * (∑ v ∈ V, dSite V Q v (p t) (s t) f) +
       s' * (∑ q ∈ Q, dSwitch V Q q (p t) (s t) f)) t := by
  have hterm : ∀ a ∈ V.powerset,
      HasDerivAt (fun τ ↦ (p τ ^ a.card * (1 - p τ) ^ (V \ a).card) * prodMean Q (s τ) (f a))
        ((p' * ((a.card : ℝ) * p t ^ (a.card - 1) * (1 - p t) ^ (V \ a).card -
          ((V \ a).card : ℝ) * p t ^ a.card * (1 - p t) ^ ((V \ a).card - 1))) *
          prodMean Q (s t) (f a) +
         (p t ^ a.card * (1 - p t) ^ (V \ a).card) *
          (s' * ∑ q ∈ Q, coordDeriv Q q (s t) (f a))) t := by
    intro a _
    have h1 : HasDerivAt (fun τ ↦ p τ ^ a.card) ((a.card : ℝ) * p t ^ (a.card - 1) * p') t :=
      hp.pow a.card
    have h2 : HasDerivAt (fun τ ↦ (1 - p τ) ^ (V \ a).card)
        (((V \ a).card : ℝ) * (1 - p t) ^ ((V \ a).card - 1) * (0 - p')) t :=
      ((hasDerivAt_const t (1 : ℝ)).fun_sub hp).pow (V \ a).card
    have h12 : HasDerivAt (fun τ ↦ p τ ^ a.card * (1 - p τ) ^ (V \ a).card)
        (p' * ((a.card : ℝ) * p t ^ (a.card - 1) * (1 - p t) ^ (V \ a).card -
          ((V \ a).card : ℝ) * p t ^ a.card * (1 - p t) ^ ((V \ a).card - 1))) t := by
      convert h1.fun_mul h2 using 1; ring
    have h3 : HasDerivAt (fun τ ↦ prodMean Q (s τ) (f a))
        ((∑ q ∈ Q, coordDeriv Q q (s t) (f a)) * s') t :=
      (hasDerivAt_prodMean Q (f a) (s t)).comp t hs
    convert h12.fun_mul h3 using 1; ring
  have hsum := HasDerivAt.fun_sum hterm
  have hp_fixed : HasDerivAt (fun x ↦ prodMean V x (fun a ↦ prodMean Q (s t) (f a)))
      (∑ a ∈ V.powerset,
        (((a.card : ℝ) * p t ^ (a.card - 1) * (1 - p t) ^ (V \ a).card -
          ((V \ a).card : ℝ) * p t ^ a.card * (1 - p t) ^ ((V \ a).card - 1))) *
          prodMean Q (s t) (f a)) (p t) := by
    apply HasDerivAt.fun_sum
    intro a _
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ a.card) ((a.card : ℝ) * p t ^ (a.card - 1)) (p t) :=
      hasDerivAt_pow a.card (p t)
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (V \ a).card)
        (((V \ a).card : ℝ) * (1 - p t) ^ ((V \ a).card - 1) * (0 - 1)) (p t) :=
      ((hasDerivAt_const (p t) (1 : ℝ)).fun_sub (hasDerivAt_id' (p t))).pow (V \ a).card
    have h12 := (h1.fun_mul h2).mul_const (prodMean Q (s t) (f a))
    convert h12 using 1; ring
  have hp_russo := hasDerivAt_prodMean V (fun a ↦ prodMean Q (s t) (f a)) (p t)
  have hp_eq := hp_fixed.unique hp_russo
  have hval : (∑ a ∈ V.powerset,
        ((p' * ((a.card : ℝ) * p t ^ (a.card - 1) * (1 - p t) ^ (V \ a).card -
          ((V \ a).card : ℝ) * p t ^ a.card * (1 - p t) ^ ((V \ a).card - 1))) *
          prodMean Q (s t) (f a) +
         (p t ^ a.card * (1 - p t) ^ (V \ a).card) *
          (s' * ∑ q ∈ Q, coordDeriv Q q (s t) (f a)))) =
      p' * (∑ v ∈ V, dSite V Q v (p t) (s t) f) +
      s' * (∑ q ∈ Q, dSwitch V Q q (p t) (s t) f) := by
    rw [Finset.sum_add_distrib]
    congr 1
    · unfold dSite; rw [← hp_eq, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro a _; ring
    · unfold dSwitch prodMean
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro q _
      apply Finset.sum_congr rfl; intro a _
      ring
  rw [hval] at hsum
  exact hsum

/-- Monotonicity along an interval `[0, 1]` from nonpositive derivative. -/
theorem antitone_of_hasDerivAt_nonpos {F : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ d ≤ 0, HasDerivAt F d t) :
    F 1 ≤ F 0 := by
  have hanti : AntitoneOn F (Set.Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t ht ↦ let ⟨_, _, hd⟩ := hderiv t ht; hd.continuousAt.continuousWithinAt)
      (fun t ht ↦ let ⟨_, _, hd⟩ := hderiv t (interior_subset ht); hd.differentiableAt.differentiableWithinAt)
      (fun t ht ↦ let ⟨d, hd0, hd⟩ := hderiv t (interior_subset ht); hd.deriv ▸ hd0)
  exact hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one

end TwoParam

end SquareSite.Upper.DiffSub
