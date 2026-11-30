module

public import SquareSite.Cylinder
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Russo's formula for increasing events determined by finitely many sites, stated for
the explicit polynomial of the event. The derivative is the sum over sites of the
probability that the site is closed and pivotal, divided by `1 - p`. -/

@[expose] public section

open scoped BigOperators

namespace SquareSite

/-- Increasing properties of occupancy functions. -/
def IncreasingProp (P : (Site → Bool) → Prop) : Prop :=
  ∀ o o' : Site → Bool, (∀ z, o z = true → o' z = true) → P o → P o'

open Classical in
/-- Masks for which `x` is closed and pivotal. -/
noncomputable def pivMasks (F : Finset Site) (P : (Site → Bool) → Prop) (x : Site) :
    Finset (Finset Site) :=
  F.powerset.filter fun b ↦ x ∉ b ∧ ¬ P (maskOcc b) ∧ P (maskOcc (insert x b))

/-- The site `x` is closed, the event fails, and opening `x` makes it occur. -/
def closedPivotal (P : (Site → Bool) → Prop) (x : Site) (o : Site → Bool) : Prop :=
  o x = false ∧ ¬ P o ∧ P (Function.update o x true)

private def russoWeight (F : Finset Site) (p : ℝ) (b : Finset Site) (x : Site) : ℝ :=
  p ^ b.card * (1 - p) ^ (F \ insert x b).card

private theorem term_deriv (F a : Finset Site) (p : ℝ) :
    HasDerivAt (fun y : ℝ ↦ y ^ a.card * (1 - y) ^ (F \ a).card)
      (∑ x ∈ a, russoWeight F p (a.erase x) x - ∑ x ∈ F \ a, russoWeight F p a x) p := by
  have h := (hasDerivAt_pow a.card p).mul
    ((hasDerivAt_pow (F \ a).card (1 - p)).comp p ((hasDerivAt_id p).const_sub 1))
  convert h using 1
  · funext y
    simp [Function.comp_def]
  have e1 : ∑ x ∈ a, russoWeight F p (a.erase x) x =
      ∑ _x ∈ a, p ^ (a.card - 1) * (1 - p) ^ (F \ a).card := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [russoWeight, Finset.insert_erase hx, Finset.card_erase_of_mem hx]
  have e2 : ∑ x ∈ F \ a, russoWeight F p a x =
      ∑ _x ∈ F \ a, p ^ a.card * (1 - p) ^ ((F \ a).card - 1) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [russoWeight]
    congr 2
    have : F \ insert x a = (F \ a).erase x := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      tauto
    rw [this, Finset.card_erase_of_mem hx]
  rw [e1, e2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  simp only [Function.comp_def]
  ring

theorem cylPoly_hasDerivAt {F : Finset Site} {P : (Site → Bool) → Prop}
    (hmono : IncreasingProp P) (p : ℝ) :
    HasDerivAt (cylPoly F P)
      (∑ x ∈ F, ∑ b ∈ pivMasks F P x, p ^ b.card * (1 - p) ^ (F \ insert x b).card) p := by
  classical
  have hsum := HasDerivAt.fun_sum (u := cylMasks F P)
    (fun a ha ↦ term_deriv F a p)
  have hfun : (fun y ↦ ∑ a ∈ cylMasks F P, y ^ a.card * (1 - y) ^ (F \ a).card) = cylPoly F P := by
    funext y; rfl
  rw [hfun] at hsum
  convert hsum using 1
  rw [Finset.sum_sub_distrib]
  let M := cylMasks F P
  -- swap the order of summation in both double sums
  have s1 : ∑ a ∈ M, ∑ x ∈ a, russoWeight F p (a.erase x) x =
      ∑ x ∈ F, ∑ a ∈ M.filter (fun a ↦ x ∈ a), russoWeight F p (a.erase x) x := by
    apply Finset.sum_comm'
    intro a x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨ha, hx⟩
      exact ⟨⟨ha, hx⟩, (mem_cylMasks.mp ha).1 hx⟩
    · rintro ⟨⟨ha, hx⟩, _⟩
      exact ⟨ha, hx⟩
  have s2 : ∑ a ∈ M, ∑ x ∈ F \ a, russoWeight F p a x =
      ∑ x ∈ F, ∑ a ∈ M.filter (fun a ↦ x ∉ a), russoWeight F p a x := by
    apply Finset.sum_comm'
    intro a x
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [s1, s2, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x hxF
  let U := F.powerset.filter fun b ↦ x ∉ b ∧ P (maskOcc (insert x b))
  let L := F.powerset.filter fun b ↦ x ∉ b ∧ P (maskOcc b)
  have hU : ∑ a ∈ M.filter (fun a ↦ x ∈ a), russoWeight F p (a.erase x) x =
      ∑ b ∈ U, russoWeight F p b x := by
    apply Finset.sum_nbij' (fun a ↦ a.erase x) (fun b ↦ insert x b)
    · intro a ha
      simp only [Finset.mem_filter, M, mem_cylMasks] at ha
      simp only [U, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨(Finset.erase_subset _ _).trans ha.1.1, Finset.notMem_erase _ _, ?_⟩
      rw [Finset.insert_erase ha.2]
      exact ha.1.2
    · intro b hb
      simp only [U, Finset.mem_filter, Finset.mem_powerset] at hb
      simp only [Finset.mem_filter, M, mem_cylMasks]
      exact ⟨⟨Finset.insert_subset hxF hb.1, hb.2.2⟩, Finset.mem_insert_self _ _⟩
    · intro a ha
      simp only [Finset.mem_filter] at ha
      exact Finset.insert_erase ha.2
    · intro b hb
      simp only [U, Finset.mem_filter] at hb
      exact Finset.erase_insert hb.2.1
    · intro a _
      rfl
  have hL : M.filter (fun a ↦ x ∉ a) = L := by
    ext b
    simp only [Finset.mem_filter, M, mem_cylMasks, L, Finset.mem_powerset]
    tauto
  have hLU : L ⊆ U := by
    intro b hb
    simp only [L, U, Finset.mem_filter] at hb ⊢
    refine ⟨hb.1, hb.2.1, hmono _ _ ?_ hb.2.2⟩
    intro z hz
    simp only [maskOcc, decide_eq_true_eq] at hz ⊢
    exact Finset.mem_insert_of_mem hz
  have hpiv : pivMasks F P x = U \ L := by
    ext b
    simp only [pivMasks, U, L, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  rw [hU, hL, hpiv, ← Finset.sum_sdiff hLU, add_sub_cancel_right]
  rfl

theorem closedPivotal_dependsOnly {F : Finset Site} {P : (Site → Bool) → Prop}
    (hP : DependsOnly F P) {x : Site} (hx : x ∈ F) : DependsOnly F (closedPivotal P x) := by
  intro o o' h ⟨h1, h2, h3⟩
  refine ⟨(h x hx) ▸ h1, fun h' ↦ h2 (hP o' o (fun z hz ↦ (h z hz).symm) h'), ?_⟩
  apply hP _ _ _ h3
  intro z hz
  by_cases hzx : z = x
  · subst hzx; simp
  · simp [Function.update, hzx, h z hz]

theorem cylMasks_closedPivotal (F : Finset Site) (P : (Site → Bool) → Prop) (x : Site) :
    cylMasks F (closedPivotal P x) = pivMasks F P x := by
  classical
  ext b
  have hu : Function.update (maskOcc b) x true = maskOcc (insert x b) := by
    funext z
    by_cases hzx : z = x
    · subst hzx; simp [maskOcc]
    · simp [Function.update, hzx, maskOcc]
  rw [mem_cylMasks]
  simp only [pivMasks, Finset.mem_filter, closedPivotal, Finset.mem_powerset]
  rw [hu]
  simp [maskOcc]

/-- Russo's formula, multiplied by `1 - p`: the derivative times `1 - p` is the sum of the
closed-pivotal probabilities. -/
theorem russo_pivotal_sum {F : Finset Site} {P : (Site → Bool) → Prop} (p : ℝ) :
    (1 - p) * (∑ x ∈ F, ∑ b ∈ pivMasks F P x, p ^ b.card * (1 - p) ^ (F \ insert x b).card) =
      ∑ x ∈ F, cylPoly F (closedPivotal P x) p := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x hx
  rw [cylPoly, cylMasks_closedPivotal, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  simp only [pivMasks, Finset.mem_filter, Finset.mem_powerset] at hb
  have hc : (F \ b).card = (F \ insert x b).card + 1 := by
    have : F \ insert x b = (F \ b).erase x := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      tauto
    rw [this, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hx, hb.2.1⟩)]
    have : 0 < (F \ b).card := Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hb.2.1⟩⟩
    omega
  rw [hc, pow_succ]
  ring

end SquareSite
