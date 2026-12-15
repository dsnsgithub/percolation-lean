import SquareSite.Core.Base
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Finite product integration, adapted from the earlier Lean supplement.
These proofs use no native decisions. The model type is SquareSite.Site. -/

namespace V4
open SquareSite Finset
noncomputable section

def isA (v : Site) : Bool := decide ((v.1 + v.2) % 2 = 1)

abbrev Obs := Finset Site → ℝ

def mean : List Site → (Site → ℝ) → Obs → ℝ
  | [], _, F => F ∅
  | u :: l, p, F =>
    (1-p u)*mean l p F + p u * mean l p (fun S => F (insert u S))

def diff (u : Site) (F : Obs) : Obs :=
  fun S => F (insert u S) - F (S.erase u)

lemma mean_congr (l : List Site) (p : Site → ℝ) {F G : Obs}
    (h : ∀ S ⊆ l.toFinset, F S = G S) : mean l p F = mean l p G := by
  induction l generalizing F G with
  | nil => exact h ∅ (empty_subset _)
  | cons v l ih =>
    simp only [List.toFinset_cons] at h
    rw [mean, mean, ih (F:=F) (G:=G) (fun S hS => h S (hS.trans (subset_insert _ _)))]
    congr 2
    exact ih (fun S hS => h _ (insert_subset_insert v hS))

lemma mean_sub (l : List Site) (p : Site → ℝ) (F G : Obs) :
    mean l p (fun S => F S - G S) = mean l p F - mean l p G := by
  induction l generalizing F G with
  | nil => rfl
  | cons u l ih =>
    rw [mean, mean, mean, ih, ih (fun S => F (insert u S)) (fun S => G (insert u S))]
    ring

lemma mean_diff_head (v : Site) (l : List Site) (p : Site → ℝ) (F : Obs)
    (hv : v ∉ l) : mean (v :: l) p (diff v F) =
      mean l p (fun S => F (insert v S)) - mean l p F := by
  have t : mean l p (diff v F) = mean l p (fun S => F (insert v S) - F S) :=
    mean_congr _ _ (fun S h => by
      have hx : v ∉ S := fun e => hv (List.mem_toFinset.mp (h e))
      simp [diff, erase_eq_of_notMem hx])
  have w : (fun S => diff v F (insert v S)) = diff v F := by
    funext S
    simp [diff]
  rw [mean, w, t, mean_sub]
  ring

lemma mean_diff_other (v u : Site) (l : List Site) (p : Site → ℝ) (F : Obs)
    (h : u ≠ v) : mean (v :: l) p (diff u F) =
      (1-p v)*mean l p (diff u F) + p v*mean l p (diff u (fun S => F (insert v S))) := by
  have e : (fun S => diff u F (insert v S)) = diff u (fun S => F (insert v S)) := by
    funext S
    simp only [diff, erase_insert_of_ne h.symm, insert_comm u v]
  rw [mean, e]

/-- Russo formula for any finite inhomogeneous product and any real observable. -/
theorem russo (l : List Site) (hl : l.Nodup) (p : ℝ → Site → ℝ) (dp : Site → ℝ)
    (s : ℝ) (hp : ∀ u, HasDerivAt (fun t => p t u) (dp u) s) (F : Obs) :
    HasDerivAt (fun t => mean l (p t) F)
      (∑ u ∈ l.toFinset, dp u * mean l (p s) (diff u F)) s := by
  induction l generalizing F with
  | nil => simpa [mean] using hasDerivAt_const s (F ∅)
  | cons v l ih =>
    obtain ⟨hv, hnd⟩ := List.nodup_cons.mp hl
    let G := fun S => F (insert v S)
    have h := (((hasDerivAt_const s (1:ℝ)).fun_sub (hp v)).fun_mul (ih hnd F)).fun_add
      ((hp v).fun_mul (ih hnd G))
    simp only [List.toFinset_cons, sum_insert (show v ∉ l.toFinset by simpa), mean_diff_head v l _ _ hv]
    have e : (∑ u ∈ l.toFinset, dp u * mean (v::l) (p s) (diff u F)) =
        (1-p s v) * (∑ u ∈ l.toFinset, dp u * mean l (p s) (diff u F)) +
        p s v * (∑ u ∈ l.toFinset, dp u * mean l (p s) (diff u G)) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl (fun u hu => ?_)
      rw [mean_diff_other v u _ _ F (fun eq => hv (eq ▸ List.mem_toFinset.mp hu))]
      dsimp [G]
      ring
    rw [e]
    convert h using 1
    · rfl
    · dsimp [G]; ring

/-- Common rate envelope, with the positive lower bound supplied separately. -/
def Envelope (p : Site → ℝ) (m : ℝ) : Prop := ∀ u, m ≤ p u ∧ p u ≤ 1

lemma mean_nonneg (l : List Site) (p : Site → ℝ) (m : ℝ)
    (hm : 0 < m) (hp : Envelope p m) (F : Obs) (hF : ∀ S, 0 ≤ F S) :
    0 ≤ mean l p F := by
  induction l generalizing F with
  | nil => exact hF ∅
  | cons u l ih =>
    rw [mean]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (hp u).2) (ih F hF))
      (mul_nonneg (hm.le.trans (hp u).1) (ih _ fun S => hF (insert u S)))

lemma mean_mono (l : List Site) (p : Site → ℝ) (m : ℝ)
    (hm : 0 < m) (hp : Envelope p m) {F G : Obs} (h : ∀ S, F S ≤ G S) :
    mean l p F ≤ mean l p G := by
  have h₀ := mean_nonneg l p m hm hp (fun S => G S - F S)
    (fun S => sub_nonneg.mpr (h S))
  rwa [mean_sub, sub_nonneg] at h₀

/-- Force one sampled site open. The cost of doing so is at most 1/m. -/
lemma open_one (l : List Site) (p : Site → ℝ) (m : ℝ)
    (hm : 0 < m) (hp : Envelope p m) (u : Site) (hu : u ∈ l)
    (F : Obs) (hF : ∀ S, 0 ≤ F S) :
    m * mean l p (fun S => F (insert u S)) ≤ mean l p F := by
  induction l generalizing F with
  | nil => simp at hu
  | cons v l ih =>
    rw [mean, mean]
    by_cases h : u = v
    · subst v
      simp only [insert_idem]
      have hc := mul_nonneg (sub_nonneg.mpr (hp u).2) (mean_nonneg l p m hm hp F hF)
      have ho := mul_le_mul_of_nonneg_right (hp u).1
        (mean_nonneg l p m hm hp (fun S => F (insert u S)) (fun S => hF (insert u S)))
      linarith only [hc,ho]
    · have hl : u ∈ l := (List.mem_cons.mp hu).resolve_left h
      have hc := mul_le_mul_of_nonneg_left (ih hl F hF) (sub_nonneg.mpr (hp v).2)
      have ho := mul_le_mul_of_nonneg_left
        (ih hl (fun S => F (insert v S)) (fun S => hF (insert v S))) (hm.le.trans (hp v).1)
      simp only [insert_comm u v]
      linarith only [hc,ho]

/-- Forcing H open costs at most m to the negative cardinality of H. -/
theorem open_set (l : List Site) (p : Site → ℝ) (m : ℝ)
    (hm : 0 < m) (hp : Envelope p m) (H : Finset Site) (hH : H ⊆ l.toFinset)
    (F : Obs) (hF : ∀ S, 0 ≤ F S) :
    m^H.card * mean l p (fun S => F (S ∪ H)) ≤ mean l p F := by
  induction H using Finset.induction_on generalizing F with
  | empty => simp
  | @insert u H hu ih =>
    have hi := ih ((subset_insert u H).trans hH) (fun S => F (insert u S))
      (fun S => hF (insert u S))
    have hj := open_one l p m hm hp u (List.mem_toFinset.mp (hH (mem_insert_self _ _))) F hF
    rw [card_insert_of_notMem hu, pow_succ]
    simp only [union_insert]
    linarith only [mul_le_mul_of_nonneg_left hi hm.le, hj]

/-- For an indicator, the event is possible with H open and impossible with H closed. -/
def activity (H : Finset Site) (F : Obs) : Obs := fun S => F (S ∪ H) - F (S \ H)

theorem active_bound (l : List Site) (p : Site → ℝ) (m : ℝ)
    (hm : 0 < m) (hp : Envelope p m) (H : Finset Site) (hH : H ⊆ l.toFinset)
    (F : Obs) (hF : ∀ S, 0 ≤ F S) (hmono : Monotone F) :
    0 ≤ mean l p (activity H F) ∧ mean l p (activity H F) ≤ mean l p F / m^H.card := by
  constructor
  · apply mean_nonneg l p m hm hp
    intro S
    exact sub_nonneg.mpr (hmono (sdiff_subset.trans subset_union_left))
  · rw [le_div_iff₀ (pow_pos hm _), mul_comm]
    refine le_trans ?_ (open_set l p m hm hp H hH F hF)
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hm.le _)
    exact mean_mono l p m hm hp fun S => sub_le_self _ (hF _)

theorem pivotal_bound (l : List Site) (p : Site → ℝ) (m : ℝ)
    (hm : 0 < m) (hp : Envelope p m) (u : Site) (hu : u ∈ l.toFinset)
    (F : Obs) (hF : ∀ S, 0 ≤ F S) (hmono : Monotone F) :
    0 ≤ mean l p (diff u F) ∧ mean l p (diff u F) ≤ mean l p F / m := by
  have heq : activity {u} F = diff u F := by
    funext S
    simp [activity, diff, sdiff_singleton_eq_erase]
  simpa only [heq, card_singleton, pow_one] using
    active_bound l p m hm hp {u} (singleton_subset_iff.mpr hu) F hF hmono

lemma mean_scale (l : List Site) (p : Site → ℝ) (F : Obs) (a : ℝ) :
    mean l p (fun S => a * F S) = a * mean l p F := by
  induction l generalizing F with
  | nil => rfl
  | cons u l ih =>
    rw [mean, mean, ih, ih (fun S => F (insert u S))]
    ring

theorem mean_perm {l l' : List Site} (h : l.Perm l') (p : Site → ℝ) (F : Obs) :
    mean l p F = mean l' p F := by
  induction h generalizing F with
  | nil => rfl
  | cons x h ih =>
    rw [mean, mean, ih F, ih (fun S => F (insert x S))]
  | swap x y l =>
    simp only [mean, insert_comm x y]
    ring
  | trans _ _ ih ih' => exact (ih F).trans (ih' F)

theorem mean_append (l r : List Site) (p : Site → ℝ) (F : Obs) :
    mean (l ++ r) p F = mean l p (fun S => mean r p (fun T => F (S ∪ T))) := by
  induction l generalizing F with
  | nil => simp [mean]
  | cons u l ih =>
    rw [List.cons_append, mean, mean, ih F, ih (fun S => F (insert u S))]
    simp only [insert_union]

theorem mean_split (V H : Finset Site) (h : H ⊆ V) (p : Site → ℝ) (F : Obs) :
    mean V.toList p F =
      mean (V \ H).toList p (fun S => mean H.toList p (fun T => F (S ∪ T))) := by
  have nd : ((V \ H).toList ++ H.toList).Nodup := by
    refine List.nodup_append.mpr ⟨nodup_toList _, nodup_toList _, ?_⟩
    intro a ha b hb he
    subst b
    exact (mem_sdiff.mp (mem_toList.mp ha)).2 (mem_toList.mp hb)
  have perm : V.toList.Perm ((V \ H).toList ++ H.toList) := by
    apply (List.perm_ext_iff_of_nodup (nodup_toList _) nd).mpr
    intro a
    rw [mem_toList, List.mem_append, mem_toList, mem_toList, ← mem_union,
      sdiff_union_of_subset h]
  exact (mean_perm perm p F).trans (mean_append _ _ p F)

theorem mean_nonneg_on (l : List Site) (p : Site → ℝ) (hp : Envelope p (2/5))
    (F : Obs) (h : ∀ S ⊆ l.toFinset, 0 ≤ F S) : 0 ≤ mean l p F := by
  induction l generalizing F with
  | nil => exact h ∅ (empty_subset _)
  | cons v l ih =>
    rw [mean]
    rw [List.toFinset_cons] at h
    exact add_nonneg
      (mul_nonneg (sub_nonneg.mpr (hp v).2)
        (ih F fun S hs => h S (hs.trans (subset_insert _ _))))
      (mul_nonneg ((show (0:ℝ) ≤ 2/5 by norm_num).trans (hp v).1)
        (ih _ fun S hs => h _ (insert_subset_insert v hs)))

theorem conditional_nonneg (V H : Finset Site) (h : H ⊆ V) (p : Site → ℝ)
    (hp : Envelope p (2/5)) (F : Obs)
    (hc : ∀ S ⊆ V \ H, 0 ≤ mean H.toList p (fun T => F (S ∪ T))) :
    0 ≤ mean V.toList p F := by
  rw [mean_split V H h]
  apply mean_nonneg_on _ _ hp
  rw [toList_toFinset]
  exact hc

theorem mean_sum (l : List Site) (p : Site → ℝ) {α : Type} (A : Finset α) (F : α → Obs) :
    mean l p (fun S => ∑ a ∈ A, F a S) = ∑ a ∈ A, mean l p (F a) := by
  induction l generalizing F with
  | nil => rfl
  | cons u l ih =>
    simp only [mean, ih F, ih (fun a S => F a (insert u S)), mul_sum, sum_add_distrib]

theorem mean_add (l : List Site) (p : Site → ℝ) (F G : Obs) :
    mean l p (fun S => F S + G S) = mean l p F + mean l p G := by
  induction l generalizing F G with
  | nil => rfl
  | cons u l ih =>
    rw [mean, mean, mean, ih F G, ih (fun S => F (insert u S)) (fun S => G (insert u S))]
    ring

def mass (V : Finset Site) (p : Site → ℝ) (S : Finset Site) : ℝ :=
  (∏ z ∈ S, p z) * (∏ z ∈ V \ S, (1 - p z))

theorem mass_nonneg (V : Finset Site) (p : Site → ℝ) (hp : ∀ z, p z ∈ Set.Icc (0:ℝ) 1)
    (S : Finset Site) : 0 ≤ mass V p S :=
  mul_nonneg (prod_nonneg fun z _ => (hp z).1)
    (prod_nonneg fun z _ => sub_nonneg.mpr (hp z).2)

private theorem mean_powerset_aux (l : List Site) (hl : l.Nodup) (p : Site → ℝ) (F : Obs) :
    mean l p F = ∑ S ∈ l.toFinset.powerset, mass l.toFinset p S * F S := by
  induction l generalizing F with
  | nil => simp [mass, mean]
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp hl
    have hx' : x ∉ l.toFinset := fun h => hx (List.mem_toFinset.mp h)
    rw [mean, ih hl F, ih hl (fun S => F (insert x S)), List.toFinset_cons,
      sum_powerset_insert hx', mul_sum, mul_sum]
    apply congrArg₂ (· + ·)
    · apply sum_congr rfl
      intro S hS
      have hs := notMem_mono (mem_powerset.mp hS) hx'
      have hd : x ∉ l.toFinset \ S := notMem_mono sdiff_subset hx'
      unfold mass
      rw [insert_sdiff_of_notMem _ hs, prod_insert hd]
      ring
    · apply sum_congr rfl
      intro S hS
      have hs := notMem_mono (mem_powerset.mp hS) hx'
      unfold mass
      rw [insert_sdiff_insert, sdiff_insert_of_notMem hx', prod_insert hs]
      ring

theorem mean_powerset (V : Finset Site) (p : Site → ℝ) (F : Obs) :
    mean V.toList p F = ∑ S ∈ V.powerset, mass V p S * F S := by
  simpa only [toList_toFinset] using mean_powerset_aux V.toList (nodup_toList V) p F

theorem mean_const (l : List Site) (p : Site → ℝ) (c : ℝ) :
    mean l p (fun _ => c) = c := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [mean, ih]
    ring

theorem sum_mass (V : Finset Site) (p : Site → ℝ) :
    ∑ S ∈ V.powerset, mass V p S = 1 := by
  simpa only [mul_one, mean_const] using (mean_powerset V p (fun _ => 1)).symm

/-- If the observable ignores all bits in H then only the assignments of
the other bits need to be enumerated. -/
theorem mean_outside (V H : Finset Site) (h : H ⊆ V) (p : Site → ℝ) (F : Obs)
    (hi : ∀ S T : Finset Site, T ⊆ H → F (S ∪ T) = F S) :
    mean V.toList p F = ∑ S ∈ (V \ H).powerset, mass (V \ H) p S * F S := by
  rw [mean_split V H h, ← mean_powerset]
  apply mean_congr
  intro S _
  refine (mean_congr _ _ (G := fun _ => F S) ?_).trans (mean_const _ _ _)
  rw [toList_toFinset]
  exact hi S

/-- A discrete derivative at v ignores the current value of the sampled
bit at v. Thus a 13-site pivotal expectation uses only 12 random sites. -/
theorem mean_pivot (V : Finset Site) (v : Site) (hv : v ∈ V) (p : Site → ℝ) (F : Obs) :
    mean V.toList p (diff v F) =
      ∑ S ∈ (V \ {v}).powerset, mass (V \ {v}) p S * diff v F S := by
  apply mean_outside V {v} (singleton_subset_iff.mpr hv)
  intro S T ht
  have h₁ : insert v (S ∪ T) = insert v S := by
    ext z
    simp only [mem_insert, mem_union]
    exact ⟨fun h => h.elim Or.inl (fun h' => h'.elim Or.inr
      (fun zT => Or.inl (mem_singleton.mp (ht zT)))), fun h => h.imp_right Or.inl⟩
  have h₂ : (S ∪ T).erase v = S.erase v := by
    ext z
    simp only [mem_erase, mem_union]
    exact ⟨fun h => ⟨h.1, h.2.resolve_right (fun zT => h.1 (mem_singleton.mp (ht zT)))⟩,
      fun h => ⟨h.1, Or.inl h.2⟩⟩
  rw [diff, diff, h₁, h₂]

end
end V4
