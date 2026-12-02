module

public import SquareSite.Core.Cylinder

/-! # Harris–FKG inequality for increasing cylinder events

For increasing events `A`, `B` determined by a finite set of sites,
`P(A) · P(B) ≤ P(A ∩ B)`. Proof by induction on the finite set, conditioning on the
state of one site; the conditioning uses `indep_split` from `SquareSite.Cylinder`. -/

@[expose] public section

open MeasureTheory Set
open scoped unitInterval

namespace SquareSite.Duality

/-- Increasing properties of occupancy functions (opening sites preserves them). -/
def Increasing (P : (Site → Bool) → Prop) : Prop :=
  ∀ o o' : Site → Bool, (∀ z, o z = true → o' z = true) → P o → P o'

theorem occ_update_open {p : unitInterval} {u : Ranks} {z : Site} (h : u z ≤ p) :
    Function.update (occupiedAt p u) z true = occupiedAt p u := by
  funext w
  by_cases hw : w = z
  · subst hw; simp [occupiedAt, h]
  · simp [Function.update, hw]

theorem occ_update_closed {p : unitInterval} {u : Ranks} {z : Site} (h : ¬ u z ≤ p) :
    Function.update (occupiedAt p u) z false = occupiedAt p u := by
  funext w
  by_cases hw : w = z
  · subst hw; simp [occupiedAt, h]
  · simp [Function.update, hw]

theorem openSite_real (p : unitInterval) (z : Site) :
    marks.real {u : Ranks | u z ≤ p} = p := by
  have : {u : Ranks | u z ≤ p} = pattern p {z} {z} := by
    ext u; simp [pattern]
  rw [this, pattern_mass p (subset_refl _)]
  simp

theorem openSite_measurable (p : unitInterval) (z : Site) :
    MeasurableSet {u : Ranks | u z ≤ p} :=
  measurableSet_le (measurable_pi_apply z) measurable_const

/-- Conditioning on the state of the site `z`. -/
theorem condition_site {F : Finset Site} {P : (Site → Bool) → Prop} (hP : DependsOnly F P)
    (z : Site) (p : unitInterval) :
    marks.real {u : Ranks | P (occupiedAt p u)} =
      p * marks.real {u : Ranks | P (Function.update (occupiedAt p u) z true)} +
      (1 - p) * marks.real {u : Ranks | P (Function.update (occupiedAt p u) z false)} := by
  classical
  set Z := {u : Ranks | u z ≤ p}
  have hZ : MeasurableSet Z := openSite_measurable p z
  have dep : ∀ b : Bool, DependsOnly (insert z F) fun o ↦ P (Function.update o z b) := by
    intro b o o' h hPo
    refine hP _ _ (fun w hw ↦ ?_) hPo
    by_cases hwz : w = z
    · subst hwz; simp
    · simp [Function.update, hwz, h w (Finset.mem_insert_of_mem hw)]
  have meas : ∀ b : Bool,
      MeasurableSet {u : Ranks | P (Function.update (occupiedAt p u) z b)} :=
    fun b ↦ cyl_measurable (dep b) p
  have indep : ∀ (b : Bool) (W : Set Ranks), MeasurableSet W →
      (∀ u v : Ranks, (∀ w ∈ ({z} : Set Site), u w = v w) → u ∈ W → v ∈ W) →
      marks.real ({u : Ranks | P (Function.update (occupiedAt p u) z b)} ∩ W) =
        marks.real {u : Ranks | P (Function.update (occupiedAt p u) z b)} * marks.real W := by
    intro b W hW dW
    refine indep_split ({z}ᶜ) (meas b) hW ?_ (by simpa using dW)
    intro u v h hu
    have e : Function.update (occupiedAt p u) z b = Function.update (occupiedAt p v) z b := by
      funext w
      by_cases hw : w = z
      · subst hw; simp
      · simp [Function.update, hw, occupiedAt, h w hw]
    simpa [mem_ofPred_eq, e] using hu
  have dZ : ∀ u v : Ranks, (∀ w ∈ ({z} : Set Site), u w = v w) → u ∈ Z → v ∈ Z := by
    intro u v h hu
    have := h z rfl
    simpa [Z, this] using hu
  have dZc : ∀ u v : Ranks, (∀ w ∈ ({z} : Set Site), u w = v w) → u ∈ Zᶜ → v ∈ Zᶜ := by
    intro u v h hu
    have := h z rfl
    simpa [Z, this] using hu
  have e1 : {u : Ranks | P (occupiedAt p u)} ∩ Z =
      {u : Ranks | P (Function.update (occupiedAt p u) z true)} ∩ Z := by
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, Z]
    constructor
    · rintro ⟨h, hz⟩; exact ⟨(occ_update_open hz).symm ▸ h, hz⟩
    · rintro ⟨h, hz⟩; exact ⟨(occ_update_open hz) ▸ h, hz⟩
  have e0 : {u : Ranks | P (occupiedAt p u)} \ Z =
      {u : Ranks | P (Function.update (occupiedAt p u) z false)} ∩ Zᶜ := by
    ext u
    simp only [mem_sdiff, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, Z]
    constructor
    · rintro ⟨h, hz⟩; exact ⟨(occ_update_closed hz).symm ▸ h, hz⟩
    · rintro ⟨h, hz⟩; exact ⟨(occ_update_closed hz) ▸ h, hz⟩
  have hsplit := measureReal_inter_add_sdiff (μ := marks) (s := {u : Ranks | P (occupiedAt p u)}) hZ
  rw [e1, e0, indep true Z hZ dZ, indep false Zᶜ hZ.compl dZc, measureReal_compl hZ,
    probReal_univ, openSite_real] at hsplit
  rw [← hsplit]
  ring

theorem real_univ_or_empty {P : (Site → Bool) → Prop} (hP : DependsOnly ∅ P) (p : unitInterval) :
    {u : Ranks | P (occupiedAt p u)} = univ ∨ {u : Ranks | P (occupiedAt p u)} = ∅ := by
  by_cases h : P (fun _ ↦ true)
  · left; ext u; simp only [mem_ofPred_eq, mem_univ, iff_true]
    exact hP _ _ (by simp) h
  · right; ext u; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact fun h' ↦ h (hP _ _ (by simp) h')

/-- **Harris–FKG inequality** for increasing events determined by finitely many sites. -/
theorem harris (F : Finset Site) : ∀ (P Q : (Site → Bool) → Prop), DependsOnly F P →
    DependsOnly F Q → Increasing P → Increasing Q → ∀ p : unitInterval,
    marks.real {u : Ranks | P (occupiedAt p u)} * marks.real {u : Ranks | Q (occupiedAt p u)} ≤
      marks.real {u : Ranks | P (occupiedAt p u) ∧ Q (occupiedAt p u)} := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro P Q hP _ _ _ p
    rcases real_univ_or_empty hP p with h | h
    · have : {u : Ranks | P (occupiedAt p u) ∧ Q (occupiedAt p u)} =
          {u : Ranks | Q (occupiedAt p u)} := by
        ext u
        have hu : u ∈ {u : Ranks | P (occupiedAt p u)} := h ▸ mem_univ u
        simp only [mem_ofPred_eq] at hu ⊢
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hu, h⟩⟩
      rw [h, this, probReal_univ, one_mul]
    · have : {u : Ranks | P (occupiedAt p u) ∧ Q (occupiedAt p u)} = ∅ := by
        ext u
        have hu : u ∉ {u : Ranks | P (occupiedAt p u)} := h ▸ notMem_empty u
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false] at hu ⊢
        exact fun h ↦ hu h.1
      rw [h, this]; simp
  | insert z G hz ih =>
    intro P Q hP hQ hPi hQi p
    have dep : ∀ {R : (Site → Bool) → Prop}, DependsOnly (insert z G) R → ∀ b : Bool,
        DependsOnly G fun o ↦ R (Function.update o z b) := by
      intro R hR b o o' h hRo
      refine hR _ _ (fun w hw ↦ ?_) hRo
      by_cases hwz : w = z
      · subst hwz; simp
      · rcases Finset.mem_insert.1 hw with e | hw
        · exact absurd e hwz
        · simp [Function.update, hwz, h w hw]
    have inc : ∀ {R : (Site → Bool) → Prop}, Increasing R → ∀ b : Bool,
        Increasing fun o ↦ R (Function.update o z b) := by
      intro R hR b o o' h hRo
      refine hR _ _ (fun w hw ↦ ?_) hRo
      by_cases hwz : w = z
      · subst hwz; simpa using hw
      · simp only [Function.update, hwz, dite_false] at hw ⊢
        exact h w hw
    have mono : ∀ {R : (Site → Bool) → Prop}, Increasing R →
        marks.real {u : Ranks | R (Function.update (occupiedAt p u) z false)} ≤
          marks.real {u : Ranks | R (Function.update (occupiedAt p u) z true)} := by
      intro R hR
      refine measureReal_mono (fun u hu ↦ hR _ _ (fun w hw ↦ ?_) hu) (measure_ne_top _ _)
      by_cases hwz : w = z
      · subst hwz; simp
      · simpa [Function.update, hwz] using hw
    have hPQ : DependsOnly (insert z G) fun o ↦ P o ∧ Q o :=
      fun o o' h hPQo ↦ ⟨hP o o' h hPQo.1, hQ o o' h hPQo.2⟩
    rw [condition_site hP z p, condition_site hQ z p,
      condition_site (P := fun o ↦ P o ∧ Q o) hPQ z p]
    have h1 := ih _ _ (dep hP true) (dep hQ true) (inc hPi true) (inc hQi true) p
    have h0 := ih _ _ (dep hP false) (dep hQ false) (inc hPi false) (inc hQi false) p
    have ma := mono hPi
    have mb := mono hQi
    have hp0 : (0 : ℝ) ≤ p := p.2.1
    have hp1 : (p : ℝ) ≤ 1 := p.2.2
    set a1 := marks.real {u : Ranks | P (Function.update (occupiedAt p u) z true)}
    set a0 := marks.real {u : Ranks | P (Function.update (occupiedAt p u) z false)}
    set b1 := marks.real {u : Ranks | Q (Function.update (occupiedAt p u) z true)}
    set b0 := marks.real {u : Ranks | Q (Function.update (occupiedAt p u) z false)}
    have key : 0 ≤ (p : ℝ) * (1 - p) * ((a1 - a0) * (b1 - b0)) :=
      mul_nonneg (mul_nonneg hp0 (by linarith)) (mul_nonneg (by linarith) (by linarith))
    have hb0 : 0 ≤ b0 := measureReal_nonneg
    have ha0 : 0 ≤ a0 := measureReal_nonneg
    nlinarith [mul_le_mul_of_nonneg_left h1 hp0,
      mul_le_mul_of_nonneg_left h0 (show (0 : ℝ) ≤ 1 - p by linarith)]

theorem harris_decreasing (F : Finset Site) (P Q : (Site → Bool) → Prop)
    (hP : DependsOnly F P) (hQ : DependsOnly F Q)
    (hPd : ∀ o o' : Site → Bool, (∀ z, o z = true → o' z = true) → P o' → P o)
    (hQd : ∀ o o' : Site → Bool, (∀ z, o z = true → o' z = true) → Q o' → Q o)
    (p : unitInterval) :
    marks.real {u : Ranks | P (occupiedAt p u)} * marks.real {u : Ranks | Q (occupiedAt p u)} ≤
      marks.real {u : Ranks | P (occupiedAt p u) ∧ Q (occupiedAt p u)} := by
  let A : Set Ranks := {u | ¬ P (occupiedAt p u)}
  let B : Set Ranks := {u | ¬ Q (occupiedAt p u)}
  have depP : DependsOnly F fun o ↦ ¬ P o := fun o o' h hn h' ↦ hn (hP o' o (fun z hz ↦ (h z hz).symm) h')
  have depQ : DependsOnly F fun o ↦ ¬ Q o := fun o o' h hn h' ↦ hn (hQ o' o (fun z hz ↦ (h z hz).symm) h')
  have incP : Increasing fun o ↦ ¬ P o := fun o o' h hn h' ↦ hn (hPd o o' h h')
  have incQ : Increasing fun o ↦ ¬ Q o := fun o o' h hn h' ↦ hn (hQd o o' h h')
  have mA : MeasurableSet A := cyl_measurable depP p
  have mB : MeasurableSet B := cyl_measurable depQ p
  have hAB : marks.real A * marks.real B ≤ marks.real (A ∩ B) :=
    harris F _ _ depP depQ incP incQ p
  have eP : {u : Ranks | P (occupiedAt p u)} = Aᶜ := by ext u; simp [A]
  have eQ : {u : Ranks | Q (occupiedAt p u)} = Bᶜ := by ext u; simp [B]
  have ePQ : {u : Ranks | P (occupiedAt p u) ∧ Q (occupiedAt p u)} = (A ∪ B)ᶜ := by
    ext u; simp [A, B]
  rw [eP, eQ, ePQ, measureReal_compl mA, measureReal_compl mB, measureReal_compl (mA.union mB),
    probReal_univ]
  have hu := measureReal_union_add_inter (μ := marks) (s := A) mB
  linarith

theorem harris_fin_decreasing (F : Finset Site) : ∀ (n : ℕ) (P : Fin n → (Site → Bool) → Prop),
    (∀ i, DependsOnly F (P i)) →
    (∀ i (o o' : Site → Bool), (∀ z, o z = true → o' z = true) → P i o' → P i o) →
    ∀ p : unitInterval,
      (∏ i : Fin n, marks.real {u : Ranks | P i (occupiedAt p u)}) ≤
        marks.real {u : Ranks | ∀ i : Fin n, P i (occupiedAt p u)}
  | 0, P, _, _, p => by
    have : {u : Ranks | ∀ i : Fin 0, P i (occupiedAt p u)} = univ := by ext u; simp
    rw [this]; simp
  | n + 1, P, hdep, hdec, p => by
    have depTail : DependsOnly F fun o ↦ ∀ i : Fin n, P i.succ o := by
      intro o o' h ho i
      exact hdep i.succ o o' h (ho i)
    have decTail : ∀ (o o' : Site → Bool), (∀ z, o z = true → o' z = true) →
        (∀ i : Fin n, P i.succ o') → (∀ i : Fin n, P i.succ o) :=
      fun o o' h ho i ↦ hdec i.succ o o' h (ho i)
    have ih := harris_fin_decreasing F n (fun i ↦ P i.succ) (fun i ↦ hdep i.succ) (fun i ↦ hdec i.succ) p
    have h2 := harris_decreasing F (P 0) (fun o ↦ ∀ i : Fin n, P i.succ o)
      (hdep 0) depTail (hdec 0) decTail p
    have heq : {u : Ranks | P 0 (occupiedAt p u) ∧ ∀ i : Fin n, P i.succ (occupiedAt p u)} =
        {u : Ranks | ∀ i : Fin (n + 1), P i (occupiedAt p u)} := by
      ext u; simp [Fin.forall_fin_succ]
    rw [Fin.prod_univ_succ]
    calc marks.real {u : Ranks | P 0 (occupiedAt p u)} *
            ∏ i : Fin n, marks.real {u : Ranks | P i.succ (occupiedAt p u)}
        ≤ marks.real {u : Ranks | P 0 (occupiedAt p u)} *
            marks.real {u : Ranks | ∀ i : Fin n, P i.succ (occupiedAt p u)} :=
          mul_le_mul_of_nonneg_left ih measureReal_nonneg
      _ ≤ marks.real {u : Ranks | P 0 (occupiedAt p u) ∧ ∀ i : Fin n, P i.succ (occupiedAt p u)} := h2
      _ = _ := by rw [heq]

end SquareSite.Duality
