module

public import SquareSite.ExitProbability

/-! Elementary facts about the Manhattan balls `ball n` used by the sharpness argument. -/

public section

namespace SquareSite

theorem mem_ball_succ (n : ℕ) (z : Site) :
    z ∈ ball (n+1) ↔ z ∈ ball n ∨ ∃ v ∈ ball n, z ∈ neighbors v := by
  simp [ball, reached]

theorem ball_zero : ball 0 = {(0,0)} := by simp [ball, reached]

theorem ball_subset_succ (n : ℕ) : ball n ⊆ ball (n+1) :=
  fun z hz ↦ (mem_ball_succ n z).mpr (Or.inl hz)

theorem ball_mono : Monotone ball := monotone_nat_of_le_succ ball_subset_succ

theorem neighbor_mem_ball {n : ℕ} {v w : Site} (hv : v ∈ ball n) (hw : w ∈ neighbors v) :
    w ∈ ball (n+1) := (mem_ball_succ n w).mpr (Or.inr ⟨v, hv, hw⟩)

theorem neighbors_add {v w : Site} (a : Site) (h : w ∈ neighbors v) :
    a + w ∈ neighbors (a + v) := by
  rcases v with ⟨v1, v2⟩
  rcases a with ⟨a1, a2⟩
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton] at h ⊢
  rcases h with rfl | rfl | rfl | rfl
  · left; ext <;> simp; ring
  · right; left; ext <;> simp; ring
  · right; right; left; ext <;> simp; ring
  · right; right; right; ext <;> simp; ring

theorem neighbors_sub' {v w : Site} (x : Site) (h : w ∈ neighbors v) :
    w - x ∈ neighbors (v - x) := by
  have := neighbors_add (-x) h
  simpa [sub_eq_add_neg, add_comm] using this

theorem neighbors_symm {v w : Site} (h : w ∈ neighbors v) : v ∈ neighbors w := by
  rcases v with ⟨v1, v2⟩
  rcases w with ⟨w1, w2⟩
  simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢
  omega

theorem ball_add {m k : ℕ} {a b : Site} (ha : a ∈ ball m) (hb : b ∈ ball k) :
    a + b ∈ ball (m + k) := by
  induction k generalizing b with
  | zero =>
    rw [ball_zero, Finset.mem_singleton] at hb
    subst hb
    have e : a + ((0,0) : Site) = a := by ext <;> simp
    rw [e]
    exact ha
  | succ k ih =>
    rcases (mem_ball_succ k b).mp hb with hb | ⟨v, hv, hw⟩
    · exact ball_subset_succ _ (ih hb)
    · exact neighbor_mem_ball (ih hv) (neighbors_add a hw)

theorem ball_abs {n : ℕ} {z : Site} (hz : z ∈ ball n) : |z.1| + |z.2| ≤ n := by
  induction n generalizing z with
  | zero =>
    rw [ball_zero, Finset.mem_singleton] at hz
    subst hz
    simp
  | succ n ih =>
    rcases (mem_ball_succ n z).mp hz with hz | ⟨v, hv, hw⟩
    · have := ih hz
      push_cast
      linarith
    · have := ih hv
      rcases v with ⟨v1, v2⟩
      rcases z with ⟨z1, z2⟩
      simp only [neighbors, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hw
      simp only at this ⊢
      push_cast
      rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have := abs_add_le v1 1; simp at this; linarith
      · have := abs_sub v1 1; simp at this; linarith
      · have := abs_add_le v2 1; simp at this; linarith
      · have := abs_sub v2 1; simp at this; linarith

theorem ball_card_le (n : ℕ) : (ball n).card ≤ (2*n+1)^2 := by
  have sub : ball n ⊆ Finset.Icc (-(n:ℤ)) n ×ˢ Finset.Icc (-(n:ℤ)) n := by
    intro z hz
    have h := ball_abs hz
    have h1 := abs_nonneg z.1
    have h2 := abs_nonneg z.2
    simp only [Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · have := neg_abs_le z.1; linarith
    · have := le_abs_self z.1; linarith
    · have := neg_abs_le z.2; linarith
    · have := le_abs_self z.2; linarith
  calc (ball n).card ≤ _ := Finset.card_le_card sub
    _ = (2*n+1)^2 := by
      rw [Finset.card_product, Int.card_Icc]
      have : ((n:ℤ) + 1 - -(n:ℤ)).toNat = 2*n+1 := by omega
      rw [this, sq]

end SquareSite
