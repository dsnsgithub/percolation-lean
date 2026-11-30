module

public import SquareSite.HistoryBatch

/-! Relabelling a slot table (slots `0, …, k-1`) to the actual child sites `φ 0, …, φ (k-1)`. -/

@[expose] public section

namespace SquareSite.History

open Finset

variable {V : Type*} [DecidableEq V]

/-- The slots whose site lies in `ξ`. -/
def pull (φ : ℕ → V) (k : ℕ) (ξ : Finset V) : Finset ℕ := (range k).filter fun i ↦ φ i ∈ ξ

/-- The site-level table of a slot table. -/
def relabel (φ : ℕ → V) (k : ℕ) (w : Finset ℕ → Finset ℕ → ℝ) (ξ y : Finset V) : ℝ :=
  if ξ ⊆ (range k).image φ ∧ y ⊆ (range k).image φ then w (pull φ k ξ) (pull φ k y) else 0

variable {φ : ℕ → V} {k : ℕ}

theorem pull_subset (ξ : Finset V) : pull φ k ξ ⊆ range k := filter_subset _ _

theorem image_pull {ξ : Finset V} (h : ξ ⊆ (range k).image φ) : (pull φ k ξ).image φ = ξ := by
  ext v
  simp only [pull, mem_image, mem_filter]
  constructor
  · rintro ⟨i, ⟨_, hi⟩, rfl⟩; exact hi
  · intro hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (h hv)
    exact ⟨i, ⟨hi, hv⟩, rfl⟩

theorem pull_image (hφ : Set.InjOn φ (range k)) {a : Finset ℕ} (ha : a ⊆ range k) :
    pull φ k (a.image φ) = a := by
  ext i
  simp only [pull, mem_filter, mem_image]
  constructor
  · rintro ⟨hi, j, hj, he⟩
    rw [← hφ (ha hj) hi he]; exact hj
  · intro hi; exact ⟨ha hi, i, hi, rfl⟩

theorem prodMass_relabel (hφ : Set.InjOn φ (range k)) (q : ℝ) (ξ : Finset V) :
    prodMass q ((range k).image φ) ξ = prodMass q (range k) (pull φ k ξ) := by
  unfold prodMass
  rw [prod_image (fun i hi j hj he ↦ hφ hi hj he)]
  refine prod_congr rfl fun i hi ↦ ?_
  simp [pull, mem_range.mp hi]

/-- Relabelling keeps the three local conditions of `WellFormed`. -/
theorem relabel_wellFormed_step (hφ : Set.InjOn φ (range k)) (q : ℝ)
    (w : Finset ℕ → Finset ℕ → ℝ)
    (hrow : ∀ ξ ∈ (range k).powerset, ∑ y ∈ (range k).powerset, w ξ y = prodMass q (range k) ξ)
    (hsupp : ∀ ξ y, w ξ y ≠ 0 → ξ ⊆ y) (hnn : ∀ ξ y, 0 ≤ w ξ y) :
    (∀ ξ ∈ ((range k).image φ).powerset, ∑ y ∈ ((range k).image φ).powerset,
        relabel φ k w ξ y = prodMass q ((range k).image φ) ξ) ∧
    (∀ ξ y, relabel φ k w ξ y ≠ 0 → ξ ⊆ y) ∧ (∀ ξ y, 0 ≤ relabel φ k w ξ y) := by
  refine ⟨fun ξ hξ ↦ ?_, fun ξ y h ↦ ?_, fun ξ y ↦ ?_⟩
  · have hξ' := mem_powerset.mp hξ
    rw [prodMass_relabel hφ, ← hrow _ (mem_powerset.mpr (pull_subset ξ))]
    refine sum_nbij' (pull φ k) (fun a ↦ a.image φ) ?_ ?_ ?_ ?_ ?_
    · intro y _; exact mem_powerset.mpr (pull_subset y)
    · intro a ha
      exact mem_powerset.mpr (image_subset_image (mem_powerset.mp ha))
    · intro y hy; exact image_pull (mem_powerset.mp hy)
    · intro a ha; exact pull_image hφ (mem_powerset.mp ha)
    · intro y hy
      simp [relabel, hξ', mem_powerset.mp hy]
  · unfold relabel at h
    split_ifs at h with hb
    · have := image_subset_image (f := φ) (hsupp _ _ h)
      rwa [image_pull hb.1, image_pull hb.2] at this
    · exact absurd rfl h
  · unfold relabel; split_ifs
    · exact hnn _ _
    · exact le_rfl

/-- A kernel-checked local transport, relabelled to its child sites, is a valid batch table. -/
theorem site_table_of_transport (q : ℚ) (s : Comparison.Local.Shape) (cols : Comparison.Local.Mask → ℝ)
    (w : Comparison.Local.Mask → Comparison.Local.Mask → ℝ)
    (hw : Comparison.Local.MaskTransport s
      (fun x ↦ (Comparison.Local.independentMass q s x : ℝ)) cols w)
    (hφ : Set.InjOn φ (range (s.majority + s.minority.toNat))) :
    let B := (range (s.majority + s.minority.toNat)).image φ
    (∀ ξ ∈ B.powerset, ∑ y ∈ B.powerset,
        relabel φ (s.majority + s.minority.toNat) w ξ y = prodMass (q : ℝ) B ξ) ∧
    (∀ ξ y, relabel φ (s.majority + s.minority.toNat) w ξ y ≠ 0 → ξ ⊆ y) ∧
    (∀ ξ y, 0 ≤ relabel φ (s.majority + s.minority.toNat) w ξ y) := by
  obtain ⟨h1, h2, h3⟩ := batch_table_of_transport q s cols w hw
  exact relabel_wellFormed_step hφ _ w h1 h2 h3

end SquareSite.History
