import SquareSite.V4.Wires

/-! Merging the terminal components in the exterior preserves noncrossing. -/
open SquareSite SquareSite.Comparison Finset
namespace V4.Planar
noncomputable section
variable {i j : ℕ} {S T : Finset Site} {a b x : Site}

def attached (P : Site → Site → Prop) (u v w : Site) : Prop := P w u ∨ P w v
def joined (P : Site → Site → Prop) (u v a b : Site) : Prop :=
  P a b ∨ (attached P u v a ∧ attached P u v b)

lemma either_post (ha : a ∉ extra i j)
    (h : Path (wired i j S ∪ extra i j) a b) :
    Path (wired i j S) a b ∨ attached (Path (wired i j S)) (L i) (R i) a := by
  obtain ⟨h,p⟩ := h
  have h₀ := (mem_union.mp h).resolve_right ha
  induction p with
  | refl => exact .inl ⟨h₀,.refl⟩
  | @tail u v _ e ih =>
    rcases ih with q|q
    · rcases mem_union.mp e.2 with k|k
      · exact .inl ⟨h₀,q.2.tail ⟨e.1,k⟩⟩
      rcases extra_adjacent (path_rev q).1 k e.1 with t|t
      · exact .inr (.inl (path_chain q (path_rev (col_path (Or.inl rfl) t))))
      · exact .inr (.inr (path_chain q (path_rev (col_path (Or.inr rfl) t))))
    · exact .inr q

lemma to_left (h : attached (Path (wired i j S)) (L i) (R i) a) :
    Path (wired i j S ∪ extra i j) a (L i) := by
  rcases h with h|h
  · exact path_mono h (fun _ h => mem_union_left _ h)
  · exact path_chain (path_mono h (fun _ h => mem_union_left _ h)) (path_rev (bridge i j S))

theorem bridge_iff (ha : a ∉ extra i j) (hb : b ∉ extra i j) :
    Path (wired i j S ∪ extra i j) a b ↔ joined (Path (wired i j S)) (L i) (R i) a b := by
  constructor
  · intro k
    by_cases p : Path (wired i j S) a b
    · exact .inl p
    exact .inr ⟨(either_post ha k).resolve_left p,
      (either_post hb (path_rev k)).resolve_left (fun h => p (path_rev h))⟩
  · rintro (q|⟨q,r⟩)
    · exact path_mono q fun _ h => mem_union_left _ h
    · exact path_chain (to_left q) (path_rev (to_left r))

lemma NC.congr {P Q : Site → Site → Prop} (h : NC P)
    (e : ∀ a ∈ touches, ∀ b ∈ touches, P a b ↔ Q a b) : NC Q := by
  intro a b c d hab hbc hcd hac hbd
  exact (e _ (port_mem a) _ (port_mem b)).mp
    (h a b c d hab hbc hcd ((e _ (port_mem a) _ (port_mem c)).mpr hac)
      ((e _ (port_mem b) _ (port_mem d)).mpr hbd))

theorem touch_cover : ∀ w ∈ shape, neighbors w ⊆ shape ∪ touches := by decide +kernel

theorem contact (hs : Disjoint S shape) (ha : a ∈ S) (off : ¬ Path S a b)
    (on_ : Path (S ∪ shape) a b) : ∃ u ∈ touches, Path S a u := by
  suffices Path S a b ∨ ∃ u ∈ touches, Path S a u from this.resolve_left off
  obtain ⟨_,p⟩ := on_
  clear off
  induction p with
  | refl => exact .inl ⟨ha,.refl⟩
  | @tail u v _ e ih =>
    rcases ih with q|q
    · rcases mem_union.mp e.2 with k|k
      · exact .inl ⟨ha,q.2.tail ⟨e.1,k⟩⟩
      have r := touch_cover v k ((mem_neighbors_iff_adj _ _).mpr (adj_rev e.1))
      exact .inr ⟨u,(mem_union.mp r).resolve_left (disjoint_left.mp hs (path_rev q).1),q⟩
    · exact .inr q

end
end V4.Planar
