import SquareSite.V4.Exposure
open SquareSite SquareSite.Comparison Finset
namespace V4.Planar
noncomputable section
variable {S T : Finset Site} {x y u v z a b : Site}

/-- A walk whose internal vertices must be open. Its endpoints are free. -/
def Near (x y : Site) := x=y ∨ Adj x y
def Link (S : Finset Site) (x y : Site) :=
  Near x y ∨ ∃ a b, Near x a ∧ Path S a b ∧ Near y b

lemma Near.symm (h : Near x y) : Near y x :=
  h.elim (fun e => .inl e.symm) (fun e => .inr (adj_rev e))

lemma Link.refl (S : Finset Site) (x : Site) : Link S x x := .inl (.inl rfl)

lemma Link.symm (h : Link S x y) : Link S y x := by
  rcases h with h | ⟨a,b,e,p,f⟩
  · exact .inl (Near.symm h)
  exact .inr ⟨b,a,f,path_rev p,e⟩

lemma Link.mono (h : Link S x y) (e : S ⊆ T) : Link T x y := by
  rcases h with h | ⟨a,b,l,p,r⟩
  · exact .inl h
  exact .inr ⟨a,b,l,path_mono p (fun _ hx => e hx),r⟩

lemma Link.of_path (p : Path S x y) : Link S x y := .inr ⟨x,y,.inl rfl,p,.inl rfl⟩

lemma near_path (hu : u ∈ S) (hv : v ∈ S) (h : Near u v) : Path S u v := by
  rcases h with rfl | h
  · exact ⟨hu,.refl⟩
  exact ⟨hu,Relation.ReflTransGen.refl.tail ⟨h,hv⟩⟩

lemma Link.touch (h : Link S u x) (hu : u ∈ S) : ∃ a, Path S u a ∧ Near x a := by
  rcases h with h | ⟨a,b,l,p,r⟩
  · exact ⟨u,⟨hu,.refl⟩,Near.symm h⟩
  exact ⟨b,path_chain (near_path hu p.1 l) p,r⟩

lemma Link.to_path (h : Link S u v) (hu : u ∈ S) (hv : v ∈ S) : Path S u v := by
  obtain ⟨a,p,e⟩ := h.touch hu
  exact path_chain p (near_path (path_rev p).1 hv (Near.symm e))

lemma Link.through (h : Link S x u) (hu : u ∈ S) (f : Link S u y) : Link S x y := by
  obtain ⟨a,p,e⟩ := h.symm.touch hu
  obtain ⟨b,q,g⟩ := f.touch hu
  exact .inr ⟨a,b,e,path_chain (path_rev p) q,g⟩

lemma cut_path (p : Path (insert z S) x y) :
    Path S x y ∨ Link S x z ∧ Link S y z := by
  obtain ⟨ho,hp⟩ := p
  induction hp with
  | refl =>
    rcases mem_insert.mp ho with rfl | h
    · exact .inr ⟨Link.refl _ _,Link.refl _ _⟩
    exact .inl ⟨h,.refl⟩
  | @tail a b hp e ih =>
    rcases mem_insert.mp e.2 with g | g
    · subst b
      refine .inr ⟨?_,Link.refl _ _⟩
      rcases ih with h|h
      · exact (Link.of_path h).through (path_rev h).1 (.inl (.inr e.1))
      exact h.1
    rcases ih with h|h
    · exact .inl ⟨h.1,h.2.tail ⟨e.1,g⟩⟩
    refine .inr ⟨h.1,?_⟩
    rcases mem_insert.mp ((path_rev (show Path (insert z S) x a from ⟨ho,hp⟩)).1) with rfl|ha
    · exact .inl (.inr (adj_rev e.1))
    exact Link.through (.inl (.inr (adj_rev e.1))) ha h.2

lemma link_insert :
    Link (insert z S) x y ↔ Link S x y ∨ Link S x z ∧ Link S y z := by
  constructor
  · rintro (h|⟨a,b,l,p,r⟩)
    · exact .inl (.inl h)
    rcases cut_path p with h|h
    · exact .inl (.inr ⟨a,b,l,h,r⟩)
    have extend (u v : Site) (hv : v ∈ insert z S) (f : Near u v) (q : Link S v z) :
        Link S u z := by
      rcases mem_insert.mp hv with rfl|g
      · exact .inl f
      exact Link.through (.inl f) g q
    exact .inr ⟨extend _ _ p.1 l h.1,extend _ _ (path_rev p).1 r h.2⟩
  rintro (h|⟨h,f⟩)
  · exact h.mono (subset_insert _ _)
  exact (h.mono (subset_insert _ _)).through (mem_insert_self _ _) (f.symm.mono (subset_insert _ _))

lemma Link.contact (h : Link (S ∪ T) x y) (off : ¬ Link S x y) :
    ∃ z ∈ T, Link S x z := by
  induction T using Finset.induction_on generalizing y with
  | empty => exact False.elim (off (by simpa using h))
  | @insert z T _ ih =>
    rw [union_insert,link_insert] at h
    rcases h with h|h
    · obtain ⟨a,ha,g⟩ := ih h off
      exact ⟨a,mem_insert_of_mem ha,g⟩
    by_cases e : Link S x z
    · exact ⟨z,mem_insert_self _ _,e⟩
    obtain ⟨a,ha,g⟩ := ih h.1 e
    exact ⟨a,mem_insert_of_mem ha,g⟩

end
end V4.Planar
