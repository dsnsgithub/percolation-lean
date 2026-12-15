import SquareSite.V4.Shift

/-! The only nonconstant 21-bit responses needed are the legal diagrams.
One relation works for all masks, including changes on overlaps. -/
open SquareSite SquareSite.Comparison Finset
namespace V4.Planar
noncomputable section

abbrev Pairs := Finset (Site × Site)
abbrev rel (E : Pairs) (a b : Site) := (a,b) ∈ E

structure Legal (E : Pairs) (a b : Site) : Prop where
  valid : ValidPairs touches E
  left : rel E a a
  right : rel E b b
  apart : ¬rel E a b
  plain : NC (rel E)
  merged : NC (joined (rel E) a b)

def connect (E : Pairs) (a b : Site) (T : Finset Site) :=
  reduced shape (shape ∪ touches) E T a b

variable {i j : ℕ} {S T : Finset Site} {a b x u v : Site}

lemma exterior_join (hu : Path S u a) (hv : Path S v b) (ha : a ∈ touches)
    (hb : b ∈ touches) (y : Site) (hy : y ∈ touches) :
    attached (Path S) u v y ↔ attached (rel (exteriorPairs touches S)) a b y := by
  simp only [attached,rel,mem_exteriorPairs,ha,hb,hy,true_and]
  exact or_congr ⟨(path_chain · hu),(path_chain · (path_rev hu))⟩
    ⟨(path_chain · hv),(path_chain · (path_rev hv))⟩

lemma legal_of_paths (hs : Disjoint S shape)
    (off : ¬Path S u v) (nc : NC (joined (Path S) u v))
    (ha : a ∈ touches) (hb : b ∈ touches) (pa : Path S u a) (pb : Path S v b) :
    Legal (exteriorPairs touches S) a b := by
  refine ⟨valid_exterior _ _,mem_exteriorPairs.mpr ⟨⟨ha,ha⟩,(path_rev pa).1,.refl⟩,
    mem_exteriorPairs.mpr ⟨⟨hb,hb⟩,(path_rev pb).1,.refl⟩,?_,?_,?_⟩
  · exact fun g => off (path_chain pa (path_chain (mem_exteriorPairs.mp g).2 (path_rev pb)))
  · refine (noncrossing hs).congr ?_
    intro y hy z hz
    simp [rel,mem_exteriorPairs,hy,hz]
  · refine nc.congr ?_
    intro y hy z hz
    unfold joined
    apply or_congr
    · simp [rel,mem_exteriorPairs,hy,hz]
    · exact and_congr (exterior_join pa pb ha hb y hy) (exterior_join pa pb ha hb z hz)

lemma erase_shape : (shape ∪ touches) \ shape = touches := by
  ext a
  have h : a ∈ touches → a ∉ shape := fun g => disjoint_left.mp touches_disjoint g
  simp only [mem_sdiff,mem_union]
  tauto

theorem routing (hs : Disjoint S shape) (hu : u ∈ S) (hv : v ∈ S)
    (off : ¬Path S u v) (on_ : Path (S ∪ shape) u v)
    (nc : NC (joined (Path S) u v)) :
    ∃ a b, Legal (exteriorPairs touches S) a b ∧
      ∀ T ⊆ shape, Path (S ∪ T) u v ↔ connect (exteriorPairs touches S) a b T := by
  obtain ⟨a,ha,pa⟩ := contact hs hu off on_
  obtain ⟨b,hb,pb⟩ := contact hs hv (fun h => off (path_rev h)) (path_rev on_)
  refine ⟨a,b,legal_of_paths hs off nc ha hb pa pb,?_⟩
  intro T ht
  have p : Path (S ∪ T) u a := path_mono pa fun _ h => mem_union_left _ h
  have q : Path (S ∪ T) v b := path_mono pb fun _ h => mem_union_left _ h
  have r := interface_reduced subset_union_left touch_cover (mem_union_right _ ha)
    (mem_union_right _ hb) hs ht
  rw [erase_shape] at r
  apply Iff.trans _ r
  exact ⟨fun h => path_chain (path_rev p) (path_chain h q),
    fun h => path_chain p (path_chain h (path_rev q))⟩

lemma join_shift (x : Site) :
    joined (Path (shift (-x) S)) (-x+u) (-x+v) a b ↔ joined (Path S) u v (x+a) (x+b) := by
  simp only [joined,attached,sh_path_iff x (S:=shift (-x) S),sh_pos,add_neg_cancel_left]

theorem joined_nc (h : interior i j x) (hs : Disjoint S (window x)) :
    NC (joined (Path (shift (-x) (wired i j S))) (-x+L i) (-x+R i)) := by
  have wd := wire_external hs (inner_win h)
  have ex : Disjoint (extra i j) (window x) := (extra_separate _ _).mono_right (inner_win h)
  have d := sh_disjoint (-x) (disjoint_union_left.mpr ⟨wd,ex⟩)
  rw [← sh_shape x,sh_neg] at d
  refine (noncrossing d).congr ?_
  intro a ha b hb
  rw [join_shift]
  have h₁ (w : Site) (hw : w ∈ touches) : x+w ∉ extra i j :=
    fun g => disjoint_left.mp (extra_separate i j) g (inner_touch h (in_shift.mpr hw))
  rw [← bridge_iff (h₁ a ha) (h₁ b hb)]
  simpa using (sh_path_iff x (S:=shift (-x) (wired i j S ∪ extra i j)) (a:=a) (b:=b))

theorem expose (h : interior i j x) (hs : Disjoint S (window x))
    (off : ¬Cross i j S) (on_ : Cross i j (S ∪ window x)) :
    ∃ E a b, Legal E a b ∧ ∀ T ⊆ shape, Cross i j (S ∪ shift x T) ↔ connect E a b T := by
  let W := shift (-x) (wired i j S)
  have hw : Disjoint W shape := by
    have d := sh_disjoint (-x) (wire_external hs (inner_win h))
    rwa [← sh_shape x,sh_neg] at d
  have o : ¬ Path W (-x+L i) (-x+R i) :=
    fun g => off (of_wire ((sh_path_iff (-x)).mpr g))
  have e (T : Finset Site) (ht : T ⊆ shape) :
      Cross i j (S ∪ shift x T) ↔ Path (W ∪ T) (-x+L i) (-x+R i) := by
    have sub := sh_mono x ht
    rw [sh_shape] at sub
    rw [wired_iff (sub.trans (inner_win h)),sh_path_iff (-x),sh_union,sh_neg]
  rw [← sh_shape] at on_
  obtain ⟨a,b,ok,f⟩ := routing hw (in_shift.mpr (posts i j S).1) (in_shift.mpr (posts i j S).2)
    o ((e shape Subset.rfl).mp on_) (joined_nc h hs)
  exact ⟨_,a,b,ok,fun T ht => (e T ht).trans (f T ht)⟩

end
end V4.Planar
#print axioms V4.Planar.expose
