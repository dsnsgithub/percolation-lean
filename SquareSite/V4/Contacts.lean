import SquareSite.V4.Circular
open SquareSite Finset
namespace V4.Front
open Packed Net Route Planar
noncomputable section
set_option maxHeartbeats 1000000
variable {x : Site} {o i j k r t u : ℕ} {v : Vec} {f : ℕ → ℕ} {d : Board}

structure Fence (d : Board) (x : Site) (o : ℕ) (v : Vec) (r k : ℕ) (f : ℕ → ℕ) : Prop where
  angle : o<8
  frame : ∀ i, d.pt i = base x (act o i)
  ext : Disjoint d.ext (window x)
  layout : Layout v r k
  matchesAt : ∀ t<16, (occupied v t).testBit r=true ↔ face x o t ∈ d.ext
  center : ∀ i<k, f i<16 ∧ Holds v r i (f i) ∧
    ∀ u<16, Holds v r i u → f i=u ∨ adjacent (f i) u=true

def pin (x : Site) (o : ℕ) (f : ℕ → ℕ) (i : ℕ) := face x o (f i)

lemma Fence.rev (g : Fence d x o v r k f) : Fence d.rev x o v r k f :=
  ⟨g.angle,g.frame,g.ext,g.layout,g.matchesAt,g.center⟩

lemma Fence.path (g : Fence d x o v r k f) (hi : i<k) (ht : t<16) (p : Holds v r i t) :
    Path d.ext (pin x o f i) (face x o t) := by
  have h := g.center i hi
  have m (u) (hu : u<16) (y : Holds v r i u) : face x o u ∈ d.ext :=
    (g.matchesAt u hu).mp ((g.layout.opened hu).mpr ⟨i,hi,y⟩)
  refine near_path (m _ h.1 h.2.1) (m _ ht p) ?_
  exact (h.2.2 t ht p).imp (congrArg (face x o)) (face_near g.angle h.1 ht)

lemma Fence.member (g : Fence d x o v r k f) (hi : i<k) : pin x o f i ∈ d.ext :=
  (g.path hi (g.center i hi).1 (g.center i hi).2.1).1

lemma Fence.picked (g : Fence d x o v r k f) (hi : i<k) (hj : j<k) (e : i<j) :
    f i < f j :=
  g.layout.order i hi j hj e _ (g.center i hi).1 (g.center i hi).2.1
    _ (g.center j hj).1 (g.center j hj).2.1

lemma Fence.touch (g : Fence d x o v r k f) (hi : Has W i) {y : Site} (hy : y ∈ d.ext)
    (h : Near (d.pt i) y) : ∃ a<k, Hit v r a i ∧ Path d.ext (pin x o f a) y := by
  rw [g.frame] at h
  obtain ⟨t,ht,rfl,b⟩ := accessible g.angle hi g.ext hy h
  obtain ⟨a,ha,w⟩ := (g.layout.opened ht).mp ((g.matchesAt _ ht).mpr hy)
  exact ⟨a,ha,(Layout.touched _ _ _ _).mpr ⟨t,ht,w,b⟩,g.path ha ht w⟩

lemma Fence.contact (g : Fence d x o v r k f) (hi : Has W i) (hj : j<k) (h : Hit v r j i) :
    Link d.ext (pin x o f j) (d.pt i) := by
  obtain ⟨t,ht,w,b⟩ := (Layout.touched _ _ _ _).mp h
  exact .inr ⟨_,_,.inl rfl,g.path hj ht w,.inr (by rw [g.frame];exact (faces_into g.angle hi ht).mpr b)⟩

lemma Fence.mark (g : Fence d x o v r k f) {z : Site} (hz : z ∈ d.ext) (hi : Has W i) :
    d.mark z i ↔ ∃ a<k, Hit v r a i ∧ Path d.ext (pin x o f a) z := by
  constructor
  · intro h
    obtain ⟨y,p,q⟩ := Link.touch h hz
    obtain ⟨a,ha,b,w⟩ := g.touch hi (path_rev p).1 q
    exact ⟨a,ha,b,path_chain w (path_rev p)⟩
  rintro ⟨a,ha,h,e⟩
  exact (Link.of_path (path_rev e)).through e.1 (g.contact hi ha h)

lemma Fence.ends (g : Fence d x o v r k f) (z : d.Valid W) (hi : Has W i)
    (hj : Has W j) (ne : i≠j) (e : near i j ≠ true) :
    d.edge i j ↔ ∃ a<k, Hit v r a i ∧ ∃ b<k, Hit v r b j ∧ Path d.ext (pin x o f a) (pin x o f b) := by
  constructor
  · rintro (u|⟨p,q,c,h,d'⟩)
    · exact False.elim (u.elim (fun w => ne (z.inject _ _ hi hj w)) (fun w => e ((z.close _ _ hi hj).mpr w)))
    obtain ⟨a,ha,y,m⟩ := g.touch hi h.1 c
    obtain ⟨b,hb,t,n⟩ := g.touch hj (path_rev h).1 d'
    exact ⟨a,ha,y,b,hb,t,path_chain m (path_chain h (path_rev n))⟩
  rintro ⟨a,ha,y,b,hb,t,w⟩
  exact (g.contact hi ha y).symm.through w.1
    ((Link.of_path w).through (path_rev w).1 (g.contact hj hb t))

def actual (d : Board) (x : Site) (o : ℕ) (f : ℕ → ℕ) : Relation :=
  ⟨fun i => Path d.ext (pin x o f i) d.l,fun i => Path d.ext (pin x o f i) d.r,
    fun i j => Path d.ext (pin x o f i) (pin x o f j)⟩

lemma Fence.exterior (g : Fence d x o v r k f) (z : d.Valid W) (off : ¬d.final) :
    Exterior d v r k (actual d x o f) :=
  ⟨off,fun _ => g.mark z.left,fun _ => g.mark z.right,fun _ _ => g.ends z⟩

lemma Fence.outer (g : Fence d x o v r k f) {E : Site → Site → Prop}
    (a : Coherent E) (nc : Around E x) :
    Outer k (fun i j => E (pin x o f i) (pin x o f j)) := by
  intro i j l t ij jl lt ht
  exact a.order nc o _ _ _ _ (g.picked (by omega) (by omega) ij)
    (g.picked (by omega) (by omega) jl) (g.picked (by omega) ht lt) (g.center t ht).1

lemma Fence.legal (g : Fence d x o v r k f) (off : ¬d.final)
    (nc : Around (Planar.joined (Path d.ext) d.l d.r) x)
    (first : ∀ i<k, (actual d x o f).b i → ∃ j < i, (actual d x o f).a j) :
    Admits (actual d x o f) k := by
  refine ⟨fun _ hi => ⟨g.member hi,.refl⟩,fun _ _ _ _ => path_rev,
    fun _ _ _ _ _ _ => path_chain,?_,?_,?_,first,?_,?_⟩
  · exact fun _ _ p _ _ => ⟨fun h => path_chain h p,fun h => path_chain h (path_rev p)⟩
  · exact fun _ _ p _ _ => ⟨fun h => path_chain h p,fun h => path_chain h (path_rev p)⟩
  · exact fun _ _ p q => off (Link.of_path (path_chain (path_rev p) q))
  · exact g.outer (path_coherent _) (around_path g.ext)
  exact g.outer ((path_coherent _).join _ _) nc

end
end V4.Front
