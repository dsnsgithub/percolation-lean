import SquareSite.V4.Intersections
namespace V4.Front
open Packed Net Route
variable {wf v u a : Vec} {p : Plan} {r k i j n q : ℕ} {P : Product}

def TileOK (P : Product) (n : ℕ) (a wf : Vec) (p : Plan) :=
  Checked (full p 750907 (P.db.n*n)) wf (P.efficient a) 675

def Segment (wf v : Vec) (start stop k : ℕ) :=
  ∀ r, start≤r → r<stop → Accept wf v r k

theorem tile_accept (check : TileOK P n a wf p) (good : Exhaustive P.db P.k)
    (depth : n≤2^P.depth) : Segment wf P.layout P.start (P.start+n) P.k := by
  intro r hr hr' d z R x hA hB h
  let i := r-P.start
  have e : r=P.start+i := by unfold i;omega
  have f : i<n := by omega
  have hi : i<2^P.depth := by omega
  rw [e] at h
  obtain ⟨u,hu,g⟩ := good R x hA hB
  have row : position P i u<P.db.n*n := by
    have t := Nat.mul_le_mul_left P.db.n f
    rw [Nat.mul_succ] at t
    unfold position; omega
  obtain ⟨l,hl,b⟩ := Checked.fullHit check row
  have C := (combined hi hu g z h a).shows
  have E := (ignore_expand _ _ _ _).shows C
  exact ⟨_,sel_lt _ _,l,hl,Same.shows (fun t ht => (b t ht).symm) E⟩

lemma Segment.add (h : Segment wf v i j k) (g : Segment wf v j q k) :
    Segment wf v i q k := by
  intro r hr hr'
  by_cases e : r<j
  · exact h r hr e
  exact g r (by omega) hr'

def Scope (wf v : Vec) (start stop : ℕ) :=
  ∀ r, start≤r → r<stop → ∃ k, Layout v r k ∧ Accept wf v r k

lemma Scope.add (h : Scope wf v i j) (g : Scope wf v j q) : Scope wf v i q := by
  intro r hr hr'
  by_cases e : r<j
  · exact h r hr e
  exact g r (by omega) hr'

lemma region (e : fullLayout v k i n = true) (hk : k≤12)
    (seg : Segment wf v i (i+n) k) : Scope wf v i (i+n) :=
  fun r l t => ⟨k,layout_sound e hk l t,seg r l t⟩

lemma short (wf v : Vec) (i j : ℕ) (hk : k<2) : Segment wf v i j k := by
  rintro _ _ _ _ _ _ x _ ⟨l,hl,b⟩ _
  obtain ⟨m,hm,_⟩ := x.first _ hl b
  omega

def Tiled (wf : Vec) := ∃ v a p, fits p v a ∧ Scope wf v 0 8484

theorem Tiled.caseOf (h : Tiled wf) (m : ℕ) (hm : m<65536) :
    ∃ o<8, ∃ v r k, Layout v r k ∧ Accept wf v r k ∧
      ∀ t<16, (occupied v t).testBit r=m.testBit (portAt o t) := by
  obtain ⟨v,a,p,w,e⟩ := h
  obtain ⟨o,ho,r,hr,b⟩ := w.find m hm
  obtain ⟨k,g,x⟩ := e r (Nat.zero_le _) hr
  exact ⟨o,ho,v,r,k,g,x,b⟩

end V4.Front
#print axioms V4.Front.tile_accept
