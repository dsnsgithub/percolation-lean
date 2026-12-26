import SquareSite.V4.Normalize
namespace V4.Net
open Packed Route Planar
noncomputable section
set_option maxHeartbeats 700000
variable {d : Board} {g : Field} {r s t k i j n : ℕ} {u v f : Vec}

structure Iso (s t : ℕ) (f : Vec) : Prop where
  into : ∀ i, Has s i → Has t (f i)
  onto : ∀ j, Has t j → ∃ i, Has s i ∧ f i=j
  inj : ∀ i j, Has s i → Has s j → f i=f j → i=j
  nearby : ∀ i j, Has s i → Has s j → near (f i) (f j) = near i j

lemma identity (s : ℕ) : Iso s s idMap :=
  ⟨fun _ h => h,fun i h => ⟨i,h,rfl⟩,fun _ _ _ _ h => h,fun _ _ _ _ => rfl⟩

lemma Iso.valid (p : Iso s t f) (a : d.Valid t) : (d.under f).Valid s :=
  ⟨a.left,a.right,fun i j hi hj h => p.inj i j hi hj (a.inject _ _ (p.into _ hi) (p.into _ hj) h),
    fun i j hi hj => by rw [← p.nearby i j hi hj];exact a.close _ _ (p.into _ hi) (p.into _ hj)⟩

lemma Iso.live (p : Iso s t f) : (d.under f).live s ↔ d.live t := by
  have m (z) : (d.under f).meets s z ↔ d.meets t z := by
    constructor
    · rintro ⟨i,hi,e⟩
      exact ⟨_,p.into i hi,e⟩
    rintro ⟨j,hj,e⟩
    obtain ⟨i,hi,rfl⟩ := p.onto j hj
    exact ⟨i,hi,e⟩
  rw [Board.live,m,m];rfl

lemma Key.expand (h : Key v r t d) (valid : d.Valid t) (live : d.live t) (p : Iso s t f)
    (hr : r<n) : Rep ((raw v f).expand (mask n)) r s (d.under f) := by
  have a (i : ℕ) (hi : Has s i) : ((raw v f).a i).testBit r = true ↔ d.A (f i) := by
    have t := p.into i hi
    exact (h.left _ t.1).trans (by simp [t,live])
  have b (i : ℕ) (hi : Has s i) : ((raw v f).b i).testBit r = true ↔ d.B (f i) := by
    have t := p.into i hi
    exact (h.right _ t.1).trans (by simp [t,live])
  refine ⟨iff_of_false (by simp [Field.expand,raw]) live.1,fun _ => a,fun _ => b,?_⟩
  intro _ i j hi hj ne ai aj
  have y := p.into i hi
  have z := p.into j hj
  change (if near i j then mask n else Nat.lor ((raw v f).e i j)
    ((raw v f).within i j)).testBit r = true ↔ d.edge (f i) (f j)
  by_cases e : near i j = true
  · rw [ite_eq_left e,mask_bit,decide_eq_true hr]
    exact iff_of_true rfl (.inl (.inr ((valid.close _ _ y z).mp ((p.nearby i j hi hj).trans e))))
  rw [ite_eq_right e,Nat.lor_eq,Nat.testBit_or,Bool.or_eq_true,Field.within,Nat.lor_eq,
    Nat.land_eq,Nat.land_eq,Nat.testBit_or,Nat.testBit_and,Nat.testBit_and,
    Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true,a i hi,a j hj,b i hi,b j hj]
  change (v (50+25*f i+f j)).testBit r = true ∨ d.group (f i) (f j) ↔ _
  rw [h.edge _ y.1 _ z.1]
  constructor
  · exact fun m => m.elim (fun q => q.2.2.2.2.2.1) valid.sameEdge
  intro edge
  by_cases m : d.group (f i) (f j)
  · exact .inr m
  exact .inl ⟨y,z,fun v => ne (p.inj i j hi hj v),fun u => e ((p.nearby i j hi hj).symm.trans u),
    live,edge,ai,aj,m⟩

lemma ignore_expand (g : Field) (m s r : ℕ) : Same ((g.expand m).out s) r (g.out s) r := by
  refine Same.of_parts (fun i hi => by rw [outA hi,outA hi];rfl)
    (fun i hi => by rw [outB hi,outB hi];rfl) ?_
  intro i hi j hj
  rw [outE hi hj,outE hi hj,Field.edge,Field.edge]
  split
  · rename_i a
    have e : near i j = false := by rw [Bool.and_eq_true] at a; simpa using a.2
    simp only [Field.expand,e,Bool.false_eq_true,ite_false,Field.within,Field.live,Nat.land_eq,
      Nat.lor_eq,Nat.testBit_and,Nat.testBit_or,minus_bit]
    generalize ((g.a i).testBit r && (g.a j).testBit r || (g.b i).testBit r && (g.b j).testBit r) = w
    cases w <;> simp
  rfl

def EmptyA (g : Field) (r s : ℕ) := ∀ i, Has s i → (g.a i).testBit r = false

lemma Blank.emptyA (h : Blank v r) (p : Iso s t f) (m : ℕ) :
    EmptyA ((raw v f).expand m) r s :=
  fun i hi => h (f i) (lt_of_lt_of_le (p.into i hi).1 (by decide))

lemma EmptyA.grow (h : EmptyA g r s) (p : Delete s t k) : EmptyA (g.openAt k) r t := by
  intro i hi
  simp [Field.openAt,Nat.testBit_or,Nat.testBit_and,h _ (p.sub i hi),h k p.1]

lemma EmptyA.blank (h : EmptyA g r s) : Blank (g.out s) r := by
  have z : (g.live s).testBit r = false := by
    apply Bool.eq_false_iff.mpr
    intro e
    rw [Field.live,minus_bit,Nat.land_eq,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true,merge_bit] at e
    obtain ⟨i,hi,m⟩ := e.1.1
    unfold getB keep at m
    split at m
    · rename_i y
      rw [h _ ⟨hi,y⟩] at m; contradiction
    simp at m
  intro k hk
  unfold Field.out
  split
  · simp [Field.sortA,Nat.testBit_and,z,apply_ite (fun x : ℕ => x.testBit r)]
  split
  · simp [Field.sortB,Nat.testBit_and,z,apply_ite (fun x : ℕ => x.testBit r)]
  simp [Field.edge,Nat.testBit_and,z,apply_ite (fun x : ℕ => x.testBit r)]

theorem Shows.change (h : Shows v r t d) (valid : d.Valid t) (p : Iso s t f)
    (hr : r<n) : Shows ((raw v f).out s) r s (d.under f) := by
  apply (ignore_expand _ (mask n) _ _).shows
  by_cases l : d.live t
  · rcases h with h|h
    · exact (h.expand valid l p hr).shows
    exact (shows_rev (d:=d.under f)).mp (h.expand valid.rev ((Board.live_rev _ _).mpr l) p hr).shows
  exact .inl (((h.blank l).emptyA p (mask n)).blank.key (fun e => l (p.live.mp e)))

end
end V4.Net
