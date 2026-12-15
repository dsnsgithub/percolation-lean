import SquareSite.V4.Grant
namespace V4.Packed
open Finset
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option exponentiation.threshold 60000
variable {b : Book} {r n i c t j : ℕ} {v : List ℕ}
variable {a : Claim} {f : ℕ → EdgeProg} {m : ℕ → Mat}

def vecRow (v : Vec) (r j : ℕ) := word 112 r (v j)
structure SoundVec (v : Vec) : Prop where
  packed_eq : ∀ i<72, v i = pack 112 256 (fun r => vecRow v r i)
  bound : ∀ r<256, ∀ i<72, vecRow v r i ≤ 2^16

lemma pivot_good (h : checkPivot 256 v = true) : SoundVec (pivotAt v) := by
  rw [checkPivot,Bool.and_eq_true,Nat.beq_eq] at h
  have e (i : ℕ) (hi : i<72) :
      pivotAt v i &&& pack 112 256 (fun _ => 2^16-1) = pivotAt v i := by
    have l : i<v.length := by rw [h.1]; exact hi
    have a := all_spec h.2 (List.getElem_mem l)
    rw [Nat.beq_eq,Nat.land_eq,repeat_ok (by decide),mask_eq] at a
    have m : Nat.mul (pack 112 256 (fun _ => 1)) (2^16-1) =
        pack 112 256 (fun _ => 2^16-1) := by
      change pack 112 256 (fun _ => 1) * (2^16-1) = _
      rw [mul_comm,pack_mul];simp
    rw [m] at a
    simpa [pivotAt,List.getD,l] using a
  have lim : ∀ _j< (256:ℕ), 2^16-1 < (2:ℕ)^112 := fun _ _ => by decide
  constructor
  · intro i hi
    exact packed (lt_of_le_of_lt ((le_of_eq (e i hi).symm).trans Nat.and_le_right) (pack_lt lim))
  · intro r hr i hi
    have z := masked (e i hi) 112 r
    rw [word_pack (f:=fun _ => 2^16-1) lim hr] at z
    exact z.trans (Nat.sub_le _ _)

def Thin (c : ℕ) : Prop := ∀ j<5, word 72 j (cost c) ≤ 2^44

lemma edge_bound {a d : Vec} (h : ∀ j<72, a j ≤ 2^16)
    (g : ∀ j<5, d j ≤ 2^38) (hc : Thin c) (w : ℕ) :
    dot 72 w 72 a + dot 72 (cost c) 5 d < 2^(112-1) := by
  have z : dot 72 (cost c) 5 d ≤ 5*(2^44*2^38) := by
    refine le_trans (sum_le_sum (g:=fun _ => 2^44*2^38) ?_) ?_
    · intro i hi
      exact Nat.mul_le_mul (hc i (mem_range.mp hi)) (g i (mem_range.mp hi))
    simp
  exact lt_of_le_of_lt (Nat.add_le_add (dot_bound a h) z) (by decide)

lemma compare_edge {p q h d : Vec} {H D : ℕ → Vec} (z : under 256 p q h d c = true)
    (hp : SoundVec p) (hq : SoundVec q) (hc : Thin c)
    (h₁ : ∀ j<5, h j = pack 112 256 (fun i => H i j))
    (h₂ : ∀ j<5, d j = pack 112 256 (fun i => D i j))
    (b₁ : ∀ i<256, ∀ j<5, H i j ≤ 2^38)
    (b₂ : ∀ i<256, ∀ j<5, D i j ≤ 2^38) (hr : r<256) :
    dot 72 (rightPivot c) 72 (vecRow q r) + dot 72 (cost c) 5 (H r) ≤
    dot 72 (leftPivot c) 72 (vecRow p r) + dot 72 (cost c) 5 (D r) := by
  let x := fun i => dot 72 (rightPivot c) 72 (vecRow q i) + dot 72 (cost c) 5 (H i)
  let y := fun i => dot 72 (leftPivot c) 72 (vecRow p i) + dot 72 (cost c) 5 (D i)
  change le 256 112 (dots 72 q (rightPivot c) 72 + dots 72 h (cost c) 5)
    (dots 72 p (leftPivot c) 72 + dots 72 d (cost c) 5) = true at z
  rw [dots_pack 72 112 _ _ _ q (vecRow q) hq.packed_eq,dots_pack 72 112 _ _ _ h H h₁,
      dots_pack 72 112 _ _ _ p (vecRow p) hp.packed_eq,dots_pack 72 112 _ _ _ d D h₂,
      pack_add,pack_add] at z
  exact le_sound (n:=256) (w:=112) (f:=x) (g:=y) (by decide)
    (fun i hi => edge_bound (hq.bound i hi) (b₁ i hi) hc _)
    (fun i hi => edge_bound (hp.bound i hi) (b₂ i hi) hc _) z hr

lemma extract_edge {x y : Parts} (h : edges f a x y n = true)
    (ht : t<n) : f t 256 (pivotP a t) (pivotQ a t) (combined x y t) (baseline x y) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [edges,Bool.and_eq_true] at h
    by_cases e : t=n
    · subst t
      exact h.1
    exact ih h.2 (by omega)

def edgeIneq (b : Book) (a : Claim) (r t c : ℕ) :=
    dot 72 (rightPivot c) 72 (vecRow (pivotQ a t) r) + dot 72 (cost c) 5 (joint b a.a a.b r t) ≤
    dot 72 (leftPivot c) 72 (vecRow (pivotP a t) r) + dot 72 (cost c) 5 (flat b a.a a.b r)

set_option maxHeartbeats 600000 in
theorem Secured.scalar (hb : Capped b) (hf : ∀ i, f i = edgeM (m i))
    (h : Secured b f a) (hr : r<256) (ht : t<58) (hc : c ∈ m t) (thin : Thin c) :
    edgeIneq b a r t c := by
  obtain ⟨x,y,h⟩ := h
  rw [scanEdge,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Nat.beq_eq,Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := h
  have g := extract_edge h₅ ht
  rw [hf t,edgeM] at g
  have p := pivot_good h₃
  have q := pivot_good h₄
  have hp : SoundVec (pivotP a t) := by unfold pivotP; split <;> assumption
  have hq : SoundVec (pivotQ a t) := by unfold pivotQ; split <;> assumption
  rw [edgeIneq,← h₁,← h₂]
  exact compare_edge (p:=pivotP a t) (q:=pivotQ a t)
    (h:=combined (plane x.val) (plane y.val) t) (d:=baseline (plane x.val) (plane y.val))
    (H:=fun i => joint b x.key y.key i t) (D:=flat b x.key y.key) (all_spec g hc)
    hp hq thin (fun _ hk => combined_eq hb x y ht hk) (fun k _ => baseline_eq hb x y k)
    (fun _ hi _ hk => combined_max hb x y hi ht hk)
    (fun _ hi k _ => baseline_max hb x y hi k) hr

end V4.Packed
#print axioms V4.Packed.Secured.scalar
