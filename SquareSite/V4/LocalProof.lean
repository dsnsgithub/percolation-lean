import SquareSite.V4.Directional
open SquareSite SquareSite.Comparison Finset
namespace V4.Front
open Net Planar Packed
noncomputable section
set_option maxHeartbeats 1200000
variable {x : Site} {S : Finset Site} {d : Board} {i j : ℕ}

lemma live_frame (h : interior i j x) (q : ¬Quiet i j S (window x)) :
    (frame i j S (base x)).live W := by
  let d := frame i j S (base x)
  obtain ⟨on_,off⟩ := not_imp.mp q
  have t : d.patch W=window x := base_win x
  have hn : ¬d.final := fun g => off (of_wire (Link.to_path g (posts i j S).1 (posts i j S).2))
  apply Board.live_of_final (T:=window x) (by rw [show (frame i j S (base x)).patch W=window x from t]) hn
  exact Link.of_path ((wired_iff (inner_win h)).mp on_)

namespace Rules
variable (r : Rules)

lemma four (g : Posed x d) (h : interior r.i r.j x) (T : Finset Site) :
    (∑ t ∈ range 4, r.side x (toward d t) T) =
    4 * score (rect r.i r.j) r.F r.speed r.field x T := by
  have sub : neighbors x ⊆ rect r.i r.j := by
    intro y hy
    exact h (around_mono _ (by decide : 1≤6) (adj_bound ((mem_neighbors_iff_adj _ _).mp hy)))
  have eq : (∑ y ∈ neighbors x, r.field x y T) = ∑ y ∈ rect r.i r.j, r.field x y T :=
    sum_subset sub fun _ _ n => r.outside (fun a => n ((mem_neighbors_iff_adj _ _).mpr a)) _
  rw [← g.directions,sum_image g.once] at eq
  simp only [side,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat,
    ← mul_sum,eq,score,mul_add]

lemma priced (g : Posed x d) (b : d.Valid W) (a : d.live W)
    (l : SameExt d (frame r.i r.j S (base x))) (h : interior r.i r.j x)
    (e : Disjoint S (window x)) {n : ℕ} (hn : n<750907) (shown : Shows (atN r.wf) n W d) :
    0 ≤ r.evaluate x S := by
  obtain ⟨known,nonneg⟩ := r.win d b a n hn shown
  have v : 0 ≤ ∑ t ∈ range 4, mean (window x).toList r.p
      (fun T => r.side x (toward d t) (S∪T)) := by
    refine (nonneg (isA x)).trans (sum_le_sum fun t ht => ?_)
    have lt := mem_range.mp ht
    have y := g.rotate lt
    have u : (rotated d t).Valid W := y.valid b.left b.right
    refine r.win_side y u ⟨l.sets,l.left,l.right⟩ h e ?_
    intro q hq
    have f := known (t*32+q) (by omega)
    rwa [subboard,show (t*32+q)/32=t by omega,show (t*32+q)%32=q by omega] at f
  rw [← mean_sum _ _ _ (fun t T => r.side x (toward d t) (S∪T))] at v
  simp only [r.four g h] at v
  rw [mean_scale] at v
  exact nonneg_of_mul_nonneg_right v (by norm_num)

lemma evaluate_ok (h : interior r.i r.j x) (e : Disjoint S (window x)) :
    0 ≤ r.evaluate x S := by
  by_cases q : Quiet r.i r.j S (window x)
  · rw [r.quiet_win q e]
  let d := frame r.i r.j S (base x)
  have val : d.Valid W := base_valid (posts r.i r.j S).1 (posts r.i r.j S).2 rfl
  have actv := live_frame h q
  obtain ⟨a,ha,b,hb,n,hn,t,g⟩ := admit_window r.cover (d:=d) rfl (wire_external e (inner_win h))
    val actv (around_join (joined_nc h e))
  exact r.priced g ((iso_act hb).valid ((iso_act ha).valid val))
    ((iso_act hb).live.mpr ((iso_act ha).live.mpr actv)) ⟨rfl,rfl,rfl⟩ h e hn t

theorem local_test : LocalTest r.i r.j r.p r.speed :=
  ⟨r.field,r.balanced,fun _ h _ e => r.evaluate_ok h e⟩

end Rules
end
end V4.Front
#print axioms V4.Front.Rules.local_test
