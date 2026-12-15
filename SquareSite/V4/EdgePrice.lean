import SquareSite.V4.Labeling
open SquareSite
namespace V4.Net
open Packed Route
noncomputable section
set_option maxHeartbeats 900000
variable {d : Board} {D : Sheet} {r i s : ℕ} {v : Vec} {p : Plan} {k : Step} {z : ℝ}
  {book : Book} {f : ℕ → EdgeProg} {ρ : Site → ℝ} {m : ℕ → Mat}

def EdgePrice (D : Sheet) (book : Book) (k : Step) (s : ℕ) (z : ℝ) :=
  ∀ d : Board, d.Valid H → Known D d → ∀ ρ : Site → ℝ,
    (∀ i, Has H i → ρ (d.pt i) = k.p z (decide (i%2=0))) →
    fee book s z true (name D d) + fee book s z false (name D (d.under flipX)) ≤
      -driftSign s * d.expect ρ 12 + driftSign s * k.path.slope z * d.expect ρ 17

lemma labels_small (idx : Index D) (a : pairClaims D v p) (cl : Claims book f v)
    (cap : Capped book) (d : Board) : name D d < 200102 := by
  by_cases h : Known D d
  · obtain ⟨i,hi,g⟩ := h
    obtain ⟨c,r,hr,t,b⟩ := assigned a cl hi
    rw [idx.found hi g,← low_label D i,b.left]
    exact secured_bound cap t hr
  rw [name,dite_eq_right h]
  decide

theorem exact_prices (idx : Index D) (a : pairClaims D v p) (cl : Claims book f v)
    (cap : Capped book) (hf : ∀ i, f i = edgeM (m i)) (hk : k.Valid) (hs : s<58)
    (h : checkH k (Nat.ble s 40) (m s) = true) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    EdgePrice D book k s z := by
  rintro d valid ⟨i,hi,g⟩ ρ rates
  obtain ⟨c,r,hr,t,b⟩ := assigned a cl hi
  have bound := secured_pays cap hf t hk hs h hz hr
  rw [edgePays,← b.left,← b.right,low_label,high_label] at bound
  rw [idx.found hi g,idx.x hi g valid]
  have money (l : ℕ) (hl : l<2) (A : Bool) (ha : A = decide (l=0)) (x : Vec)
      (e : ∀ a<8, ∀ b<9, x (9*a+b) = tally D.counts i l a b) :
      pivotValue k z A x = d.expect ρ (mid l) := by
    have o := counts_order hl
    have w := (idx.built.counted g valid hi hl (k.p z A) (k.p z (!A))
      (le_of_eq o.1) (le_of_eq o.2)).2
    rw [o.1,o.2] at w
    refine (total_value e).trans (w.trans (walk_expect valid hl ?_).symm)
    intro j hj
    rw [rates j hj,ha,rateAt]
    have u : j%2=0 ∨ j%2=1 := by omega
    interval_cases l <;> rcases u with u|u <;> simp [u]
  have x : pivotValue k z true (vecRow (pivotAt c.u) r) = d.expect ρ 12 := by
    apply money 0 (by decide) true rfl
    intro a ha b' hb
    rw [← b.low _ (by omega),← count_eq,mul_zero,zero_add]
  have y : pivotValue k z false (vecRow (pivotAt c.v) r) = d.expect ρ 17 := by
    apply money 1 (by decide) false rfl
    intro a ha b' hb
    rw [← b.high _ (by omega),← count_eq]
    rw [show 900+12*(9*a+b')=36+12*(72*1+(9*a+b')) by omega]
  rwa [x,y] at bound

end
end V4.Net
#print axioms V4.Net.exact_prices
