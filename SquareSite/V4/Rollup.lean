import SquareSite.V4.Leaves
import SquareSite.V4.Counting
namespace V4.Net
open Packed Route Planar Finset
noncomputable section
open Classical
set_option maxHeartbeats 1000000
variable {d : Board} {D : Sheet} {r l a b j n s : ℕ} {u v w : Vec} {L : List ℕ}

def rateAt (p q : ℝ) (l i : ℕ) := if i%2=l then p else q
def effect (d : Board) (l : ℕ) : ℝ := if d.sensitive (mid l) then 1 else 0
def walk (l : ℕ) (p q : ℝ) : List ℕ → Board → ℝ
  | [], d => (1-q)*effect d l + q*effect (d.put (mate l)) l
  | i::t, d => (1-rateAt p q l i)*walk l p q t d + rateAt p q l i*walk l p q t (d.put i)

def sameCount (l : ℕ) : List ℕ → ℕ
  | [] => 0
  | i::t => if i%2=l then sameCount l t+1 else sameCount l t
def oppCount (l : ℕ) : List ℕ → ℕ
  | [] => 1
  | i::t => if i%2=l then oppCount l t else oppCount l t+1

def Counted (v : Vec) (r l : ℕ) (p q : ℝ) (L : List ℕ) (d : Board) :=
  Limited (tally v r l) (sameCount l L) (oppCount l L) ∧
  total p q (sameCount l L) (oppCount l L) (tally v r l) = walk l p q L d

lemma leaf_score (m : Shows u r middle d) (z : d.Valid middle)
    (h : complete u v 1728 = true) (hl : l<2) (ha : a<8) (hb : b<9) :
    (tally v r l a b:ℝ) =
    if a=0 then if b=0 then effect d l else if b=1 then effect (d.put (mate l)) l else 0 else 0 := by
  rw [tally,last_digit h (by omega)]
  have f := last_bits m z hl ha hb
  let t := (lastAt u (72*l+(9*a+b))).testBit r
  have g : (t.toNat:ℝ) = if t=true then 1 else 0 := by cases t <;> rfl
  rw [g]
  unfold t
  simp only [f,effect]
  by_cases ha : a=0
  · by_cases hb : b=0
    · simp [hb,ha]
    by_cases hc : b=1 <;> simp [ha,hb,hc]
  simp [ha]

lemma counted_leaf (m : Shows u r middle d) (z : d.Valid middle)
    (h : complete u v 1728 = true) (hl : l<2) (p q : ℝ) : Counted v r l p q [] d := by
  have e := fun a ha b hb => leaf_score (a:=a) (b:=b) m z h hl ha hb
  rw [Counted,sameCount,oppCount]
  constructor
  · intro a ha b hb t
    have y := e a ha b hb
    split_ifs at y <;> try omega
    all_goals exact_mod_cast y
  rw [total,average,sum_eq_single_of_mem 0 (mem_range.mpr (by decide))]
  · rw [average,show 9=7+1+1 by decide,sum_range_succ',sum_range_succ']
    rw [sum_eq_zero (fun i hi => by
      have hx := mem_range.mp hi
      rw [e 0 (by decide) (i+1+1) (by omega)]
      simp)]
    simp [e 0 (by decide) 0 (by decide),e 0 (by decide) 1 (by decide),coin,walk]
    ring
  intro a ha h0
  rw [avg_zero _ _ _ (fun b hb => by rw [e a (mem_range.mp ha) b hb,ite_eq_right h0]),zero_mul]

lemma Counted.copy {p q : ℝ} {i : ℕ} (f : Counted u r l p q L d) (hl : l<2)
    (h : Equivalent v i u r) : Counted v i l p q L d := by
  refine ⟨fun a ha b hb t => (h.tally_eq hl ha hb).trans (f.1 a ha b hb t),?_⟩
  refine Eq.trans ?_ f.2
  apply avg_congr
  intro a ha
  exact avg_congr _ _ _ fun b hb => by rw [h.tally_eq hl ha hb]

theorem Verified.counted (cert : Verified D s L) (m : Shows D.graph r s d)
    (z : d.Valid s) (hr : r<D.n) (hl : l<2) (p q : ℝ)
    (sm : sameCount l L ≤ 7) (om : oppCount l L ≤ 8) : Counted D.counts r l p q L d := by
  induction cert generalizing d r with
  | base h => exact counted_leaf m z h hl _ _
  | @next D T s t j x y a b L del good rest ih =>
    have co : sameCount l L ≤ 7 ∧ oppCount l L ≤ 8 := by
      simp only [sameCount,oppCount] at sm om
      split at sm <;> split at om <;> omega
    obtain ⟨i,hi,e,f⟩ := good.shut.next m z del hr
    obtain ⟨u,hu,w,g⟩ := good.opened.next m z del hr
    have ec : Counted x r l p q L d := (ih e (z.take del false) hi co.1 co.2).copy hl f
    have eo : Counted y r l p q L (d.put j) := (ih w (z.take del true) hu co.1 co.2).copy hl g
    have k := fun a ha b hb => tally_add (a:=a) (b:=b) good.add r hl ha hb
    rw [Counted,walk,← ec.2,← eo.2]
    by_cases same : j%2=l
    · simp only [sameCount,oppCount,rateAt,same,ite_true] at sm om k ⊢
      exact incrementA _ _ (Nat.lt_of_succ_le sm) ec.1 eo.1 k
    simp only [sameCount,oppCount,rateAt,same,ite_false] at sm om k ⊢
    exact incrementB _ _ (Nat.lt_of_succ_le om) ec.1 eo.1 k

end
end V4.Net
