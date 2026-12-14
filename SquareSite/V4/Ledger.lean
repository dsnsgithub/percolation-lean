import SquareSite.V4.Concat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A bundle represents exactly the sum of the values at the displayed
addresses. Irrespective of the untrusted order in which the subtrees are
combined, every field is a sum of at most 24 entries. -/
open Finset
set_option exponentiation.threshold 60000
namespace V4.Packed

def Capped (b : Book) : Prop :=
  ∀ i < 200102, b i < 2^(56*1024) ∧ ∀ j < 1024, word 56 j (b i) ≤ 2^37

def legalTags (r ids : ℕ) := ∀ j < r, word 18 j ids < 200102
def amount (b : Book) (r ids j : ℕ) :=
  ∑ i ∈ range r, word 56 j (b (word 18 i ids))

variable {b : Book} {r s n m k x t u v w i j : ℕ}

lemma amount_le (hb : Capped b) (hk : legalTags r k) (hj : j<1024) :
    amount b r k j ≤ r*2^37 := by
  apply le_trans (sum_le_sum (g:=fun _ => 2^37) (fun i (hi : i ∈ range r) =>
    (hb _ (hk i (mem_range.mp hi))).2 j hj))
  simp

lemma amount_ok (hb : Capped b) (hk : legalTags r k) (hr : r≤24) :
    ∀ j<1024, amount b r k j < 2^56 := by
  intro j hj
  exact lt_of_le_of_lt ((amount_le hb hk hj).trans (Nat.mul_le_mul_right _ hr)) (by decide)

lemma tag_append (hk : k < 2^(18*r)) (ha : legalTags r k) (hb : legalTags s u) :
    legalTags (r+s) (cat k u (18*r)) := by
  intro j hj
  by_cases h : j<r
  · rw [word_cat_left hk h]
    exact ha _ h
  rw [show j=r+(j-r) by omega,word_cat_right hk]
  exact hb _ (by omega)

lemma sum_append (hk : k < 2^(18*r)) (b : Book) (s u j : ℕ) :
    amount b (r+s) (cat k u (18*r)) j = amount b r k j + amount b s u j := by
  rw [amount,Finset.sum_range_add]
  congr 1
  · unfold amount
    exact sum_congr rfl fun i hi => by rw [word_cat_left hk (mem_range.mp hi)]
  · simp only [amount,word_cat_right hk]

structure Line (b : Book) (r k x : ℕ) : Prop where
  short : k < 2^(18*r)
  ids : legalTags r k
  money : x = pack 56 1024 (amount b r k)

lemma Line.small (hb : Capped b) (line : Line b r k x) (hr : r≤24) : x < 2^57344 := by
  rw [line.money]
  exact pack_lt (amount_ok hb line.ids hr)

lemma Line.read (hb : Capped b) (line : Line b r k x) (hr : r≤24) (hj : j<1024) :
    word 56 j x = amount b r k j := by
  rw [line.money,word_pack (amount_ok hb line.ids hr) hj]

lemma Line.one (hb : Capped b) (hk : k<200102) : Line b 1 k (b k) := by
  have h : k < 2^18 := by omega
  refine ⟨by simpa using h,?_,?_⟩
  · intro j hj
    rw [show j=0 by omega,word_zero h]
    exact hk
  · have e : amount b 1 k = fun j => word 56 j (b k) := by
      funext j
      simp only [amount,Finset.range_one,sum_singleton,word_zero h]
    rw [e]
    exact packed (hb k hk).1

lemma Line.add (a : Line b r k x) (e : Line b s u v) :
    Line b (r+s) (cat k u (18*r)) (x+v) := by
  refine ⟨cat_strict a.short e.short,tag_append a.short a.ids e.ids,?_⟩
  rw [a.money,e.money,pack_add]
  exact pack_congr fun i _ => (sum_append a.short b s u i).symm

structure Sheet (b : Book) (r n k x : ℕ) : Prop where
  keys : k < 2^(18*r*n)
  vals : x < 2^(57344*n)
  lines : ∀ i < n, Line b r (word (18*r) i k) (word 57344 i x)

lemma Line.sheet (hb : Capped b) (h : Line b r k x) (hr : r≤24) : Sheet b r 1 k x := by
  refine ⟨by simpa using h.short,by simpa using h.small hb hr,?_⟩
  intro i hi
  rw [show i=0 by omega,word_zero h.short,word_zero (h.small hb hr)]
  exact h

lemma Sheet.one (h : Sheet b r 1 k x) : Line b r k x := by
  have g := h.lines 0 (by decide)
  have a := h.keys
  have c := h.vals
  rw [mul_one] at a c
  rwa [word_zero a,word_zero c] at g

lemma Sheet.stack (a : Sheet b r n k x) (e : Sheet b r m u v) :
    Sheet b r (n+m) (cat k u (18*r*n)) (cat x v (57344*n)) := by
  refine ⟨cat_strict a.keys e.keys,cat_strict a.vals e.vals,?_⟩
  intro i hi
  by_cases h : i<n
  · rw [word_cat_left a.keys h,word_cat_left a.vals h]
    exact a.lines _ h
  rw [show i=n+(i-n) by omega,word_cat_right a.keys,word_cat_right a.vals]
  exact e.lines _ (by omega)

lemma Build.correct (hb : Capped b) (h : Build b r n k x) (hr : r≤24) : Sheet b r n k x := by
  induction h with
  | atom l y hl he =>
    rw [← he]
    rw [Nat.ble_eq] at hl
    exact (Line.one hb (show l < 200102 by omega)).sheet hb hr
  | @add r s i j x y a e ha he =>
    change r+s ≤ 24 at hr
    exact ((ha (by omega)).one.add (he (by omega)).one).sheet hb hr
  | pile a e ha he => exact (ha hr).stack (he hr)

lemma Batch.good (hb : Capped b) (x : Batch b) (i : ℕ) (hi : i<10) :
    Sheet b (sizes.atN i) 256 (x.keys.atN i) (x.vals.atN i) := by
  interval_cases i
  · exact x.t0.built.correct hb (by decide)
  · exact x.t1.built.correct hb (by decide)
  · exact x.t2.built.correct hb (by decide)
  · exact x.t3.built.correct hb (by decide)
  · exact x.t4.built.correct hb (by decide)
  · exact x.t5.built.correct hb (by decide)
  · exact x.t6.built.correct hb (by decide)
  · exact x.t7.built.correct hb (by decide)
  · exact x.t8.built.correct hb (by decide)
  · exact x.t9.built.correct hb (by decide)

end V4.Packed
