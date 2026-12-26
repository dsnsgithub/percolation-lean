import SquareSite.V4.Bundles
namespace V4
open Packed Net Route
noncomputable section
def Span (P : ℕ → Prop) (i j : ℕ) := ∀ n, i≤n → n<j → P n

lemma Span.put {P : ℕ → Prop} (i : ℕ) (p : P i) : Span P i (i+1) := by
  intro n a b
  rwa [show n=i by omega]

lemma Span.join {P : ℕ → Prop} {i j l : ℕ} (a : Span P i j) (b : Span P j l) : Span P i l :=
  fun n hn g => if h : n<j then a n hn h else b n (le_of_not_gt h) g

lemma Span.all {P : ℕ → Prop} {n : ℕ} (a : Span P 0 n) : ∀ i<n, P i := fun i => a i (Nat.zero_le i)

def ClaimAt (b : Book) (f : ℕ → EdgeProg) (v : Vec) (i : ℕ) :=
  ∃ c, Secured b f c ∧ auditClaim c i v=true

lemma Span.claims {b f v} (h : Span (ClaimAt b f v) 0 782) : Claims b f v := by
  intro i hi
  obtain ⟨c,a,e⟩ := h.all (i/256) (by omega)
  refine ⟨c,i%256,by omega,a,?_⟩
  have q := claim_cells e (by omega : i%256<256)
  rwa [show 256*(i/256)+i%256=i by omega] at q

def PaidAt (b : Book) (f : ℕ → Program) (y : ℕ → Table) (i : ℕ) :=
  ∃ t, Paid b f t ∧ auditTag t i y Data.seq 10=true

lemma settle {b f y} {g : ℕ → Tags} {n : ℕ}
    (e : inspectGroups g n 5 y Data.seq 10 = true) (j : ℕ) (hj : j<32)
    (p : Paid b f (g j)) :
    Span (PaidAt b f y) (32*n+j) (32*n+j+1) :=
  Span.put _ ⟨_,p,read_grouped (i:=j) hj e⟩

def MapAt (D : Sheet) (wf : Table) (y : ℕ → Table) (k : ℕ) :=
  ∃ p : Plan, Checked (full p D.n 750907) D.graph (project 750907 wf (y k) k) 693
end
end V4
