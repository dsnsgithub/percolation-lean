import SquareSite.V4.Rollup
namespace V4.Net
open Packed Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

lemma deleteCheck {s t i : ℕ} (h : Has s i ∧ ∀ j : Fin 25, Has t j ↔ Has s j ∧ j.val ≠ i) :
    Delete s t i := by
  refine ⟨h.1,fun j => ?_⟩
  by_cases e : j<25
  · exact h.2 ⟨j,e⟩
  simp [Has,e]

def isoCheck (s t : ℕ) (f : Vec) :=
  (∀ i : Fin 25, Has s i.val → Has t (f i.val)) ∧
  (∀ j : Fin 25, Has t j.val → ∃ i : Fin 25, Has s i.val ∧ f i.val=j.val) ∧
  (∀ i j : Fin 25, Has s i.val → Has s j.val → f i.val=f j.val → i=j) ∧
  (∀ i j : Fin 25, Has s i.val → Has s j.val → near (f i.val) (f j.val)=near i.val j.val)

instance (s t : ℕ) (f : Vec) : Decidable (isoCheck s t f) := by unfold isoCheck;infer_instance

lemma iso_of_check {s t : ℕ} {f : Vec} (e : isoCheck s t f) : Iso s t f := by
  refine ⟨fun i hi => e.1 ⟨i,hi.1⟩ hi,?_,?_,?_⟩
  · intro j hj
    obtain ⟨i,hi,h⟩ := e.2.1 ⟨j,hj.1⟩ hj
    exact ⟨i,hi,h⟩
  · intro i j hi hj h
    exact congrArg Fin.val (e.2.2.1 ⟨i,hi.1⟩ ⟨j,hj.1⟩ hi hj h)
  intro i j hi hj
  exact e.2.2.2 ⟨i,hi.1⟩ ⟨j,hj.1⟩ hi hj

lemma isoX : Iso H H flipX := iso_of_check (by decide +kernel)
lemma isoY : Iso H H flipY := iso_of_check (by decide +kernel)
lemma isoT {t : ℕ} (h : t<4) : Iso W W (fun i => turn i t) := by
  interval_cases t <;> apply iso_of_check <;> decide +kernel

def order : List ℕ := [10,6,15,21,14,19,8,7,23,22,18,13,11,16]
def ordered (l : ℕ) := order ++ [mid l,mate l]
lemma counts_order {l : ℕ} (hl : l<2) : sameCount l order=7 ∧ oppCount l order=8 := by
  interval_cases l <;> decide +kernel
lemma order_set {l : ℕ} (hl : l<2) : (ordered l).toFinset=slots H ∧ (ordered l).Nodup := by
  interval_cases l <;> decide +kernel

end
end V4.Net
