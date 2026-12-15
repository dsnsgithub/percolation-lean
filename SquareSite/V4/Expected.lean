import SquareSite.V4.Layout
open SquareSite Finset
namespace V4.Net
open Packed Planar
noncomputable section
open Classical
set_option maxHeartbeats 1200000
variable {d : Board} {p q : ℝ} {l i s : ℕ} {ρ : Site → ℝ} {t : List ℕ}

def Board.signal (d : Board) : Obs := fun U =>
  if Link (d.ext ∪ U) d.l d.r then 1 else 0

lemma signal_put (d : Board) (i : ℕ) :
    (fun T => d.signal (insert (d.pt i) T)) = (d.put i).signal := by
  funext T
  rw [Board.signal,union_insert,Board.signal,Board.put]
  simp only [insert_union]

lemma signal_empty (d : Board) : d.signal ∅ = if d.final then 1 else 0 := by
  simp only [Board.signal,union_empty,Board.final]
  exact if_congr Iff.rfl rfl rfl

lemma signal_effect (d : Board) (l : ℕ) :
    d.signal {d.pt (mid l)} - d.signal ∅ = effect d l := by
  have a : d.signal {d.pt (mid l)} = (d.put (mid l)).signal ∅ :=
    congrFun (signal_put d (mid l)) ∅
  rw [a,signal_empty,signal_empty,effect,Board.sensitive]
  simp only [Board.final_put]
  by_cases e : d.final
  · simp [e]
  simp [e]

lemma walk_mean (d : Board) (l : ℕ) (ρ : Site → ℝ) (p q : ℝ) (t : List ℕ)
    (h : ∀ i ∈ t, d.pt (mid l) ≠ d.pt i) (g : d.pt (mid l) ≠ d.pt (mate l))
    (a : ∀ i ∈ t, ρ (d.pt i)=rateAt p q l i) (b : ρ (d.pt (mate l))=q) :
    mean ((t++[mid l,mate l]).map d.pt) ρ (diff (d.pt (mid l)) d.signal) = walk l p q t d := by
  induction t generalizing d with
  | nil =>
    simp only [List.nil_append,List.map_cons,List.map_nil]
    rw [mean_diff_head _ _ _ _ (by simp [g]),mean,mean,mean,mean,mean,mean,walk,b,
      ← signal_effect d l]
    simp only [Finset.insert_empty]
    have e := signal_effect (d.put (mate l)) l
    rw [← signal_put] at e
    change d.signal (insert (d.pt (mate l)) {d.pt (mid l)}) - d.signal {d.pt (mate l)} = _ at e
    rw [← e,Finset.pair_comm (d.pt (mate l))]
    ring
  | cons i t ih =>
    have e : ∀ j ∈ t, d.pt (mid l) ≠ d.pt j := fun j hj => h j (List.mem_cons_of_mem _ hj)
    have f : ∀ j ∈ t, ρ (d.pt j)=rateAt p q l j := fun j hj => a j (List.mem_cons_of_mem _ hj)
    rw [List.cons_append,List.map_cons,mean_diff_other _ _ _ _ _ (h i (by simp)),
      signal_put,a i (by simp),ih d e g f b,walk]
    exact congrArg (fun x : ℝ => (1-rateAt p q l i)*walk l p q t d+rateAt p q l i*x)
      (ih (d.put i) e g f b)

lemma Board.Valid.perm (z : d.Valid s) (e : t.toFinset=slots s) (nd : t.Nodup) :
    (d.patch s).toList.Perm (t.map d.pt) := by
  have k (i) : i ∈ t ↔ Has s i := by rw [← List.mem_toFinset,e,in_slots]
  have q := nd.map_on (f:=d.pt) (fun x hx y hy => z.inject _ _ ((k _).mp hx) ((k _).mp hy))
  refine (List.perm_ext_iff_of_nodup (nodup_toList _) q).mpr ?_
  intro x
  rw [mem_toList,Board.mem_patch,List.mem_map]
  simp only [k]

def Board.expect (d : Board) (ρ : Site → ℝ) (i : ℕ) :=
  mean (d.patch H).toList ρ (diff (d.pt i) d.signal)

lemma walk_expect (z : d.Valid H) (hl : l<2) (a : ∀ i, Has H i → ρ (d.pt i)=rateAt p q l i) :
    d.expect ρ (mid l) = walk l p q order d := by
  have e := order_set hl
  have m (i) : i ∈ ordered l ↔ Has H i := by rw [← List.mem_toFinset,e.1,in_slots]
  have hi : Has H (mid l) := (m _).mp (by simp [ordered])
  have hj : Has H (mate l) := (m _).mp (by simp [ordered])
  have u (i) (h : i ∈ order) : Has H i := (m i).mp (by simp [ordered,h])
  have o : mid l ∉ order := by interval_cases l <;> decide
  rw [Board.expect,mean_perm (z.perm e.1 e.2)]
  refine walk_mean d l ρ p q order (fun i h w => o ((z.inject _ _ hi (u _ h) w).symm ▸ h))
    (fun w => ?_) (fun i h => a _ (u _ h)) ?_
  · have : mid l ≠ mate l := by interval_cases l <;> decide
    exact this (z.inject _ _ hi hj w)
  rw [a _ hj,rateAt,ite_eq_right (by interval_cases l <;> decide)]

end
end V4.Net
