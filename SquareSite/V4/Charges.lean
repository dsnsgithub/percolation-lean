import SquareSite.V4.Rectangle
import SquareSite.V4.Curve

/-! Local cancellation and summation of the boundary error.
The only geometric input needed here is support in a 5 by 5 square. -/
open SquareSite Finset
namespace V4
noncomputable section
def rates (s b : ℝ) (v : Site) : ℝ := if isA v then 1-s else b
def drive (m c : ℝ) (v : Site) : ℝ := if isA v then -m else m*c

def Regular (p : Site → ℝ) : Prop :=
  Envelope p (2/5) ∧ ∀ v, isA v = false → p v ≤ 3/5

theorem rates_regular {s b : ℝ} (hs : s ∈ Set.Icc (0:ℝ) (3/5))
    (hb : b ∈ Set.Icc (2/5:ℝ) (3/5)) : Regular (rates s b) := by
  obtain ⟨u,v⟩ := hs
  obtain ⟨w,y⟩ := hb
  constructor
  · intro x
    unfold rates
    split <;> constructor <;> linarith
  · intro x hx
    simpa [rates,hx]

theorem drive_bound {m c : ℝ} (hm : m = -1 ∨ m = 1) (hc : c ∈ Set.Icc (0:ℝ) 2)
    (v : Site) : -2 ≤ drive m c v := by
  obtain ⟨h₁,h₂⟩ := hc
  unfold drive
  rcases hm with rfl|rfl <;> split <;> linarith

def bill (V : Finset Site) (p : Site → ℝ) (F : Obs) (v : Site) : ℝ :=
  p v * (1-p v) * mean V.toList p (diff v F)

variable {V R B : Finset Site} {p d : Site → ℝ} {F : Obs}

theorem bill_nonneg (hp : Regular p) (hf : Monotone F) (V : Finset Site) (v : Site) :
    0 ≤ bill V p F v :=
  mul_nonneg (mul_nonneg ((by norm_num : (0:ℝ) ≤ 2/5).trans (hp.1 v).1)
    (sub_nonneg.mpr (hp.1 v).2))
    (mean_nonneg _ _ _ (by norm_num) hp.1 _ (diff_nonneg hf v))

theorem screen_card (x : Site) : (around x 2 ∪ screen x).card ≤ 49 := by
  have : around x 2 ∪ screen x ⊆ around x 3 :=
    union_subset (around_mono x (by decide)) (filter_subset _ _)
  simpa only [card_around,show (2*3+1 : ℕ)^2 = 49 by decide,show (2*1+1 : ℕ)^2 = 9 by decide] using card_le_card this

def toll : ℝ := 110 / (2/5:ℝ)^49

lemma toll_pos : 0 < toll := by unfold toll; positivity

theorem pay (hp : Regular p) (hf : Monotone F) (x : Site)
    (guard : Screens F (around x 2) (screen x)) (hl : around x 2 ∪ screen x ⊆ V) :
    11 * mean V.toList p (activity (around x 2) F) ≤
      toll * ∑ v ∈ screen x, bill V p F v := by
  have hc : ∀ v ∈ screen x, p v ≤ 3/5 :=
    fun v hv => hp.2 v (mem_filter.mp hv).2
  have act : 0 ≤ mean V.toList p (activity (around x 2) F) :=
    mean_nonneg _ _ _ (by norm_num) hp.1 _ fun S =>
      sub_nonneg.mpr (hf (sdiff_subset.trans subset_union_left))
  have h := screened_activity hp.1 hc hf guard hl
  have hpow := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2/5) (by norm_num) (screen_card x)
  have g := (mul_le_mul_of_nonneg_right hpow act).trans h
  have e : ∑ v ∈ screen x, mean V.toList p (diff v F) ≤
      10 * ∑ v ∈ screen x, bill V p F v := by
    rw [mul_sum]
    apply sum_le_sum
    intro v hv
    have a : (2/5:ℝ)*(2/5) ≤ p v*(1-p v) := mul_le_mul (hp.1 v).1
      (by linarith [hc v hv]) (by norm_num) ((by norm_num : (0:ℝ) ≤ 2/5).trans (hp.1 v).1)
    rw [bill,← mul_assoc]
    exact le_mul_of_one_le_left (mean_nonneg _ _ _ (by norm_num) hp.1 _ (diff_nonneg hf v))
      (by linarith)
  rw [toll,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [g.trans e]

/-- The overlap multiplicity comes only from a 7 by 7 square. -/
theorem overlap_charge (R B : Finset Site) (g : Site → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ R, ∑ v ∈ B ∩ around x 3, g v ≤ 49 * ∑ v ∈ B, g v := by
  have h : ∀ x, ∑ v ∈ B ∩ around x 3, g v =
      ∑ v ∈ B, if x ∈ around v 3 then g v else 0 := by
    intro x
    rw [← sum_filter]
    have q : B ∩ around x 3 = B.filter (fun v => x ∈ around v 3) := by
      ext v
      simp only [mem_inter, mem_filter, around_swap (x:=x) (v:=v)]
    rw [q]
  simp_rw [h]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro v _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have k : (R.filter fun x => x ∈ around v 3).card ≤ 49 := by
    have t : (R.filter fun x => x ∈ around v 3) ⊆ around v 3 := fun x hx => (mem_filter.mp hx).2
    simpa only [card_around,show (2*3+1 : ℕ)^2 = 49 by decide,show (2*1+1 : ℕ)^2 = 9 by decide] using card_le_card t
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast k) (hg v)

abbrev Field := Site → Site → Obs

def score (R : Finset Site) (F : Obs) (d : Site → ℝ) (f : Field) (x : Site) : Obs :=
  fun S => d x * diff x F S + ∑ y ∈ R, f x y S

structure Balanced (F : Obs) (f : Field) : Prop where
  swap : ∀ x y S, f x y S = -f y x S
  near : ∀ x y, y ∉ around x 1 → ∀ S, f x y S = 0
  bound : ∀ x y S, -activity (around x 2) F S ≤ f x y S

theorem cancel {f : Field} (h : Balanced F f) (R : Finset Site) (d : Site → ℝ)
    (S : Finset Site) :
    ∑ x ∈ R, score R F d f x S = ∑ x ∈ R, d x * diff x F S := by
  have e : (∑ x ∈ R, ∑ y ∈ R, f x y S) = -(∑ x ∈ R, ∑ y ∈ R, f x y S) := by
    conv_lhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => h.swap y x S
  simp only [score,sum_add_distrib]
  linarith only [e]

lemma local_loss {f : Field} (h : Balanced F f) (hf : Monotone F)
    (hd : ∀ x, -2 ≤ d x) (R : Finset Site) (x : Site) (S : Finset Site) :
    -11 * activity (around x 2) F S ≤ score R F d f x S := by
  have g := diff_nonneg hf x S
  have b : diff x F S ≤ activity (around x 2) F S := by
    apply sub_le_sub
    · exact hf (insert_subset (mem_union_right _ (around_center x 2)) subset_union_left)
    · refine hf (fun w hw => mem_erase.mpr ⟨?_,(mem_sdiff.mp hw).1⟩)
      rintro rfl
      exact (mem_sdiff.mp hw).2 (around_center w 2)
  have e : ∑ y ∈ R ∩ around x 1, f x y S = ∑ y ∈ R, f x y S := by
    apply sum_subset inter_subset_left
    intro y hy hn
    exact h.near x y (fun t => hn (mem_inter.mpr ⟨hy,t⟩)) S
  have t := sum_le_sum (s := R ∩ around x 1) (fun y _ => h.bound x y S)
  rw [sum_const,nsmul_eq_mul,e] at t
  have count : ((R ∩ around x 1).card:ℝ) ≤ 9 := by
    have t' : (R ∩ around x 1).card ≤ 9 := by
      simpa only [card_around,show (2*3+1 : ℕ)^2 = 49 by decide,show (2*1+1 : ℕ)^2 = 9 by decide] using card_le_card (inter_subset_right (s₁:=R) (s₂:=around x 1))
    exact_mod_cast t'
  unfold score
  linarith only [b,t,mul_le_mul_of_nonneg_right count (g.trans b),mul_le_mul_of_nonneg_right (hd x) g]

end
end V4
