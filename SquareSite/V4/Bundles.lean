import SquareSite.V4.Projection
import SquareSite.V4.GroupProof
import SquareSite.V4.Data.Order
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace V4.Net
open Packed Finset
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12288
variable {D : Sheet} {wf : Table} {y : ℕ → Table} {book : Book} {f : ℕ → Program}
  {m : ℕ → Mat} {d : Board} {k : Step} {z : ℝ} {s r i g j : ℕ}

def bucket (i : ℕ) := 5*(i%2) + i/2%2 + i/4%2 + i/8%2 + i/16%2

def pairs : Finset (Σ _ : ℕ, ℕ) := (range 10).sigma (fun g => range (sizes.atN g))
def scan (a : Σ _ : ℕ, ℕ) := Data.seq a.1 a.2

lemma tagged : ∀ x ∈ pairs, bucket (scan x)=x.1 := by decide +kernel
lemma reordered : pairs.image scan=range 128 := by decide +kernel
lemma once : Set.InjOn scan (↑pairs) := by
  apply card_image_iff.mp
  rw [reordered]
  decide +kernel

lemma scan_lt (hg : g<10) (hj : j<sizes.atN g) : Data.seq g j<128 := by
  rw [← mem_range,← reordered]
  exact mem_image.mpr ⟨⟨g,j⟩,mem_sigma.mpr ⟨mem_range.mpr hg,mem_range.mpr hj⟩,rfl⟩

def Prices (book : Book) (f : ℕ → Program) (y : ℕ → Table) :=
  ∀ b<2934, ∃ t, Paid book f t ∧ auditTag t b y Data.seq 10=true

def WindowPrice (D : Sheet) (wf : Table) (book : Book) (k : Step) (s : ℕ) (z : ℝ) :=
  ∀ d : Board, d.Valid W → d.live W → ∀ r<750907, Shows (atN wf) r W d →
    (∀ j<128, Known D (subboard d j)) ∧
    ∀ a : Bool, 0 ≤ ∑ i ∈ range 4, ∑ q ∈ range 32, weight k z a (bucket q) *
      fee book s z a (name D (Drop (rotated d i) q))

lemma priced_sum {t : Tags} (a : Bool) (ok : winPays k s z book t r a)
    (h : ∀ g<10, ∀ j<sizes.atN g, name D (subboard d (Data.seq g j))=tag t r g j) :
    0 ≤ ∑ i ∈ range 4, ∑ q ∈ range 32, weight k z a (bucket q) *
      fee book s z a (name D (Drop (rotated d i) q)) := by
  let F := fun u => weight k z a (bucket u) * fee book s z a (name D (subboard d u))
  have v : 0 ≤ ∑ u ∈ range 128, F u := by
    rw [← reordered,sum_image once]
    have q : (∑ x ∈ pairs, F (scan x)) =
        ∑ x ∈ pairs, weight k z a x.1 * fee book s z a (tag t r x.1 x.2) := by
      apply sum_congr rfl
      intro x hx
      have p := mem_sigma.mp hx
      have e := h x.1 (mem_range.mp p.1) x.2 (mem_range.mp p.2)
      unfold F
      rw [tagged x hx]
      exact congrArg (fun n => weight k z a x.1*fee book s z a n) e
    rw [q,pairs,sum_sigma]
    simpa only [winPays,mul_sum] using ok
  rw [show (128:ℕ)=4*32 by decide,split_sum] at v
  refine le_trans v (le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun q hq => ?_))
  have b := mem_range.mp hq
  have x : bucket (i*32+q) = bucket q := by unfold bucket;omega
  dsimp only [F]
  rw [x,subboard,show (i*32+q)/32=i by omega,show (i*32+q)%32=q by omega]

theorem bill_windows (idx : Index D) (h : Maps D wf y) (paid : Prices book f y)
    (cap : Capped book) (hf : ∀ i, f i = evalM (m i)) (hk : k.Valid) (hs : s<58)
    (e : ∀ a, checkW k a (m (ord s a))=true) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    WindowPrice D wf book k s z := by
  intro d valid live i hi ok
  have get := fun j hj => h.identify (k:=j) idx ok valid live hi hj
  refine ⟨fun j hj => (get j hj).1,?_⟩
  intro a
  obtain ⟨t,pt,read⟩ := paid (i/256) (by omega)
  have w := paid_nonneg cap hf pt hk hs (e a) hz (show i%256<256 by omega)
  refine priced_sum a w ?_
  intro g hg j hj
  rw [(get _ (scan_lt hg hj)).2,← tag_cell read (by omega : i%256<256) hg hj,
    show 256*(i/256)+i%256=i by omega]

end
end V4.Net
#print axioms V4.Net.bill_windows
