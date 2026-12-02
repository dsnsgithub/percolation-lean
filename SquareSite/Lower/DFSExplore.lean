module

public import SquareSite.Core.Base
public import SquareSite.Core.FiniteClusters
public import SquareSite.Lower.LocalFactor
public import SquareSite.Lower.PosteriorTree
public import SquareSite.Lower.Exploration
public import SquareSite.Lower.Transports
public import SquareSite.Lower.HistoryRelabel

/-! The coupled DFS exploration tree, its well-formedness (`CoupledWF`), geometric box
invariants, and the deterministic finite-volume cluster-transfer certificate. -/

@[expose] public section

namespace SquareSite.Comparison.DFS

open Finset Local Posterior Exploration

/-! ### Coupled exploration trees -/

/-- A finite adaptive exploration tree bundling the comparison-record table `w` and the
hidden-to-record transition probability `hstep` at every step. -/
inductive CoupledTree where
  | stop : CoupledTree
  | step (B : Finset Site)
      (w : Finset Site → Finset Site → ℝ)
      (hstep : Finset Site → Finset LayerSite → ℝ)
      (next : Finset Site → CoupledTree) : CoupledTree

/-- Project a `CoupledTree` to the underlying comparison-record `History.Explore`. -/
def CoupledTree.toExplore : CoupledTree → History.Explore Site
  | .stop => .stop
  | .step B w _ next => .step B w fun y ↦ (next y).toExplore

/-- Well-formedness of a `CoupledTree` relative to the unrevealed box `R`. -/
def CoupledWF : CoupledTree → Finset Site → Prop
  | .stop, _ => True
  | .step B w hstep next, R =>
    B ⊆ R ∧
    (∀ ξ ∈ B.powerset, ∑ y ∈ B.powerset, w ξ y = History.prodMass (q₀Rat : ℝ) B ξ) ∧
    (∀ ξ y, w ξ y ≠ 0 → ξ ⊆ y) ∧
    (∀ ξ y, 0 ≤ w ξ y) ∧
    (∀ y ∈ B.powerset, ∀ η, 0 ≤ hstep y η) ∧
    (∀ η, ∑ y ∈ B.powerset, hstep y η = 1) ∧
    (∀ y, y ∉ B.powerset → ∀ η, hstep y η = 0) ∧
    ∀ y, CoupledWF (next y) (R \ B)

theorem CoupledWF.toExplore_wellFormed :
    ∀ {t : CoupledTree} {R : Finset Site}, CoupledWF t R → History.WellFormed (q₀Rat : ℝ) t.toExplore R
  | .stop, _, _ => trivial
  | .step _ _ _ _, _, ⟨hB, hrow, hsupp, hnn, _, _, _, hnext⟩ =>
    ⟨hB, hrow, hsupp, hnn, fun y ↦ (hnext y).toExplore_wellFormed⟩

/-- Joint finite-box weight assigned to comparison set `ξ ⊆ R` and hidden layer set `η`. -/
noncomputable def coupledWeight : CoupledTree → Finset Site → Finset Site → Finset LayerSite → ℝ
  | .stop, R, ξ, _ => if ξ ⊆ R then History.prodMass (q₀Rat : ℝ) R ξ else 0
  | .step B w hstep next, R, ξ, η =>
    ∑ y ∈ B.powerset,
      let colSum := ∑ ξ' ∈ B.powerset, w ξ' y
      if colSum = 0 then 0
      else (w (ξ ∩ B) y / colSum) * hstep y η * coupledWeight (next y) (R \ B) (ξ \ B) η

theorem coupledWeight_nonneg {t : CoupledTree} {R : Finset Site} (ht : CoupledWF t R)
    (ξ : Finset Site) (η : Finset LayerSite) : 0 ≤ coupledWeight t R ξ η := by
  induction t generalizing R ξ with
  | stop =>
    simp only [coupledWeight]
    split_ifs
    · exact History.prodMass_nonneg (by norm_num [q₀Rat]) (by norm_num [q₀Rat]) _ _
    · exact le_rfl
  | step B w hstep next ih =>
    obtain ⟨-, -, -, hnn, hhnn, -, -, hnext⟩ := ht
    simp only [coupledWeight]
    refine sum_nonneg fun y hy ↦ ?_
    split_ifs with hcs
    · exact le_rfl
    · have hcs_pos : 0 < ∑ ξ' ∈ B.powerset, w ξ' y :=
        lt_of_le_of_ne (sum_nonneg fun ξ' _ ↦ hnn ξ' y) (Ne.symm hcs)
      exact mul_nonneg (mul_nonneg (div_nonneg (hnn _ _) hcs_pos.le) (hhnn y hy η))
        (ih y (R := R \ B) (hnext y) (ξ \ B))

theorem coupledWeight_eq_zero_of_not_subset {t : CoupledTree} {R ξ : Finset Site} (h : ¬ ξ ⊆ R)
    (η : Finset LayerSite) (ht : CoupledWF t R) : coupledWeight t R ξ η = 0 := by
  induction t generalizing R ξ with
  | stop => simp [coupledWeight, h]
  | step B w _ next ih =>
    obtain ⟨hB, -, -, -, -, -, -, hnext⟩ := ht
    simp only [coupledWeight]
    refine sum_eq_zero fun y _ ↦ ?_
    split_ifs
    · rfl
    · have hsub : ¬ ξ \ B ⊆ R \ B := fun h' ↦ h fun z hz ↦ by
        by_cases hzB : z ∈ B
        · exact hB hzB
        · exact (mem_sdiff.mp (h' (mem_sdiff.mpr ⟨hz, hzB⟩))).1
      rw [ih y (R := R \ B) hsub (hnext y), mul_zero]

/-- Predicate that whenever a column sum of `w` vanishes, the corresponding hidden transition
also vanishes for every `η`. -/
def HiddenZeroOnZeroCol : CoupledTree → Prop
  | .stop => True
  | .step B w hstep next =>
    (∀ y ∈ B.powerset, (∑ ξ' ∈ B.powerset, w ξ' y) = 0 → ∀ η, hstep y η = 0) ∧
    ∀ y, HiddenZeroOnZeroCol (next y)

theorem sum_comp_coupledWeight {t : CoupledTree} {R : Finset Site} (ht : CoupledWF t R)
    (hz : HiddenZeroOnZeroCol t) (η : Finset LayerSite) :
    ∑ ξ ∈ R.powerset, coupledWeight t R ξ η = 1 := by
  induction t generalizing R with
  | stop =>
    simp only [coupledWeight]
    exact (sum_congr rfl fun ξ hξ ↦ by simp [mem_powerset.mp hξ]).trans
      (History.sum_prodMass (q₀Rat : ℝ) R)
  | step B w hstep next ih =>
    obtain ⟨hB, -, -, _, -, hsum_h, -, hnext⟩ := ht
    obtain ⟨hz_step, hz_next⟩ := hz
    simp only [coupledWeight]
    have hsplit : ∀ f : Finset Site → ℝ,
        ∑ ξ ∈ R.powerset, f ξ =
          ∑ ξB ∈ B.powerset, ∑ ξR ∈ (R \ B).powerset, f (ξB ∪ ξR) := by
      intro f
      simp_rw [← Finset.sum_product']
      refine Eq.symm (sum_nbij' (fun p : Finset Site × Finset Site ↦ p.1 ∪ p.2)
        (fun ξ : Finset Site ↦ (ξ ∩ B, ξ \ B)) ?_ ?_ ?_ ?_ ?_)
      · rintro ⟨ξB, ξR⟩ h
        simp only [mem_product, mem_powerset] at h ⊢
        exact union_subset (h.1.trans hB) (h.2.trans sdiff_subset)
      · intro ξ hξ
        simp only [mem_product, mem_powerset] at hξ ⊢
        exact ⟨inter_subset_right, sdiff_subset_sdiff hξ le_rfl⟩
      · rintro ⟨ξB, ξR⟩ h
        simp only [mem_product, mem_powerset] at h
        have hξR : ∀ v ∈ ξR, v ∉ B := fun v hv ↦ (mem_sdiff.mp (h.2 hv)).2
        refine Prod.ext ?_ ?_
        · ext v; simp only [mem_inter, mem_union]
          exact ⟨fun ⟨hv, hb⟩ ↦ hv.elim id fun hr ↦ absurd hb (hξR v hr), fun hv ↦ ⟨Or.inl hv, h.1 hv⟩⟩
        · ext v; simp only [mem_sdiff, mem_union]
          exact ⟨fun ⟨hv, hb⟩ ↦ hv.elim (fun h1 ↦ absurd (h.1 h1) hb) id, fun hv ↦ ⟨Or.inr hv, hξR v hv⟩⟩
      · intro ξ _; ext v; simp only [mem_union, mem_inter, mem_sdiff]; tauto
      · intro _ _; rfl
    rw [hsplit]
    have hcomm2 : ∀ ξB ∈ B.powerset,
        (∑ ξR ∈ (R \ B).powerset, ∑ y ∈ B.powerset,
          if (∑ ξ' ∈ B.powerset, w ξ' y) = 0 then 0
          else (w ((ξB ∪ ξR) ∩ B) y / ∑ ξ' ∈ B.powerset, w ξ' y) * hstep y η *
            coupledWeight (next y) (R \ B) ((ξB ∪ ξR) \ B) η) =
        ∑ y ∈ B.powerset,
          if (∑ ξ' ∈ B.powerset, w ξ' y) = 0 then 0
          else (w ξB y / ∑ ξ' ∈ B.powerset, w ξ' y) * hstep y η *
            ∑ ξR ∈ (R \ B).powerset, coupledWeight (next y) (R \ B) ξR η := by
      intro ξB hξB
      rw [sum_comm]
      refine sum_congr rfl fun y _ ↦ ?_
      have heq_sub : ∀ ξR ∈ (R \ B).powerset, (ξB ∪ ξR) ∩ B = ξB ∧ (ξB ∪ ξR) \ B = ξR := by
        intro ξR hξR
        have hξB' := mem_powerset.mp hξB
        have hξR' := mem_powerset.mp hξR
        have hdis : Disjoint ξR B := disjoint_sdiff_self_left.mono_left hξR'
        constructor
        · ext v; simp only [mem_inter, mem_union]
          exact ⟨fun ⟨hv, hb⟩ ↦ hv.elim id fun hr ↦ absurd hb (disjoint_left.mp hdis hr), fun hv ↦ ⟨Or.inl hv, hξB' hv⟩⟩
        · ext v; simp only [mem_sdiff, mem_union]
          exact ⟨fun ⟨hv, hb⟩ ↦ hv.elim (fun h1 ↦ absurd (hξB' h1) hb) id, fun hv ↦ ⟨Or.inr hv, disjoint_left.mp hdis hv⟩⟩
      split_ifs
      · exact sum_const_zero
      · rw [mul_sum]
        refine sum_congr rfl fun ξR hξR ↦ ?_
        rw [(heq_sub ξR hξR).1, (heq_sub ξR hξR).2]
    rw [sum_congr rfl hcomm2, sum_comm]
    refine Eq.trans (sum_congr rfl fun y hy ↦ ?_) (hsum_h η)
    by_cases hcs : (∑ ξ' ∈ B.powerset, w ξ' y) = 0
    · simp only [hcs, ↓reduceIte, sum_const_zero]
      exact (hz_step y hy hcs η).symm
    · have ih_y : ∑ ξR ∈ (R \ B).powerset, coupledWeight (next y) (R \ B) ξR η = 1 :=
        ih y (R := R \ B) (hnext y) (hz_next y)
      simp only [hcs, ↓reduceIte, ih_y, mul_one]
      rw [← sum_mul, ← sum_div, div_self hcs, one_mul]

/-! ### Shape extraction, slot indexing, and `DFSInv` -/

/-- True precisely when an `Exploration.Entry` is a minority child of its parent. -/
def isMinChild (e : Entry) : Bool :=
  match e.parentDir with
  | none => false
  | some dx => positive e.dir != positive dx

/-- The spatial batch of unrevealed sites exposed by expanding `e`. -/
def slotSites (A : Finset Site) (e : Entry) : Finset Site :=
  ((slotDirs A e).map (e.pos + ·)).toFinset

/-- The `Local.Shape` matching `slotDirs A e`. -/
def shapeOf (A : Finset Site) (e : Entry) : Shape :=
  ⟨(freeDirs A e.pos (majorityDirs e.dir)).length,
    decide (0 < (freeDirs A e.pos (minorityDirs e.dir)).length)⟩

/-- Coordinate map from slot index `i` to the lattice site `e.pos + L[i]`. -/
def slotPos (e : Entry) (L : List Site) (i : ℕ) : Site :=
  e.pos + L.getD i (0, 0)

theorem allDirs_nodup : allDirs.Nodup := by
  decide

theorem slotDirs_nodup (A : Finset Site) (e : Entry) : (slotDirs A e).Nodup := by
  unfold slotDirs
  refine List.Nodup.append ?_ ?_ ?_
  · exact allDirs_nodup.filter _ |>.filter _
  · exact allDirs_nodup.filter _ |>.filter _
  · intro d hd1 hd2
    simp only [freeDirs, majorityDirs, minorityDirs, List.mem_filter] at hd1 hd2
    have h1 := hd1.1.2
    have h2 := hd2.1.2
    simp_all

theorem slotPos_injOn (e : Entry) {L : List Site} (hL : L.Nodup) :
    Set.InjOn (slotPos e L) (Finset.range L.length) := by
  intro i hi j hj heq
  rw [mem_coe, mem_range] at hi hj
  simp only [slotPos] at heq
  have hget : L.getD i (0, 0) = L.getD j (0, 0) := add_left_cancel heq
  simp only [List.getD, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.getD_some] at hget
  exact hL.getElem_inj_iff.mp hget

theorem slotSites_eq_image (A : Finset Site) (e : Entry) :
    slotSites A e = (Finset.range (slotDirs A e).length).image (slotPos e (slotDirs A e)) := by
  ext z
  simp only [slotSites, List.mem_toFinset, List.mem_map, mem_image, mem_range, slotPos]
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨i, hi, hid⟩ := List.getElem_of_mem hd
    refine ⟨i, hi, ?_⟩
    simp [List.getD, hi, hid]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(slotDirs A e)[i], List.getElem_mem hi, ?_⟩
    simp [List.getD, hi]

theorem slotDirs_length_eq (A : Finset Site) (e : Entry) :
    (slotDirs A e).length =
      (freeDirs A e.pos (majorityDirs e.dir)).length +
      (freeDirs A e.pos (minorityDirs e.dir)).length := by
  simp [slotDirs, List.length_append]

theorem majorityDirs_length (d : Site) : (majorityDirs d).length = 2 := by
  cases hp : positive d <;> simp only [majorityDirs, allDirs, hp] <;> decide

theorem shapeOf_mem_shapes {s : State} {e : Entry} {rest : List Entry}
    (hs : Inv s) (hst : s.stack = e :: rest) (hne : slotDirs s.assigned e ≠ []) :
    shapeOf s.assigned e ∈ shapes := by
  have hmin := minority_le_one hs hst
  have hmaj : (freeDirs s.assigned e.pos (majorityDirs e.dir)).length ≤ 2 := by
    calc
      (freeDirs s.assigned e.pos (majorityDirs e.dir)).length ≤ (majorityDirs e.dir).length :=
        List.Sublist.length_le (List.filter_sublist)
      _ = 2 := majorityDirs_length e.dir
  have hne' : (freeDirs s.assigned e.pos (majorityDirs e.dir)).length +
      (freeDirs s.assigned e.pos (minorityDirs e.dir)).length ≠ 0 := by
    rw [← slotDirs_length_eq]
    exact (List.length_pos_iff.mpr hne).ne'
  unfold shapeOf shapes
  set m := (freeDirs s.assigned e.pos (majorityDirs e.dir)).length
  set k := (freeDirs s.assigned e.pos (minorityDirs e.dir)).length
  have hk : k = 0 ∨ k = 1 := by omega
  rcases hk with hk0 | hk1
  · have hm : m = 1 ∨ m = 2 := by omega
    rcases hm with hm1 | hm2
    · simp [hm1, hk0]
    · simp [hm2, hk0]
  · have hm : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hm with hm0 | hm1 | hm2
    · simp [hm0, hk1]
    · simp [hm1, hk1]
    · simp [hm2, hk1]

theorem shapeOf_toNat_eq {s : State} {e : Entry} {rest : List Entry}
    (hs : Inv s) (hst : s.stack = e :: rest) :
    (shapeOf s.assigned e).majority + (shapeOf s.assigned e).minority.toNat =
      (slotDirs s.assigned e).length := by
  have hmin := minority_le_one hs hst
  rw [slotDirs_length_eq, shapeOf]
  dsimp only
  rcases Nat.eq_zero_or_pos (freeDirs s.assigned e.pos (minorityDirs e.dir)).length with h0 | hpos
  · simp [h0]
  · have h1 : (freeDirs s.assigned e.pos (minorityDirs e.dir)).length = 1 := by omega
    simp [h1]

theorem shapeOf_maj_lt_two_of_min {s : State} {e : Entry} {rest : List Entry}
    (hs : Inv s) (hst : s.stack = e :: rest) (hm : isMinChild e = true) :
    (shapeOf s.assigned e).majority < 2 := by
  have hle : (freeDirs s.assigned e.pos (majorityDirs e.dir)).length ≤ 2 := by
    calc
      (freeDirs s.assigned e.pos (majorityDirs e.dir)).length ≤ (majorityDirs e.dir).length :=
        List.Sublist.length_le (List.filter_sublist)
      _ = 2 := majorityDirs_length e.dir
  by_contra hlt
  have heq2 : 2 ≤ (freeDirs s.assigned e.pos (majorityDirs e.dir)).length := by
    unfold shapeOf at hlt; dsimp only at hlt; omega
  rcases two_majority_slots hs hst heq2 with hnone | ⟨dx, hdx, hpe⟩
  · simp [isMinChild, hnone] at hm
  · simp [isMinChild, hdx, hpe] at hm

/-- Root neighbourhood directions ordered identically to `Exploration.rootState`. -/
def rootDirsList : List Site := allDirs

theorem rootDirsList_nodup : rootDirsList.Nodup := allDirs_nodup

theorem rootDirsSet_eq_image :
    rootDirsSet = (Finset.range 4).image (fun i ↦ (0, 0) + rootDirsList.getD i (0, 0)) := by
  decide

theorem rootPos_injOn :
    Set.InjOn (fun i ↦ (0, 0) + rootDirsList.getD i (0, 0)) (Finset.range 4) := by
  intro i hi j hj heq
  rw [mem_coe, mem_range] at hi hj
  interval_cases i <;> interval_cases j <;> simp [rootDirsList, allDirs] at heq <;> rfl

/-- Construct the initial DFS state from a recorded subset `y₀ ⊆ rootDirsSet`. -/
def rootStateFromSet (y₀ : Finset Site) : State :=
  rootState (History.pull (fun i ↦ (0, 0) + rootDirsList.getD i (0, 0)) 4 y₀)

/-- Expected orientations of the waiting stack entries strictly behind the active child of `f`. -/
def frameTailMinList (f : Frame) : List Bool :=
  List.replicate (successes f.shape f.y - 1 - f.doneMaj.length) false ++
    (if f.doneMaj.length < successes f.shape f.y ∧ minorityBit f.shape f.y = some true then [true] else [])

/-- Expected orientations of all remaining children of `f` (active child followed by `frameTailMinList f`). -/
def frameFullMinList (f : Frame) : List Bool :=
  (!f.inMaj) :: frameTailMinList f

theorem pushed_eq_filter_range (e : Entry) (L : List Site) (y : Mask) :
    pushed e L y =
      ((List.range L.length).filter fun i ↦ i ∈ y).map fun i ↦
        ⟨e.pos + L.getD i (0, 0), L.getD i (0, 0), some e.dir⟩ := by
  unfold pushed
  have hzip : L.zipIdx = (List.range L.length).map fun i ↦ (L.getD i (0, 0), i) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.length_zipIdx] at hi1
      simp [List.getD, hi1]
  rw [hzip, List.filter_map, List.map_map]
  rfl

theorem pushed_nodup_pos (e : Entry) {L : List Site} (hL : L.Nodup) (y : Mask) :
    ((pushed e L y).map Entry.pos).Nodup := by
  rw [pushed_eq_filter_range, List.map_map]
  refine List.Nodup.map_on ?_ (List.nodup_range.filter _)
  intro i hi j hj heq
  simp only [List.mem_filter, List.mem_range] at hi hj
  exact slotPos_injOn e hL (by simpa using hi.1) (by simpa using hj.1) heq

/-- Complete geometric and DFS-spine invariant maintained at step `k ≤ n`. -/
structure DFSInv (n k : ℕ) (s : State) (sp : List Frame) : Prop where
  inv : Inv s
  orig_assigned : (0, 0) ∈ s.assigned
  assigned_sub : s.assigned ⊆ insert (0, 0) (boxR n)
  succ_sub : s.successes ⊆ s.assigned
  stack_spec : ∀ e ∈ s.stack, e.pos ∈ s.successes ∧ e.pos ≠ (0, 0) ∧
    e.pos.1.natAbs + e.pos.2.natAbs ≤ k + 1
  stack_nodup : (s.stack.map Entry.pos).Nodup
  orig_not_stack : (0, 0) ∉ s.stack.map Entry.pos
  spine_inv : SpineInv sp
  stack_empty_sp : s.stack = [] → sp = []
  head_match : ∀ e rest, s.stack = e :: rest →
    isMinChild e = (match sp with | [] => false | f :: _ => !f.inMaj)
  tail_match : ∃ kRoot : ℕ,
    s.stack.tail.map isMinChild = sp.flatMap frameTailMinList ++ List.replicate kRoot false
  popped_exists : ∃ popped : Finset Site,
    (0, 0) ∈ popped ∧
    popped ⊆ s.successes ∧
    Disjoint popped (s.stack.map Entry.pos).toFinset ∧
    popped ∪ (s.stack.map Entry.pos).toFinset = s.successes ∧
    (∀ u ∈ popped, neighbors u ⊆ s.assigned) ∧
    (s.stack ≠ [] → popped.card = k + 1)

theorem frameTailMinList_cons_inv {f : Frame} (him : f.doneMaj.length < successes f.shape f.y)
    {sub : Parent → ℝ}
    (hmore : f.doneMaj.length + 1 < successes f.shape f.y ∨ minorityBit f.shape f.y = some true) :
    let f' : Frame := ⟨f.shape, f.y, f.v, f.doneMaj ++ [fun a ↦ majEdgeLift a sub]⟩
    frameTailMinList f = (!f'.inMaj) :: frameTailMinList f' := by
  intro f'
  by_cases hlt' : f'.doneMaj.length < successes f.shape f.y
  · have hm' : f'.inMaj = true := decide_eq_true hlt'
    have hlen' : f'.doneMaj.length = f.doneMaj.length + 1 := by simp [f']
    obtain ⟨d, hd⟩ : ∃ d, successes f.shape f.y - 1 - f.doneMaj.length = d + 1 :=
      ⟨successes f.shape f.y - 1 - f.doneMaj.length - 1, by omega⟩
    have hd' : successes f.shape f.y - 1 - f'.doneMaj.length = d := by omega
    simp only [frameTailMinList, f', hd, hd', hm', Bool.not_true, List.replicate_succ, him, hlt',
      List.cons_append]
  · have hlen' : f'.doneMaj.length = f.doneMaj.length + 1 := by simp [f']
    have hrem0 : successes f.shape f.y - 1 - f.doneMaj.length = 0 := by omega
    have hrem0' : successes f.shape f.y - 1 - (f.doneMaj.length + 1) = 0 := by omega
    have hle' : successes f.shape f.y ≤ f.doneMaj.length + 1 := by omega
    have hm' : f'.inMaj = false := decide_eq_false hlt'
    have hmb : minorityBit f.shape f.y = some true := by
      rcases hmore with hm | hb
      · exact absurd (by simp [f', hm]) hlt'
      · exact hb
    simp [frameTailMinList, f', hrem0, hrem0', hle', hm', him, hmb]

theorem frameTailMinList_nil_inv {f : Frame} (_hf : FrameInv f) (him : f.doneMaj.length < successes f.shape f.y)
    (hnone : ¬ (f.doneMaj.length + 1 < successes f.shape f.y ∨ minorityBit f.shape f.y = some true)) :
    frameTailMinList f = [] := by
  have h1 : successes f.shape f.y - 1 - f.doneMaj.length = 0 := by omega
  have h2 : ¬ minorityBit f.shape f.y = some true := fun hb ↦ hnone (Or.inr hb)
  simp [frameTailMinList, h1, h2]

theorem frameTailMinList_nil_of_min {f : Frame} (him : ¬ f.doneMaj.length < successes f.shape f.y) :
    frameTailMinList f = [] := by
  have h1 : successes f.shape f.y - 1 - f.doneMaj.length = 0 := by omega
  simp [frameTailMinList, h1, him]

theorem pushed_isMinChild_eq (A : Finset Site) (e : Entry) (y : Mask)
    (hk : (freeDirs A e.pos (minorityDirs e.dir)).length ≤ 1) :
    let L := slotDirs A e
    let j := successes (shapeOf A e) y
    (pushed e L y).map isMinChild =
      List.replicate j false ++ (if minorityBit (shapeOf A e) y = some true then [true] else []) := by
  intro L j
  set lMaj := freeDirs A e.pos (majorityDirs e.dir)
  set lMin := freeDirs A e.pos (minorityDirs e.dir)
  have hL : L = lMaj ++ lMin := rfl
  have hlMaj : ∀ d ∈ lMaj, positive d = positive e.dir := fun d hd ↦ by
    simp only [lMaj, freeDirs, majorityDirs, List.mem_filter, beq_iff_eq] at hd
    exact hd.1.2
  have hlMin : ∀ d ∈ lMin, positive d ≠ positive e.dir := fun d hd ↦ by
    simp only [lMin, freeDirs, minorityDirs, List.mem_filter, bne_iff_ne] at hd
    exact hd.1.2
  have hzip_split : L.zipIdx = lMaj.zipIdx ++ (lMin.zipIdx.map fun p ↦ (p.1, p.2 + lMaj.length)) := by
    rw [hL, List.zipIdx_append]
    congr 1
    have hzi : ∀ (l : List Site) (n : ℕ), l.zipIdx n = (l.zipIdx).map fun p ↦ (p.1, p.2 + n) := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        intro n
        simp only [List.zipIdx_cons, List.map_cons, Nat.zero_add]
        rw [ih (n + 1), ih 1, List.map_map]
        congr 1
        refine List.map_congr_left fun p _ ↦ ?_
        refine Prod.ext rfl ?_
        simp only [Function.comp]; omega
    simpa using hzi lMin lMaj.length
  unfold pushed
  rw [hzip_split, List.filter_append, List.map_append, List.map_append]
  congr 1
  · have hfalse : ∀ x ∈ (((lMaj.zipIdx).filter fun p ↦ p.2 ∈ y).map fun p ↦
        ⟨e.pos + p.1, p.1, some e.dir⟩).map isMinChild, x = false := by
      intro x hx
      simp only [List.mem_map] at hx
      rcases hx with ⟨e', he', rfl⟩
      simp only [List.mem_filter] at he'
      rcases he' with ⟨⟨p1, i1⟩, ⟨h1, -⟩, rfl⟩
      have hd := List.fst_mem_of_mem_zipIdx h1
      simp [isMinChild, hlMaj p1 hd]
    rw [List.eq_replicate_iff]
    refine ⟨?_, hfalse⟩
    simp only [List.length_map, j, successes, shapeOf]
    clear hfalse
    have hidx : (lMaj.zipIdx.filter fun p ↦ p.2 ∈ y).length =
        ((Finset.range lMaj.length).filter fun i ↦ i ∈ y).card := by
      have hmap : lMaj.zipIdx = (List.range lMaj.length).map fun i ↦ (lMaj.getD i (0, 0), i) := by
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          simp only [List.length_zipIdx] at hi1
          simp [List.getD, hi1]
      rw [hmap, List.filter_map, List.length_map]
      have hcard : ((List.range lMaj.length).filter fun i ↦ i ∈ y).length =
          ((Finset.range lMaj.length).filter fun i ↦ i ∈ y).card := by
        rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
        congr 1
        ext i; simp
      exact hcard
    rw [hidx]
    dsimp only [lMaj]
    congr 1
  · rcases hmin : lMin with _ | ⟨d, t⟩
    · have hk0 : (freeDirs A e.pos (minorityDirs e.dir)).length = 0 := by
        change lMin.length = 0; simp [hmin]
      simp [minorityBit, shapeOf, hk0]
    · have ht : t = [] := by
        rw [hmin, List.length_cons] at hk
        have : t.length = 0 := by omega
        exact List.eq_nil_of_length_eq_zero this
      subst ht
      have hk1 : (freeDirs A e.pos (minorityDirs e.dir)).length = 1 := by
        change lMin.length = 1; simp [hmin]
      have hd_mem : d ∈ lMin := by simp [hmin]
      have hdn : positive d ≠ positive e.dir := hlMin d hd_mem
      have hdn_bne : (positive d != positive e.dir) = true := bne_iff_ne.mpr hdn
      by_cases hmy : lMaj.length ∈ y
      · dsimp only [lMaj] at hmy ⊢
        simp [minorityBit, shapeOf, hk1, hmy, isMinChild, hdn_bne]
      · dsimp only [lMaj] at hmy ⊢
        simp [minorityBit, shapeOf, hk1, hmy]

theorem dfsInv_root (n : ℕ) (y₀ : Finset Site) :
    DFSInv n 0 (rootStateFromSet y₀) [] := by
  refine ⟨inv_root _, ?_, ?_, ?_, ?_, ?_, ?_, trivial, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · simp [rootStateFromSet, rootState]
  · intro z hz
    simp only [rootStateFromSet, rootState, List.mem_toFinset, List.mem_map, mem_insert] at hz ⊢
    rcases hz with rfl | ⟨d, hd, rfl⟩
    · exact Or.inl rfl
    · right
      refine rootDirsSet_subset_boxR n ?_
      simp only [allDirs, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> decide
  · intro z hz
    simp only [rootStateFromSet, rootState, mem_insert, List.mem_toFinset, List.mem_map,
      List.mem_filter] at hz ⊢
    rcases hz with rfl | ⟨⟨d, i⟩, ⟨hdi, -⟩, rfl⟩
    · exact Or.inl rfl
    · right; exact ⟨d, List.fst_mem_of_mem_zipIdx hdi, rfl⟩
  · intro e he
    simp only [rootStateFromSet, rootState, List.mem_map, List.mem_filter] at he
    obtain ⟨⟨d, i⟩, ⟨hdi, hi⟩, rfl⟩ := he
    have hd : d ∈ allDirs := List.fst_mem_of_mem_zipIdx hdi
    simp only [allDirs, List.mem_cons, List.not_mem_nil, or_false] at hd
    refine ⟨?_, ?_, ?_⟩
    · simp only [rootStateFromSet, rootState, mem_insert, List.mem_toFinset, List.mem_map, List.mem_filter]
      exact Or.inr ⟨(d, i), ⟨hdi, hi⟩, rfl⟩
    · rcases hd with rfl | rfl | rfl | rfl <;> simp
    · rcases hd with rfl | rfl | rfl | rfl <;> simp
  · simp only [rootStateFromSet, rootState, List.map_map]
    refine List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) ?_
    decide
  · simp only [rootStateFromSet, rootState, List.mem_map, List.mem_filter]
    rintro ⟨e, ⟨⟨d, i⟩, ⟨hdi, -⟩, rfl⟩, he0⟩
    have hd : d = (1, 0) ∨ d = (0, 1) ∨ d = (-1, 0) ∨ d = (0, -1) := by
      simpa [allDirs] using List.fst_mem_of_mem_zipIdx hdi
    rcases hd with rfl | rfl | rfl | rfl <;> simp at he0
  · intro e rest hst
    have he : e ∈ (rootStateFromSet y₀).stack := by simp [hst]
    simp only [rootStateFromSet, rootState, List.mem_map, List.mem_filter] at he
    obtain ⟨_, -, rfl⟩ := he
    rfl
  · refine ⟨((rootStateFromSet y₀).stack.tail).length, ?_⟩
    simp only [List.flatMap_nil, List.nil_append]
    apply List.ext_getElem
    · simp
    · intro i hi1 _
      simp only [List.getElem_map, List.getElem_replicate]
      have hi' : i < (rootStateFromSet y₀).stack.tail.length := by simpa using hi1
      have he : (rootStateFromSet y₀).stack.tail[i]'hi' ∈ (rootStateFromSet y₀).stack :=
        List.mem_of_mem_tail (List.getElem_mem hi')
      dsimp only [rootStateFromSet, rootState] at he ⊢
      simp only [List.mem_map, List.mem_filter] at he
      obtain ⟨_, -, he_eq⟩ := he
      rw [← he_eq]
      rfl
  · refine ⟨{(0, 0)}, mem_singleton_self _, ?_, ?_, ?_, ?_, fun _ ↦ by simp⟩
    · intro z hz; simp only [mem_singleton] at hz; subst hz; simp [rootStateFromSet, rootState]
    · simp only [disjoint_singleton_left, List.mem_toFinset, List.mem_map]
      rintro ⟨e, he, he0⟩
      simp only [rootStateFromSet, rootState, List.mem_map, List.mem_filter] at he
      obtain ⟨⟨d, i⟩, ⟨hdi, -⟩, rfl⟩ := he
      have hd : d = (1, 0) ∨ d = (0, 1) ∨ d = (-1, 0) ∨ d = (0, -1) := by
        simpa [allDirs] using List.fst_mem_of_mem_zipIdx hdi
      rcases hd with rfl | rfl | rfl | rfl <;> simp at he0
    · ext z
      simp only [mem_union, mem_singleton, List.mem_toFinset, List.mem_map,
        rootStateFromSet, rootState, mem_insert, List.mem_filter]
      constructor
      · rintro (rfl | ⟨e, ⟨⟨d, i⟩, ⟨hdi, hi⟩, rfl⟩, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨(d, i), ⟨hdi, hi⟩, rfl⟩
      · rintro (rfl | ⟨⟨d, i⟩, ⟨hdi, hi⟩, rfl⟩)
        · exact Or.inl rfl
        · right; exact ⟨_, ⟨(d, i), ⟨hdi, hi⟩, rfl⟩, rfl⟩
    · intro u hu
      simp only [mem_singleton] at hu; subst hu
      intro z hz
      simp only [neighbors, mem_insert, mem_singleton] at hz
      simp only [rootStateFromSet, rootState, mem_insert, List.mem_toFinset, List.mem_map, allDirs]
      rcases hz with rfl | rfl | rfl | rfl <;> decide

/-! ### Clamped priors, node transitions, and `dfsBuild` -/

theorem inputFloor_le_of_lt_two {m : ℕ} (hm : m < 2) :
    (inputFloor m tunedSettings : ℝ) ≤ 1 / 5 := by
  have h : inputFloor m tunedSettings ≤ (1 / 5 : ℚ) := by
    unfold inputFloor
    have hne : m ≠ 2 := by omega
    simp [hne]
  have hq : ((inputFloor m tunedSettings : ℚ) : ℝ) ≤ ((1 / 5 : ℚ) : ℝ) := Rat.cast_le.mpr h
  simpa using hq

theorem inputFloor_le_spineV {n k : ℕ} {s : State} {sp : List Frame} {e : Entry} {rest : List Entry}
    (hinv : DFSInv n k s sp) (hst : s.stack = e :: rest) :
    (inputFloor (shapeOf s.assigned e).majority tunedSettings : ℝ) ≤ spineV sp ∧ spineV sp ≤ 1 := by
  cases sp with
  | nil =>
    simp only [spineV]
    exact ⟨(inputFloor_lt_one _).2.le, le_rfl⟩
  | cons f fs =>
    have hb := f.childV_bounds hinv.spine_inv.1
    simp only [spineV]
    refine ⟨?_, hb.2⟩
    by_cases hmaj : f.inMaj = true
    · simp only [hmaj, ↓reduceIte] at hb
      exact le_trans (inputFloor_le_sameFloor _) hb.1
    · have hmf : f.inMaj = false := Bool.eq_false_iff.mpr hmaj
      simp only [hmf, Bool.false_eq_true, ↓reduceIte] at hb
      have hmin : isMinChild e = true := by
        simpa [hmf] using hinv.head_match e rest hst
      have hm_lt : (shapeOf s.assigned e).majority < 2 :=
        shapeOf_maj_lt_two_of_min hinv.inv hst hmin
      exact le_trans (inputFloor_le_of_lt_two hm_lt) hb.1

private theorem recordBase_pos_kernel :
    ∀ s ∈ shapes, ∀ y ∈ s.masks,
      0 < recordBase q₀Rat h₀Rat s y tunedSettings ∧
        0 ≤ recordSlope q₀Rat h₀Rat s y tunedSettings := by
  decide +kernel

theorem observedMass_pos {s : Shape} (hs : s ∈ shapes) {y : Mask} (hy : y ∈ s.masks)
    {v : ℝ} (hv : 0 ≤ v) :
    0 < observedMass q₀Rat h₀Rat s v y tunedSettings := by
  obtain ⟨hb, hsl⟩ := recordBase_pos_kernel s hs y hy
  have hb' : (0 : ℝ) < (recordBase q₀Rat h₀Rat s y tunedSettings : ℝ) := by exact_mod_cast hb
  have hsl' : (0 : ℝ) ≤ (recordSlope q₀Rat h₀Rat s y tunedSettings : ℝ) := by exact_mod_cast hsl
  have hq0 : (0 : ℝ) ≤ (q₀Rat : ℝ) := by norm_num [q₀Rat]
  have hden : (0 : ℝ) < 1 + (q₀Rat : ℝ) * v := by positivity
  unfold observedMass
  exact div_pos (by linarith [mul_nonneg hv hsl']) hden

/-- Clamp `v` inside `[inputFloor m tunedSettings, 1]`. -/
noncomputable def clampV (m : ℕ) (v : ℝ) : ℝ :=
  max (min v 1) (inputFloor m tunedSettings : ℝ)

theorem clampV_bounds (m : ℕ) (v : ℝ) :
    (inputFloor m tunedSettings : ℝ) ≤ clampV m v ∧ clampV m v ≤ 1 :=
  ⟨le_max_right _ _, max_le (min_le_right _ _) (inputFloor_lt_one m).2.le⟩

theorem clampV_nonneg (m : ℕ) (v : ℝ) : 0 ≤ clampV m v :=
  le_trans (inputFloor_lt_one m).1 (clampV_bounds m v).1

theorem clampV_eq_self {m : ℕ} {v : ℝ}
    (hlo : (inputFloor m tunedSettings : ℝ) ≤ v) (hhi : v ≤ 1) :
    clampV m v = v := by
  unfold clampV
  rw [min_eq_left hhi, max_eq_left hlo]

private theorem list_sum_ne_zero_exists (l : List ℚ) (h : l.sum ≠ 0) :
    ∃ x ∈ l, x ≠ 0 := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    by_cases ha : a = 0
    · simp only [List.sum_cons, ha, zero_add] at h
      obtain ⟨x, hx, hx0⟩ := ih h
      exact ⟨x, List.mem_cons_of_mem _ hx, hx0⟩
    · exact ⟨a, List.mem_cons_self, ha⟩

/-- Any step mask `y` with positive `stepProbFromCols` satisfies `connects` at every
successful majority or minority slot. -/
theorem stepProbFromCols_connects (H : ℚ) (cfg : Settings) (s : Shape) (a : Parent) (o : Bool)
    (cs : List Column) (y : Mask)
    (hne : stepProbFromCols H cfg s a o cs y ≠ 0) :
    (∀ i ∈ y, i < s.majority → connects o (parentColumn a o) (cs.getD i (false, false)) = true) ∧
    (s.minority = true → s.majority ∈ y →
      connects (!o) (parentColumn a o) (cs.getD s.majority (false, false)) = true) := by
  unfold stepProbFromCols at hne
  dsimp only at hne
  obtain ⟨_, hM_map, hwm_ne⟩ := list_sum_ne_zero_exists _ hne
  rw [List.mem_map] at hM_map
  obtain ⟨⟨M, wm⟩, hM, rfl⟩ := hM_map
  obtain ⟨_, hMi_map, hwi_ne⟩ := list_sum_ne_zero_exists _ hwm_ne
  rw [List.mem_map] at hMi_map
  obtain ⟨⟨Mi, wi⟩, hMi, rfl⟩ := hMi_map
  dsimp only at hwi_ne
  split_ifs at hwi_ne with hy_eq
  · have hM_prop : ∀ i ∈ M, i < s.majority ∧ connects o (parentColumn a o) (cs.getD i (false, false)) = true := by
      unfold majorityOutcomes at hM
      by_cases hm : s.majority = 2 ∧
          connects o (parentColumn a o) (cs.getD 0 (false, false)) = true ∧
          connects o (parentColumn a o) (cs.getD 1 (false, false)) = true
      · simp only [hm, and_self, ↓reduceIte, List.mem_cons, Prod.mk.injEq,
          List.not_mem_nil, or_false] at hM
        intro i hi
        rcases hM with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · simp only [mem_singleton] at hi
          subst hi
          exact ⟨by omega, hm.2.1⟩
        · simp only [mem_singleton] at hi
          subst hi
          exact ⟨by omega, hm.2.2⟩
        · simp only [mem_insert, mem_singleton] at hi
          rcases hi with rfl | rfl
          · exact ⟨by omega, hm.2.1⟩
          · exact ⟨by omega, hm.2.2⟩
      · simp only [hm, ↓reduceIte, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hM
        intro i hi
        rw [hM.1, mem_filter, mem_range] at hi
        exact hi
    have hMi_prop : ∀ i ∈ Mi, i = s.majority ∧ s.minority = true ∧
        connects (!o) (parentColumn a o) (cs.getD s.majority (false, false)) = true := by
      intro i hi
      by_cases hr : (if s.minority then some (connects (!o) (parentColumn a o)
          (cs.getD s.majority (false, false))) else none) = some true
      · have hmin : s.minority = true := by by_contra h; simp [h] at hr
        have hconn : connects (!o) (parentColumn a o) (cs.getD s.majority (false, false)) = true := by
          simpa [hmin] using hr
        simp only [hr, ↓reduceIte] at hMi
        split_ifs at hMi
        · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hMi
          rcases hMi with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · simp only [mem_singleton] at hi; exact ⟨hi, hmin, hconn⟩
          · simp at hi
        · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hMi
          rw [hMi.1, mem_singleton] at hi
          exact ⟨hi, hmin, hconn⟩
      · simp only [hr, ↓reduceIte, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hMi
        rw [hMi.1] at hi; simp at hi
    constructor
    · intro i hi hilt
      rw [← hy_eq, mem_union] at hi
      rcases hi with hiM | hiMi
      · exact (hM_prop i hiM).2
      · exfalso; have := (hMi_prop i hiMi).1; omega
    · intro hmin hm
      rw [← hy_eq, mem_union] at hm
      rcases hm with hmM | hmMi
      · exfalso; have := (hM_prop s.majority hmM).1; omega
      · exact (hMi_prop s.majority hmMi).2.2
  · exact absurd rfl hwi_ne

/-- A `connects` edge in direction `d ∈ unitDirs` yields an explicit `layerAdjacent` witness
between occupied layers of `z` and `z + d` inside `η`. -/
theorem connects_layerAdjacent {η : Finset LayerSite} {z d : Site} (hd : d ∈ unitDirs)
    (hc : connects (positive d) (colAt η z) (colAt η (z + d)) = true) :
    ∃ i j : Fin 2, (z, i) ∈ η ∧ (z + d, j) ∈ η ∧ layerAdjacent (z, i) (z + d, j) := by
  rcases z with ⟨z1, z2⟩
  have hd_cases : d = (1, 0) ∨ d = (0, 1) ∨ d = (-1, 0) ∨ d = (0, -1) := by
    simpa [unitDirs, mem_insert, mem_singleton] using hd
  have hnb : (z1, z2) + d ∈ neighbors (z1, z2) := by
    rcases hd_cases with rfl | rfl | rfl | rfl <;>
      simp only [neighbors, mem_insert, mem_singleton, Prod.mk_add_mk, sub_eq_add_neg, add_zero] <;>
      tauto
  have hdisj :
      ((colAt η (z1, z2)).1 = true ∧ (colAt η ((z1, z2) + d)).1 = true) ∨
      ((colAt η (z1, z2)).2 = true ∧ (colAt η ((z1, z2) + d)).2 = true) ∨
      (positive d = true ∧ (colAt η (z1, z2)).1 = true ∧ (colAt η ((z1, z2) + d)).2 = true) ∨
      (positive d = false ∧ (colAt η (z1, z2)).2 = true ∧ (colAt η ((z1, z2) + d)).1 = true) := by
    cases hpd : positive d <;> simp [connects, hpd] at hc <;> tauto
  rcases hdisj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hpd, h1, h2⟩ | ⟨hpd, h1, h2⟩
  · refine ⟨1, 1, ?_, ?_, Or.inl ⟨rfl, hnb⟩⟩
    · simpa [colAt] using h1
    · simpa [colAt] using h2
  · refine ⟨0, 0, ?_, ?_, Or.inl ⟨rfl, hnb⟩⟩
    · simpa [colAt] using h1
    · simpa [colAt] using h2
  · have hpos : d = (1, 0) ∨ d = (0, 1) := by
      rcases hd_cases with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · simp [positive] at hpd
      · simp [positive] at hpd
    refine ⟨1, 0, ?_, ?_, Or.inr (Or.inr (Or.inl ?_))⟩
    · simpa [colAt] using h1
    · simpa [colAt] using h2
    · refine ⟨rfl, rfl, ?_⟩
      rcases hpos with rfl | rfl
      · left; simp only [Prod.mk_add_mk]; exact Prod.ext (by omega) (by omega)
      · right; simp only [Prod.mk_add_mk]; exact Prod.ext (by omega) (by omega)
  · have hneg : d = (-1, 0) ∨ d = (0, -1) := by
      rcases hd_cases with rfl | rfl | rfl | rfl
      · simp [positive] at hpd
      · simp [positive] at hpd
      · exact Or.inl rfl
      · exact Or.inr rfl
    refine ⟨0, 1, ?_, ?_, Or.inr (Or.inr (Or.inr ?_))⟩
    · simpa [colAt] using h1
    · simpa [colAt] using h2
    · refine ⟨rfl, rfl, ?_⟩
      rcases hneg with rfl | rfl
      · left; simp only [Prod.mk_add_mk]; exact Prod.ext (by omega) (by omega)
      · right; simp only [Prod.mk_add_mk]; exact Prod.ext (by omega) (by omega)

/-- Batch revealed at a DFS node `(s, sp)` (`∅` when the stack is empty or there are no free slots). -/
def nodeB (s : State) : Finset Site :=
  match s.stack with
  | [] => ∅
  | e :: _ =>
    let L := slotDirs s.assigned e
    let sh := shapeOf s.assigned e
    if sh ∈ shapes ∧ sh.majority + sh.minority.toNat = L.length then slotSites s.assigned e else ∅

/-- Monotone transport witness selected for `(sh, vClamp)` from `tuned_monotone_transport`. -/
noncomputable def chosenMaskTransport (sh : Shape) (hsh : sh ∈ shapes) (v : ℝ) : Mask → Mask → ℝ :=
  Classical.choose (tuned_monotone_transport sh hsh (clampV sh.majority v)
    (clampV_bounds sh.majority v).1 (clampV_bounds sh.majority v).2)

theorem chosenMaskTransport_spec (sh : Shape) (hsh : sh ∈ shapes) (v : ℝ) :
    MaskTransport sh (fun x ↦ (independentMass q₀Rat sh x : ℝ))
      (fun y ↦ observedMass q₀Rat h₀Rat sh (clampV sh.majority v) y tunedSettings)
      (chosenMaskTransport sh hsh v) :=
  Classical.choose_spec (tuned_monotone_transport sh hsh (clampV sh.majority v)
    (clampV_bounds sh.majority v).1 (clampV_bounds sh.majority v).2)

/-- Comparison-record coupling table at a DFS node `(s, sp)`. -/
noncomputable def nodeW (s : State) (sp : List Frame) : Finset Site → Finset Site → ℝ :=
  match s.stack with
  | [] => fun ξ y ↦ if ξ = ∅ ∧ y = ∅ then 1 else 0
  | e :: _ =>
    let L := slotDirs s.assigned e
    let sh := shapeOf s.assigned e
    if h : sh ∈ shapes ∧ sh.majority + sh.minority.toNat = L.length then
      History.relabel (slotPos e L) L.length (chosenMaskTransport sh h.1 (spineV sp))
    else
      fun ξ y ↦ if ξ = ∅ ∧ y = ∅ then 1 else 0

/-- Hidden-to-record transition probability at a DFS node `s`. -/
def nodeHStep (s : State) : Finset Site → Finset LayerSite → ℝ :=
  match s.stack with
  | [] => fun y _ ↦ if y = ∅ then 1 else 0
  | e :: _ =>
    let L := slotDirs s.assigned e
    let sh := shapeOf s.assigned e
    if sh ∈ shapes ∧ sh.majority + sh.minority.toNat = L.length then
      fun y η ↦
        if y ∈ (slotSites s.assigned e).powerset then
          stepProbFromCols h₀Rat tunedSettings sh (colParent (positive e.dir) (colAt η e.pos))
            (positive e.dir) (L.map (fun d ↦ colAt η (e.pos + d)))
            (History.pull (slotPos e L) L.length y)
        else 0
    else
      fun y _ ↦ if y = ∅ then 1 else 0

/-- Next exploration state after expanding the top entry of `s.stack` on record `y`. -/
def nodeNextState (s : State) (y : Finset Site) : State :=
  match s.stack with
  | [] => s
  | e :: _ =>
    let L := slotDirs s.assigned e
    let sh := shapeOf s.assigned e
    if sh ∈ shapes ∧ sh.majority + sh.minority.toNat = L.length then
      step s (History.pull (slotPos e L) L.length y)
    else
      step s ∅

/-- Next active DFS spine after expanding the top entry of `s.stack` on record `y`. -/
noncomputable def nodeNextSpine (s : State) (sp : List Frame) (y : Finset Site) : List Frame :=
  match s.stack with
  | [] => sp
  | e :: _ =>
    let L := slotDirs s.assigned e
    let sh := shapeOf s.assigned e
    if sh ∈ shapes ∧ sh.majority + sh.minority.toNat = L.length then
      let yMask := History.pull (slotPos e L) L.length y
      let v := clampV sh.majority (spineV sp)
      if successes sh yMask ≠ 0 ∨ minorityBit sh yMask = some true then
        ⟨sh, yMask, v, []⟩ :: sp
      else
        let h := retention h₀Rat sh.majority 0
        let sub : Parent → ℝ := fun a ↦
          (recordFactor q₀Rat h sh.majority 0 (minorityBit sh yMask) a tunedSettings : ℝ)
        match popDone sp sub with
        | Sum.inl sp' => sp'
        | Sum.inr _ => []
    else
      match popDone sp (fun _ ↦ 1) with
      | Sum.inl sp' => sp'
      | Sum.inr _ => []

/-- Build the finite DFS coupled exploration tree with remaining step budget `rem`. -/
noncomputable def dfsBuild : ℕ → State → List Frame → CoupledTree
  | 0, _, _ => .stop
  | rem + 1, s, sp =>
    match s.stack with
    | [] => .stop
    | _ :: _ =>
      .step (nodeB s) (nodeW s sp) (nodeHStep s)
        (fun y ↦ dfsBuild rem (nodeNextState s y) (nodeNextSpine s sp y))

/-- Root hidden-to-record transition: deterministic subset of active root neighbours. -/
def rootHiddenStep (y : Finset Site) (η : Finset LayerSite) : ℝ :=
  if y = rootDirsSet.filter (fun z ↦ colAt η z ≠ (false, false)) then 1 else 0

/-- The depth-`n` coupled exploration tree rooted at `(0, 0)`. -/
noncomputable def rootCoupledTree (n : ℕ) : CoupledTree :=
  .step rootDirsSet rootTable rootHiddenStep
    (fun y ↦ dfsBuild n (rootStateFromSet y) [])

theorem validNodeSub_leaf {sh : Shape} (hsh : sh ∈ shapes) {yMask : Mask} (hyMask : yMask ∈ sh.masks)
    (h0 : successes sh yMask = 0) :
    let h := retention h₀Rat sh.majority 0
    ValidNodeSub (fun a ↦ (recordFactor q₀Rat h sh.majority 0 (minorityBit sh yMask) a tunedSettings : ℝ)) := by
  have hmin1 : ValidMinVal (fun _ ↦ 1) := ⟨by norm_num, rfl, by norm_num, le_rfl⟩
  have hsub := validNodeSub_node hsh hyMask (ws := []) (hlen := by simp [h0])
    (hws := fun _ hw ↦ absurd hw List.not_mem_nil) hmin1
  simpa [h0] using hsub

theorem popDone_stack_inv (sp : List Frame) (hsp : SpineInv sp) {sub : Parent → ℝ}
    (hsub : ValidNodeSub sub) {rest : List Entry}
    (htail : ∃ kRoot : ℕ, rest.map isMinChild = sp.flatMap frameTailMinList ++ List.replicate kRoot false) :
    let sp' := match popDone sp sub with | Sum.inl s' => s' | Sum.inr _ => []
    SpineInv sp' ∧
    (rest = [] → sp' = []) ∧
    (∀ e' rest', rest = e' :: rest' → isMinChild e' = (match sp' with | [] => false | f :: _ => !f.inMaj)) ∧
    (∃ kRoot' : ℕ, rest.tail.map isMinChild = sp'.flatMap frameTailMinList ++ List.replicate kRoot' false) := by
  induction sp generalizing sub with
  | nil =>
    obtain ⟨kRoot, hk⟩ := htail
    simp only [popDone, List.flatMap_nil, List.nil_append] at hk ⊢
    refine ⟨trivial, fun _ ↦ trivial, ?_, ?_⟩
    · intro e' rest' hr
      subst hr
      simp only [List.map_cons] at hk
      rcases kRoot with _ | k'
      · simp at hk
      · rw [List.replicate_succ] at hk
        exact (List.cons.inj hk).1
    · cases rest with
      | nil => exact ⟨0, rfl⟩
      | cons e' rest' =>
        rcases kRoot with _ | k'
        · simp at hk
        · rw [List.map_cons, List.replicate_succ] at hk
          exact ⟨k', (List.cons.inj hk).2⟩
  | cons f fs ih =>
    obtain ⟨hf, hfv, hfs⟩ := hsp
    let h := retention h₀Rat f.shape.majority (successes f.shape f.y)
    let recF := fun a ↦ (recordFactor q₀Rat h f.shape.majority (successes f.shape f.y)
      (minorityBit f.shape f.y) a tunedSettings : ℝ)
    by_cases him : f.doneMaj.length < successes f.shape f.y
    · let f' : Frame := ⟨f.shape, f.y, f.v, f.doneMaj ++ [fun a ↦ majEdgeLift a sub]⟩
      have hf'_len : f'.doneMaj.length ≤ successes f.shape f.y := by
        simp [f', Nat.succ_le_of_lt him]
      have hf'_valid : ∀ w ∈ f'.doneMaj, ValidMajVal w :=
        validMaj_append_one hf.hd_valid hsub.maj
      have hsub_pop : popDone (f :: fs) sub =
          (if (f'.doneMaj.length < successes f.shape f.y) ∨ minorityBit f.shape f.y = some true then
            Sum.inl (f' :: fs)
          else
            popDone fs (fun a ↦ recF a * (f'.doneMaj.map (· a)).prod)) := by
        simp only [popDone, him, ↓reduceIte, f', h, recF]
      dsimp only
      rw [hsub_pop]
      by_cases hmore : f'.doneMaj.length < successes f.shape f.y ∨ minorityBit f.shape f.y = some true
      · simp only [hmore, ↓reduceIte]
        have hf'_inv : FrameInv f' :=
          ⟨hf.hs, hf.hy, hf.hv_lo, hf.hv_hi, hf'_len, hf'_valid, fun heq ↦ by
            rcases hmore with hm | hb
            · dsimp only [f'] at heq hm; exact absurd heq (Nat.ne_of_lt hm)
            · exact hb⟩
        obtain ⟨kRoot, hk⟩ := htail
        have hmore' : f.doneMaj.length + 1 < successes f.shape f.y ∨ minorityBit f.shape f.y = some true := by
          simpa [f'] using hmore
        have hcons := frameTailMinList_cons_inv him (sub := sub) hmore'
        change frameTailMinList f = (!f'.inMaj) :: frameTailMinList f' at hcons
        rw [List.flatMap_cons, hcons, List.cons_append] at hk
        refine ⟨⟨hf'_inv, hfv, hfs⟩, ?_, ?_, ?_⟩
        · intro hr
          rw [hr] at hk
          simp at hk
        · intro e' rest' hr
          subst hr
          rw [List.map_cons] at hk
          exact (List.cons.inj hk).1
        · cases rest with
          | nil => simp at hk
          | cons e' rest' =>
            rw [List.map_cons] at hk
            exact ⟨kRoot, by simpa using (List.cons.inj hk).2⟩
      · simp only [hmore, ↓reduceIte]
        rw [not_or] at hmore
        have hf'_full : f'.doneMaj.length = successes f.shape f.y :=
          Nat.le_antisymm hf'_len (Nat.le_of_not_lt hmore.1)
        let sub_f : Parent → ℝ := fun a ↦ recF a * (f'.doneMaj.map (· a)).prod
        have hmin1 : ValidMinVal (fun _ ↦ 1) := ⟨by norm_num, rfl, by norm_num, le_rfl⟩
        have hsub_f_ok : ValidNodeSub sub_f := by
          simpa [sub_f, mul_one, recF, h] using validNodeSub_node hf.hs hf.hy hf'_full hf'_valid hmin1
        have hmore' : ¬ (f.doneMaj.length + 1 < successes f.shape f.y ∨ minorityBit f.shape f.y = some true) := by
          have hlen' : f'.doneMaj.length = f.doneMaj.length + 1 := by simp [f']
          rw [← hlen']
          exact not_or.mpr hmore
        have hnil := frameTailMinList_nil_inv hf him hmore'
        obtain ⟨kRoot, hk⟩ := htail
        rw [List.flatMap_cons, hnil, List.nil_append] at hk
        exact ih hfs hsub_f_ok ⟨kRoot, hk⟩
    · simp only [popDone, him, ↓reduceIte]
      have hh := retention_bounds f.shape.majority (successes f.shape f.y)
      have hmin_ok : ValidMinVal (fun a ↦ minEdgeLift (h : ℝ) a sub) := hsub.min (h : ℝ) hh.1 hh.2
      let sub_f : Parent → ℝ := fun a ↦ recF a * (f.doneMaj.map (· a)).prod * minEdgeLift (h : ℝ) a sub
      have hlen : f.doneMaj.length = successes f.shape f.y :=
        Nat.le_antisymm hf.hd_len (Nat.le_of_not_lt him)
      have hsub_f_ok : ValidNodeSub sub_f := validNodeSub_node hf.hs hf.hy hlen hf.hd_valid hmin_ok
      have hnil := frameTailMinList_nil_of_min him
      obtain ⟨kRoot, hk⟩ := htail
      rw [List.flatMap_cons, hnil, List.nil_append] at hk
      exact ih hfs hsub_f_ok ⟨kRoot, hk⟩

theorem allDirs_mem_unitDirs {d : Site} (hd : d ∈ allDirs) :
    d ∈ unitDirs ∧ d.1.natAbs + d.2.natAbs ≤ 1 := by
  simp only [allDirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> decide

theorem slotDirs_mem_unitDirs (A : Finset Site) (e : Entry) {d : Site} (hd : d ∈ slotDirs A e) :
    d ∈ unitDirs ∧ d.1.natAbs + d.2.natAbs ≤ 1 := by
  unfold slotDirs at hd
  rw [List.mem_append] at hd
  have ha : d ∈ allDirs := by
    rcases hd with hd1 | hd2
    · exact ((List.mem_filter.mp hd1).1 |> List.mem_filter.mp).1
    · exact ((List.mem_filter.mp hd2).1 |> List.mem_filter.mp).1
  exact allDirs_mem_unitDirs ha

theorem dfsInv_step {n k : ℕ} {s : State} {sp : List Frame} {e : Entry} {rest : List Entry}
    (hinv : DFSInv n k s sp) (hst : s.stack = e :: rest) (hk : k < n) (y : Finset Site) :
    DFSInv n (k + 1) (nodeNextState s y) (nodeNextSpine s sp y) := by
  let L := slotDirs s.assigned e
  let sh := shapeOf s.assigned e
  have hk_min : (freeDirs s.assigned e.pos (minorityDirs e.dir)).length ≤ 1 :=
    minority_le_one hinv.inv hst
  have hsh_len : sh.majority + sh.minority.toNat = L.length := shapeOf_toNat_eq hinv.inv hst
  have he_mem : e ∈ s.stack := by simp [hst]
  have he_spec := hinv.stack_spec e he_mem
  have he_dir : e.dir ∈ unitDirs := (hinv.inv e he_mem).1
  have hpush_abs : ∀ d ∈ L, e.pos + d ≠ (0, 0) ∧ (e.pos + d).1.natAbs + (e.pos + d).2.natAbs ≤ k + 2 := by
    intro d hd
    have hfresh := batch_fresh s.assigned e d hd
    have hneq0 : e.pos + d ≠ (0, 0) := fun h0 ↦ hfresh (h0 ▸ hinv.orig_assigned)
    have hdu := (slotDirs_mem_unitDirs s.assigned e hd).2
    have hsum : (e.pos + d).1.natAbs + (e.pos + d).2.natAbs ≤ k + 2 := by
      have h1 := Int.natAbs_add_le e.pos.1 d.1
      have h2 := Int.natAbs_add_le e.pos.2 d.2
      have he3 := he_spec.2.2
      dsimp only [Prod.fst_add, Prod.snd_add]
      omega
    exact ⟨hneq0, hsum⟩
  have hstep_geom : ∀ yMask : Mask,
      (yMask ⊆ Finset.range L.length) →
      let s' := step s yMask
      Inv s' ∧
      (0, 0) ∈ s'.assigned ∧
      s'.assigned ⊆ insert (0, 0) (boxR n) ∧
      s'.successes ⊆ s'.assigned ∧
      (∀ e' ∈ s'.stack, e'.pos ∈ s'.successes ∧ e'.pos ≠ (0, 0) ∧
        e'.pos.1.natAbs + e'.pos.2.natAbs ≤ k + 2) ∧
      (s'.stack.map Entry.pos).Nodup ∧
      (0, 0) ∉ s'.stack.map Entry.pos ∧
      (∃ popped' : Finset Site,
        (0, 0) ∈ popped' ∧
        popped' ⊆ s'.successes ∧
        Disjoint popped' (s'.stack.map Entry.pos).toFinset ∧
        popped' ∪ (s'.stack.map Entry.pos).toFinset = s'.successes ∧
        (∀ u ∈ popped', neighbors u ⊆ s'.assigned) ∧
        (s'.stack ≠ [] → popped'.card = k + 2)) := by
    intro yMask hyMask s'
    have hs'_eq : s' =
        ⟨s.assigned ∪ (L.map (e.pos + ·)).toFinset, pushed e L yMask ++ rest,
          s.successes ∪ ((pushed e L yMask).map Entry.pos).toFinset⟩ := by
      simp [s', step, hst, L]
    have hpush_fresh : ∀ e' ∈ pushed e L yMask, e'.pos ∉ s.assigned := by
      intro e' he'
      obtain ⟨⟨d, _⟩, ⟨h1, -⟩, rfl⟩ := by
        simpa only [pushed, List.mem_map, List.mem_filter] using he'
      exact batch_fresh s.assigned e d (List.fst_mem_of_mem_zipIdx h1)
    have hpush_sub_L : ∀ e' ∈ pushed e L yMask, e'.pos ∈ (L.map (e.pos + ·)).toFinset := by
      intro e' he'
      obtain ⟨⟨d, _⟩, ⟨h1, -⟩, rfl⟩ := by
        simpa only [pushed, List.mem_map, List.mem_filter] using he'
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨d, List.fst_mem_of_mem_zipIdx h1, rfl⟩)
    refine ⟨by dsimp only [s']; exact inv_step hinv.inv yMask, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hs'_eq]; exact mem_union_left _ hinv.orig_assigned
    · rw [hs'_eq]
      intro z hz
      rw [mem_union] at hz
      rcases hz with hza | hzb
      · exact hinv.assigned_sub hza
      · simp only [List.mem_toFinset, List.mem_map] at hzb
        obtain ⟨d, hd, rfl⟩ := hzb
        obtain ⟨hneq0, hsum⟩ := hpush_abs d hd
        exact mem_insert_of_mem (mem_boxR_of_abs (le_of_lt hk) hneq0 hsum)
    · rw [hs'_eq]
      intro z hz
      rw [mem_union] at hz
      rcases hz with hzs | hzp
      · exact mem_union_left _ (hinv.succ_sub hzs)
      · simp only [List.mem_toFinset, List.mem_map] at hzp
        obtain ⟨e', he', rfl⟩ := hzp
        exact mem_union_right _ (hpush_sub_L e' he')
    · rw [hs'_eq]
      intro e' he'
      rw [List.mem_append] at he'
      rcases he' with hep | her
      · obtain ⟨⟨d, _⟩, ⟨h1, -⟩, rfl⟩ := by
          simpa only [pushed, List.mem_map, List.mem_filter] using hep
        have hd := List.fst_mem_of_mem_zipIdx h1
        obtain ⟨hneq0, hsum⟩ := hpush_abs d hd
        exact ⟨mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hep, rfl⟩)), hneq0, hsum⟩
      · have hmem_st : e' ∈ s.stack := by simp [hst, her]
        have hsp' := hinv.stack_spec e' hmem_st
        exact ⟨mem_union_left _ hsp'.1, hsp'.2.1, by omega⟩
    · rw [hs'_eq]
      dsimp only
      rw [List.map_append, List.nodup_append]
      refine ⟨pushed_nodup_pos e (slotDirs_nodup s.assigned e) yMask, ?_, ?_⟩
      · have hn := hinv.stack_nodup
        rw [hst, List.map_cons, List.nodup_cons] at hn
        exact hn.2
      · intro z hz1 b hb hzb
        subst hzb
        simp only [List.mem_map] at hz1 hb
        obtain ⟨e1, he1, rfl⟩ := hz1
        obtain ⟨e2, he2, heq⟩ := hb
        have hn := hpush_fresh e1 he1
        have hm : e2 ∈ s.stack := by simp [hst, he2]
        have hs2 : e2.pos ∈ s.assigned := hinv.succ_sub (hinv.stack_spec e2 hm).1
        exact hn (heq ▸ hs2)
    · rw [hs'_eq]
      intro h0
      simp only [List.mem_map, List.mem_append] at h0
      obtain ⟨e', he', he'0⟩ := h0
      rcases he' with hep | her
      · exact (hpush_fresh e' hep) (he'0.symm ▸ hinv.orig_assigned)
      · exact hinv.orig_not_stack (List.mem_map.mpr ⟨e', by simp [hst, her], he'0⟩)
    · obtain ⟨popped, h0p, hps, hdis, hun, hnb, hcard⟩ := hinv.popped_exists
      have hst_ne : s.stack ≠ [] := by simp [hst]
      have hpcard := hcard hst_ne
      have he_not_pop : e.pos ∉ popped := fun hmem ↦
        disjoint_left.mp hdis hmem (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he_mem, rfl⟩))
      refine ⟨insert e.pos popped, mem_insert_of_mem h0p, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hs'_eq]
        intro z hz
        rw [mem_insert] at hz
        rcases hz with rfl | hzp
        · exact mem_union_left _ he_spec.1
        · exact mem_union_left _ (hps hzp)
      · rw [hs'_eq]
        dsimp only
        rw [List.map_append, List.toFinset_append, disjoint_union_right]
        constructor
        · rw [disjoint_insert_left]
          refine ⟨?_, ?_⟩
          · intro hc
            simp only [List.mem_toFinset, List.mem_map] at hc
            obtain ⟨e', he', he'eq⟩ := hc
            exact hpush_fresh e' he' (he'eq ▸ hinv.succ_sub he_spec.1)
          · rw [disjoint_left]
            intro z hzp hc
            simp only [List.mem_toFinset, List.mem_map] at hc
            obtain ⟨e', he', rfl⟩ := hc
            exact hpush_fresh e' he' (hinv.succ_sub (hps hzp))
        · rw [disjoint_insert_left]
          refine ⟨?_, ?_⟩
          · have hn := hinv.stack_nodup
            rw [hst, List.map_cons, List.nodup_cons] at hn
            simpa using hn.1
          · rw [disjoint_left]
            intro z hzp hzst
            simp only [List.mem_toFinset, List.mem_map] at hzst
            obtain ⟨e', he', rfl⟩ := hzst
            exact disjoint_left.mp hdis hzp (List.mem_toFinset.mpr (List.mem_map.mpr ⟨e', by simp [hst, he'], rfl⟩))
      · rw [hs'_eq]
        dsimp only
        rw [List.map_append, List.toFinset_append]
        have hst_eq : (s.stack.map Entry.pos).toFinset =
            insert e.pos (rest.map Entry.pos).toFinset := by
          simp [hst]
        ext z
        simp only [mem_union, mem_insert, List.mem_toFinset, List.mem_map]
        constructor
        · intro hlhs
          rcases hlhs with (rfl | hzp) | (⟨e', he', rfl⟩ | ⟨e', he', rfl⟩)
          · exact Or.inl (hun ▸ mem_union_right _ (by simp [hst]))
          · exact Or.inl (hps hzp)
          · exact Or.inr ⟨e', he', rfl⟩
          · exact Or.inl (hun ▸ mem_union_right _ (List.mem_toFinset.mpr
              (List.mem_map.mpr ⟨e', hst.symm ▸ List.mem_cons_of_mem e he', rfl⟩)))
        · intro hrhs
          rcases hrhs with hzs | ⟨e', he', rfl⟩
          · rw [← hun, mem_union, hst_eq] at hzs
            simp only [mem_insert, List.mem_toFinset, List.mem_map] at hzs
            rcases hzs with hzp | rfl | ⟨e', he', rfl⟩
            · exact Or.inl (Or.inr hzp)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr (Or.inr ⟨e', he', rfl⟩)
          · exact Or.inr (Or.inl ⟨e', he', rfl⟩)
      · rw [hs'_eq]
        intro u hu
        rw [mem_insert] at hu
        rcases hu with rfl | hup
        · exact neighbors_subset_after s.assigned e he_dir
        · exact fun w hw ↦ mem_union_left _ (hnb u hup hw)
      · intro _
        rw [card_insert_of_notMem he_not_pop, hpcard]
  by_cases hcond : sh ∈ shapes ∧ sh.majority + sh.minority.toNat = L.length
  · let yMask := History.pull (slotPos e L) L.length y
    have hyMask_sub : yMask ⊆ Finset.range L.length := History.pull_subset y
    have hyMask_mem : yMask ∈ sh.masks := by
      rw [Shape.masks, hcond.2, mem_powerset]
      exact hyMask_sub
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hstep_geom yMask hyMask_sub
    have hns : nodeNextState s y = step s yMask := by simp [nodeNextState, hst, L, sh, hcond, yMask]
    rw [hns]
    have hv_bnds := inputFloor_le_spineV hinv hst
    have hv_eq : clampV sh.majority (spineV sp) = spineV sp := clampV_eq_self hv_bnds.1 hv_bnds.2
    have hpush_min := pushed_isMinChild_eq s.assigned e yMask hk_min
    change (pushed e L yMask).map isMinChild =
      List.replicate (successes sh yMask) false ++
        (if minorityBit sh yMask = some true then [true] else []) at hpush_min
    by_cases hmore : successes sh yMask ≠ 0 ∨ minorityBit sh yMask = some true
    · have hnsp : nodeNextSpine s sp y = ⟨sh, yMask, clampV sh.majority (spineV sp), []⟩ :: sp := by
        simp [nodeNextSpine, hst, L, sh, hcond, yMask, hmore]
      rw [hnsp]
      let f_e : Frame := ⟨sh, yMask, clampV sh.majority (spineV sp), []⟩
      have hf_e_inv : FrameInv f_e :=
        ⟨hcond.1, hyMask_mem, (clampV_bounds _ _).1, (clampV_bounds _ _).2,
          Nat.zero_le _, fun _ hw ↦ absurd hw List.not_mem_nil, fun heq ↦ by
            rcases hmore with hne0 | hb
            · exact absurd heq.symm hne0
            · exact hb⟩
      have hsp'_inv : SpineInv (f_e :: sp) := ⟨hf_e_inv, hv_eq, hinv.spine_inv⟩
      have hfull_eq : frameFullMinList f_e = (pushed e L yMask).map isMinChild := by
        rw [hpush_min]
        unfold frameFullMinList frameTailMinList Frame.inMaj
        rcases Nat.eq_zero_or_pos (successes sh yMask) with hj0 | hjpos
        · have hb : minorityBit sh yMask = some true := by
            rcases hmore with hne0 | hb
            · exact absurd hj0 hne0
            · exact hb
          dsimp only [f_e]
          simp [hj0, hb]
        · have hj1 : ∃ j', successes sh yMask = j' + 1 := ⟨successes sh yMask - 1, by omega⟩
          rcases hj1 with ⟨j', hj'⟩
          dsimp only [f_e]
          simp [hj', List.replicate_succ]
      have hpush_ne : pushed e L yMask ≠ [] := by
        intro hnil
        rw [hnil, List.map_nil] at hfull_eq
        simp [frameFullMinList] at hfull_eq
      obtain ⟨e1, rest1, he1⟩ := List.exists_cons_of_ne_nil hpush_ne
      have hst'_eq : (step s yMask).stack = e1 :: (rest1 ++ rest) := by
        simp [step, hst, L, he1]
      refine ⟨g1, g2, g3, g4, g5, g6, g7, hsp'_inv, ?_, ?_, ?_, g8⟩
      · intro hem; rw [hst'_eq] at hem; simp at hem
      · intro e' rest' hr
        rw [hst'_eq] at hr
        obtain ⟨rfl, -⟩ := List.cons.inj hr
        have hm1 := congrArg List.head? hfull_eq
        rw [he1, List.map_cons, frameFullMinList] at hm1
        simpa using hm1.symm
      · obtain ⟨kRoot, hkRoot⟩ := hinv.tail_match
        simp only [hst, List.tail_cons] at hkRoot
        have htail1 : rest1.map isMinChild = frameTailMinList f_e := by
          have hm := hfull_eq.symm
          rw [he1, List.map_cons, frameFullMinList] at hm
          exact (List.cons.inj hm).2
        refine ⟨kRoot, ?_⟩
        rw [hst'_eq, List.tail_cons, List.map_append, htail1, hkRoot, List.flatMap_cons]
        change frameTailMinList f_e ++ (List.flatMap frameTailMinList sp ++ List.replicate kRoot false) =
          (frameTailMinList f_e ++ List.flatMap frameTailMinList sp) ++ List.replicate kRoot false
        rw [List.append_assoc]
    · have hnsp : nodeNextSpine s sp y =
          match popDone sp (fun a ↦ (recordFactor q₀Rat (retention h₀Rat sh.majority 0) sh.majority
            0 (minorityBit sh yMask) a tunedSettings : ℝ)) with
          | Sum.inl sp' => sp'
          | Sum.inr _ => [] := by
        simp [nodeNextSpine, hst, L, sh, hcond, yMask, hmore]
      rw [hnsp]
      have hj0 : successes sh yMask = 0 := by
        by_contra hne0; exact hmore (Or.inl hne0)
      have hmb : ¬ minorityBit sh yMask = some true := fun hb ↦ hmore (Or.inr hb)
      have hpush_nil : pushed e L yMask = [] := by
        rw [← List.map_eq_nil_iff (f := isMinChild), hpush_min, hj0]
        simp [hmb]
      have hst'_eq : (step s yMask).stack = rest := by
        simp [step, hst, L, hpush_nil]
      have hsub_ok := validNodeSub_leaf hcond.1 hyMask_mem hj0
      have htail_rest : ∃ kRoot, rest.map isMinChild =
          sp.flatMap frameTailMinList ++ List.replicate kRoot false := by
        obtain ⟨kRoot, hkRoot⟩ := hinv.tail_match
        simp only [hst, List.tail_cons] at hkRoot
        exact ⟨kRoot, hkRoot⟩
      obtain ⟨p1, p2, p3, p4⟩ := popDone_stack_inv sp hinv.spine_inv hsub_ok htail_rest
      cases hpop_res : popDone sp (fun a ↦ (recordFactor q₀Rat (retention h₀Rat sh.majority 0)
          sh.majority 0 (minorityBit sh yMask) a tunedSettings : ℝ)) with
      | inl sp' =>
        simp only [hpop_res] at p1 p2 p3 p4 ⊢
        refine ⟨g1, g2, g3, g4, g5, g6, g7, p1, ?_, ?_, ?_, g8⟩
        · intro hem; rw [hst'_eq] at hem; exact p2 hem
        · intro e' rest' hr; rw [hst'_eq] at hr
          cases sp' with
          | nil => exact p3 e' rest' hr
          | cons fh ft => exact p3 e' rest' hr
        · rw [hst'_eq]; exact p4
      | inr _ =>
        simp only [hpop_res] at p1 p2 p3 p4 ⊢
        refine ⟨g1, g2, g3, g4, g5, g6, g7, p1, fun _ ↦ rfl, ?_, ?_, g8⟩
        · intro e' rest' hr; rw [hst'_eq] at hr; exact p3 e' rest' hr
        · rw [hst'_eq]; exact p4
  · have hns : nodeNextState s y = step s ∅ := by simp [nodeNextState, hst, L, sh, hcond]
    have hnsp : nodeNextSpine s sp y =
        match popDone sp (fun _ ↦ 1) with | Sum.inl sp' => sp' | Sum.inr _ => [] := by
      simp [nodeNextSpine, hst, L, sh, hcond]
    rw [hns, hnsp]
    have hL_nil : L = [] := by
      by_contra hL_ne
      exact hcond ⟨shapeOf_mem_shapes hinv.inv hst hL_ne, hsh_len⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := hstep_geom ∅ (empty_subset _)
    have hpush_nil : pushed e L ∅ = [] := by simp [L, hL_nil, pushed]
    have hst'_eq : (step s ∅).stack = rest := by simp [step, hst, L, hpush_nil]
    have htail_rest : ∃ kRoot, rest.map isMinChild =
        sp.flatMap frameTailMinList ++ List.replicate kRoot false := by
      obtain ⟨kRoot, hkRoot⟩ := hinv.tail_match
      simp only [hst, List.tail_cons] at hkRoot
      exact ⟨kRoot, hkRoot⟩
    obtain ⟨p1, p2, p3, p4⟩ := popDone_stack_inv sp hinv.spine_inv validNodeSub_one htail_rest
    cases hpop_res : popDone sp (fun _ ↦ 1) with
    | inl sp' =>
      simp only [hpop_res] at p1 p2 p3 p4 ⊢
      refine ⟨g1, g2, g3, g4, g5, g6, g7, p1, ?_, ?_, ?_, g8⟩
      · intro hem; rw [hst'_eq] at hem; exact p2 hem
      · intro e' rest' hr; rw [hst'_eq] at hr
        cases sp' with
        | nil => exact p3 e' rest' hr
        | cons fh ft => exact p3 e' rest' hr
      · rw [hst'_eq]; exact p4
    | inr _ =>
      simp only [hpop_res] at p1 p2 p3 p4 ⊢
      refine ⟨g1, g2, g3, g4, g5, g6, g7, p1, fun _ ↦ rfl, ?_, ?_, g8⟩
      · intro e' rest' hr; rw [hst'_eq] at hr; exact p3 e' rest' hr
      · rw [hst'_eq]; exact p4

theorem nodeW_spec {n k : ℕ} {s : State} {sp : List Frame} {e : Entry} {rest : List Entry}
    (hinv : DFSInv n k s sp) (hst : s.stack = e :: rest) (hk : k ≤ n) :
    let B := nodeB s
    B ⊆ boxR n \ s.assigned ∧
    (∀ ξ ∈ B.powerset, ∑ y ∈ B.powerset, nodeW s sp ξ y = History.prodMass (q₀Rat : ℝ) B ξ) ∧
    (∀ ξ y, nodeW s sp ξ y ≠ 0 → ξ ⊆ y) ∧
    (∀ ξ y, 0 ≤ nodeW s sp ξ y) ∧
    (∀ y ∈ B.powerset, ∑ ξ ∈ B.powerset, nodeW s sp ξ y =
      if slotDirs s.assigned e ≠ [] then
        let L := slotDirs s.assigned e
        let sh := shapeOf s.assigned e
        observedMass q₀Rat h₀Rat sh (spineV sp) (History.pull (slotPos e L) L.length y) tunedSettings
      else 1) := by
  let L := slotDirs s.assigned e
  let sh := shapeOf s.assigned e
  have hsh_len : sh.majority + sh.minority.toNat = L.length := shapeOf_toNat_eq hinv.inv hst
  by_cases hL : L = []
  · have hcond : ¬ (sh ∈ shapes ∧ sh.majority + sh.minority.toNat = L.length) := by
      intro ⟨hsh, hl⟩
      have h0 : sh.majority = 0 ∧ sh.minority = false := by
        rw [hL, List.length_nil] at hl
        cases hmin : sh.minority
        · simp [hmin] at hl; exact ⟨hl, rfl⟩
        · simp [hmin] at hl
      have hsh_eq : sh = ⟨0, false⟩ := by
        rcases sh with ⟨m_s, b_s⟩
        dsimp only at h0
        rw [h0.1, h0.2]
      rw [hsh_eq] at hsh; simp [shapes] at hsh
    have hB : nodeB s = ∅ := by simp [nodeB, hst, L, sh, hcond]
    have hW : nodeW s sp = fun ξ y ↦ if ξ = ∅ ∧ y = ∅ then 1 else 0 := by
      simp [nodeW, hst, L, sh, hcond]
    intro B
    dsimp only [B]
    rw [hB, hW]
    refine ⟨empty_subset _, ?_, ?_, ?_, ?_⟩
    · intro ξ hξ; simp only [powerset_empty, mem_singleton] at hξ; subst hξ
      simp [History.prodMass]
    · intro ξ y hne; dsimp only at hne; split_ifs at hne with h0
      · rw [h0.1, h0.2]
      · exact absurd rfl hne
    · intro ξ y; dsimp only; split_ifs <;> norm_num
    · intro y hy; simp only [powerset_empty, mem_singleton] at hy; subst hy
      simp [L, hL]
  · have hsh : sh ∈ shapes := shapeOf_mem_shapes hinv.inv hst hL
    have hcond : sh ∈ shapes ∧ sh.majority + sh.minority.toNat = L.length := ⟨hsh, hsh_len⟩
    let φ := slotPos e L
    have hinj : Set.InjOn φ (Finset.range (sh.majority + sh.minority.toNat)) := by
      rw [hsh_len]; exact slotPos_injOn e (slotDirs_nodup s.assigned e)
    have hinj_L : Set.InjOn φ (Finset.range L.length) := slotPos_injOn e (slotDirs_nodup s.assigned e)
    have hB : nodeB s = Finset.image φ (Finset.range (sh.majority + sh.minority.toNat)) := by
      simp [nodeB, hst, L, sh, hcond, φ, slotSites_eq_image]
    have hB_L : nodeB s = Finset.image φ (Finset.range L.length) := by
      rw [← hsh_len]; exact hB
    have hB_slot : nodeB s = slotSites s.assigned e := by simp [nodeB, hst, L, sh, hcond]
    have hB_img : slotSites s.assigned e = Finset.image φ (Finset.range (sh.majority + sh.minority.toNat)) := by
      rw [← hB_slot, hB]
    have hW_eq : nodeW s sp = History.relabel φ L.length (chosenMaskTransport sh hsh (spineV sp)) := by
      simp [nodeW, hst, L, sh, hcond, φ]
    have hMT := chosenMaskTransport_spec sh hsh (spineV sp)
    obtain ⟨hrow, hsupp, hnn⟩ := History.site_table_of_transport q₀Rat sh _ _ hMT hinj
    have he_mem : e ∈ s.stack := by simp [hst]
    have he_spec := hinv.stack_spec e he_mem
    have hv_bnds := inputFloor_le_spineV hinv hst
    have hv_eq : clampV sh.majority (spineV sp) = spineV sp := clampV_eq_self hv_bnds.1 hv_bnds.2
    intro B
    dsimp only [B]
    rw [hB_slot]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      simp only [slotSites, List.mem_toFinset, List.mem_map] at hz
      obtain ⟨d, hd, rfl⟩ := hz
      have hfresh := batch_fresh s.assigned e d hd
      have hneq0 : e.pos + d ≠ (0, 0) := fun h0 ↦ hfresh (h0 ▸ hinv.orig_assigned)
      have hdu := (slotDirs_mem_unitDirs s.assigned e hd).2
      have hsum : (e.pos + d).1.natAbs + (e.pos + d).2.natAbs ≤ k + 2 := by
        have h1 := Int.natAbs_add_le e.pos.1 d.1
        have h2 := Int.natAbs_add_le e.pos.2 d.2
        have he3 := he_spec.2.2
        dsimp only [Prod.fst_add, Prod.snd_add]
        omega
      exact mem_sdiff.mpr ⟨mem_boxR_of_abs hk hneq0 hsum, hfresh⟩
    · simpa [hB_img, hW_eq, hsh_len] using hrow
    · simpa [hW_eq, hsh_len] using hsupp
    · simpa [hW_eq, hsh_len] using hnn
    · intro y hy
      rw [← hB_slot, hB_L, mem_powerset] at hy
      rw [← hB_slot, hB_L]
      have hyMask : History.pull φ L.length y ∈ sh.masks := by
        rw [Shape.masks, hsh_len, mem_powerset]
        exact History.pull_subset y
      have hcol := hMT.col_sum (History.pull φ L.length y) hyMask
      rw [hv_eq] at hcol
      rw [hW_eq]
      have hre :
          ∑ ξ ∈ (Finset.image φ (Finset.range L.length)).powerset,
              History.relabel φ L.length (chosenMaskTransport sh hsh (spineV sp)) ξ y =
            ∑ i ∈ sh.masks, chosenMaskTransport sh hsh (spineV sp) i (History.pull φ L.length y) := by
        refine sum_nbij' (History.pull φ L.length) (Finset.image φ) ?_ ?_ ?_ ?_ ?_
        · intro ξ hξ
          rw [Shape.masks, hsh_len, mem_powerset]
          exact History.pull_subset ξ
        · intro i hi
          rw [Shape.masks, hsh_len, mem_powerset] at hi
          rw [mem_powerset]
          exact Finset.image_subset_image hi
        · intro ξ hξ
          rw [mem_powerset] at hξ
          exact History.image_pull hξ
        · intro i hi
          rw [Shape.masks, hsh_len, mem_powerset] at hi
          exact History.pull_image hinj_L hi
        · intro ξ hξ
          rw [mem_powerset] at hξ
          simp [History.relabel, hξ, hy]
      rw [hre, hcol]
      simp [L, hL, sh, φ]

theorem nodeHStep_spec {n k : ℕ} {s : State} {sp : List Frame} {e : Entry} {rest : List Entry}
    (hinv : DFSInv n k s sp) (hst : s.stack = e :: rest) :
    (∀ y ∈ (nodeB s).powerset, ∀ η, 0 ≤ nodeHStep s y η) ∧
    (∀ η, ∑ y ∈ (nodeB s).powerset, nodeHStep s y η = 1) ∧
    (∀ y, y ∉ (nodeB s).powerset → ∀ η, nodeHStep s y η = 0) := by
  let L := slotDirs s.assigned e
  let sh := shapeOf s.assigned e
  have hsh_len : sh.majority + sh.minority.toNat = L.length := shapeOf_toNat_eq hinv.inv hst
  by_cases hL : L = []
  · have hcond : ¬ (sh ∈ shapes ∧ sh.majority + sh.minority.toNat = L.length) := by
      intro ⟨hsh, hl⟩
      have h0 : sh.majority = 0 ∧ sh.minority = false := by
        rw [hL, List.length_nil] at hl
        cases hmin : sh.minority
        · simp [hmin] at hl; exact ⟨hl, rfl⟩
        · simp [hmin] at hl
      have hsh_eq : sh = ⟨0, false⟩ := by
        rcases sh with ⟨m_s, b_s⟩
        dsimp only at h0
        rw [h0.1, h0.2]
      rw [hsh_eq] at hsh; simp [shapes] at hsh
    have hB : nodeB s = ∅ := by simp [nodeB, hst, L, sh, hcond]
    have hH : nodeHStep s = fun y _ ↦ if y = ∅ then 1 else 0 := by
      simp [nodeHStep, hst, L, sh, hcond]
    rw [hB, hH]
    refine ⟨?_, ?_, ?_⟩
    · intro y hy η; simp only [powerset_empty, mem_singleton] at hy; simp [hy]
    · intro η; simp
    · intro y hy η; simp only [powerset_empty, mem_singleton] at hy; simp [hy]
  · have hsh : sh ∈ shapes := shapeOf_mem_shapes hinv.inv hst hL
    have hcond : sh ∈ shapes ∧ sh.majority + sh.minority.toNat = L.length := ⟨hsh, hsh_len⟩
    let φ := slotPos e L
    have hinj_L : Set.InjOn φ (Finset.range L.length) := slotPos_injOn e (slotDirs_nodup s.assigned e)
    have hB : nodeB s = slotSites s.assigned e := by simp [nodeB, hst, L, sh, hcond]
    have hB_img : slotSites s.assigned e = Finset.image φ (Finset.range L.length) := by
      simpa [φ, slotPos] using slotSites_eq_image s.assigned e
    have hH : nodeHStep s = fun y η ↦
        if y ∈ (slotSites s.assigned e).powerset then
          (stepProbFromCols h₀Rat tunedSettings sh (colParent (positive e.dir) (colAt η e.pos))
            (positive e.dir) (L.map (fun d ↦ colAt η (e.pos + d)))
            (History.pull φ L.length y) : ℝ)
        else 0 := by
      simp [nodeHStep, hst, L, sh, hcond, φ]
    rw [hB, hH]
    refine ⟨?_, ?_, ?_⟩
    · intro y hy η
      simp only [hy, ↓reduceIte]
      exact_mod_cast stepProbFromCols_nonneg (colParent (positive e.dir) (colAt η e.pos))
        (positive e.dir) sh (L.map (fun d ↦ colAt η (e.pos + d))) (History.pull φ L.length y)
    · intro η
      have h1 :
          ∑ y ∈ (slotSites s.assigned e).powerset,
              (if y ∈ (slotSites s.assigned e).powerset then
                (stepProbFromCols h₀Rat tunedSettings sh (colParent (positive e.dir) (colAt η e.pos))
                  (positive e.dir) (L.map (fun d ↦ colAt η (e.pos + d)))
                  (History.pull φ L.length y) : ℝ)
              else 0) =
            ∑ yMask ∈ sh.masks,
              (stepProbFromCols h₀Rat tunedSettings sh (colParent (positive e.dir) (colAt η e.pos))
                (positive e.dir) (L.map (fun d ↦ colAt η (e.pos + d))) yMask : ℝ) := by
        refine sum_nbij' (History.pull φ L.length) (Finset.image φ) ?_ ?_ ?_ ?_ ?_
        · intro y _
          rw [Shape.masks, hsh_len, mem_powerset]
          exact History.pull_subset y
        · intro yMask hyMask
          rw [Shape.masks, hsh_len, mem_powerset] at hyMask
          rw [hB_img, mem_powerset]
          exact Finset.image_subset_image hyMask
        · intro y hy
          rw [hB_img, mem_powerset] at hy
          exact History.image_pull hy
        · intro yMask hyMask
          rw [Shape.masks, hsh_len, mem_powerset] at hyMask
          exact History.pull_image hinj_L hyMask
        · intro y hy
          simp [hy]
      rw [h1]
      exact_mod_cast sum_stepProbFromCols (colParent (positive e.dir) (colAt η e.pos))
        (positive e.dir) sh hsh (L.map (fun d ↦ colAt η (e.pos + d)))
    · intro y hy η; simp [hy]

theorem nodeNextState_assigned {n k : ℕ} {s : State} {sp : List Frame} {e : Entry} {rest : List Entry}
    (hinv : DFSInv n k s sp) (hst : s.stack = e :: rest) (y : Finset Site) :
    (nodeNextState s y).assigned = s.assigned ∪ nodeB s := by
  let L := slotDirs s.assigned e
  let sh := shapeOf s.assigned e
  by_cases hcond : sh ∈ shapes ∧ sh.majority + sh.minority.toNat = L.length
  · simp [nodeNextState, nodeB, step, hst, L, sh, hcond, slotSites]
  · have hL_nil : L = [] := by
      by_contra hL_ne
      exact hcond ⟨shapeOf_mem_shapes hinv.inv hst hL_ne, shapeOf_toNat_eq hinv.inv hst⟩
    have hnot : ¬ (shapeOf s.assigned e ∈ shapes ∧
        (shapeOf s.assigned e).majority + (shapeOf s.assigned e).minority.toNat =
          (slotDirs s.assigned e).length) := hcond
    simp only [nodeNextState, nodeB, step, hst, hnot, ↓reduceIte]
    simp [L, hL_nil]

theorem dfsBuild_wf {n : ℕ} (rem k : ℕ) (s : State) (sp : List Frame)
    (hinv : DFSInv n k s sp) (hk : k + rem = n) :
    CoupledWF (dfsBuild rem s sp) (boxR n \ s.assigned) ∧
      HiddenZeroOnZeroCol (dfsBuild rem s sp) := by
  induction rem generalizing k s sp with
  | zero => exact ⟨trivial, trivial⟩
  | succ rem ih =>
    cases hst : s.stack with
    | nil => simp [dfsBuild, hst, CoupledWF, HiddenZeroOnZeroCol]
    | cons e rest =>
      have hk_lt : k < n := by omega
      obtain ⟨hB_sub, hrow, hsupp, hnn, hcol⟩ := nodeW_spec hinv hst (le_of_lt hk_lt)
      obtain ⟨hhnn, hsum_h, hh0⟩ := nodeHStep_spec hinv hst
      have hsub_ih : ∀ y : Finset Site,
          CoupledWF (dfsBuild rem (nodeNextState s y) (nodeNextSpine s sp y))
            ((boxR n \ s.assigned) \ nodeB s) ∧
          HiddenZeroOnZeroCol (dfsBuild rem (nodeNextState s y) (nodeNextSpine s sp y)) := by
        intro y
        have hdiff : (boxR n \ s.assigned) \ nodeB s = boxR n \ (nodeNextState s y).assigned := by
          rw [nodeNextState_assigned hinv hst y, sdiff_sdiff_left]
        rw [hdiff]
        exact ih (k + 1) (nodeNextState s y) (nodeNextSpine s sp y) (dfsInv_step hinv hst hk_lt y) (by omega)
      have hzero : ∀ y ∈ (nodeB s).powerset,
          (∑ ξ' ∈ (nodeB s).powerset, nodeW s sp ξ' y) = 0 → ∀ η, nodeHStep s y η = 0 := by
        intro y hy hcs η
        rw [hcol y hy] at hcs
        split_ifs at hcs with hL
        · let L := slotDirs s.assigned e
          let sh := shapeOf s.assigned e
          have hsh : sh ∈ shapes := shapeOf_mem_shapes hinv.inv hst hL
          have hsh_len : sh.majority + sh.minority.toNat = L.length := shapeOf_toNat_eq hinv.inv hst
          have hyMask : History.pull (slotPos e L) L.length y ∈ sh.masks := by
            rw [Shape.masks, hsh_len, mem_powerset]
            exact History.pull_subset y
          have hpos := observedMass_pos hsh hyMask (spineV_nonneg hinv.spine_inv)
          exact absurd hcs hpos.ne'
        · norm_num at hcs
      refine ⟨?_, ?_⟩
      · simp only [dfsBuild, hst, CoupledWF]
        exact ⟨hB_sub, hrow, hsupp, hnn, hhnn, hsum_h, hh0, fun y ↦ (hsub_ih y).1⟩
      · simp only [dfsBuild, hst, HiddenZeroOnZeroCol]
        exact ⟨hzero, fun y ↦ (hsub_ih y).2⟩

private theorem prodMass_root_pos (y : Finset Site) :
    0 < History.prodMass (1 - (q₀Rat : ℝ) ^ 2) rootDirsSet y := by
  unfold History.prodMass
  refine prod_pos fun z _ ↦ ?_
  split_ifs <;> norm_num [q₀Rat]

theorem dfsCoupledTree_wf (n : ℕ) :
    CoupledWF (rootCoupledTree n) (boxR n) := by
  refine ⟨rootDirsSet_subset_boxR n, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ξ hξ; exact rootTable_row_sum hξ
  · intro ξ y hne; exact rootTable_supported hne
  · intro ξ y; exact rootTable_nonneg ξ y
  · intro y _ η; unfold rootHiddenStep; split_ifs <;> norm_num
  · intro η
    let yη := rootDirsSet.filter (fun z ↦ colAt η z ≠ (false, false))
    have hyη : yη ∈ rootDirsSet.powerset := mem_powerset.mpr (filter_subset _ _)
    unfold rootHiddenStep
    change (∑ y ∈ rootDirsSet.powerset, if y = yη then (1 : ℝ) else 0) = 1
    rw [sum_ite_eq']
    simp [hyη]
  · intro y hy η
    unfold rootHiddenStep
    split_ifs with heq
    · exfalso; apply hy; rw [heq, mem_powerset]; exact filter_subset _ _
    · rfl
  · intro y
    have hass : boxR n \ rootDirsSet = boxR n \ (rootStateFromSet y).assigned := by
      ext z
      simp only [mem_sdiff, rootStateFromSet, rootState, mem_insert, List.mem_toFinset, List.mem_map,
        rootDirsSet]
      constructor
      · rintro ⟨hzB, hzR⟩
        refine ⟨hzB, ?_⟩
        rintro (rfl | ⟨d, hd, rfl⟩)
        · exact not_origin_mem_boxR n hzB
        · apply hzR
          simp only [allDirs, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with rfl | rfl | rfl | rfl <;> decide
      · rintro ⟨hzB, hza⟩
        refine ⟨hzB, fun hzR ↦ hza (Or.inr ?_)⟩
        simp only [mem_singleton] at hzR
        rcases hzR with rfl | rfl | rfl | rfl <;>
          [exact ⟨(1, 0), by simp [allDirs], rfl⟩;
           exact ⟨(0, 1), by simp [allDirs], rfl⟩;
           exact ⟨(-1, 0), by simp [allDirs], rfl⟩;
           exact ⟨(0, -1), by simp [allDirs], rfl⟩]
    rw [hass]
    exact (dfsBuild_wf n 0 (rootStateFromSet y) [] (dfsInv_root n y) (zero_add n)).1

theorem dfsCoupledTree_zeroCol (n : ℕ) :
    HiddenZeroOnZeroCol (rootCoupledTree n) := by
  refine ⟨?_, fun y ↦ ?_⟩
  · intro y hy hcs η
    rw [rootTable_col_sum hy] at hcs
    exact absurd hcs (prodMass_root_pos y).ne'
  · exact (dfsBuild_wf n 0 (rootStateFromSet y) [] (dfsInv_root n y) (zero_add n)).2

/-! ### Agreement on `layerBoxR n` and the deterministic cluster certificate -/

theorem colAt_eq_of_eqOn {η₁ η₂ : Finset LayerSite} {z : Site}
    (hz : ∀ j : Fin 2, (z, j) ∈ η₁ ↔ (z, j) ∈ η₂) :
    colAt η₁ z = colAt η₂ z := by
  simp [colAt, hz 0, hz 1]

theorem dfsBuild_congr_layer {n : ℕ} (rem k : ℕ) (s : State) (sp : List Frame)
    (hinv : DFSInv n k s sp) (hk : k + rem = n)
    (ξ : Finset Site) {η₁ η₂ : Finset LayerSite}
    (hagree : ∀ z ∈ boxR n, ∀ j : Fin 2, (z, j) ∈ η₁ ↔ (z, j) ∈ η₂) :
    coupledWeight (dfsBuild rem s sp) (boxR n \ s.assigned) ξ η₁ =
      coupledWeight (dfsBuild rem s sp) (boxR n \ s.assigned) ξ η₂ := by
  induction rem generalizing k s sp ξ with
  | zero => rfl
  | succ rem ih =>
    cases hst : s.stack with
    | nil => simp only [dfsBuild, hst]; rfl
    | cons e rest =>
      have hk_lt : k < n := by omega
      have hB_sub := (nodeW_spec hinv hst (le_of_lt hk_lt)).1
      have he_mem : e ∈ s.stack := by simp [hst]
      have he_box : e.pos ∈ boxR n := by
        have := hinv.assigned_sub (hinv.succ_sub (hinv.stack_spec e he_mem).1)
        rw [mem_insert] at this
        exact this.resolve_left (hinv.stack_spec e he_mem).2.1
      have hH_eq : ∀ y ∈ (nodeB s).powerset, nodeHStep s y η₁ = nodeHStep s y η₂ := by
        intro y _
        let L := slotDirs s.assigned e
        let sh := shapeOf s.assigned e
        by_cases hcond : sh ∈ shapes ∧ sh.majority + sh.minority.toNat = L.length
        · have he_col := colAt_eq_of_eqOn (hagree e.pos he_box)
          have hcond' : shapeOf s.assigned e ∈ shapes ∧
              (shapeOf s.assigned e).majority + (shapeOf s.assigned e).minority.toNat =
                (slotDirs s.assigned e).length := hcond
          have hmap : L.map (fun d ↦ colAt η₁ (e.pos + d)) = L.map (fun d ↦ colAt η₂ (e.pos + d)) := by
            refine List.map_congr_left fun d hd ↦ ?_
            have hd_mem : e.pos + d ∈ nodeB s := by
              rw [nodeB, hst]
              dsimp only
              simp only [hcond', and_self, ↓reduceIte]
              exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨d, hd, rfl⟩)
            exact colAt_eq_of_eqOn (hagree _ (mem_sdiff.mp (hB_sub hd_mem)).1)
          have hmap' : List.map (fun d ↦ colAt η₁ (e.pos + d)) (slotDirs s.assigned e) =
              List.map (fun d ↦ colAt η₂ (e.pos + d)) (slotDirs s.assigned e) := hmap
          unfold nodeHStep
          simp only [hst, hcond', and_self, ↓reduceIte, he_col, hmap']
        · simp [nodeHStep, hst, L, sh, hcond]
      simp only [dfsBuild, hst, coupledWeight]
      refine sum_congr rfl fun y hy ↦ ?_
      split_ifs
      · rfl
      · have hdiff : (boxR n \ s.assigned) \ nodeB s = boxR n \ (nodeNextState s y).assigned := by
          rw [nodeNextState_assigned hinv hst y, sdiff_sdiff_left]
        rw [hH_eq y hy, hdiff, ih (k + 1) _ _ (dfsInv_step hinv hst hk_lt y) (by omega) _]

theorem coupledWeight_root_congr_layer (n : ℕ) (ξ : Finset Site) {η₁ η₂ : Finset LayerSite}
    (hagree : ∀ z ∈ boxR n, ∀ j : Fin 2, (z, j) ∈ η₁ ↔ (z, j) ∈ η₂) :
    coupledWeight (rootCoupledTree n) (boxR n) ξ η₁ =
      coupledWeight (rootCoupledTree n) (boxR n) ξ η₂ := by
  have hfilter : rootDirsSet.filter (fun z ↦ colAt η₁ z ≠ (false, false)) =
      rootDirsSet.filter (fun z ↦ colAt η₂ z ≠ (false, false)) := by
    refine Finset.filter_congr fun z hz ↦ ?_
    rw [colAt_eq_of_eqOn (hagree z (rootDirsSet_subset_boxR n hz))]
  have hass : ∀ y, boxR n \ rootDirsSet = boxR n \ (rootStateFromSet y).assigned := by
    intro y
    ext z
    simp only [mem_sdiff, rootStateFromSet, rootState, mem_insert, List.mem_toFinset, List.mem_map,
      rootDirsSet]
    constructor
    · rintro ⟨hzB, hzR⟩
      refine ⟨hzB, ?_⟩
      rintro (rfl | ⟨d, hd, rfl⟩)
      · exact not_origin_mem_boxR n hzB
      · apply hzR
        simp only [allDirs, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl <;> decide
    · rintro ⟨hzB, hza⟩
      refine ⟨hzB, fun hzR ↦ hza (Or.inr ?_)⟩
      simp only [mem_singleton] at hzR
      rcases hzR with rfl | rfl | rfl | rfl <;>
        [exact ⟨(1, 0), by simp [allDirs], rfl⟩;
         exact ⟨(0, 1), by simp [allDirs], rfl⟩;
         exact ⟨(-1, 0), by simp [allDirs], rfl⟩;
         exact ⟨(0, -1), by simp [allDirs], rfl⟩]
  simp only [rootCoupledTree, coupledWeight]
  refine sum_congr rfl fun y _ ↦ ?_
  split_ifs
  · rfl
  · simp only [rootHiddenStep, hfilter]
    rw [hass y, dfsBuild_congr_layer n 0 (rootStateFromSet y) [] (dfsInv_root n y)
      (zero_add n) (ξ \ rootDirsSet) hagree]

theorem coupledWeight_insert_root (n : ℕ) (ξ : Finset Site) (η : Finset LayerSite) :
    coupledWeight (rootCoupledTree n) (boxR n) ξ (insert ((0, 0), 0) (insert ((0, 0), 1) η)) =
      coupledWeight (rootCoupledTree n) (boxR n) ξ η := by
  refine coupledWeight_root_congr_layer n ξ fun z hz j ↦ ?_
  have hz0 : z ≠ (0, 0) := fun h ↦ not_origin_mem_boxR n (h ▸ hz)
  simp [hz0]

private theorem openPath_layer_step {occ : LayerSite → Prop} {a b c : LayerSite}
    (h1 : openPath layerAdjacent occ a b) (he : layerAdjacent b c) (hc : occ c) :
    openPath layerAdjacent occ a c :=
  ⟨h1.1, h1.2.tail ⟨he, hc⟩⟩

private theorem closed_cluster_le_succ {n k : ℕ} {s : State} {sp : List Frame}
    (hinv : DFSInv n k s sp) (hst : s.stack = [])
    {ξ : Finset Site} (pocc : Site → Bool) (hpocc : ∀ z ∈ boxR n, pocc z = true ↔ z ∈ ξ)
    (hzero : ∀ z ∈ s.assigned \ s.successes, z ≠ (0, 0) ∧ z ∉ ξ)
    (hle : s.successes.card ≤ n) :
    ¬ ∃ C : Finset Site, n < C.card ∧ ∀ z ∈ C, BReach pocc z := by
  rintro ⟨C, hCn, hCsub⟩
  obtain ⟨popped, h0p, hps, -, hun, hnb, -⟩ := hinv.popped_exists
  have hsucc_pop : s.successes = popped := by simpa [hst] using hun.symm
  have hreach_succ : ∀ z, BReach pocc z → z ∈ s.successes := by
    intro z hz
    induction hz with
    | origin _ => exact hps h0p
    | @step a b _ hbu hcv ih =>
      have hbp : a ∈ popped := hsucc_pop ▸ ih
      have hca : b ∈ s.assigned := hnb a hbp hbu
      by_cases hb0 : b = (0, 0)
      · exact hb0 ▸ hps h0p
      · have hbbox : b ∈ boxR n := by
          have := hinv.assigned_sub hca
          rw [mem_insert] at this
          exact this.resolve_left hb0
        have hbξ : b ∈ ξ := (hpocc b hbbox).mp hcv
        by_contra hbns
        exact (hzero b (mem_sdiff.mpr ⟨hca, hbns⟩)).2 hbξ
  have hC_sub : C ⊆ s.successes := fun z hz ↦ hreach_succ z (hCsub z hz)
  have := card_le_card hC_sub
  omega

private theorem openPath_bridge_to_child {n : ℕ} {η : Finset LayerSite}
    {u z : Site} {j₀ j₁ j₂ : Fin 2}
    (hreach : openPath layerAdjacent (fun a ↦ a.1 ∈ insert (0, 0) (boxR n) ∧ a ∈ η) ((0, 0), 0) (u, j₀))
    (hu_box : u ∈ insert (0, 0) (boxR n)) (hu₁ : (u, j₁) ∈ η)
    (hz_box : z ∈ insert (0, 0) (boxR n)) (hz₂ : (z, j₂) ∈ η)
    (hadj : layerAdjacent (u, j₁) (z, j₂)) :
    openPath layerAdjacent (fun a ↦ a.1 ∈ insert (0, 0) (boxR n) ∧ a ∈ η) ((0, 0), 0) (z, j₂) := by
  let loc : LayerSite → Prop := fun a ↦ a.1 ∈ insert (0, 0) (boxR n) ∧ a ∈ η
  by_cases hj : j₀ = j₁
  · subst hj
    exact openPath_layer_step hreach hadj ⟨hz_box, hz₂⟩
  · have hadj01 : layerAdjacent (u, j₀) (u, j₁) := Or.inr (Or.inl ⟨rfl, hj⟩)
    have h1 := @openPath_layer_step loc ((0, 0), 0) (u, j₀) (u, j₁) hreach hadj01 ⟨hu_box, hu₁⟩
    exact openPath_layer_step h1 hadj ⟨hz_box, hz₂⟩

private theorem succ_cluster_of_reach {n : ℕ} {η : Finset LayerSite} {succ : Finset Site}
    (hlt : n < succ.card)
    (hreach : ∀ z ∈ succ, colAt η z ≠ (false, false) ∧
      ∃ j : Fin 2, openPath layerAdjacent (fun a ↦ a.1 ∈ insert (0, 0) (boxR n) ∧ a ∈ η) ((0, 0), 0) (z, j)) :
    ∃ S : Finset LayerSite, n < S.card ∧
      ∀ a ∈ S, openPath layerAdjacent (fun a ↦ a.1 ∈ insert (0, 0) (boxR n) ∧ a ∈ η) ((0, 0), 0) a := by
  classical
  let pick : Site → LayerSite := fun z ↦
    if hz : z ∈ succ then (z, Classical.choose (hreach z hz).2) else (z, 0)
  have hpinj : Set.InjOn pick succ := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hz1' : z₁ ∈ succ := hz₁
    have hz2' : z₂ ∈ succ := hz₂
    simp only [pick, hz1', hz2', ↓reduceDIte] at heq
    exact (Prod.mk.inj heq).1
  refine ⟨succ.image pick, ?_, ?_⟩
  · rw [card_image_of_injOn hpinj]; exact hlt
  · intro a ha
    rw [mem_image] at ha
    obtain ⟨z, hz, rfl⟩ := ha
    simpa [pick, hz] using Classical.choose_spec (hreach z hz).2

private theorem dfsBuild_certificate {n : ℕ} (rem k : ℕ) (s : State) (sp : List Frame)
    (hinv : DFSInv n k s sp) (hk : k + rem = n)
    {ξ : Finset Site} {η : Finset LayerSite}
    (pocc : Site → Bool) (hpocc : ∀ z ∈ boxR n, pocc z = true ↔ z ∈ ξ)
    (hzero : ∀ z ∈ s.assigned \ s.successes, z ≠ (0, 0) ∧ z ∉ ξ)
    (hreach : ∀ z ∈ s.successes, colAt η z ≠ (false, false) ∧
      ∃ j : Fin 2, openPath layerAdjacent (fun a ↦ a.1 ∈ insert (0, 0) (boxR n) ∧ a ∈ η) ((0, 0), 0) (z, j))
    (hne0 : coupledWeight (dfsBuild rem s sp) (boxR n \ s.assigned) (ξ \ s.assigned) η ≠ 0) :
    (∃ C : Finset Site, n < C.card ∧ ∀ z ∈ C, BReach pocc z) →
      ∃ S : Finset LayerSite, n < S.card ∧
        ∀ a ∈ S, openPath layerAdjacent (fun a ↦ a.1 ∈ insert (0, 0) (boxR n) ∧ a ∈ η) ((0, 0), 0) a := by
  let loc : LayerSite → Prop := fun a ↦ a.1 ∈ insert (0, 0) (boxR n) ∧ a ∈ η
  induction rem generalizing k s sp with
  | zero =>
    intro hC
    by_cases hst : s.stack = []
    · rcases lt_or_ge n s.successes.card with hlt | hle
      · exact succ_cluster_of_reach hlt hreach
      · exact absurd hC (closed_cluster_le_succ hinv hst pocc hpocc hzero hle)
    · obtain ⟨popped, _, hps, _, _, _, hcard⟩ := hinv.popped_exists
      have hgt : n < s.successes.card := by
        have hc := hcard hst
        have hl : popped.card ≤ s.successes.card := card_le_card hps
        omega
      exact succ_cluster_of_reach hgt hreach
  | succ rem ih =>
    cases hst : s.stack with
    | nil =>
      intro hC
      rcases lt_or_ge n s.successes.card with hlt | hle
      · exact succ_cluster_of_reach hlt hreach
      · exact absurd hC (closed_cluster_le_succ hinv hst pocc hpocc hzero hle)
    | cons e rest =>
      intro hC
      have hk_lt : k < n := by omega
      obtain ⟨hB_sub, -, hsupp, -, _⟩ := nodeW_spec hinv hst (le_of_lt hk_lt)
      simp only [dfsBuild, hst, coupledWeight] at hne0
      have hex_y : ∃ y ∈ (nodeB s).powerset,
          (if (∑ ξ' ∈ (nodeB s).powerset, nodeW s sp ξ' y) = 0 then 0
           else (nodeW s sp ((ξ \ s.assigned) ∩ nodeB s) y /
             ∑ ξ' ∈ (nodeB s).powerset, nodeW s sp ξ' y) * nodeHStep s y η *
               coupledWeight (dfsBuild rem (nodeNextState s y) (nodeNextSpine s sp y))
                 ((boxR n \ s.assigned) \ nodeB s) ((ξ \ s.assigned) \ nodeB s) η) ≠ 0 := by
        by_contra h
        push Not at h
        exact hne0 (sum_eq_zero h)
      obtain ⟨y, hyB, hy_ne⟩ := hex_y
      split_ifs at hy_ne with hcs
      · exact absurd rfl hy_ne
      have hw_ne : nodeW s sp ((ξ \ s.assigned) ∩ nodeB s) y ≠ 0 := by
        intro hw0; rw [hw0, zero_div, zero_mul, zero_mul] at hy_ne; exact hy_ne rfl
      have hh_ne : nodeHStep s y η ≠ 0 := by
        intro hh0; rw [hh0, mul_zero, zero_mul] at hy_ne; exact hy_ne rfl
      have hnext_ne : coupledWeight (dfsBuild rem (nodeNextState s y) (nodeNextSpine s sp y))
          ((boxR n \ s.assigned) \ nodeB s) ((ξ \ s.assigned) \ nodeB s) η ≠ 0 := by
        intro hnw0; rw [hnw0, mul_zero] at hy_ne; exact hy_ne rfl
      have hdiffR : (boxR n \ s.assigned) \ nodeB s = boxR n \ (nodeNextState s y).assigned := by
        rw [nodeNextState_assigned hinv hst y, sdiff_sdiff_left]
      have hdiffX : (ξ \ s.assigned) \ nodeB s = ξ \ (nodeNextState s y).assigned := by
        rw [nodeNextState_assigned hinv hst y, sdiff_sdiff_left]
      rw [hdiffR, hdiffX] at hnext_ne
      have hw_sub : (ξ \ s.assigned) ∩ nodeB s ⊆ y := hsupp _ _ hw_ne
      let L := slotDirs s.assigned e
      let sh := shapeOf s.assigned e
      by_cases hcond : sh ∈ shapes ∧ sh.majority + sh.minority.toNat = L.length
      · let φ := slotPos e L
        let yMask := History.pull φ L.length y
        have hB_eq : nodeB s = Finset.image φ (Finset.range L.length) := by
          simp [nodeB, hst, L, sh, hcond, φ, slotSites_eq_image]
        have hy_sub_img : y ⊆ Finset.image φ (Finset.range L.length) := by
          rw [← hB_eq]; exact mem_powerset.mp hyB
        have himg_y : Finset.image φ yMask = y := History.image_pull hy_sub_img
        have hsucc' : (nodeNextState s y).successes = s.successes ∪ y := by
          have hcond' : shapeOf s.assigned e ∈ shapes ∧
              (shapeOf s.assigned e).majority + (shapeOf s.assigned e).minority.toNat =
                (slotDirs s.assigned e).length := hcond
          have hpush_eq : ((pushed e L yMask).map Entry.pos).toFinset = y := by
            conv_rhs => rw [← himg_y]
            rw [pushed_eq_filter_range, List.map_map]
            ext z
            simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_range, mem_image,
              decide_eq_true_eq]
            constructor
            · rintro ⟨i, ⟨_, hi2⟩, rfl⟩
              exact ⟨i, hi2, rfl⟩
            · rintro ⟨i, hi2, rfl⟩
              exact ⟨i, ⟨mem_range.mp (History.pull_subset y hi2), hi2⟩, rfl⟩
          unfold nodeNextState
          simp only [hst, hcond', and_self, ↓reduceIte, step]
          exact congrArg (s.successes ∪ ·) hpush_eq
        have hass' : (nodeNextState s y).assigned = s.assigned ∪ nodeB s :=
          nodeNextState_assigned hinv hst y
        have hzero' : ∀ z ∈ (nodeNextState s y).assigned \ (nodeNextState s y).successes,
            z ≠ (0, 0) ∧ z ∉ ξ := by
          intro z hz
          rw [hass', hsucc', mem_sdiff, mem_union, mem_union, not_or] at hz
          rcases hz with ⟨hza | hzB, hzns, hzny⟩
          · exact hzero z (mem_sdiff.mpr ⟨hza, hzns⟩)
          · have hz_na : z ∉ s.assigned := (mem_sdiff.mp (hB_sub hzB)).2
            refine ⟨fun h0 ↦ hz_na (h0 ▸ hinv.orig_assigned), fun hzξ ↦ hzny ?_⟩
            exact hw_sub (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hzξ, hz_na⟩, hzB⟩)
        have he_mem : e ∈ s.stack := by simp [hst]
        have he_succ : e.pos ∈ s.successes := (hinv.stack_spec e he_mem).1
        have he_reach := hreach e.pos he_succ
        have he_col_ne : colAt η e.pos ≠ (false, false) := he_reach.1
        have he_pc : parentColumn (colParent (positive e.dir) (colAt η e.pos)) (positive e.dir) =
            colAt η e.pos := parentColumn_colParent he_col_ne
        have hh_step_ne : stepProbFromCols h₀Rat tunedSettings sh
            (colParent (positive e.dir) (colAt η e.pos)) (positive e.dir)
            (L.map (fun d ↦ colAt η (e.pos + d))) yMask ≠ 0 := by
          have hcond' : shapeOf s.assigned e ∈ shapes ∧
              (shapeOf s.assigned e).majority + (shapeOf s.assigned e).minority.toNat =
                (slotDirs s.assigned e).length := hcond
          have hy_slot : y ∈ (slotSites s.assigned e).powerset := by
            simpa [nodeB, hst, L, sh, hcond] using hyB
          unfold nodeHStep at hh_ne
          simp only [hst, hcond', and_self, hy_slot, ↓reduceIte] at hh_ne
          exact Rat.cast_ne_zero.mp hh_ne
        have hconn := stepProbFromCols_connects h₀Rat tunedSettings sh
          (colParent (positive e.dir) (colAt η e.pos)) (positive e.dir)
          (L.map (fun d ↦ colAt η (e.pos + d))) yMask hh_step_ne
        have hreach' : ∀ z ∈ (nodeNextState s y).successes, colAt η z ≠ (false, false) ∧
            ∃ j : Fin 2, openPath layerAdjacent loc ((0, 0), 0) (z, j) := by
          intro z hz
          rw [hsucc', mem_union] at hz
          rcases hz with hzs | hzy
          · exact hreach z hzs
          · rw [← himg_y, mem_image] at hzy
            obtain ⟨i, hi_yMask, rfl⟩ := hzy
            have hi_lt : i < L.length := mem_range.mp (History.pull_subset y hi_yMask)
            set d := L.getD i (0, 0)
            have hd_mem : d ∈ L := by
              simp only [d, List.getD, List.getElem?_eq_getElem hi_lt, Option.getD_some]
              exact List.getElem_mem hi_lt
            have hd_unit : d ∈ unitDirs := (slotDirs_mem_unitDirs s.assigned e hd_mem).1
            have hcol_getD : (L.map (fun d' ↦ colAt η (e.pos + d'))).getD i (false, false) =
                colAt η (e.pos + d) := by
              simp [d, List.getD, hi_lt]
            have hcon_dir : connects (positive d) (colAt η e.pos) (colAt η (e.pos + d)) = true := by
              let lMaj := freeDirs s.assigned e.pos (majorityDirs e.dir)
              let lMin := freeDirs s.assigned e.pos (minorityDirs e.dir)
              have hL_split : L = lMaj ++ lMin := rfl
              have hmaj_eq : sh.majority = lMaj.length := rfl
              have hopt : L[i]? = some d := by
                simp [d, List.getElem?_eq_getElem hi_lt]
              by_cases him : i < sh.majority
              · have him' : i < lMaj.length := hmaj_eq ▸ him
                rw [hL_split, List.getElem?_append_left him', List.getElem?_eq_getElem him'] at hopt
                have hd_maj : d ∈ lMaj := Option.some.inj hopt ▸ List.getElem_mem him'
                have hpos_d : positive d = positive e.dir := by
                  simp only [lMaj, freeDirs, majorityDirs, List.mem_filter, beq_iff_eq] at hd_maj
                  exact hd_maj.1.2
                rw [hpos_d, ← he_pc, ← hcol_getD]
                exact hconn.1 i hi_yMask him
              · have hmin_len : lMin.length ≤ 1 := minority_le_one hinv.inv hst
                have hL_sum : L.length = lMaj.length + lMin.length := slotDirs_length_eq s.assigned e
                have hmaj_le : lMaj.length ≤ i := Nat.le_of_not_lt (hmaj_eq ▸ him)
                have hlMin_1 : lMin.length = 1 := by omega
                have hsh_min : sh.minority = true := by
                  unfold sh shapeOf
                  change decide (0 < lMin.length) = true
                  simp [hlMin_1]
                have hi_eq : i = sh.majority := by rw [hmaj_eq]; omega
                have hi0 : i - lMaj.length < lMin.length := by omega
                rw [hL_split, List.getElem?_append_right hmaj_le, List.getElem?_eq_getElem hi0] at hopt
                have hd_min : d ∈ lMin := Option.some.inj hopt ▸ List.getElem_mem hi0
                have hpos_d : positive d = !positive e.dir := by
                  simp only [lMin, freeDirs, minorityDirs, List.mem_filter, bne_iff_ne] at hd_min
                  cases hpd : positive d <;> cases hpe : positive e.dir
                  · exact absurd (by simp [hpd, hpe]) hd_min.1.2
                  · rfl
                  · rfl
                  · exact absurd (by simp [hpd, hpe]) hd_min.1.2
                rw [hpos_d, ← he_pc, ← hcol_getD, hi_eq]
                exact hconn.2 hsh_min (hi_eq ▸ hi_yMask)
            obtain ⟨j₁, j₂, hj₁, hj₂, hadj⟩ := connects_layerAdjacent hd_unit hcon_dir
            have hj2_ne : colAt η (φ i) ≠ (false, false) := by
              intro hf
              have hz_eq : e.pos + d = φ i := rfl
              have hj2' : (φ i, j₂) ∈ η := hz_eq ▸ hj₂
              fin_cases j₂ <;> simp only [colAt, Prod.mk.injEq, decide_eq_false_iff_not] at hf
              · exact hf.2 hj2'
              · exact hf.1 hj2'
            refine ⟨hj2_ne, j₂, ?_⟩
            obtain ⟨j₀, hj₀⟩ := he_reach.2
            have hu_box : e.pos ∈ insert (0, 0) (boxR n) := hinv.assigned_sub (hinv.succ_sub he_succ)
            have hz_box : φ i ∈ insert (0, 0) (boxR n) := by
              have : φ i ∈ nodeB s := hB_eq ▸ mem_image_of_mem φ (mem_range.mpr hi_lt)
              exact mem_insert_of_mem (mem_sdiff.mp (hB_sub this)).1
            exact openPath_bridge_to_child hj₀ hu_box hj₁ hz_box (by simpa [φ, slotPos, d] using hj₂)
              (by simpa [φ, slotPos, d] using hadj)
        exact ih (k + 1) (nodeNextState s y) (nodeNextSpine s sp y)
          (dfsInv_step hinv hst hk_lt y) (by omega) hzero' hreach' hnext_ne hC
      · have hL_nil : L = [] := by
          by_contra hL_ne
          exact hcond ⟨shapeOf_mem_shapes hinv.inv hst hL_ne, shapeOf_toNat_eq hinv.inv hst⟩
        have hnot : ¬ (shapeOf s.assigned e ∈ shapes ∧
            (shapeOf s.assigned e).majority + (shapeOf s.assigned e).minority.toNat =
              (slotDirs s.assigned e).length) := hcond
        have hass' : (nodeNextState s y).assigned = s.assigned := by
          unfold nodeNextState
          simp only [hst, hnot, ↓reduceIte, step]
          simp [L, hL_nil]
        have hsucc' : (nodeNextState s y).successes = s.successes := by
          unfold nodeNextState
          simp only [hst, hnot, ↓reduceIte, step, pushed]
          simp [L, hL_nil]
        have hzero' : ∀ z ∈ (nodeNextState s y).assigned \ (nodeNextState s y).successes,
            z ≠ (0, 0) ∧ z ∉ ξ := by
          simpa [hass', hsucc'] using hzero
        have hreach' : ∀ z ∈ (nodeNextState s y).successes, colAt η z ≠ (false, false) ∧
            ∃ j : Fin 2, openPath layerAdjacent loc ((0, 0), 0) (z, j) := by
          intro z hz
          exact hreach z (hsucc' ▸ hz)
        exact ih (k + 1) (nodeNextState s y) (nodeNextSpine s sp y)
          (dfsInv_step hinv hst hk_lt y) (by omega) hzero' hreach' hnext_ne hC

theorem dfsCoupledTree_certificate (n : ℕ) {ξ : Finset Site} {η : Finset LayerSite}
    (h00 : ((0, 0), (0 : Fin 2)) ∈ η) (h01 : ((0, 0), (1 : Fin 2)) ∈ η)
    (hne0 : coupledWeight (rootCoupledTree n) (boxR n) ξ η ≠ 0)
    (pocc : Site → Bool) (hpocc : ∀ z ∈ boxR n, pocc z = true ↔ z ∈ ξ)
    (ploc : LayerSite → Prop) (hploc : ∀ z ∈ insert (0, 0) (boxR n), ∀ j : Fin 2, ploc (z, j) ↔ (z, j) ∈ η) :
    (∃ C : Finset Site, n < C.card ∧ ∀ z ∈ C, BReach pocc z) →
      ∃ S : Finset LayerSite, n < S.card ∧ ∀ a ∈ S, openPath layerAdjacent ploc ((0, 0), 0) a := by
  have hξ_sub : ξ ⊆ boxR n := by
    by_contra hns
    exact hne0 (coupledWeight_eq_zero_of_not_subset hns η (dfsCoupledTree_wf n))
  intro hC
  simp only [rootCoupledTree, coupledWeight] at hne0
  have hex0 : ∃ y₀ ∈ rootDirsSet.powerset,
      (if (∑ ξ' ∈ rootDirsSet.powerset, rootTable ξ' y₀) = 0 then 0
       else (rootTable (ξ ∩ rootDirsSet) y₀ / ∑ ξ' ∈ rootDirsSet.powerset, rootTable ξ' y₀) *
         rootHiddenStep y₀ η *
         coupledWeight (dfsBuild n (rootStateFromSet y₀) []) (boxR n \ rootDirsSet)
           (ξ \ rootDirsSet) η) ≠ 0 := by
    by_contra h
    push Not at h
    exact hne0 (sum_eq_zero h)
  obtain ⟨y₀, hy₀, hy₀_ne⟩ := hex0
  split_ifs at hy₀_ne
  · exact absurd rfl hy₀_ne
  have hw0 : rootTable (ξ ∩ rootDirsSet) y₀ ≠ 0 := fun h ↦ by
    rw [h, zero_div, zero_mul, zero_mul] at hy₀_ne; exact hy₀_ne rfl
  have hh0 : rootHiddenStep y₀ η ≠ 0 := fun h ↦ by
    rw [h, mul_zero, zero_mul] at hy₀_ne; exact hy₀_ne rfl
  have hnext_ne : coupledWeight (dfsBuild n (rootStateFromSet y₀) []) (boxR n \ rootDirsSet)
      (ξ \ rootDirsSet) η ≠ 0 := fun h ↦ by
    rw [h, mul_zero] at hy₀_ne; exact hy₀_ne rfl
  have hy₀_sub : ξ ∩ rootDirsSet ⊆ y₀ := rootTable_supported hw0
  have hy₀_eq : y₀ = rootDirsSet.filter (fun z ↦ colAt η z ≠ (false, false)) := by
    unfold rootHiddenStep at hh0
    by_contra hne
    simp [hne] at hh0
  have hass0 : (rootStateFromSet y₀).assigned = insert (0, 0) rootDirsSet := by
    ext z
    simp only [rootStateFromSet, rootState, mem_insert, List.mem_toFinset, List.mem_map, rootDirsSet]
    constructor
    · rintro (rfl | ⟨d, hd, rfl⟩)
      · exact Or.inl rfl
      · right
        simp only [allDirs, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl <;> decide
    · rintro (rfl | hzR)
      · exact Or.inl rfl
      · right
        simp only [mem_singleton] at hzR
        rcases hzR with rfl | rfl | rfl | rfl <;>
          [exact ⟨(1, 0), by simp [allDirs], rfl⟩;
           exact ⟨(0, 1), by simp [allDirs], rfl⟩;
           exact ⟨(-1, 0), by simp [allDirs], rfl⟩;
           exact ⟨(0, -1), by simp [allDirs], rfl⟩]
  have hall_zip : allDirs.zipIdx = [((1, 0), 0), ((0, 1), 1), ((-1, 0), 2), ((0, -1), 3)] := rfl
  have hsucc0 : (rootStateFromSet y₀).successes = insert (0, 0) y₀ := by
    ext z
    simp only [rootStateFromSet, rootState, mem_insert, List.mem_toFinset, List.mem_map, List.mem_filter]
    constructor
    · rintro (rfl | ⟨⟨d, i⟩, ⟨hdi, hi⟩, rfl⟩)
      · exact Or.inl rfl
      · right
        have hi' : i ∈ History.pull (fun i ↦ (0, 0) + rootDirsList.getD i (0, 0)) 4 y₀ := by
          simpa using hi
        have hy0_sub_R : y₀ ⊆ rootDirsSet := mem_powerset.mp hy₀
        have himg := History.image_pull (φ := fun i ↦ (0, 0) + rootDirsList.getD i (0, 0)) (k := 4)
          (by simpa [rootDirsSet_eq_image] using hy0_sub_R)
        rw [← himg, mem_image]
        refine ⟨i, hi', ?_⟩
        rw [hall_zip] at hdi
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hdi
        rcases hdi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    · rintro (rfl | hzy)
      · exact Or.inl rfl
      · right
        have hy0_sub_R : y₀ ⊆ rootDirsSet := mem_powerset.mp hy₀
        have himg := History.image_pull (φ := fun i ↦ (0, 0) + rootDirsList.getD i (0, 0)) (k := 4)
          (by simpa [rootDirsSet_eq_image] using hy0_sub_R)
        rw [← himg, mem_image] at hzy
        obtain ⟨i, hi, rfl⟩ := hzy
        have hilt : i < 4 := mem_range.mp (History.pull_subset y₀ hi)
        refine ⟨(rootDirsList.getD i (0, 0), i), ⟨?_, by simpa using hi⟩, rfl⟩
        rw [hall_zip]
        interval_cases i <;> decide
  have hdiffR : boxR n \ rootDirsSet = boxR n \ (rootStateFromSet y₀).assigned := by
    rw [hass0]
    ext z
    simp only [mem_sdiff, mem_insert, not_or]
    exact ⟨fun ⟨hzB, hzR⟩ ↦ ⟨hzB, fun h ↦ not_origin_mem_boxR n (h ▸ hzB), hzR⟩,
      fun ⟨hzB, _, hzR⟩ ↦ ⟨hzB, hzR⟩⟩
  have hdiffX : ξ \ rootDirsSet = ξ \ (rootStateFromSet y₀).assigned := by
    rw [hass0]
    ext z
    simp only [mem_sdiff, mem_insert, not_or]
    exact ⟨fun ⟨hzξ, hzR⟩ ↦ ⟨hzξ, fun h0 ↦ not_origin_mem_boxR n (h0 ▸ hξ_sub hzξ), hzR⟩,
      fun ⟨hzξ, _, hzR⟩ ↦ ⟨hzξ, hzR⟩⟩
  rw [hdiffR, hdiffX] at hnext_ne
  have hzero0 : ∀ z ∈ (rootStateFromSet y₀).assigned \ (rootStateFromSet y₀).successes,
      z ≠ (0, 0) ∧ z ∉ ξ := by
    intro z hz
    rw [hass0, hsucc0, mem_sdiff, mem_insert, mem_insert, not_or] at hz
    rcases hz with ⟨rfl | hzR, hzn0, hzny⟩
    · exact absurd rfl hzn0
    · exact ⟨hzn0, fun hzξ ↦ hzny (hy₀_sub (mem_inter.mpr ⟨hzξ, hzR⟩))⟩
  have hreach0 : ∀ z ∈ (rootStateFromSet y₀).successes, colAt η z ≠ (false, false) ∧
      ∃ j : Fin 2, openPath layerAdjacent (fun a ↦ a.1 ∈ insert (0, 0) (boxR n) ∧ a ∈ η) ((0, 0), 0) (z, j) := by
    let loc : LayerSite → Prop := fun a ↦ a.1 ∈ insert (0, 0) (boxR n) ∧ a ∈ η
    have hloc0 : loc ((0, 0), 0) := ⟨mem_insert_self _ _, h00⟩
    have hreach00 : openPath layerAdjacent loc ((0, 0), 0) ((0, 0), 0) := ⟨hloc0, Relation.ReflTransGen.refl⟩
    have h0_col : colAt η (0, 0) = (true, true) := by simp [colAt, h00, h01]
    intro z hz
    rw [hsucc0, mem_insert] at hz
    rcases hz with rfl | hzy
    · exact ⟨by simp [h0_col], 0, hreach00⟩
    · rw [hy₀_eq, mem_filter] at hzy
      obtain ⟨hzR, hzcol⟩ := hzy
      have hz_unit : z ∈ unitDirs := by
        simpa [rootDirsSet, unitDirs, mem_insert, mem_singleton] using hzR
      have hconn : connects (positive z) (colAt η (0, 0)) (colAt η ((0, 0) + z)) = true := by
        rw [h0_col, show (0, 0) + z = z from zero_add z]
        rcases c_eq : colAt η z with ⟨_ | _, _ | _⟩
        · exact absurd c_eq hzcol
        · cases positive z <;> decide
        · cases positive z <;> decide
        · cases positive z <;> decide
      obtain ⟨j₁, j₂, hj₁, hj₂, hadj⟩ := connects_layerAdjacent hz_unit hconn
      rw [show (0, 0) + z = z from zero_add z] at hj₂ hadj
      exact ⟨hzcol, j₂, openPath_bridge_to_child hreach00 (mem_insert_self _ _) hj₁
        (mem_insert_of_mem (rootDirsSet_subset_boxR n hzR)) hj₂ hadj⟩
  obtain ⟨S, hSn, hS⟩ := dfsBuild_certificate n 0 (rootStateFromSet y₀) []
    (dfsInv_root n y₀) (zero_add n) pocc hpocc hzero0 hreach0 hnext_ne hC
  refine ⟨S, hSn, fun a ha ↦ ?_⟩
  obtain ⟨h0, hp⟩ := hS a ha
  clear ha
  have hp' : Relation.ReflTransGen (fun u v ↦ layerAdjacent u v ∧ ploc v) ((0, 0), 0) a := by
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.tail ⟨hstep.1, (hploc _ hstep.2.1 _).mpr hstep.2.2⟩
  exact ⟨(hploc (0, 0) (mem_insert_self _ _) 0).mpr h0.2, hp'⟩

end SquareSite.Comparison.DFS
