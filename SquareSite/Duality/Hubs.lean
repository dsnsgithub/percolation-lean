module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # Deterministic cut-hub counting for Burton–Keane uniqueness

Adapts the hub-counting lemma (`card_add_two_le_card_of_isHub`) and `withinGraph` walk API from
Bollobás–Riordan (2006), Ch. 5, Lemma 3. Any non-empty finite family `𝓚` of pairwise disjoint
internally connected hubs relative to a boundary vertex set `L` satisfies `𝓚.card + 2 ≤ L.card`. -/

@[expose] public section

namespace SquareSite.Duality

open SimpleGraph Finset

variable {V : Type*}

/-- The subgraph of `G` keeping only edges with both endpoints in `R`. -/
def withinGraph (G : SimpleGraph V) (R : Set V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∈ R ∧ v ∈ R
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1.ne rfl⟩

@[simp] theorem withinGraph_adj {G : SimpleGraph V} {R : Set V} {u v : V} :
    (withinGraph G R).Adj u v ↔ G.Adj u v ∧ u ∈ R ∧ v ∈ R := Iff.rfl

theorem withinGraph_le (G : SimpleGraph V) (R : Set V) : withinGraph G R ≤ G :=
  fun _ _ h ↦ h.1

theorem withinGraph_mono (G : SimpleGraph V) {R R' : Set V} (h : R ⊆ R') :
    withinGraph G R ≤ withinGraph G R' :=
  fun _ _ huv ↦ ⟨huv.1, h huv.2.1, h huv.2.2⟩

theorem withinGraph_mono_left {G G' : SimpleGraph V} (h : G ≤ G') (S : Set V) :
    withinGraph G S ≤ withinGraph G' S :=
  fun _ _ hxy ↦ ⟨h hxy.1, hxy.2.1, hxy.2.2⟩

theorem withinGraph_withinGraph (G : SimpleGraph V) (S T : Set V) :
    withinGraph (withinGraph G S) T = withinGraph G (S ∩ T) := by
  ext x y
  simp only [withinGraph_adj, Set.mem_inter_iff]
  tauto

theorem reachable_withinGraph_of_support_subset (G : SimpleGraph V) {S : Set V} {u v : V}
    (p : G.Walk u v) (hp : ∀ x ∈ p.support, x ∈ S) : (withinGraph G S).Reachable u v := by
  induction p with
  | nil => rfl
  | @cons x y z h p ih =>
    have hx : x ∈ S := hp x (by simp)
    have hp' : ∀ a ∈ p.support, a ∈ S := fun a ha ↦ hp a (by simp [ha])
    have hy : y ∈ S := hp' y p.start_mem_support
    exact (Adj.reachable (show (withinGraph G S).Adj x y from ⟨h, hx, hy⟩)).trans (ih hp')

theorem exists_adj_reachable_withinGraph_of_walk (G : SimpleGraph V) {S : Set V} {u v : V}
    (p : G.Walk u v) (hu : u ∈ S) (hx : ∃ x ∈ p.support, x ∉ S) :
    ∃ a b, a ∈ S ∧ b ∉ S ∧ G.Adj a b ∧ b ∈ p.support ∧ (withinGraph G S).Reachable u a := by
  induction p with
  | nil =>
    obtain ⟨x, hx, hxS⟩ := hx
    rw [Walk.support_nil, List.mem_singleton] at hx
    exact absurd (hx ▸ hu) hxS
  | @cons x y z h p ih =>
    by_cases hy : y ∈ S
    · obtain ⟨a, b, ha, hb, hab, hbs, hr⟩ := by
        refine ih hy ?_
        obtain ⟨w, hw, hwS⟩ := hx
        rw [Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact absurd hu hwS
        · exact ⟨w, hw, hwS⟩
      exact ⟨a, b, ha, hb, hab, by simp [hbs],
        (Adj.reachable (show (withinGraph G S).Adj x y from ⟨h, hu, hy⟩)).trans hr⟩
    · exact ⟨x, y, hu, hy, h, by simp, Reachable.refl _⟩

/-- A hub `K` relative to `L`: non-empty, disjoint from `L`, internally connected, with three
external neighbours in distinct components of `G - K` each reaching `L`. -/
structure IsHub (G : SimpleGraph V) (L : Finset V) (K : Finset V) : Prop where
  nonempty : K.Nonempty
  disjoint : Disjoint K L
  connected : ∀ x ∈ K, ∀ y ∈ K, (withinGraph G ↑K).Reachable x y
  branches : ∃ w : Fin 3 → V, (∀ i, w i ∉ K) ∧ (∀ i, ∃ k ∈ K, G.Adj k (w i)) ∧
      (∀ i j, (withinGraph G (↑K)ᶜ).Reachable (w i) (w j) → i = j) ∧
      (∀ i, ∃ ℓ ∈ L, (withinGraph G (↑K)ᶜ).Reachable (w i) ℓ)

theorem IsHub.of_reachable {G : SimpleGraph V} {L L' K K' : Finset V} (hK' : IsHub G L K')
    (hKconn : ∀ x ∈ K, ∀ y ∈ K, (withinGraph G ↑K).Reachable x y) (hKK' : Disjoint K K')
    {k₀ : V} (hk₀ : k₀ ∈ K) (hk₀L' : k₀ ∈ L') (hK'L' : Disjoint K' L')
    (hLL' : ∀ ℓ ∈ L, ∀ x ∈ K', (withinGraph G (↑K)ᶜ).Reachable x ℓ → ℓ ∈ L') :
    IsHub G L' K' := by
  obtain ⟨w, hw1, hw2, hw3, hw4⟩ := hK'.branches
  refine ⟨hK'.nonempty, hK'L', hK'.connected, w, hw1, hw2, hw3, fun i ↦ ?_⟩
  have hKsub : (↑K : Set V) ⊆ (↑K' : Set V)ᶜ := fun x hx hx' ↦ Finset.disjoint_left.1 hKK' hx hx'
  obtain ⟨ℓ, hℓL, hreach⟩ := hw4 i
  obtain ⟨π⟩ := hreach
  by_cases hA : ∀ x ∈ π.support, x ∈ (↑K : Set V)ᶜ
  · refine ⟨ℓ, ?_, ⟨π⟩⟩
    obtain ⟨k, hk, hadj⟩ := hw2 i
    refine hLL' ℓ hℓL k hk ?_
    have hwi : w i ∈ (↑K : Set V)ᶜ := hA _ π.start_mem_support
    have hkK : k ∈ (↑K : Set V)ᶜ := fun hkK ↦ Finset.disjoint_left.1 hKK' hkK hk
    have h1 : (withinGraph G (↑K)ᶜ).Adj k (w i) := ⟨hadj, hkK, hwi⟩
    exact h1.reachable.trans (reachable_withinGraph_of_support_subset G
      (π.mapLe (withinGraph_le G _)) (by simpa only [Walk.support_mapLe_eq_support] using hA))
  · push Not at hA
    refine ⟨k₀, hk₀L', ?_⟩
    have hin : ∀ b ∈ K, (withinGraph G (↑K')ᶜ).Reachable b k₀ := fun b hb ↦
      (hKconn b hb k₀ hk₀).mono (withinGraph_mono G hKsub)
    by_cases hwi : w i ∈ K
    · exact hin _ hwi
    · obtain ⟨a, b, -, hb, hab, -, hr⟩ :=
        exists_adj_reachable_withinGraph_of_walk (withinGraph G (↑K')ᶜ) π
          (S := (↑K : Set V)ᶜ) hwi (by simpa only [Set.mem_compl_iff, not_not] using hA)
      have hb' : b ∈ K := by simpa only [Set.mem_compl_iff, not_not, Finset.mem_coe] using hb
      exact ((hr.mono (withinGraph_le _ _)).trans hab.reachable).trans (hin b hb')

/-- Hub counting lemma (Bollobás–Riordan 2006, Ch. 5, Lemma 3): `|𝓚| + 2 ≤ |L|`. -/
theorem card_add_two_le_card_of_isHub (G : SimpleGraph V) (L : Finset V)
    (𝓚 : Finset (Finset V)) (hne : 𝓚.Nonempty)
    (hdisj : ∀ K ∈ 𝓚, ∀ K' ∈ 𝓚, K ≠ K' → Disjoint K K') (hhub : ∀ K ∈ 𝓚, IsHub G L K) :
    𝓚.card + 2 ≤ L.card := by
  classical
  suffices H : ∀ (n : ℕ) (L : Finset V) (𝓚 : Finset (Finset V)), 𝓚.card = n → 𝓚.Nonempty →
      (∀ K ∈ 𝓚, ∀ K' ∈ 𝓚, K ≠ K' → Disjoint K K') → (∀ K ∈ 𝓚, IsHub G L K) →
      𝓚.card + 2 ≤ L.card from H _ L 𝓚 rfl hne hdisj hhub
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L 𝓚 hn hne hdisj hhub
  obtain ⟨K, hK⟩ := hne
  have hubK := hhub K hK
  obtain ⟨k₀, hk₀⟩ := hubK.nonempty
  obtain ⟨w, hw1, hw2, hw3, hw4⟩ := hubK.branches
  set G' : SimpleGraph V := withinGraph G (↑K : Set V)ᶜ with hG'
  set mk : V → G'.ConnectedComponent := G'.connectedComponentMk with hmk
  set 𝓚' : Finset (Finset V) := 𝓚.erase K with h𝓚'
  set Lc : G'.ConnectedComponent → Finset V := fun c ↦ L.filter fun x ↦ mk x = c with hLc
  set Kc : G'.ConnectedComponent → Finset (Finset V) :=
    fun c ↦ 𝓚'.filter fun K' ↦ ∃ x ∈ K', mk x = c with hKc
  have h𝓚'sub : 𝓚' ⊆ 𝓚 := erase_subset _ _
  have hK'ne : ∀ K' ∈ 𝓚', K' ≠ K := fun K' h ↦ (mem_erase.1 h).1
  have hK'disj : ∀ K' ∈ 𝓚', Disjoint K K' := fun K' h ↦ hdisj K hK K' (h𝓚'sub h) (hK'ne K' h).symm
  have hF1 : ∀ K' ∈ 𝓚', ∀ x ∈ K', ∀ y ∈ K', mk x = mk y := by
    intro K' hK' x hx y hy
    apply ConnectedComponent.sound
    refine ((hhub K' (h𝓚'sub hK')).connected x hx y hy).mono (withinGraph_mono G ?_)
    exact fun z hz hzK ↦ Finset.disjoint_left.1 (hK'disj K' hK') hzK hz
  have hF2 : ∀ c, (Kc c).Nonempty → (Kc c).card + 1 ≤ (Lc c).card := by
    intro c hc
    have hlt : (Kc c).card < n :=
      calc (Kc c).card ≤ 𝓚'.card := card_le_card (filter_subset _ _)
        _ < 𝓚.card := card_erase_lt_of_mem hK
        _ = n := hn
    have hk₀L : k₀ ∉ Lc c := fun h ↦ Finset.disjoint_left.1 hubK.disjoint hk₀ (mem_filter.1 h).1
    have key := ih _ hlt (insert k₀ (Lc c)) (Kc c) rfl hc
      (fun K₁ h₁ K₂ h₂ hne ↦ hdisj K₁ (h𝓚'sub (mem_filter.1 h₁).1) K₂ (h𝓚'sub (mem_filter.1 h₂).1) hne)
      ?_
    · rw [card_insert_of_notMem hk₀L] at key
      omega
    · intro K' hK'
      obtain ⟨hK'𝓚', x₀, hx₀, hx₀c⟩ := mem_filter.1 hK'
      have hub' := hhub K' (h𝓚'sub hK'𝓚')
      refine hub'.of_reachable hubK.connected (hK'disj K' hK'𝓚') hk₀ (mem_insert_self _ _) ?_ ?_
      · rw [Finset.disjoint_left]
        rintro z hz hz'
        rcases mem_insert.1 hz' with rfl | hz'
        · exact Finset.disjoint_left.1 (hK'disj K' hK'𝓚') hk₀ hz
        · exact Finset.disjoint_left.1 hub'.disjoint hz (mem_filter.1 hz').1
      · intro ℓ hℓ x hx hr
        refine mem_insert_of_mem (mem_filter.2 ⟨hℓ, ?_⟩)
        rw [← hx₀c, ← hF1 K' hK'𝓚' x hx x₀ hx₀]
        exact (ConnectedComponent.sound hr).symm
  set cw : Fin 3 → G'.ConnectedComponent := fun i ↦ mk (w i) with hcw
  have hcw_inj : Function.Injective cw := fun i j h ↦ hw3 i j (ConnectedComponent.exact h)
  have hLc_pos : ∀ i, 1 ≤ (Lc (cw i)).card := by
    intro i
    obtain ⟨ℓ, hℓ, hr⟩ := hw4 i
    exact card_pos.2 ⟨ℓ, mem_filter.2 ⟨hℓ, (ConnectedComponent.sound hr).symm⟩⟩
  set T : Finset G'.ConnectedComponent := univ.image cw with hT
  have hTcard : T.card = 3 := by
    rw [hT, card_image_of_injective _ hcw_inj]; simp
  set S : Finset G'.ConnectedComponent := L.image mk ∪ 𝓚'.biUnion fun K' ↦ K'.image mk with hS
  have hTS : T ⊆ S := by
    intro c hc
    obtain ⟨i, -, rfl⟩ := mem_image.1 hc
    obtain ⟨ℓ, hℓ, hr⟩ := hw4 i
    exact mem_union_left _ (mem_image.2 ⟨ℓ, hℓ, (ConnectedComponent.sound hr).symm⟩)
  have hLsum : L.card = ∑ c ∈ S, (Lc c).card :=
    card_eq_sum_card_fiberwise fun x hx ↦ mem_union_left _ (mem_image_of_mem _ hx)
  have hKsum : 𝓚'.card = ∑ c ∈ S, (Kc c).card := by
    have hcover : 𝓚' = S.biUnion Kc := by
      ext K'
      simp only [mem_biUnion]
      constructor
      · intro hK'
        obtain ⟨x, hx⟩ := (hhub K' (h𝓚'sub hK')).nonempty
        exact ⟨mk x, mem_union_right _ (mem_biUnion.2 ⟨K', hK', mem_image_of_mem _ hx⟩),
          mem_filter.2 ⟨hK', x, hx, rfl⟩⟩
      · rintro ⟨c, -, hc⟩
        exact (mem_filter.1 hc).1
    rw [hcover, card_biUnion]
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro K' hK₁ hK₂
    obtain ⟨hK', x, hx, hx'⟩ := mem_filter.1 hK₁
    obtain ⟨-, y, hy, hy'⟩ := mem_filter.1 hK₂
    exact hne (hx'.symm.trans ((hF1 K' hK' x hx y hy).trans hy'))
  have hpt : ∀ c ∈ S, (Kc c).card + (if c ∈ T then 1 else 0) ≤ (Lc c).card := by
    intro c _
    by_cases hKc : (Kc c).Nonempty
    · have := hF2 c hKc
      split_ifs <;> omega
    · rw [not_nonempty_iff_eq_empty] at hKc
      rw [hKc, card_empty]
      split_ifs with hcT
      · obtain ⟨i, -, rfl⟩ := mem_image.1 hcT
        simpa using hLc_pos i
      · simp
  have hsum := Finset.sum_le_sum hpt
  rw [sum_add_distrib, ← hLsum, ← hKsum, ← card_eq_sum_ite hTS, hTcard, h𝓚',
    card_erase_of_mem hK] at hsum
  have h1 : 1 ≤ 𝓚.card := card_pos.2 ⟨K, hK⟩
  omega

end SquareSite.Duality
