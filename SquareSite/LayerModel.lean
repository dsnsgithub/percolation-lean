module

public import SquareSite.Model

/-! The two-layer column graph in the attachment and the matching square lattice. -/

@[expose] public section

open MeasureTheory

namespace SquareSite.Comparison

abbrev LayerSite := Site × Fin 2
abbrev LayerRanks := LayerSite → unitInterval

def layerCoordinates (a : LayerSite) : Site :=
  (a.1.1-a.1.2, a.1.1+a.1.2+(a.2.val : ℤ))

def forwardCross (a b : LayerSite) : Prop :=
  a.2 = 1 ∧ b.2 = 0 ∧ (b.1 = (a.1.1+1, a.1.2) ∨ b.1 = (a.1.1, a.1.2+1))

def layerAdjacent (a b : LayerSite) : Prop :=
  (a.2 = b.2 ∧ b.1 ∈ neighbors a.1) ∨ (a.1 = b.1 ∧ a.2 ≠ b.2) ∨
    forwardCross a b ∨ forwardCross b a

def matchingAdjacent (a b : Site) : Prop :=
  a ≠ b ∧ -1 ≤ b.1 - a.1 ∧ b.1 - a.1 ≤ 1 ∧ -1 ≤ b.2 - a.2 ∧ b.2 - a.2 ≤ 1

/-- Both the initial site and every subsequent site on a finite path must be open. -/
def openPath {V : Type*} (edge : V → V → Prop) (occ : V → Prop) (x z : V) : Prop :=
  occ x ∧ Relation.ReflTransGen (fun a b ↦ edge a b ∧ occ b) x z

def graphPercolates {V : Type*} (edge : V → V → Prop) (x : V) (p : unitInterval) :
    Set (V → unitInterval) :=
  {u | (Set.ofPred (openPath edge (fun v ↦ u v ≤ p) x)).Infinite}

noncomputable def layerMarks : Measure LayerRanks :=
  Measure.infinitePi (fun _ : LayerSite ↦ (volume : Measure unitInterval))

noncomputable def layerTheta (p : unitInterval) : ℝ :=
  layerMarks.real (graphPercolates layerAdjacent ((0,0),0) p)

noncomputable def matchingTheta (p : unitInterval) : ℝ :=
  marks.real (graphPercolates matchingAdjacent (0,0) p)

noncomputable def matchingCritical : unitInterval := sInf {p | 0 < matchingTheta p}

end SquareSite.Comparison
