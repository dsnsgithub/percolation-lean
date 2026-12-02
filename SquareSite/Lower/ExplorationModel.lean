module

public import SquareSite.Core.Base

/-! The public part of the depth-first column exploration of `square_site_percolation_bound.pdf`
(docs branch), pages 2–3. A state records the assigned columns, the stack of successful
columns waiting to expand and the recorded successes. Given the recorded mask of the
current batch (a set of slot indices), the next state is determined. -/

@[expose] public section

namespace SquareSite.Exploration

/-- The four unit directions, in the fixed coordinate order used for ties. -/
def allDirs : List Site := [(1,0), (0,1), (-1,0), (0,-1)]

def unitDirs : Finset Site := {(1,0), (0,1), (-1,0), (0,-1)}

/-- Positive orientation means `+e₁` or `+e₂`. -/
def positive (d : Site) : Bool := decide (0 < d.1 + d.2)

/-- Directions with the orientation of the incoming edge: majority slots. -/
def majorityDirs (d : Site) : List Site := allDirs.filter fun e ↦ positive e == positive d

/-- Directions with the other orientation: minority slots (the parent direction is among
them, and is never free). -/
def minorityDirs (d : Site) : List Site := allDirs.filter fun e ↦ positive e != positive d

/-- Directions from `x` whose neighbour is not yet assigned. -/
def freeDirs (A : Finset Site) (x : Site) (l : List Site) : List Site :=
  l.filter fun e ↦ decide (x + e ∉ A)

/-- A successful column waiting on the stack, with its incoming direction and (except for
children of the root) the incoming direction of its parent. -/
structure Entry where
  pos : Site
  dir : Site
  parentDir : Option Site
  deriving DecidableEq

/-- Slots of a batch: free majority slots first, then the free minority slot. -/
def slotDirs (A : Finset Site) (e : Entry) : List Site :=
  freeDirs A e.pos (majorityDirs e.dir) ++ freeDirs A e.pos (minorityDirs e.dir)

/-- The successful children, as new stack entries, in slot order. -/
def pushed (e : Entry) (L : List Site) (y : Finset ℕ) : List Entry :=
  ((L.zipIdx).filter fun p ↦ p.2 ∈ y).map fun p ↦ ⟨e.pos + p.1, p.1, some e.dir⟩

structure State where
  assigned : Finset Site
  stack : List Entry
  successes : Finset Site

/-- Expand the column on top of the stack, given the recorded mask of its batch. The
successful children go on top in slot order, so both majority subtrees are explored
before the minority child (depth first). -/
def step (s : State) (y : Finset ℕ) : State :=
  match s.stack with
  | [] => s
  | e :: rest =>
    let L := slotDirs s.assigned e
    ⟨s.assigned ∪ (L.map (e.pos + ·)).toFinset, pushed e L y ++ rest,
      s.successes ∪ ((pushed e L y).map Entry.pos).toFinset⟩

/-- After the two-open root records its four natural connections. -/
def rootState (y : Finset ℕ) : State :=
  ⟨insert (0,0) (allDirs.map ((0,0) + ·)).toFinset,
    ((allDirs.zipIdx).filter fun p ↦ p.2 ∈ y).map fun p ↦ ⟨(0,0) + p.1, p.1, none⟩,
    insert (0,0) ((((allDirs.zipIdx).filter fun p ↦ p.2 ∈ y).map fun p ↦ (0,0) + p.1).toFinset)⟩

def run (s : State) (records : List (Finset ℕ)) : State := records.foldl step s

/-- Stack invariant: every waiting column's parent is assigned and has all of its neighbours
assigned, and so does its grandparent when it has one. -/
def Inv (s : State) : Prop :=
  ∀ e ∈ s.stack, e.dir ∈ unitDirs ∧ e.pos - e.dir ∈ s.assigned ∧
    neighbors (e.pos - e.dir) ⊆ s.assigned ∧
    ∀ dx, e.parentDir = some dx → dx ∈ unitDirs ∧ neighbors (e.pos - e.dir - dx) ⊆ s.assigned

end SquareSite.Exploration
