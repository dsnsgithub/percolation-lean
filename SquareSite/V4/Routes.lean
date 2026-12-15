import SquareSite.V4.Packed

/-!
A witness that every row selected by a first mask also occurs in a second
table. Permute the two tables together and require every requested row to
equal its immediate predecessor. A descending chain ends at a supplied row.
The reordering need not be a sort. All switches are checked.
-/
namespace V4.Route
open Packed

abbrev Switch := Nat × Nat
abbrev Plan := List Switch
def knob (s : Switch) (x : Nat) : Nat :=
  let t := Nat.land s.2 (Nat.xor x (Nat.shiftRight x s.1))
  Nat.xor (Nat.xor x t) (Nat.shiftLeft t s.1)
def safe (s : Switch) := Nat.beq (Nat.land s.2 (Nat.shiftLeft s.2 s.1)) 0
def move : Plan → Nat → Nat
  | [], x => x
  | s::ss, x => knob s (move ss x)
def proper : Plan → Bool
  | [] => true
  | s::ss => safe s && proper ss
def backs (flags x : Nat) :=
  Nat.beq (Nat.land flags (Nat.xor x (Nat.shiftLeft x 1))) 0

structure Info where
  plan : Plan
  n : Nat
  source : Nat
  need : Nat

def Info.flag (v : Info) := move v.plan (Nat.shiftLeft v.need v.n)
def Info.on (v : Info) (x y : Nat) := move v.plan (Nat.lor (Nat.land x (mask v.n)) (Nat.shiftLeft y v.n))
def Info.pair (v : Info) (x y : Nat) := backs v.flag (v.on x y)
def Info.ok (v : Info) :=
  proper v.plan && Nat.beq (Nat.shiftRight v.source v.n) 0 &&
  Nat.beq (Nat.land v.flag 1) 0 && v.pair v.source v.need

def both (v : Info) (f g : Nat → Nat) : Nat → Nat → Bool
  | _, 0 => true
  | i, k+1 => v.pair (f i) (g i) && both v f g (Nat.succ i) k

/-- Split by columns when the bit vectors are large. -/
def Included (v : Info) (f g : Nat → Nat) (w : Nat) :=
  v.ok = true ∧ ∀ i < w, v.pair (f i) (g i) = true

end V4.Route
