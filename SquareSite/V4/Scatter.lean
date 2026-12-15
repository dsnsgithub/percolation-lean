import SquareSite.V4.Networks
import SquareSite.V4.Capacity

/-! Bit planes of a block of 256 rows, linked to both row encodings. -/
namespace V4.Packed
open Net

def spread (w : Nat) : Nat → Nat → Nat
  | 0, x => Nat.land x (mask w)
  | i+1, x =>
    let d := Nat.shiftLeft w i
    cat (spread w i (Nat.land x (mask d))) (spread w i (Nat.shiftRight x d)) (Nat.shiftLeft 512 i)

def planes (w x : Nat) := transpose 512 256 1 (spread w 8 x) 8
def onePlane (v i : Nat) := word 256 (2*(i%256)+i/256) v

def matchesBits (x : Nat) (v : Vec) (b u : Nat) : Nat → Bool
  | 0 => true
  | h+1 => Nat.beq (onePlane x (u+h)) (word 256 b (v h)) && matchesBits x v b u h

def groupMatch (x : Nat) (y : Nat → Vec) (b : Nat) : Nat → Bool
  | 0 => true
  | j+1 => matchesBits x (y j) b (18*j) 18 && groupMatch x y b j

abbrev Address := Nat → Nat → Nat

noncomputable def auditTag (t : Tags) (b : Nat) (ids : Nat → Table) (a : Address) : Nat → Bool
  | 0 => true
  | g+1 =>
    groupMatch (planes (18*sizes.atN g) (t.atN g)) (fun j => Net.atN (ids (a g j))) b (sizes.atN g)
      && auditTag t b ids a g

def singleMatch (v : Vec) (b o x : Nat) :=
  Nat.beq (Nat.land x (Nat.mul (repeat1 256 112) (mask 12))) x &&
  matchesBits (planes 112 x) (fun j => v (o+j)) b 0 12

def costMatch (v : Vec) (b o : Nat) (x : List Nat) : Nat → Bool
  | 0 => true
  | j+1 => singleMatch v b (o+12*j) (pivotAt x j) && costMatch v b o x j

def auditClaim (c : Claim) (b : Nat) (v : Vec) :=
  matchesBits (planes 18 c.a) v b 0 18 &&
  matchesBits (planes 18 c.b) (fun i => v (18+i)) b 0 18 &&
  costMatch v b 36 c.u 72 && costMatch v b 900 c.v 72

noncomputable def atC (t : Table) (i : Nat) := read i 11 t
end V4.Packed
