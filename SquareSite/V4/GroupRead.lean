import SquareSite.V4.Scatter
namespace V4.Packed
open Net

/-- Concatenate the same bit plane from a power of two of consecutive blocks. -/
def gluePlane (f : Nat → Tags) (g j : Nat) : Nat → Nat → Nat
  | lo, 0 => onePlane (planes (18*sizes.atN g) ((f lo).atN g)) j
  | lo, n+1 =>
    cat (gluePlane f g j lo n) (gluePlane f g j (lo+2^n) n) (256*2^n)

def groupedBits (f : Nat → Tags) (g lo b n : Nat) (v : Vec) : Nat → Bool
  | 0 => true
  | k+1 => Nat.beq (gluePlane f g (lo+k) 0 n) (word (256*2^n) b (v k)) &&
      groupedBits f g lo b n v k

def groupedRow (f : Nat → Tags) (g b n : Nat) (v : Nat → Vec) : Nat → Bool
  | 0 => true
  | j+1 => groupedBits f g (18*j) b n (v j) 18 && groupedRow f g b n v j

noncomputable def oneGroup (f : Nat → Tags) (b n : Nat) (ids : Nat → Table) (a : Address) (g : Nat) :=
  groupedRow f g b n (fun j => Net.atN (ids (a g j))) (sizes.atN g)

noncomputable def inspectGroups (f : Nat → Tags) (b n : Nat) (ids : Nat → Table) (a : Address) :
    Nat → Bool
  | 0 => true
  | g+1 => oneGroup f b n ids a g && inspectGroups f b n ids a g

def zeroTags : Tags := ⟨0,0,0,0,0,0,0,0,0,0⟩
end V4.Packed
