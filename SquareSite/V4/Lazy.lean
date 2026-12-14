import SquareSite.V4.Tile
namespace V4.Front
open Packed Net Route
def fixed {α : Type} (v : Nat → α) (j : Nat) :=
  [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 23,v 24].getD j (v 0)

def stable (g : Net.Field) : Net.Field :=
  ⟨fixed g.a,fixed g.b,fixed (fun i => fixed (g.e i)),g.done⟩

def Product.efficient (P : Product) (a : Vec) := (rotate (stable P.combine) a).out W

end V4.Front
