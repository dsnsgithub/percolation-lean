import SquareSite.V4.GeometryLit
import SquareSite.V4.Scatter

namespace V4.Net
open Packed Route

def stitch (x y : Vec) (k i : Nat) := if Nat.ble k i then y (i-k) else x i

structure Sheet where
  n : Nat
  graph : Vec
  counts : Vec

def Sheet.key (d : Sheet) := stitch d.graph d.counts 675
def Sheet.labels (d : Sheet) := stitch (fun j => d.graph (675+j)) d.counts 36

def linkKey (d : Sheet) (s j : Nat) (op : Bool) (u : Vec) :=
  let g := (raw d.graph idMap).expand (mask d.n)
  stitch ((if op then g.openAt j else g).out s) u 675

def transfer (d t : Sheet) (s j : Nat) (op : Bool) (u : Vec) (p : Plan) :=
  Checked (full p t.n d.n) t.key (linkKey d s j op u) 2403

def mirror (v : Vec) (f : Vec) (reverse : Bool) :=
  stitch ((raw v f).out H)
    (fun k => if reverse then (if Nat.ble k 17 then v (693+k) else v (675+(k-18)))
                          else v (675+k)) 675

def orbit (d : Sheet) (f : Vec) (reverse : Bool) (p : Plan) :=
  Checked (full p d.n d.n) d.graph (mirror d.graph f reverse) 711

def pairClaims (d : Sheet) (v : Vec) (p : Plan) :=
  Checked (full p 200192 d.n) v d.labels 1764

def revRow (i : Nat) := (26-i/25)*25+i%25
def sorted (d : Sheet) :=
  let f := fun i => d.graph (revRow i)
  let u := gt f (fun i => Nat.shiftLeft (f i) 1) 675
  Nat.beq (Nat.land u (mask d.n)) (Nat.sub (mask d.n) 1)

def firstEmpty (v : Vec) := Nat.beq (Nat.land (merge v 711) 1) 0

def carry (x y z : Nat) := Nat.lor (Nat.land x y) (Nat.land (Nat.xor x y) z)

def plus (x y z : Vec) : Nat → Nat → Nat → Bool
  | _, 0, c => Nat.beq c 0
  | i, k+1, c =>
    Nat.beq (Nat.xor (Nat.xor (x i) (y i)) c) (z i) &&
    plus x y z (i+1) k (carry (x i) (y i) c)

def col (v : Vec) (t k : Nat) := v (12*t+k)
def priorCost (v : Vec) (j i k : Nat) :=
  if Nat.beq (j%2) (i/72) then
    if Nat.ble 9 (i%72) then col v (i-9) k else 0
  else if Nat.ble 1 (i%9) then col v (i-1) k else 0

def plusAll (x y z : Vec) (j : Nat) : Nat → Bool
  | 0 => true
  | i+1 => plus (col x i) (priorCost y j i) (col z i) 0 12 0 && plusAll x y z j i

structure StepOK (d t : Sheet) (s j : Nat) (x y : Vec) (a b : Plan) : Prop where
  shut : transfer d t s j false x a
  opened : transfer d t s j true y b
  add : plusAll x y d.counts j 144 = true

def singlePivot (v : Vec) (k : Nat) := Nat.land (v k) (v (25+k))
def doublePivot (v : Vec) := Nat.land (Nat.lor (v 12) (v 17)) (Nat.lor (v 37) (v 42))
def lastAt (v : Vec) (i : Nat) :=
  let a := if Nat.ble i 71 then 12 else 17
  if Nat.beq (i%72) 0 then singlePivot v a
  else if Nat.beq (i%72) 1 then minusBits (doublePivot v) (singlePivot v (29-a))
  else 0

def complete : Vec → Vec → Nat → Bool
  | _, _, 0 => true
  | u, v, i+1 => Nat.beq (v i) (if Nat.beq (i%12) 0 then lastAt u (i/12) else 0)
      && complete u v i

end V4.Net
