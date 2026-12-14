import SquareSite.V4.Frontier
namespace V4.Front
open Packed Net Route

/-! Shape of an occupied layout. Direction numbers consist of an optional
reflection (high bit), followed in the indexing convention by quarter turns. -/
def act (o i : Nat) := if Nat.ble 4 o then flipY (turn i (o%4)) else turn i (o%4)
def portAt (o t : Nat) :=
  let x := (t+15-4*(o%4))%16
  if Nat.ble 4 o then (16-x)%16 else x

def steer (a : Vec) (f : Vec) :=
  let b := fun i => choose (a 0) (f (i+1)) (f i)
  let c := fun i => choose (a 1) (b (i+2)) (b i)
  choose (a 2) (c 4) (c 0)

def groupAt (v : Vec) (i t : Nat) := v (16*i+t)
def occupied (v : Vec) (t : Nat) := merge (fun i => groupAt v i t) 12

def pattern (i : Nat) := minusBits (mask 65536) (low 65536 (Nat.shiftLeft 1 i))
def demand (a : Vec) (t : Nat) := steer a (fun o => pattern (portAt o t))

def fits (p : Plan) (v a : Vec) := Checked (full p 8484 65536) (occupied v) (demand a) 16

def adjacent (u t : Nat) :=
  Nat.beq (u/4) (t/4) && Nat.ble (u%4) 2 && Nat.ble (t%4) 2 && Nat.beq (u-t+(t-u)) 1

def hub (v : Vec) (i p : Nat) :=
  minusBits (groupAt v i p)
    (merge (fun t => if Nat.beq p t || adjacent p t then 0 else groupAt v i t) 16)
def orderedPair (v : Vec) (i j : Nat) :=
  merge (fun p => Nat.land (groupAt v j p)
    (merge (fun t => if Nat.ble p t then groupAt v i t else 0) 16)) 16
def holes (v : Vec) (k : Nat) :=
  merge (fun i => if Nat.ble k i then merge (groupAt v i) 16 else 0) 12

def fullLayout (v : Vec) (k lo n : Nat) :=
  let m := Nat.shiftLeft (mask n) lo
  let lack := merge (fun i => minusBits m (merge (hub v i) 16)) k
  let overlap := merge (fun j => merge (fun i => orderedPair v i j) j) k
  Nat.beq lack 0 && Nat.beq (Nat.land m (holes v k)) 0 && Nat.beq (Nat.land m overlap) 0

def touch : Nat → Nat
  | 0 => 2097152
  | 1 => 4194304
  | 2 => 8388608
  | 3 => 8912896
  | 4 => 524288
  | 5 => 16384
  | 6 => 512
  | 7 => 520
  | 8 => 8
  | 9 => 4
  | 10 => 2
  | 11 => 34
  | 12 => 32
  | 13 => 1024
  | 14 => 32768
  | _ => 2129920

def seen (v : Vec) (i x : Nat) :=
  merge (fun t => if bit (touch t) x then groupAt v i t else 0) 16

def tile (w x : Nat) : Nat → Nat
  | 0 => Nat.land x (mask w)
  | b+1 =>
    let z := tile w x b
    cat z z (Nat.shiftLeft w b)

def fill (w : Nat) : Nat → Nat → Nat
  | 0,x => if bit x 0 then mask w else 0
  | b+1,x =>
    cat (fill w b x) (fill w b (Nat.shiftRight x (Nat.shiftLeft 1 b))) (Nat.shiftLeft w b)

structure Product where
  layout : Vec
  db : ListDB
  k : Nat
  start : Nat
  depth : Nat

def Product.L (P : Product) (i x : Nat) :=
  let a := word (Nat.shiftLeft 1 P.depth) 0 (Nat.shiftRight (seen P.layout i x) P.start)
  if Nat.beq a 0 then 0 else fill P.db.n P.depth a

def Product.R (P : Product) (col : Nat) := tile P.db.n (P.db.v col) P.depth
def Product.many (P : Product) : ListDB := ⟨Nat.shiftLeft P.db.n P.depth,P.R⟩

def joinAt (k : Nat) (u v : Vec) := merge (fun i => if Nat.beq (u i) 0 then 0 else Nat.land (u i) (v i)) k

def Product.combine (P : Product) : Net.Field :=
  let s := fun x i => P.L i x
  let r := P.many
  let extra := fun y i => joinAt P.k (s y) (r.E i)
  ⟨fun x => joinAt P.k (s x) r.A,fun x => joinAt P.k (s x) r.B,
    fun x y => joinAt P.k (s x) (extra y),0⟩

def permute (g : Net.Field) (f : Vec) : Net.Field :=
  ⟨fun i => g.a (f i),fun i => g.b (f i),fun i j => g.e (f i) (f j),g.done⟩
def rotate (g : Net.Field) (a : Vec) : Net.Field :=
  ⟨fun i => steer a (fun o => g.a (act o i)),fun i => steer a (fun o => g.b (act o i)),
    fun i j => steer a (fun o => g.e (act o i) (act o j)),g.done⟩

def Product.result (P : Product) (a : Vec) := (rotate P.combine a).out W

def Covered (P : Product) (n : Nat) (a wf : Vec) (p : Plan) :=
  Checked (full p 750907 (P.db.n*n)) wf (P.result a) 675

end V4.Front
