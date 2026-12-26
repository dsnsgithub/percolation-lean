import SquareSite.V4.GeometryLit
/-! Enumeration check for a marked noncrossing relation. A prefix can be
extended to a new ordinary class, either terminal, or an existing ordinary
class. Consecutive rows witness that no permitted option is lost. -/
namespace V4.Front
open Packed Net Route
structure ListDB where
  n : Nat
  v : Vec

noncomputable def db (n : Nat) (t : Table) : ListDB := ⟨n,fun i => read i 9 t⟩

def ListDB.ones (d : ListDB) := mask d.n
def ListDB.A (d : ListDB) (i : Nat) := d.v i
def ListDB.B (d : ListDB) (i : Nat) := d.v (12+i)
def ListDB.M (d : ListDB) (i : Nat) := Nat.lor (d.A i) (d.B i)
def ListDB.E (d : ListDB) (i j : Nat) :=
  if Nat.beq i j then d.ones
  else if Nat.ble i j then d.v (24+12*j+i) else d.v (24+12*i+j)
def ListDB.U (d : ListDB) (i j : Nat) := Nat.lor (d.E i j) (Nat.land (d.M i) (d.M j))
def ListDB.look (d : ListDB) (k o : Nat) := d.v (168+15*k+o)

def beside (x : Nat) := Nat.xor x (Nat.shiftLeft x 1)
def ListDB.breaks (d : ListDB) (k : Nat) :=
  merge (fun i => Nat.lor (Nat.lor (beside (d.A i)) (beside (d.B i)))
    (merge (fun j => beside (d.E i j)) k)) k

def barred (e : Nat → Vec) (k b : Nat) :=
  merge (fun a =>
    minusBits (merge (fun c => if Nat.ble (b+1) c then e a c else 0) k) (e a b)) b

def ListDB.similar (d : ListDB) (o i : Nat) :=
  if Nat.beq o 0 then 0 else if Nat.beq o 1 then d.A i else if Nat.beq o 2 then d.B i
  else d.E (o-3) i

def ListDB.available (d : ListDB) (k o : Nat) :=
  let ok := if Nat.beq o 2 then Nat.land d.ones (merge d.A k)
            else if Nat.ble 3 o then minusBits d.ones (d.M (o-3)) else d.ones
  minusBits ok (merge (fun b =>
    Nat.lor (Nat.land (d.similar o b) (barred d.E k b))
      (Nat.land (if Nat.beq o 1 || Nat.beq o 2 then d.M b else d.similar o b)
        (barred d.U k b))) k)

def ListDB.exactAt (d : ListDB) (k o : Nat) :=
  let a := if Nat.beq o 1 then d.ones else 0
  let b := if Nat.beq o 2 then d.ones else 0
  minusBits d.ones (Nat.lor (Nat.lor (Nat.xor (d.A k) a) (Nat.xor (d.B k) b))
    (merge (fun i => Nat.xor (d.E k i) (d.similar o i)) k))

def cover (need good left breaks : Nat) : Bool :=
  let miss := minusBits need good
  let lo := Nat.land miss left
  let hi := minusBits miss left
  let up := minusBits (Nat.shiftLeft (Nat.lor good lo) 1) breaks
  let down := Nat.shiftRight (minusBits (Nat.lor good hi) breaks) 1
  Nat.beq (minusBits lo up) 0 && Nat.beq (minusBits hi down) 0

def ListDB.check (d : ListDB) (k o : Nat) :=
  cover (d.available k o) (d.exactAt k o) (d.look k o) (d.breaks k)

def ListDB.each (d : ListDB) (k : Nat) : Nat → Bool
  | 0 => true
  | o+1 => d.check k o && d.each k o

def ListDB.active (d : ListDB) (k : Nat) :=
  Nat.land d.ones (Nat.land (merge d.A k) (merge d.B k))

def allOf (d : ListDB) : Nat → Bool
  | 0 => true
  | k+1 => d.each k (k+3) && allOf d k

def routing (a b : ListDB) (k : Nat) (p : Plan) : Info :=
  ⟨p,b.n,mask b.n,a.active k⟩

def Trim (a b : ListDB) (k : Nat) (p : Plan) :=
  Checked (routing a b k p) b.v a.v 168

end V4.Front
