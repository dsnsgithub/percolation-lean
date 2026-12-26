import SquareSite.V4.Routes
/-! Bit slices for the local geometry. Every bit position stands for a
different diagram. Positions on the five by five grid are column-major. -/
namespace V4.Net
open Packed Route

abbrev Table := Parts
noncomputable def atN (t : Table) (j : Nat) := read j 10 t
def W : Nat := 15728622
def H : Nat := 15728622 - (2^2+2^1+2^3+2^5+2^9)

def bit (s j : Nat) := Nat.beq (Nat.land (Nat.shiftRight s j) 1) 1
def near (x y : Nat) :=
  let a := x/5
  let b := y/5
  let c := x%5
  let d := y%5
  Nat.beq (a-b+(b-a)+(c-d)+(d-c)) 1

def turn (x : Nat) : Nat → Nat
  | 0 => x
  | k+1 =>
    let y := turn x k
    y%5*5 + (4-y/5)
def idMap (x : Nat) := x
def flipY (x : Nat) := x/5*5+(4-x%5)
def flipX (x : Nat) := (5-x/5)*5+x%5

structure Field where
  a : Vec
  b : Vec
  e : Nat → Vec
  done : Nat

def raw (v : Vec) (p : Vec) : Field :=
  ⟨fun i => v (p i),fun i => v (25+p i),
   fun i j => v (50+25*(p i)+p j),0⟩

def minusBits (x y : Nat) := Nat.xor x (Nat.land x y)
def choose (z x y : Nat) := Nat.xor y (Nat.land z (Nat.xor x y))

def Field.within (g : Field) (i j : Nat) :=
  Nat.lor (Nat.land (g.a i) (g.a j)) (Nat.land (g.b i) (g.b j))
def Field.expand (g : Field) (full : Nat) : Field :=
  {g with e := fun i j =>
    if near i j then full else Nat.lor (g.e i j) (g.within i j)}

def Field.openAt (g : Field) (i : Nat) : Field :=
  ⟨fun x => Nat.lor (g.a x) (Nat.land (g.a i) (g.e i x)),
   fun x => Nat.lor (g.b x) (Nat.land (g.b i) (g.e i x)),
   fun x y => Nat.lor (g.e x y) (Nat.land (g.e i x) (g.e i y)),
   Nat.lor g.done (Nat.land (g.a i) (g.b i))⟩

def Field.advance (g : Field) (s j : Nat) : Field :=
  if Nat.beq (Nat.land s 1) 1 then g.openAt j else g

def merge (x : Vec) : Nat → Nat
  | 0 => 0
  | j+1 => Nat.lor (merge x j) (x j)
def gt (x y : Vec) : Nat → Nat
  | 0 => 0
  | j+1 => choose (Nat.xor (x j) (y j)) (x j) (gt x y j)

def keep (s : Nat) (x : Vec) (j : Nat) := if bit s j then x j else 0

def Field.live (g : Field) (s : Nat) :=
  minusBits (Nat.land (merge (keep s g.a) 25) (merge (keep s g.b) 25)) g.done

def Field.swapAB (g : Field) (s : Nat) :=
  gt (keep s g.a) (keep s g.b) 25

def Field.edge (g : Field) (s i j : Nat) :=
  if bit s i && bit s j && !(Nat.beq i j) && !(near i j) then
    let co := fun v => Nat.land (g.a v) (g.b v)
    Nat.land (g.live s)
      (minusBits (g.e i j) (Nat.lor (Nat.lor (co i) (co j)) (g.within i j)))
  else 0

def Field.sortA (g : Field) (s : Nat) (i : Nat) :=
  if bit s i then Nat.land (g.live s) (choose (g.swapAB s) (g.b i) (g.a i)) else 0
def Field.sortB (g : Field) (s : Nat) (i : Nat) :=
  if bit s i then Nat.land (g.live s) (choose (g.swapAB s) (g.a i) (g.b i)) else 0

def Field.out (g : Field) (s i : Nat) :=
  if Nat.ble i 24 then g.sortA s i
  else if Nat.ble i 49 then g.sortB s (i-25)
  else g.edge s ((i-50)/25) ((i-50)%25)

def apply5 (g : Field) (q : Nat) :=
  let a := g.advance q 2
  let b := a.advance (q/2) 1
  let c := b.advance (q/4) 3
  let d := c.advance (q/8) 5
  d.advance (q/16) 9

def requested (n : Nat) (v ids : Vec) (k i : Nat) :=
  if Nat.ble i 674 then
    let g := (raw v (fun x => turn x (k/32))).expand (mask n)
    (apply5 g (k%32)).out H i
  else ids (i-675)

noncomputable def project (n : Nat) (w y : Table) (k : Nat) :=
  requested n (atN w) (atN y) k

def full (p : Plan) (n m : Nat) : Info := ⟨p,n,mask n,mask m⟩

end V4.Net
