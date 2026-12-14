import SquareSite.V4.Packed

/-!
Conditions across a shared edge. Each test reads a pair of directed
prices, and the two distributions of pivotal configurations. No search
or stochastic calculation is part of these conditions.
-/
namespace V4.Packed

def permitted : Nat :=
  Nat.add (Nat.mul (repeat1 580 56) (mask 37)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 580 56) 36))
def okPrice (x : Nat) : Bool := Nat.beq (Nat.land x permitted) x
def okTree : Parts → Bool
  | .leaf x => okPrice x
  | .branch a b => okTree a && okTree b

structure Claim where
  a : Nat
  b : Nat
  u : List Nat
  v : List Nat

def HVec := Nat → Nat
abbrev EdgeProg := Nat → Vec → Vec → Vec → Vec → Bool
def leftPivot (c : Nat) := c
def rightPivot (c : Nat) := Nat.shiftRight c 5184
def cost (c : Nat) := Nat.shiftRight c 10368

def under (n : Nat) (p q h d : Vec) (c : Nat) :=
  le n 112 (Nat.add (dots 72 q (rightPivot c) 72) (dots 72 h (cost c) 5))
    (Nat.add (dots 72 p (leftPivot c) 72) (dots 72 d (cost c) 5))

def edgeM (m : Mat) (n : Nat) (p q h d : Vec) := all (under n p q h d) m

def checkPivot (n : Nat) (v : List Nat) :=
  Nat.beq v.length 72 &&
  all (fun a => Nat.beq (Nat.land a (Nat.mul (repeat1 n 112) (mask 16))) a) v
def pivotAt (x : List Nat) (i : Nat) := x.getD i 0
def pivotP (claim : Claim) (s : Nat) : Vec :=
  if Nat.ble s 40 then pivotAt claim.u else pivotAt claim.v
def pivotQ (claim : Claim) (s : Nat) : Vec :=
  if Nat.ble s 40 then pivotAt claim.v else pivotAt claim.u

def plane (x : Nat) := cut 28672 9 (transpose 512 256 112 x 8)
noncomputable def fieldAt (a : Parts) (q j : Nat) :=
  half 256 (read (Nat.add (Nat.mul (Nat.mod j 256) 2) (Nat.div j 256)) 9 a) q
noncomputable def combined (a b : Parts) (s k : Nat) :=
  let j := Nat.add (Nat.mul s 5) k
  Nat.add (fieldAt a 0 j) (fieldAt b 56 j)
noncomputable def baseline (a b : Parts) (_ : Nat) :=
  Nat.add (fieldAt a 0 290) (fieldAt b 0 290)

noncomputable def edges (prog : Nat → EdgeProg) (claim : Claim) (a b : Parts) : Nat → Bool
  | 0 => true
  | k+1 =>
    prog k 256 (pivotP claim k) (pivotQ claim k) (combined a b k) (baseline a b) &&
    edges prog claim a b k

noncomputable def scanEdge {book : Book} (prog : Nat → EdgeProg) (claim : Claim)
    (x y : Box book 1 256) : Bool :=
  Nat.beq x.key claim.a && Nat.beq y.key claim.b &&
  checkPivot 256 claim.u && checkPivot 256 claim.v &&
  edges prog claim (plane x.val) (plane y.val) 58

def Secured (book : Book) (prog : Nat → EdgeProg) (claim : Claim) : Prop :=
  ∃ x y : Box book 1 256, scanEdge prog claim x y = true

theorem secure (book : Book) (prog : Nat → EdgeProg) (claim : Claim)
    (x y : Box book 1 256) (h : scanEdge prog claim x y = true) : Secured book prog claim :=
  ⟨x,y,h⟩

end V4.Packed
