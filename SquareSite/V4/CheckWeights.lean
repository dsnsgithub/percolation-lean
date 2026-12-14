import SquareSite.V4.Capacity

/-!
The matrix coefficients are checked against products of small polynomials.
A polynomial with nonnegative coefficients and sum below 2^2688 can be
evaluated at that base to recover every coefficient by a shift and mask.
-/
namespace V4.Packed

structure Step where
  u : Nat
  s : Nat
  b : Nat
  c : Nat
  t : Nat
  e : Nat
  d : Nat

def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | j+1 => f j && every f j

def radix := Nat.shiftLeft 1 2688
def little (f : Nat → Nat) := Nat.ble (f 1) (mask 2688)
def coeff (f : Nat → Nat) (i : Nat) := word 2688 i (f radix)
def lin (a b x : Nat) := a+b*x
def quad (a b c x : Nat) := a+(b+c*x)*x
def Step.A (k : Step) (op : Bool) :=
  if op then lin (k.u-k.s) (k.u-k.t) else lin k.s k.t
def Step.B (k : Step) (op : Bool) :=
  let mid := 2*k.u*k.b + (k.t-k.s)*k.c
  if op then quad (k.u*k.b) mid (k.u*k.e)
  else quad (k.u*(k.u-k.b)) (2*k.u^2-mid) (k.u*(k.u-k.e))

def state (k : Step) (a : Bool) (n i x : Nat) :=
  let f := if a then k.A else k.B
  (f true x)^i * (f false x)^(n-i)
def prob (k : Step) (a : Bool) (n m i j x : Nat) :=
  state k a n i x * state k (!a) m j x

def factor : Nat → Nat
  | 0 => 1
  | 1 => 4
  | 2 => 6
  | 3 => 4
  | _ => 1

def mon (l x : Nat) := factor l * x^l
def wd (a : Bool) : Nat := if a then 38 else 30
def pd (a : Bool) : Nat := if a then 9 else 6
def baseW (k : Step) (a : Bool) (g x : Nat) := prob k a 1 4 (g/5) (g%5) x
def lowW (k : Step) (a : Bool) (j x : Nat) :=
  baseW k a (j/5) x * mon (j%5) x * (1+x)^(wd a-pd a-4)
def highW (k : Step) (a : Bool) (g x : Nat) :=
  baseW k a g x * (1+x)^(wd a-pd a)
def edgeProb (k : Step) (a : Bool) (j x : Nat) :=
  prob k a 7 8 (j/9) (j%9) x * (if a then 1 else lin k.c k.d x)
def elev (j x : Nat) := mon j x * (1+x)^19
def multW (k : Step) (a : Bool) (i : Nat) :=
  k.u^(pd a) * word 48 i ((1+2^48)^(wd a))
def scale56 := 2^56
def checkW (k : Step) (a : Bool) (m : Mat) : Bool :=
  Nat.beq m.length (wd a + 1) &&
  every (fun j => little (lowW k a j)) 50 &&
  every (fun j => little (highW k a j)) 10 &&
  every (fun i =>
    let c := m.getD i 0
    let d := multW k a i
    every (fun j => Nat.ble (word 56 j c * d) (coeff (lowW k a j) i * scale56)) 50 &&
    every (fun j => Nat.ble (coeff (highW k a j) i * scale56)
      (word 56 j (Nat.shiftRight c 2800)*d)) 10) (wd a+1)

def checkH (k : Step) (plus : Bool) (m : Mat) : Bool :=
  Nat.beq m.length 24 &&
  every (fun j => little (edgeProb k plus j) && little (edgeProb k (!plus) j)) 72 &&
  every (fun j => little (elev j)) 5 &&
  every (fun i =>
    let c := m.getD i 0
    let d := k.u^23
    every (fun j => Nat.ble (word 72 j (leftPivot c) * d)
      (coeff (edgeProb k plus j) i * scale56)) 72 &&
    every (fun j => Nat.ble (coeff (edgeProb k (!plus) j) i * scale56)
      (word 72 j (rightPivot c) * d)) 72 &&
    every (fun j => Nat.beq (word 72 j (cost c)) (coeff (elev j) i * 2^18) &&
      Nat.ble (word 72 j (cost c)) (2^44)) 5) 24

def conforms (k : Step) (plus : Bool) (ma mb mh : Mat) :=
  checkW k true ma && checkW k false mb && checkH k plus mh

end V4.Packed
