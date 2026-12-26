/- Untrusted Nat-literal packing supplement for LeanExport.
   Splits Nat literals larger than `leafBits` into balanced trees of
   Nat.shiftLeft and Nat.add. No hypotheses or axioms are introduced. -/
partial def packNat (leafBits n : Nat) : Expr :=
  if n.log2 < leafBits then mkRawNatLit n
  else
    let k := leafBits <<< (n.log2 / leafBits).log2
    let h := n >>> k
    let l := n - (h <<< k)
    let sh := mkApp2 (mkConst ``Nat.shiftLeft) (packNat leafBits h) (mkRawNatLit k)
    if l == 0 then sh else mkApp2 (mkConst ``Nat.add) sh (packNat leafBits l)

/-- Independently evaluate the emitted tree, checking the leaf bound and
    using multiplication by a power of two for the shift. -/
partial def readPack (leafBits : Nat) : Expr → Option Nat
  | .lit (.natVal n) => if n.log2 < leafBits then some n else none
  | .app (.app (.const op []) a) b => do
    if op == ``Nat.add then return (← readPack leafBits a) + (← readPack leafBits b)
    if op == ``Nat.shiftLeft then
      let .lit (.natVal k) := b | none
      return (← readPack leafBits a) * (2 ^ k)
    none
  | _ => none

/-- Divide-and-conquer decimal output at 10^18 word granularity. -/
def bases : Array Nat := Id.run do
  let mut ps := #[10^18]
  for _ in [:14] do
    let x := ps.back!
    ps := ps.push (x*x)
  return ps

def pads : Array String := Id.run do
  let mut a := #[]
  for n in [:19] do a := a.push (String.ofList (List.replicate n '0'))
  return a

def decimalAux (n : Nat) (first : Bool) (out : String) : Nat → String
  | 0 =>
    let part := toString n
    if first then out ++ part else (out ++ pads[18-part.utf8ByteSize]!) ++ part
  | k + 1 =>
    let factor := bases[k]!
    if first && n < factor then decimalAux n true out k
    else
      let q := n / factor
      decimalAux (n - q*factor) false (decimalAux q first out k) k

def decimal (n : Nat) : String :=
  if n < bases[0]! then toString n
  else decimalAux n true "" 15
