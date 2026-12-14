import SquareSite.V4.Literal

/-!
Construct bundles of references to proven price slots. Every join and stack
has an inductive proof. A different order, repeated label or wrong sum
must still pass the test against the prescribed vector of labels.
-/
open Lean Elab Command
namespace V4.Literal
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

def amounts := #[4,16,24,16,4,4,16,24,16,4]
def tagName (k : Nat) := named s!"tag{k}"
def paidName (k : Nat) := named s!"paid{k}"
def ids (k : Nat) := inputs s!"addr{k}"

elab "#tags " base:num count:num : command => do
  for k in [base.getNat:base.getNat+count.getNat] do
    let raw ← ids k
    if raw.size != 73728 then throwError "Incorrect length"
    let mut p := mkApp (mkConst `V4.Packed.Ten.mk) (mkConst `Nat)
    let mut off := 0
    for r in amounts do
      p := mkApp p (mkRawNatLit (decode raw off (r*576)))
      off := off + r*576
    liftCoreM <| addDef (tagName k) (mkConst `V4.Packed.Tags) p

def at18 (b : ByteArray) (k : Nat) : Nat :=
  let off := 18*k/8
  let z := b[off]!.toNat + 256*b[off+1]!.toNat + 65536*b[off+2]!.toNat
  (z >>> (18*k % 8)) &&& 262143

def glue (b : Expr) (m n : Nat) :=
  mkApp3 (mkConst `V4.Packed.join) b (mkRawNatLit m) (mkRawNatLit n)

def line (b : Expr) (z : ByteArray) (offset r : Nat) : Expr := Id.run do
  let mut a := #[]
  for j in [:r] do
    a := a.push (mkConst (slotName (at18 z (offset+j))))
  for k in [:4] do
    if a.size == 1 then break
    if a.size == 3 then
      let p := mkApp2 (glue b 8 8) a[0]! a[1]!
      return mkApp2 (glue b 16 8) p a[2]!
    a := foldPairs a (glue b (2^k) (2^k)) 1
  return a[0]!

def bundle (book : Expr) (raw : ByteArray) : Expr := Id.run do
  let mut result := mkApp (mkConst `V4.Packed.Batch.mk) book
  let mut off := 0
  for r in amounts do
    let mut a := #[]
    for j in [:256] do
      a := a.push (line book raw (off+j*r) r)
    for k in [:8] do
      let w := mkRawNatLit (2^k)
      let op := mkApp4 (mkConst `V4.Packed.stack) book (mkRawNatLit r) w w
      a := foldPairs a op 1
    result := mkApp result a[0]!
    off := off+256*r
  return result

elab "#charge " i:num : command => do
  let k := i.getNat
  let raw ← ids k
  let b := mkConst (named "book")
  let p := mkConst (named "allP")
  let tag := mkConst (tagName k)
  let note := named s!"bundle{k}"
  let type := mkApp3 (mkConst `V4.Packed.Paid) b p tag
  let proof := mkApp5 (mkConst `V4.Packed.pay) b p tag (mkConst note) truth
  let x := bundle b raw
  liftCoreM <| do
    addDef note (mkApp (mkConst `V4.Packed.Batch) b) x
    addProof (paidName k) type proof

end V4.Literal
