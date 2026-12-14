import SquareSite.V4.Invoice
import SquareSite.V4.Unroll
import SquareSite.V4.Capacity
open Lean Elab Command
namespace V4.Literal
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

def eSpecial (buf : ByteArray) (k : Nat) : Expr × Expr := Id.run do
  let mut row := mkConst `Bool.true
  let ty := mkConst `Nat
  let vec := mkConst `V4.Packed.Vec
  let cmp := mkConst `V4.Packed.le
  let n := mkBVar 4
  let mut mat := #[]
  for j in [:24] do
    let src := (k*24+23-j)*1341
    mat := mat.push (mkRawNatLit (decode buf src 1341))
    let mut p := mkRawNatLit 0
    let mut q := mkRawNatLit 0
    let mut h := mkRawNatLit 0
    let mut d := mkRawNatLit 0
    for i in [:72] do
      p := coeff p (mkRawNatLit (decode buf (src+9*i) 9)) (mkBVar 3) (mkRawNatLit i)
      q := coeff q (mkRawNatLit (decode buf (src+648+9*i) 9)) (mkBVar 2) (mkRawNatLit i)
    for i in [:5] do
      let c := mkRawNatLit (decode buf (src+1296+9*i) 9)
      h := coeff h c (mkBVar 1) (mkRawNatLit i)
      d := coeff d c (mkBVar 0) (mkRawNatLit i)
    let a := mkApp2 (mkConst `Nat.add) q h
    let b := mkApp2 (mkConst `Nat.add) p d
    let e := mkApp4 cmp n (mkRawNatLit 112) a b
    row := mkApp2 (mkConst `Bool.and) e row
  for x in [`d,`h,`q,`p] do
    row := mkLambda x .default vec row
  return (appList ty mat.reverse,mkLambda `n .default ty row)

elab "#h_programs " key:num count:num : command => do
  let buf ← inputs "ematrix"
  liftCoreM <| do
    for k in [key.getNat:key.getNat+count.getNat] do
      let (mat,v) := eSpecial buf k
      let x := named s!"Q{k}"
      let y := named s!"H{k}"
      addDef x (mkConst `V4.Packed.Mat) mat
      let ty := mkConst `V4.Packed.EdgeProg
      addDef y ty v
      let interp := mkApp (mkConst `V4.Packed.edgeM) (mkConst x)
      addProof (named s!"h{k}_ok") (equality ty (mkConst y) interp) (refl ty (mkConst y))

def makeEdge (book : Expr) (buf : ByteArray) (s : Nat) : Expr := Id.run do
  let mut a := #[]
  for j in [:256] do
    a := a.push (mkConst (slotName (at18 buf (s*256+j))))
  for k in [:8] do
    let w := mkRawNatLit (2^k)
    let op := mkApp4 (mkConst `V4.Packed.stack) book (mkRawNatLit 1) w w
    a := foldPairs a op 1
  return a[0]!

def eInput (buf : ByteArray) : Expr := Id.run do
  let mut out := mkApp2 (mkConst `V4.Packed.Claim.mk) (mkRawNatLit (decode buf 0 576))
    (mkRawNatLit (decode buf 576 576))
  for s in [:2] do
    let mut v := #[]
    for k in [:72] do
      v := v.push (mkRawNatLit (decode buf (1152+(s*72+k)*3584) 3584))
    out := mkApp out (appList (mkConst `Nat) v)
  return out

elab "#secure " i:num : command => do
  let k := i.getNat
  let buf ← inputs s!"cl{k}"
  let b := mkConst (named "book")
  let p := mkConst (named "allH")
  let cn := named s!"claim{k}"
  let c := mkConst cn
  let type := mkApp3 (mkConst `V4.Packed.Secured) b p c
  let t := mkApp3 (mkConst `V4.Packed.Box) b (mkRawNatLit 1) (mkRawNatLit 256)
  let a0 := named s!"front{k}"
  let a1 := named s!"back{k}"
  let proof := mkApp6 (mkConst `V4.Packed.secure) b p c (mkConst a0) (mkConst a1) truth
  liftCoreM <| do
    addDef cn (mkConst `V4.Packed.Claim) (eInput buf)
    addDef a0 t (makeEdge b buf 0)
    addDef a1 t (makeEdge b buf 1)
    addProof (named s!"safe{k}") type proof

end V4.Literal
