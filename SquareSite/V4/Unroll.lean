import SquareSite.V4.Literal

/-!
Specialize the linear forms to an explicit expression tree. Every
specialization has its own kernel proof of equality to the interpreter.
-/
open Lean Elab Command
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

namespace V4.Literal

def coeff (n m a b : Expr) := mkApp2 (mkConst `Nat.add) n
  (mkApp2 (mkConst `Nat.mul) m (mkApp a b))

def specialize (buf : ByteArray) (start count : Nat) : Expr × Expr := Id.run do
  let mut row := mkConst `Bool.true
  let ty := mkConst `Nat
  let vec := mkConst `V4.Packed.Vec
  let cmp := mkConst `V4.Packed.le
  let n := mkBVar 2
  let mut mat := #[]
  for k in [:count] do
    let src := (start+count-k-1)*420
    mat := mat.push (mkRawNatLit (decode buf src 420))
    let mut a := mkRawNatLit 0
    let mut b := mkRawNatLit 0
    for i in [:50] do
      let c := mkRawNatLit (decode buf (src+7*i) 7)
      b := coeff b c (mkBVar 0) (mkRawNatLit i)
    for i in [:10] do
      let c := mkRawNatLit (decode buf (src+350+7*i) 7)
      a := coeff a c (mkBVar 1) (mkRawNatLit i)
    let e := mkApp4 cmp n (mkRawNatLit 112) a b
    row := mkApp2 (mkConst `Bool.and) e row
  let fn := mkLambda `n .default ty (mkLambda `a .default vec (mkLambda `b .default vec row))
  return (appList ty mat.reverse,fn)

elab "#w_programs " key:num count:num : command => do
  let buf ← inputs "weight"
  liftCoreM <| do
    for k in [key.getNat:key.getNat+count.getNat] do
      let start := k/2*70 + (k%2)*39
      let size := if k%2 == 0 then 39 else 31
      let (mat,v) := specialize buf start size
      let x := named s!"M{k}"
      let y := named s!"P{k}"
      addDef x (mkConst `V4.Packed.Mat) mat
      let ty := mkConst `V4.Packed.Program
      addDef y ty v
      let interp := mkApp (mkConst `V4.Packed.evalM) (mkConst x)
      addProof (named s!"p{k}_ok") (equality ty (mkConst y) interp) (refl ty (mkConst y))

end V4.Literal
