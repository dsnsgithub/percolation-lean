import SquareSite.V4.Packed
import Lean.Elab.Command
/-!
Untrusted data reader. The declarations use ordinary safe definitions and
equality proofs. All values and all proof terms go through Lean's kernel.
-/
open Lean Elab Command
namespace V4.Literal
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

partial def decode (buf : ByteArray) (i cnt : Nat) : Nat :=
  if cnt ≤ 32 then Id.run do
    let mut out := 0
    for j in [:cnt] do
      out := (out <<< 8) + buf[i+cnt-j-1]!.toNat
    return out
  else
    let left := cnt/2
    (decode buf (i+left) (cnt-left) <<< (8*left)) + decode buf i left

def appList (type : Expr) (args : Array Expr) : Expr := Id.run do
  let mut v := mkApp (mkConst `List.nil [.zero]) type
  let f := mkApp (mkConst `List.cons [.zero]) type
  for a in args.reverse do
    v := mkApp2 f a v
  return v

def addDef (name : Name) (type value : Expr) : CoreM Unit :=
  addDecl (.defnDecl { name, levelParams := [], type, value, hints := .regular 2, safety := .safe })

def addProof (name : Name) (type value : Expr) : CoreM Unit :=
  addDecl (.thmDecl {name, levelParams := [], type, value})

def refl (type value : Expr) :=
  mkApp2 (mkConst `Eq.refl [.succ .zero]) type value
def truth := refl (mkConst `Bool) (mkConst `Bool.true)
def equality (type a b : Expr) :=
  mkApp3 (mkConst `Eq [.succ .zero]) type a b
def named (s : String) := Name.str `V4.Data s

elab "#kernel_true " nm:ident " : " p:term : command => do
  let e ← liftTermElabM do
    let a ← Term.elabTermEnsuringType p (mkConst `Bool)
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars a
  let type := equality (mkConst `Bool) e (mkConst `Bool.true)
  liftCoreM <| addProof nm.getId type truth

def foldPairs (arr : Array Expr) (op : Expr) (n : Nat) : Array Expr := Id.run do
  let mut v := arr
  for _ in [:n] do
    let mut new := #[]
    for k in [:v.size/2] do
      new := new.push (mkApp2 op v[2*k]! v[2*k+1]!)
    v := new
  return v

def inputs (s : String) : IO ByteArray := do
  let p : System.FilePath := "SquareSite/V4/cert/" ++ s ++ ".bin"
  if ← p.pathExists then IO.FS.readBinFile p
  else IO.FS.readBinFile ("cert/" ++ s ++ ".bin")

def partName (j : Nat) := named s!"part{j}"
def partN := 16384

elab "#price_part " j:num : command => do
  let i := j.getNat
  let b ← inputs s!"part{i}"
  let mut a := #[]
  let mk := mkConst `V4.Packed.Parts.leaf
  if b.size != partN*4067 then throwError "Bad price slice"
  for k in [:partN] do
    a := a.push (mkApp mk (mkRawNatLit (decode b (k*4067) 4067)))
  let out := foldPairs a (mkConst `V4.Packed.Parts.branch) 14
  liftCoreM <| addDef (partName i) (mkConst `V4.Packed.Parts) out[0]!

elab "#price_root" : command => do
  let mut a := #[]
  for i in [:16] do
    a := a.push (mkConst (partName (min 12 i)))
  let out := foldPairs a (mkConst `V4.Packed.Parts.branch) 4
  let ty := mkConst `Nat
  let v := mkLambda `i .default ty (mkApp3 (mkConst `V4.Packed.read) (mkBVar 0) (mkRawNatLit 18) out[0]!)
  liftCoreM <| addDef (named "book") (mkConst `V4.Packed.Book) v

def slotName (i : Nat) := Name.num `V4.Data.Slot i
def atomVal (tree : Expr) (i : Nat) : Expr := Id.run do
  let mut p := tree
  for k in [:14] do
    p := if i.testBit (13-k) then p.appArg! else p.appFn!.appArg!
  return p.appArg!

elab "#price_slots " j:num : command => do
  let idx := j.getNat
  let some (.defnInfo d) := (← getEnv).find? (partName idx) | throwError "Price slice missing"
  let book := mkConst (named "book")
  let ty := mkApp3 (mkConst `V4.Packed.Box) book (mkRawNatLit 1) (mkRawNatLit 1)
  let make := mkApp (mkConst `V4.Packed.slot) book
  liftCoreM <| do
    for i in [:partN] do
      let n := idx*partN+i
      if n ≥ 200102 then break
      let a := atomVal d.value i
      let v := mkApp4 make (mkRawNatLit n) a truth (refl (mkConst `Nat) a)
      addDef (slotName n) ty v

end V4.Literal
