import SquareSite.V4.Literal
import SquareSite.V4.Networks

namespace V4.Route

def quick (v : Info) (x y : Nat) := (Nat.beq x 0 && Nat.beq y 0) || v.pair x y

def batch (v : Info) (f g : Nat → Nat) : Nat → Nat → Bool
  | _, 0 => true
  | i, k+1 => quick v (f i) (g i) && batch v f g (Nat.succ i) k

def Common (v : Info) (f g : Nat → Nat) (start w : Nat) :=
  ∀ i, start ≤ i → i < start+w → quick v (f i) (g i) = true

theorem verified {v : Info} {f g : Nat → Nat} {s w : Nat} (e : batch v f g s w = true) :
    Common v f g s w := by
  induction w generalizing s with
  | zero => intro i hi hi'; omega
  | succ w ih =>
    rw [batch,Bool.and_eq_true] at e
    intro i hi hi'
    by_cases h : i = s
    · subst i; exact e.1
    exact ih e.2 i (by omega) (by omega)

theorem join {v : Info} {f g : Nat → Nat} {s m w : Nat}
    (e : Common v f g s m) (h : Common v f g (s+m) w) :
    Common v f g s (m+w) := by
  intro i hi hi'
  by_cases x : i < s+m
  · exact e i hi x
  exact h i (by omega) (by omega)

def Checked (v : Info) (f g : Nat → Nat) (w : Nat) :=
  v.ok = true ∧ Common v f g 0 w
end V4.Route

open Lean Elab Command
namespace V4.Literal
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

elab "#table " nm:ident fn:str d:num : command => do
  let b ← inputs fn.getString
  let n := decode b 4 4
  let dep := d.getNat
  let mut a := #[]
  let mk := mkConst `V4.Packed.Parts.leaf
  let mut off := 8
  if n > 2^dep then throwError "Large table"
  for k in [:2^dep] do
    if k < n then
      let l := decode b off 4
      a := a.push (mkApp mk (mkRawNatLit (decode b (off+4) l)))
      off := off+4+l
    else a := a.push (mkApp mk (mkRawNatLit 0))
  if off != b.size then throwError "Truncated table"
  let out := foldPairs a (mkConst `V4.Packed.Parts.branch) dep
  liftCoreM <| addDef nm.getId (mkConst `V4.Packed.Parts) out[0]!

elab "#plan " nm:ident fn:str : command => do
  let b ← inputs fn.getString
  let n := decode b 0 4
  let cnt := 2^n/8
  let mut a := #[]
  let ty := mkConst `Nat
  let mk := mkApp2 (mkConst `Prod.mk [.zero,.zero]) ty ty
  let off := if decode b 12 4 == 0 then 16 else 16+(decode b 8 4+7)/8
  if off+(2*n-1)*cnt != b.size then throwError "Truncated plan"
  for k in [:2*n-1] do
    let l := 2^(min k (2*n-2-k))
    a := a.push (mkApp2 mk (mkRawNatLit l) (mkRawNatLit (decode b (off+k*cnt) cnt)))
  let v := appList (mkConst `V4.Route.Switch) a.reverse
  liftCoreM <| addDef nm.getId (mkConst `V4.Route.Plan) v
end V4.Literal
