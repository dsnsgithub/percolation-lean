/- This local index hashes all the limbs of sparse integers. A fingerprint
   only selects a bucket. Every hit is still checked by the original BEq Expr.
   The table is used by lookup and insertion, never enumerated for output. -/
@[inline] public def limbHash (n : Nat) : UInt64 :=
  if n < 9223372036854775783 then n.toUInt64
  else mixHash n.log2.toUInt64 (n % 9223372036854775783).toUInt64

/-- Follow closed shift/add trees, including their partial applications.
    Depth is bounded so unrelated symbolic terms cannot cause an unbounded walk. -/
public def scalarHash (e : Expr) : Nat → UInt64
  | 0 => e.hash
  | fuel+1 =>
    match e with
    | .lit (.natVal n) => mixHash e.hash (limbHash n)
    | .app (.app (.const op []) x) y =>
        if op == ``Nat.add || op == ``Nat.shiftLeft then
          mixHash e.hash (mixHash (scalarHash x fuel) (scalarHash y fuel))
        else e.hash
    | .app (.const op []) x =>
        if op == ``Nat.add || op == ``Nat.shiftLeft then
          mixHash e.hash (scalarHash x fuel)
        else e.hash
    | _ => e.hash

/-- Include both components of the immediate enclosing application. -/
public def indexHash (e : Expr) : UInt64 :=
  match e with
  | .app f a => mixHash e.hash (mixHash (scalarHash f 16) (scalarHash a 16))
  | .lit (.natVal n) => mixHash e.hash (limbHash n)
  | _ => e.hash

public def packedIndex : Hashable Expr := ⟨indexHash⟩
attribute [local instance 2000] packedIndex
