open NatPack

def selfTest : IO Unit := do
  for n in [0,1,9,10,18,512,2048,8192,16384,32768,65536] do
    for x in [2^n - 1,2^n,2^n + 1,2^n/13 + 1234567890123456789012345,10^((n+2)/4)] do
      unless (decimal x).toNat? == some x do
        throw (IO.userError "Decimal round-trip failed")
      for bits in [512,8192,16384,32768] do
        unless readPack bits (packNat bits x) == some x do
          throw (IO.userError "Tree round-trip failed")
  IO.eprintln "PASS: 55 decimal cases and 220 exact tree round-trips"

public def main (args : List String) : IO Unit := do
  if args == ["--self-test"] then return ← selfTest
  let bits :: mod :: "--" :: names := args |
    throw (IO.userError "usage: natpack <leaf-bits> MODULE -- CONSTANT ...")
  let some width := bits.toNat? | throw (IO.userError "Invalid leaf width")
  unless 256 ≤ width && width ≤ 65536 && !names.isEmpty do
    throw (IO.userError "Expected 256..65536 bits and at least one constant")
  initSearchPath (← findSysroot)
  let some moduleName := Syntax.decodeNameLit ("`" ++ mod) | throw (IO.userError "Invalid module")
  let env ← importModules #[{module := moduleName}] {}
  let targets ← names.mapM fun n => do
    let some c := Syntax.decodeNameLit ("`" ++ n) | throw (IO.userError s!"Invalid constant {n}")
    pure c
  IO.eprintln s!"natpack untrusted export, leafBits={width}, module={moduleName}"
  NatPack.dumpEnv env width (some targets)
