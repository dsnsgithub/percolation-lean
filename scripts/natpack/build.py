"""Build the untrusted natpack exporter against the active Lean toolchain."""
from pathlib import Path
import os
import subprocess
import sys

base = Path(__file__).resolve().parent
if len(sys.argv) < 2:
    raise SystemExit("usage: python3 build.py /path/to/lean-toolchain-prefix")

runtime = Path(sys.argv[1]).resolve()
bin_dir = runtime / "bin"
tmp = base / "tmp"
tmp.mkdir(exist_ok=True)

src = runtime / "src" / "lean" / "LeanExport" / "Basic.lean"
if not src.is_file():
    raise SystemExit(f"Could not find LeanExport/Basic.lean under {runtime}")

s = src.read_text("utf-8")


def change(a: str, b: str) -> None:
    global s
    if s.count(a) != 1:
        raise ValueError(f"Expected exactly 1 occurrence of patch anchor:\n{a}")
    s = s.replace(a, b)


def read(name: str) -> str:
    return (base / name).read_text("utf-8")


change("namespace LeanExport", "namespace NatPack\n\n" + read("Packed.inc") + "\n" + read("Index.inc"))
change("end LeanExport", "end NatPack\n\n" + read("Main.inc"))
change("  env : Environment", "  env : Environment\n  leafBits : Nat")
change("  visitedNames :", "  packedCount : Nat := 0\n  visitedNames :")
change("M.run (env : Environment) (act", "M.run (env : Environment) (leafBits : Nat) (act")
change("ReaderT.run (r := { env })", "ReaderT.run (r := { env, leafBits })")
change(
    "  | .bvar .. | .sort .. | .const .. | .lit _ => pure e",
    """  | .lit (.natVal n) => do
    let bits := (← read).leafBits
    if n.log2 < bits then pure e else
      let tree := packNat bits n
      unless readPack bits tree == some n do
        throw (IO.userError "Natural number split failed exact reconstruction")
      modify fun st => { st with packedCount := st.packedCount+1 }
      pure tree
  | .bvar .. | .sort .. | .const .. | .lit _ => pure e""",
)
change('("natVal", s!"{i}")', '("natVal", decimal i)')
change(
    '("name", "lean4export"),\n    ("version", "3.1.0")',
    '("name", "natpack-export"),\n    ("version", "1.0.0")',
)
change("(env : Environment) (constants?", "(env : Environment) (leafBits : Nat) (constants?")
change("  M.run env do", "  M.run env leafBits do")
change(
    "    dumpMetadata\n    for c",
    """    dumpMetadata
    dumpConstant ``Nat.add
    dumpConstant ``Nat.shiftLeft
    for c""",
)
change(
    "      dumpConstant c\n\nend NatPack",
    """      dumpConstant c
    IO.eprintln s!"PASS exact reconstruction of {(← get).packedCount} large literal occurrences. Emitted {(← get).visitedExprs.size} distinct expressions."

end NatPack""",
)

(base / "NatPack.lean").write_text(s, encoding="utf-8", newline="\n")

env = dict(
    os.environ,
    TMP=str(tmp),
    TEMP=str(tmp),
    TMPDIR=str(tmp),
    LEAN_NUM_THREADS="1",
    LEAN_ABORT_ON_PANIC="1",
    PATH=str(bin_dir) + os.pathsep + os.environ["PATH"],
    OMP_NUM_THREADS="1",
)

exe = ".exe" if os.name == "nt" else ""


def run(*cmd: object) -> None:
    print(" ".join(str(c) for c in cmd), flush=True)
    res = subprocess.run([str(c) for c in cmd], cwd=base, env=env)
    res.check_returncode()


run(bin_dir / ("lean" + exe), "-s65536", "-j1", "-c", "tmp/NatPack.c", "NatPack.lean")
opts = ["-Wl,--threads=1", "-Wl,--stack,67108864"] if os.name == "nt" else []
run(bin_dir / ("leanc" + exe), "-O3", "-o", "natpack" + exe, "tmp/NatPack.c", *opts)
run(base / ("natpack" + exe), "--self-test")
