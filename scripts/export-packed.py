#!/usr/bin/env python3
"""Untrusted packed-solution exporter for any Lean 4 repo using `lake comparator`.

Reads `comparator.json` dynamically, builds `scripts/natpack` against the active
Lean toolchain (into `.lake/natpack-build`), and exports
`<solution_module>-<leaf_bits>.ndjson` into the repo root with large Nat
literals split into `Nat.add (Nat.shiftLeft h k) l` trees.

This script NEVER runs `lake comparator` or exports `Challenge`. Run stock
`lake comparator --solution-from-export=<output>` yourself afterward so the
entire script stays strictly on the untrusted side of the trust boundary.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

SCRIPT_DIR = Path(__file__).resolve().parent
PACKER_SRC = SCRIPT_DIR / "natpack"

BUILTIN_EXPORT_CONSTANTS = [
    "Quot", "Quot.mk", "Quot.lift", "Quot.ind",
    "Nat", "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod",
    "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight",
    "String", "String.mk", "String.ofList", "Char", "Char.ofNat", "List",
    "eagerReduce", "optParam", "autoParam", "semiOutParam", "outParam",
]


def log(msg: str) -> None:
    print(f"[natpack] {msg}", flush=True)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def find_repo_root(explicit: Path | None) -> Path:
    if explicit is not None:
        repo = explicit.resolve()
        if not (repo / "comparator.json").is_file():
            raise SystemExit(f"No comparator.json found in {repo}")
        return repo
    for candidate in (SCRIPT_DIR.parent, Path.cwd().resolve()):
        if (candidate / "comparator.json").is_file():
            return candidate
    raise SystemExit("Run from inside a Lean repo with comparator.json (or pass --repo).")


def run(
    cmd: list[str],
    cwd: Path | None = None,
    dry_run: bool = False,
    stdout_path: Path | None = None,
    stderr_path: Path | None = None,
) -> int:
    pretty = " ".join(str(c) for c in cmd)
    where = f" (in {cwd})" if cwd else ""
    log(f"$ {pretty}{where}")
    if dry_run:
        return 0
    out_f = stdout_path.open("wb") if stdout_path else None
    err_f = stderr_path.open("wb") if stderr_path else None
    try:
        return subprocess.run([str(c) for c in cmd], cwd=cwd, stdout=out_f, stderr=err_f).returncode
    finally:
        if out_f:
            out_f.close()
        if err_f:
            err_f.close()


def detect_lean_prefix(repo: Path, dry_run: bool) -> Path:
    if dry_run:
        return Path("<lean-toolchain-prefix>")
    ver = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=repo, text=True).strip()
    log(f"Lean toolchain: {ver}")
    prefix = subprocess.check_output(["lake", "env", "lean", "--print-prefix"], cwd=repo, text=True).strip()
    return Path(prefix).resolve()


def build_natpack(toolchain: Path, build_dir: Path, dry_run: bool) -> Path:
    exe = build_dir / ("natpack.exe" if os.name == "nt" else "natpack")
    stamp = build_dir / ".toolchain"
    if exe.is_file() and stamp.is_file() and stamp.read_text("utf-8").strip() == str(toolchain):
        log(f"Reusing existing natpack: {exe}")
        return exe
    if not dry_run:
        build_dir.parent.mkdir(parents=True, exist_ok=True)
        if build_dir.exists():
            shutil.rmtree(build_dir)
        shutil.copytree(PACKER_SRC, build_dir)
    if run([sys.executable, "-B", str(build_dir / "build.py"), str(toolchain)], cwd=build_dir, dry_run=dry_run) != 0:
        raise SystemExit("Failed to build natpack")
    if not dry_run:
        stamp.write_text(str(toolchain) + "\n", encoding="utf-8")
    return exe


def export_targets(comp_cfg: dict) -> list[str]:
    ordered: list[str] = []
    for name in [
        *comp_cfg.get("theorem_names", []),
        *comp_cfg.get("permitted_axioms", []),
        *BUILTIN_EXPORT_CONSTANTS,
    ]:
        if name not in ordered:
            ordered.append(name)
    return ordered


def main() -> None:
    ap = argparse.ArgumentParser(
        description="Export a packed Solution .ndjson into the repo root for stock `lake comparator`."
    )
    ap.add_argument("--repo", type=Path, help="Path to Lean repo containing comparator.json (auto-detected if omitted).")
    ap.add_argument("-o", "--out", type=Path, help="Output .ndjson path (default: <repo>/<Solution>-<bits>.ndjson).")
    ap.add_argument("--leaf-bits", type=int, default=8192, help="Max Nat literal bit width per leaf (256..65536, default: 8192).")
    ap.add_argument("--skip-build", action="store_true", help="Skip `lake build <solution_module>` (assume .oleans are already built).")
    ap.add_argument("--dry-run", action="store_true", help="Print commands without executing them.")
    args = ap.parse_args()

    repo = find_repo_root(args.repo)
    comp_cfg = json.loads((repo / "comparator.json").read_text("utf-8"))
    solution_mod = comp_cfg["solution_module"]
    targets = export_targets(comp_cfg)

    out_path = (args.out if args.out is not None else repo / f"{solution_mod}-{args.leaf_bits}.ndjson").resolve()
    build_dir = repo / ".lake" / "natpack-build"
    pack_log = build_dir / f"{out_path.stem}.log"

    if not args.dry_run:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        build_dir.mkdir(parents=True, exist_ok=True)

    toolchain = detect_lean_prefix(repo, args.dry_run)

    if not args.skip_build:
        if run(["lake", "build", solution_mod], cwd=repo, dry_run=args.dry_run) != 0:
            raise SystemExit(f"lake build {solution_mod} failed")

    natpack = build_natpack(toolchain, build_dir, args.dry_run)

    rc = run(
        ["lake", "env", str(natpack), str(args.leaf_bits), solution_mod, "--", *targets],
        cwd=repo,
        dry_run=args.dry_run,
        stdout_path=out_path,
        stderr_path=pack_log,
    )
    if rc != 0:
        raise SystemExit(f"natpack failed; inspect {pack_log}")

    if not args.dry_run:
        if "PASS exact reconstruction" not in pack_log.read_text("utf-8", errors="replace"):
            raise SystemExit(f"natpack did not report PASS exact reconstruction; inspect {pack_log}")
        digest = sha256_file(out_path)
        log(f"Exported: {out_path} ({out_path.stat().st_size:,} bytes)")
        log(f"SHA-256:  {digest}")
    else:
        log("Dry run complete.")

    rel_or_abs = out_path.name if out_path.parent == repo else str(out_path)
    print("\nNow verify independently with stock `lake comparator`:")
    print(f"  lake comparator --solution-from-export={rel_or_abs}")


if __name__ == "__main__":
    main()
