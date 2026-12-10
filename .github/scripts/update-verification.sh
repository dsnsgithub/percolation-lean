#!/usr/bin/env bash
set -euo pipefail

cd "$(git rev-parse --show-toplevel)"

comparator_log=$(mktemp)
axioms_file=$(mktemp --suffix=.lean)
output_file=$(mktemp)
hashes_file=$(mktemp)
cleanup() {
  rm -f "$comparator_log" "$axioms_file" "$output_file" "$hashes_file"
}
trap cleanup EXIT

lake env lake comparator 2>&1 | tee "$comparator_log"

python3 - "$axioms_file" <<'PY'
import json
import sys

with open("comparator.json", encoding="utf-8") as config_file:
    config = json.load(config_file)

with open(sys.argv[1], "w", encoding="utf-8") as lean_file:
    print(f"import {config['solution_module']}", file=lean_file)
    for name in config["theorem_names"]:
        print(f"#print axioms {name}", file=lean_file)
PY
axioms=$(lake env lean "$axioms_file")

{
  echo "=== 3. SHA-256 ==="
  sha256sum lean-toolchain lakefile.toml lake-manifest.json comparator.json
  find . -name '*.lean' -not -path './.lake/*' -not -path './.git/*' -print0 \
    | sort -z \
    | xargs -0 sha256sum
} > "$hashes_file"

if [ -f verification.txt ] && diff -q \
    <(sed -n '/^=== 3\. SHA-256 ===$/,$p' verification.txt) "$hashes_file" >/dev/null; then
  echo "Proof sources are unchanged; leaving verification.txt as is."
  if [ -n "${GITHUB_OUTPUT:-}" ]; then
    echo "changed=false" >> "$GITHUB_OUTPUT"
  fi
  exit 0
fi

{
  echo "=== 1. COMPARATOR ==="
  cat "$comparator_log"
  echo "Exit code: 0"
  echo
  echo "=== 2. AXIOMS ==="
  printf '%s\n' "$axioms"
  echo
  cat "$hashes_file"
} > "$output_file"

mv "$output_file" verification.txt

if [ -n "${GITHUB_OUTPUT:-}" ]; then
  echo "changed=true" >> "$GITHUB_OUTPUT"
fi
