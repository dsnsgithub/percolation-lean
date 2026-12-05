#!/usr/bin/env bash
# Verify the solution with `lake comparator` and refresh verification.txt.
#
# verification.txt is only rewritten after the comparator succeeds, so a failed
# run leaves the previous record untouched.
set -euo pipefail

cd "$(git rev-parse --show-toplevel)"

comparator_log=$(mktemp)
axioms_file=$(mktemp --suffix=.lean)
output_file=$(mktemp)
cleanup() {
  rm -f "$comparator_log" "$axioms_file" "$output_file"
}
trap cleanup EXIT

# 1. Run the comparator. Both stdout and stderr belong in the record, and
#    `tee` keeps the output visible in CI logs.
lake env lake comparator 2>&1 | tee "$comparator_log"

# 2. Audit the axioms of the targets named in comparator.json. Reading the
#    configuration here keeps the audit in sync with what was compared.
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

# 3. Assemble the new record in a temporary file and move it into place only
#    once every section has been produced.
{
  echo "=== 1. COMPARATOR ==="
  cat "$comparator_log"
  echo "Exit code: 0"
  echo
  echo "=== 2. AXIOMS ==="
  printf '%s\n' "$axioms"
  echo
  echo "=== 3. SHA-256 ==="
  sha256sum lean-toolchain lakefile.toml lake-manifest.json comparator.json
  find . -name '*.lean' -not -path './.lake/*' -not -path './.git/*' -print0 \
    | sort -z \
    | xargs -0 sha256sum
} > "$output_file"

mv "$output_file" verification.txt
