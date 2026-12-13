#!/usr/bin/env bash
# One command that says whether the repository is in a good state.
#   scripts/check.sh               catalogue check, regenerate sky.json and the census, check the
#                                  star map's hand-written Lean references (check_site_data.py)
#   scripts/check.sh --lean        also: full Lean build with no sorry/axiom, the statement library,
#                                  and lake comparator on every proved entry (sandboxed: Linux only)
#   scripts/check.sh --lean --no-sandbox   the same on macOS, comparator without its sandbox
set -euo pipefail
cd "$(dirname "$0")/.."

# Plain commands only: `set -e` does not stop on a failure on the left of `&&`.
python3 scripts/check_catalog.py > /dev/null
echo "catalogue: ok"
python3 scripts/check_proposition_review.py
python3 scripts/export_sky.py
python3 scripts/check_site_data.py
# Verify the committed proof graph without compiling Lean.
python3 -m unittest discover -s tests -p 'test_interior.py'
python3 scripts/readme_progress.py
if compgen -G "census/raw/*.json" > /dev/null; then python3 scripts/build_census.py; fi

if [[ "${1:-}" == "--lean" ]]; then
  log=$(mktemp)
  if lake build 2>&1 | tee "$log" | { grep -E "^(✖|error)" || true; }; then
    :
  else
    build_status=$?
    echo "lean: build failed (log: $log)"
    exit "$build_status"
  fi
  if grep -q "^✖" "$log"; then echo "lean: build failed (log: $log)"; exit 1; fi
  if grep -qE "declaration uses .sorry." "$log"; then echo "lean: sorry found (log: $log)"; exit 1; fi
  if grep -rnE "^\s*axiom\s" Coelestis CoelestisStatements CoelestisTest; then echo "lean: axiom declared"; exit 1; fi
  echo "lean: ok"
  # Statements are proved by `sorry` on purpose; they only have to elaborate.
  log=$(mktemp)
  if lake build CoelestisStatements 2>&1 | tee "$log" | { grep -E "^(✖|error)" || true; }; then
    :
  else
    build_status=$?
    echo "statements: build failed (log: $log)"
    exit "$build_status"
  fi
  echo "statements: ok"
  python3 scripts/comparator.py --run ${2:+"$2"}
fi
