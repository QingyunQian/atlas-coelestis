#!/usr/bin/env bash
# Build a static project site. Original artwork stays in site/.
set -euo pipefail
cd "$(dirname "$0")/.."
out=${1:-build/pages}
if [[ -e "$out" ]]; then
  echo "Choose a fresh output directory: $out" >&2
  exit 1
fi
# Check the existing snapshot before creating output or exporting other data.
# This validates catalogue and selected roots only; it does not rebuild Lean
# or prove that the snapshot captures the latest proof dependencies.
if ! "${PYTHON:-python3.11}" -m unittest discover -s tests -p test_interior.py; then
  echo "Proof snapshot validation failed; update it after building Lean, then retry." >&2
  exit 1
fi
mkdir -p "$out"
"${PYTHON:-python3.11}" scripts/export_sky.py --out "$out/sky.json"
cp site/*.html site/interior.gz site/editions.json site/anatomia.json "$out/"
cp -R site/js site/css site/fonts "$out/"
touch "$out/.nojekyll"
cp -R site/assets "$out/"
du -sh "$out"
