#!/usr/bin/env bash
# Check that this machine meets docs/setup.md. Prints one line per requirement; exits 1 if one is missing.
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
fail=0
ok()   { printf '  ok       %s\n' "$1"; }
miss() { printf '  MISSING  %s\n' "$1"; fail=1; }
note() { printf '  note     %s\n' "$1"; }

command -v elan >/dev/null && ok "elan $(elan --version | awk '{print $2}')" \
  || miss "elan: install from https://github.com/leanprover/elan"
want=$(cat lean-toolchain)
if command -v lean >/dev/null; then
  have=$(lean --version 2>/dev/null | head -1)
  [[ "$have" == *"${want##*:v}"* ]] && ok "lean ${want##*:} (from lean-toolchain)" \
    || miss "lean: expected $want, got '$have'"
else
  miss "lean: comes with elan once elan is installed"
fi
command -v git >/dev/null && ok "git" || miss "git"

py=$(command -v python3)
if [[ -n "$py" ]] && "$py" -c 'import sys; sys.exit(sys.version_info < (3, 11))'; then
  ok "python $("$py" -c 'import sys; print(*sys.version_info[:3], sep=".")') (>= 3.11, standard library only)"
else
  miss "python3 >= 3.11 (needed for tomllib)"
fi

free_gb=$(df -Pk . | awk 'NR==2 {print int($4 / 1048576)}')
if [[ -d .lake/packages/mathlib ]]; then ok "Mathlib fetched in .lake ($free_gb GB free)"
elif (( free_gb >= 12 )); then ok "disk: $free_gb GB free (about 12 GB needed)"
else miss "disk: $free_gb GB free, about 12 GB needed for .lake"; fi

if [[ "$(uname)" == Linux ]]; then
  command -v bwrap >/dev/null && ok "bubblewrap (comparator sandbox)" \
    || note "bubblewrap not found: scripts/check.sh --lean needs it, or add --no-sandbox"
else
  note "$(uname): comparator has no sandbox here; use scripts/check.sh --lean --no-sandbox"
fi

exit $fail
