#!/usr/bin/env python3
"""Check that every `proved` catalogue entry proves exactly its reviewed statement.

    python3 scripts/comparator.py                  # write comparator/<ID>.json for each proved entry
    python3 scripts/comparator.py --run            # also run `lake comparator` on each (needs Linux + bwrap)
    python3 scripts/comparator.py --run --no-sandbox

For an entry with `module = "QuantumFoundations.Variational"` and `lean = [...]`, the challenge is
`CoelestisStatements.QuantumFoundations.Variational` (the reviewed statement, proved by `sorry`) and the
solution is `Coelestis.QuantumFoundations.Variational` (the proof, same theorem names). `lake comparator`
accepts only if each theorem has the same statement in both, uses no axiom beyond the three below, and
passes the kernel.

`lake comparator` sandboxes the solution build with bubblewrap, which exists only on Linux. On macOS use
`--no-sandbox` (passes `--inadvisably-no-sandbox`): the statement/axiom/kernel checks still run, but a
malicious solution file could tamper with the build, so only CI's sandboxed run counts as admission.
"""
import argparse
import json
import subprocess
import sys
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "comparator"
AXIOMS = ["propext", "Quot.sound", "Classical.choice"]


def configs():
    for f in sorted((ROOT / "catalog").glob("[0-9][0-9]_*.toml")):
        for t in tomllib.loads(f.read_text())["theory"]:
            if t["status"] == "proved":
                yield t["id"], {
                    "challenge_module": f"CoelestisStatements.{t['module']}",
                    "solution_module": f"Coelestis.{t['module']}",
                    "theorem_names": t["lean"],
                    "permitted_axioms": AXIOMS,
                }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--run", action="store_true", help="run lake comparator on every config")
    ap.add_argument("--no-sandbox", action="store_true", help="pass --inadvisably-no-sandbox (macOS)")
    ap.add_argument("ids", nargs="*", help="only these catalogue ids")
    args = ap.parse_args()

    selected = [(tid, cfg) for tid, cfg in configs() if not args.ids or tid in args.ids]
    missing = sorted(set(args.ids) - {tid for tid, _ in selected})
    if missing:
        print(f"No proved catalogue entry for: {', '.join(missing)}", file=sys.stderr)
        sys.exit(1)
    OUT.mkdir(exist_ok=True)
    paths = []
    for tid, cfg in selected:
        path = OUT / f"{tid}.json"
        path.write_text(json.dumps(cfg, indent=2) + "\n")
        paths.append((tid, path))
    print(f"{len(paths)} comparator configs in {OUT.relative_to(ROOT)}/")
    if not args.run:
        return

    failed = []
    for tid, path in paths:
        cmd = ["lake", "comparator", f"--config={path}"] + (["--inadvisably-no-sandbox"] if args.no_sandbox else [])
        r = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True)
        verdict = {0: "accepted", 1: "REJECTED", 2: "COULD NOT START"}.get(r.returncode, f"exit {r.returncode}")
        print(f"{tid}: {verdict}")
        if r.returncode:
            failed.append(tid)
            print((r.stdout + r.stderr)[-3000:], file=sys.stderr)
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
