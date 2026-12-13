"""Reconcile the first candidate survey with permanent IDs. Never allocate IDs.

With --lean, also inspect already compiled modules. This is neither a rebuild
nor a review of the scientific content. Run only against trusted Lean sources.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess
import tempfile

import check_catalog as catalog

ROOT = catalog.ROOT


def candidates(folder):
    """Read all survey formats through one identity, ignoring provisional IDs."""
    seen = set()
    paths = sorted(folder.glob("directions-*.json"))
    if not paths:
        raise ValueError(f"No candidate batches in {folder}")
    for path in paths:
        batch = json.loads(path.read_text())
        for row in batch if isinstance(batch, list) else batch["propositions"]:
            parent = row.get("parent") or row["parent_id"]
            key = parent, row["lean"]
            if key in seen:
                raise ValueError(f"Duplicate candidate {key}")
            seen.add(key)
            yield path.stem, key, row


def reconcile():
    sources = catalog.imported_libraries()
    registry = catalog.Registry(catalog.formalchem_registry())
    registry.folder = ROOT / "vendor/FormalChem"
    indexed = {(t["id"], p["lean"]): p for _, cat in catalog.load() for t in cat["theory"]
               for p in t.get("propositions", []) if not p.get("retired")}
    for batch, key, row in candidates(ROOT / "docs/proposition-candidates"):
        prop = indexed.get(key)
        kind = "statement" if row.get("statement") else "theorem"
        record = dict(parent=key[0], lean=key[1], kind=kind, path=row["path"], line=row["line"],
                      scope=row["scope"], id=None, reviewed=None, declaration_checked=False)
        if prop:
            repo, entry = prop["source"].split(":", 1)
            entry, _, anchor = entry.partition("#")
            path = catalog.proposition_source_file(sources, registry, repo, entry, prop.get("file"))
            if (path != ROOT / row["path"] or prop.get("kind", "theorem") != kind or
                    catalog.proposition_declaration_line(path, key[1], anchor, kind=kind) != row["line"]):
                raise ValueError(f"{prop['id']} differs from the survey file, line or declaration kind")
            record.update(id=prop["id"], name=prop["name"], source=prop["source"], reviewed=prop.get("reviewed"))
        yield batch, record


AUDIT = """
open Lean Elab Command
def auditDecl (expected n : Name) (statement : Bool) : CommandElabM Unit := do
  let env ← getEnv
  let some decl := env.find? n | throwError "Missing {n}"
  let some idx := env.getModuleIdxFor? n | throwError "Origin missing {n}"
  unless env.allImportedModuleNames[idx.toNat]! == expected do throwError "Wrong module {n}"
  match decl, statement with
  | .thmInfo _, false => pure ()
  | .defnInfo d, true => unless d.type == mkSort .zero do throwError "Expected Prop {n}"
  | _, _ => throwError "Wrong kind {n}"
  let axioms ← Lean.collectAxioms n
  let unusual := axioms.filter fun a => a != `propext && a != `Quot.sound && a != `Classical.choice
  unless unusual.isEmpty do throwError "Unusual axioms {n}: {unusual}"
"""


def audit_lean(records):
    modules, calls = set(), []
    for record in records:
        path = Path(record["path"])
        parts = path.with_suffix("").parts
        if parts[0] == "vendor":
            module = ".".join(parts[2:])
        elif parts[:2] == (".lake", "packages"):
            module = ".".join(parts[3:])
        else:
            raise ValueError(f"Unsupported survey path {path}")
        name = record["lean"]
        if not all(re.fullmatch(r"[\w.']+", ident) for ident in (module, name)):
            raise ValueError(f"Unexpected Lean identifier {module} or {name}")
        modules.add(module)
        statement = "true" if record["kind"] == "statement" else "false"
        calls.append(f"run_cmd auditDecl `{module} `{name} {statement}")
    with tempfile.TemporaryDirectory() as folder:
        script = Path(folder) / "AtlasSurvey.lean"
        imports = ["import Lean.Util.CollectAxioms", *(f"import {m}" for m in sorted(modules))]
        script.write_text("\n".join([*imports, AUDIT, *calls, ""]))
        subprocess.run(["lake", "env", "lean", str(script)], cwd=ROOT, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true", help="inspect compiled declarations and axioms")
    parser.add_argument("--out", type=Path, help="write a normalized JSON review queue")
    args = parser.parse_args()
    batches = {}
    for batch, record in reconcile():
        batches.setdefault(batch, []).append(record)
    for batch, rows in batches.items():
        if args.lean:
            audit_lean(rows)
            for row in rows:
                row["declaration_checked"] = True
        counts = Counter(r["kind"] if r["id"] else "pending" for r in rows)
        print(f"{batch}: {len(rows)} candidates, {dict(counts)}", flush=True)
    if args.out:
        args.out.write_text(json.dumps([r for rows in batches.values() for r in rows],
                                        ensure_ascii=False, indent=2) + "\n")


if __name__ == "__main__":
    main()
