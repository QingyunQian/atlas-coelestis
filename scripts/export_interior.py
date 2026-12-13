#!/usr/bin/env python3
"""Export two layers of proof references from locally built oleans.

Run after lake build. The snapshot indexes roots by catalogue theory and by
individual theorem/lemma proposition ID.
"""
import gzip
import json
from pathlib import Path
import re
import subprocess
import tempfile

import check_catalog as catalog

ROOT = catalog.ROOT

# Reading theorem values rather than parsing tactics also sees inferred lemmas.
QUERY = r'''
set_option maxRecDepth 8192
open Lean
def edgeKind (env : Environment) (n : Name) : String :=
  match env.find? n with
  | some (.thmInfo _) => "theorem"
  | some (.axiomInfo _) => "axiom"
  | _ => ""

def emitGraph (entries : Array (String × Name × String × Bool)) : CoreM Unit := do
  let env ← getEnv
  let mut queue := #[]
  for (id, mod, decl, exact) in entries do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let root ← if exact then do
      let n := decl.toName
      unless env.getModuleIdxFor? n == some idx && edgeKind env n == "theorem" do
        throwError "{id}: expected theorem {decl} defined in {mod}"
      pure n
    else do
      let matches' := env.header.moduleData[idx.toNat]!.constNames.filter fun n =>
        (n.toString == decl || n.toString.endsWith ("." ++ decl)) && edgeKind env n == "theorem"
      if matches'.size != 1 then throwError "ambiguous or absent {id} {decl}: {matches'}"
      pure matches'[0]!
    IO.println (Json.compress (toJson #[id,root.toString]))
    queue := queue.push root
  let mut seen : NameSet := {}
  for depth in [:3] do
    let mut next := #[]
    for n in queue do
      if seen.contains n then continue
      seen := seen.insert n
      let mut deps := #[]
      if let some (.thmInfo info) := env.find? n then
        deps := info.value.getUsedConstants.filter fun c => edgeKind env c != ""
      let mod := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!.toString
      IO.println (Json.compress (toJson (n.toString, edgeKind env n, mod.getD "", deps.map (·.toString))))
      if depth < 2 then next := next ++ deps
    queue := next
'''


def theory_entries():
    raw = (ROOT / "site/js/concordance.js").read_text().split("const concordance = ", 1)[1]
    entries = [(key, v["path"][:-5].replace("/", "."), v["name"].removeprefix("_root_."))
               for key, v in json.loads(raw.strip().removesuffix(";")).items()]
    entries += [("QM-02", "Coelestis.QuantumFoundations.Variational", n)
                for n in ("rayleigh_ritz", "rayleigh_ritz_attained")]
    entries.append(("QM-04", "ChemPaperLib.QuantumChemistry.VariationalPrinciple", "hellmann_feynman"))
    return entries


def proposition_entries():
    """Find the exact compiled module of every proof-backed catalogue proposition."""
    sources = catalog.imported_libraries()
    registry = catalog.Registry(catalog.formalchem_registry())
    registry.folder = ROOT / "vendor/FormalChem"
    for _, direction in catalog.load():
        for theory in direction["theory"]:
            if theory["status"] not in {"proved", "imported", "imported-partial", "imported-statement"}:
                continue
            for prop in theory.get("propositions", []):
                if prop.get("retired") or prop.get("kind", "theorem") != "theorem":
                    continue
                if "source" in prop:
                    repo, entry = prop["source"].split(":", 1)
                    path = catalog.proposition_source_file(sources, registry, repo, entry.split("#")[0], prop.get("file"))
                    if path is None:
                        raise ValueError(f"{prop['id']}: cannot resolve {prop['source']} to a Lean file")
                    folders = [registry.folder] if repo == "FormalChem" else sources[repo]
                    folder = next(folder for folder in folders if path.is_relative_to(folder))
                    module = ".".join(path.relative_to(folder).with_suffix("").parts)
                else:
                    module = f"Coelestis.{theory['module']}"
                yield prop["id"], module, prop["lean"]


def inspect(entries, roots, nodes):
    modules = sorted({mod for _, mod, _, _ in entries})
    assert all(re.fullmatch(r"[\w.']+", mod) for mod in modules)
    query = "import Lean\n" + "".join(f"import {m}\n" for m in modules) + QUERY
    # Several small arrays in the same environment avoid both elaborator recursion
    # limits and inconsistent name resolution across separately imported batches.
    for start in range(0, len(entries), 128):
        query += "\n#eval emitGraph #[\n" + ",\n".join(
            f'({json.dumps(key)}, "{mod}".toName, {json.dumps(name, ensure_ascii=False)}, {str(exact).lower()})'
            for key, mod, name, exact in entries[start:start + 128]) + "]\n"
    with tempfile.TemporaryDirectory() as folder:
        source = Path(folder) / "Observe.lean"
        source.write_text(query)
        proc = subprocess.run(["lake", "env", "lean", str(source)], cwd=ROOT, stdout=subprocess.PIPE, text=True)
        if proc.returncode:
            raise SystemExit("\n".join(row for row in proc.stdout.splitlines() if not row.startswith("[")))
    for row in proc.stdout.splitlines():
        if not row.startswith('["'):
            continue
        data = json.loads(row)
        if isinstance(data[1], str):
            roots.setdefault(data[0], []).append(data[1])
        else:
            name, (kind, (mod, deps)) = data
            node = dict(kind=kind, module=mod, deps=sorted(deps))
            if nodes.setdefault(name, node) != node:
                raise ValueError(f"Conflicting proof nodes for {name} in {nodes[name]['module']} and {mod}")


def main():
    theories = theory_entries()
    propositions = list(proposition_entries())
    entries = [(*row, False) for row in theories] + [(*row, True) for row in propositions]
    roots, nodes = {}, {}
    # AxQMLib and LeanCondensedMatter declare distinct constants named POVM.
    primary, axqm = [], []
    for entry in entries:
        batch = axqm if entry[1].startswith(("AxQM.", "ToMathlib.")) else primary
        batch.append(entry)
    for batch in (primary, axqm):
        if batch:
            inspect(batch, roots, nodes)
    for node in nodes.values():
        deps = node["deps"]
        node["deps"] = [n for n in deps if n in nodes]
        node["truncated"] = len(node["deps"]) < len(deps)
    assert sum(map(len, roots.values())) == len(entries) and all(n in nodes for ns in roots.values() for n in ns)
    proposition_roots = {}
    for pid, module, name in propositions:
        if roots.pop(pid, None) != [name] or nodes[name]["module"] != module:
            raise ValueError(f"{pid}: missing exported theorem {name} from {module}")
        proposition_roots[pid] = name
        parent = pid.rsplit(".", 1)[0]
        roots.setdefault(parent, []).append(name)
    roots = {parent: list(dict.fromkeys(names)) for parent, names in roots.items()}
    assert "sorryAx" not in nodes
    graph = {"roots": roots, "propositionRoots": proposition_roots, "nodes": nodes,
             "version": (ROOT / "lean-toolchain").read_text().strip()}
    packed = bytearray(gzip.compress(json.dumps(graph, ensure_ascii=False, separators=(",", ":")).encode(), mtime=0))
    packed[9] = 255  # gzip OS byte: Python 3.11 writes the host OS, 3.12+ writes 255 ("unknown"); fix it so output is byte-stable
    target = ROOT / "site/interior.gz"
    with tempfile.NamedTemporaryFile(dir=target.parent, prefix=".interior-", delete=False) as tmp:
        temporary = Path(tmp.name)
        try:
            tmp.write(packed)
        except BaseException:
            temporary.unlink(missing_ok=True)
            raise
    try:
        temporary.replace(target)
    finally:
        temporary.unlink(missing_ok=True)
    print(f"{len(roots)} theory entries, {len(proposition_roots)} propositions, {len(nodes)} proof nodes")


if __name__ == "__main__":
    main()
