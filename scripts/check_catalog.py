"""Validate catalog/*.toml and print per-direction coverage.

    python3 scripts/check_catalog.py [--formalchem PATH/TO/formalization.yaml]

`from` entries are `FormalChem:<registry id>` or `<library>:<Module.Path>` (a module or a directory) for a
library whose plan in census/libraries.toml is vendored, require or porting, optionally followed by
`#<theorem>` (a `theorem` or `lemma` declared in that file) when the file holds several catalogue results; paths are checked under vendor/<id>/ or
.lake/packages/<package>/ (the package name lake-manifest.json gives for that id).
FormalChem ids are checked against vendor/FormalChem/formalization.yaml (or --formalchem): each must exist and the registry entries no catalogue imports are
listed.  Exits non-zero on any error.

Active propositions record `id`, `name` and `lean`, with optional `kind`, `source`, `file`, `reviewed` and
`depends`. `file` specifies an exact file within a directory-backed source, relative to its library
root. Each review and prerequisite list applies only to its own proposition. A retired proposition
keeps its id with `retired = true` and a `note`.
"""
import argparse
import json
import re
import sys
import tomllib
from collections import Counter
from datetime import date
from pathlib import Path, PurePosixPath

import graph

ROOT = Path(__file__).resolve().parent.parent
STATUS = {"todo", "stated", "proved", "disputed", "imported", "imported-partial", "imported-statement"}
SETTING = {"finite-dim", "discrete", "continuum", "assumption-based"}
REQUIRED = {"id", "name", "who", "year", "setting", "status"}
OPTIONAL = {"propositions", "contribution", "from", "depends", "generalizes", "approximates", "equivalent", "note", "ref", "module", "lean", "reviewed", "by"}
PROPOSITION_REQUIRED = {"id", "name", "lean"}
PROPOSITION_OPTIONAL = {"kind", "source", "file", "reviewed", "depends"}
# A `proved` entry names its module (`QuantumFoundations.Variational`) and theorems (`lean`). The statement
# is CoelestisStatements/<module>.lean, the proof Coelestis/<module>.lean, with the same theorem names;
# `lake comparator` (scripts/comparator.py) checks that the proofs prove exactly the statements.


def load_bib(folder=ROOT / "catalog" / "refs"):
    """key -> fields from catalog/refs/*.bib. One `field = {value},` per line, as the files are written."""
    bib, errors = {}, []
    for f in sorted(folder.glob("*.bib")):
        for chunk in re.split(r"^@", f.read_text(), flags=re.M)[1:]:
            head, _, body = chunk.partition("\n")
            key = head.partition("{")[2].rstrip(",").strip()
            fields = {k.lower(): v.strip() for k, v in
                      re.findall(r"^\s*(\w+)\s*=\s*[{\"](.*)[}\"],?\s*$", body, re.M)}
            # `openalex = {W...}` is for pre-DOI works (old journals and books) that OpenAlex indexes.
            if not any(fields.get(k) for k in ("doi", "eprint", "isbn", "openalex")):
                errors.append(f"{f.name}:{key}: needs a doi, eprint (arXiv), isbn or openalex id")
            if fields.get("openalex") and not re.fullmatch(r"W\d+", fields["openalex"]):
                errors.append(f"{f.name}:{key}: openalex must be a work id like W2288095892")
            if key in bib and bib[key] != fields:
                errors.append(f"{f.name}:{key}: defined twice with different fields")
            bib[key] = fields
    return bib, errors


# A library can be named in `from` once its code is here: vendored, required, or being ported.
IMPORTED = {"vendored", "require", "porting"}
# Vendored libraries that are not default build targets (lakefile.toml): `lake build` compiles a module of
# theirs only if something imports it, so every module the catalogue names must be imported here.
BUILT_ON_IMPORT = {"physlib"}
IMPORTS = ROOT / "CoelestisImports.lean"


def lake_packages():
    """Lowercased library id -> Lake package name from lake-manifest.json (Lake writes `.lake/packages/mathlib`
    for the library we call `Mathlib`; Linux file systems are case-sensitive)."""
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    return {p["name"].lower(): p for p in manifest["packages"]}


def imported_libraries():
    """library id -> source folders to look for modules in (vendor/<id>, .lake/packages/<package>)."""
    libs = tomllib.loads((ROOT / "census" / "libraries.toml").read_text())["library"]
    packages = lake_packages()
    return {l["id"]: [ROOT / "vendor" / l["id"],
                      ROOT / ".lake" / "packages" / packages.get(l["id"].lower(), {"name": l["id"]})["name"]]
            for l in libs if l["plan"] in IMPORTED}


def modules_under(folders, entry):
    """The module `entry`, or every module in the directory `entry`."""
    rel = entry.replace(".", "/")
    for d in folders:
        if (d / rel).with_suffix(".lean").is_file():
            return [entry]
        if (d / rel).is_dir():
            return sorted(".".join(f.relative_to(d).with_suffix("").parts) for f in (d / rel).rglob("*.lean"))
    return []


def module_exists(folders, module):
    rel = module.replace(".", "/")
    return any((d / rel).with_suffix(".lean").is_file() or (d / rel).is_dir() for d in folders)


def declaration_line(file, decl):
    """Line (from 1) where `file` declares the theorem or lemma `decl`, or None."""
    pattern = re.compile(rf"^(?:(?:private|protected|nonrec)\s+)*(?:theorem|lemma)\s+{re.escape(decl)}(?:\s|$)")
    return next((i for i, row in enumerate(file.read_text().splitlines(), 1) if pattern.match(row)), None)


class Registry(dict):
    """FormalChem registry id -> path, plus `folder`, the directory the paths are relative to."""


def formalchem_registry(path=ROOT / "vendor" / "FormalChem" / "formalization.yaml"):
    """FormalChem registry id -> path (a .lean file or a directory), in registry order."""
    return dict(re.findall(r"^  - id: (\S+)\n(?:    .*\n)*?    path: (\S+)", path.read_text(), re.M))


def load():
    files = sorted((ROOT / "catalog").glob("[0-9][0-9]_*.toml"))
    return [(f, tomllib.loads(f.read_text())) for f in files]


def retired_ids(path=ROOT / "catalog" / "retired" / "theories.toml"):
    """Theory id -> id it was merged into, for entries removed from the catalogue."""
    if not path.exists():
        return {}
    return {t["id"]: t["merged_into"] for t in tomllib.loads(path.read_text())["theory"]}


def check_proved(where, t):
    """The statement and proof files exist and both declare every listed theorem."""
    errors = []
    if not t.get("module") or not t.get("lean"):
        return [f"{where}: a proved entry needs `module` and `lean`"]
    for lib in ("CoelestisStatements", "Coelestis"):
        path = ROOT / lib / (t["module"].replace(".", "/") + ".lean")
        if not path.is_file():
            errors.append(f"{where}: missing {path.relative_to(ROOT)}")
            continue
        for name in t["lean"]:
            if proposition_declaration_line(path, name) is None:
                errors.append(f"{where}: {path.relative_to(ROOT)} declares no theorem {name}")
    return errors


def anchored_file(sources, registry, repo, entry):
    """The .lean file a `from` entry with `#decl` points into; None if there is none, False if unknown
    (FormalChem without its registry)."""
    if repo == "FormalChem":
        if registry is None or entry not in registry:
            return False
        file = registry.folder / registry[entry]
        return file if file.suffix == ".lean" and file.is_file() else None
    rel = entry.replace(".", "/")
    return next((f for d in sources[repo] if (f := (d / rel).with_suffix(".lean")).is_file()), None)


def proposition_source_file(sources, registry, repo, entry, file=None):
    """Resolve a module or an explicitly chosen file under a source directory."""
    if file is not None:
        if not isinstance(file, str) or any(part in ("", ".", "..") for part in file.split("/")):
            return None
        if "\\" in file or "\0" in file or PurePosixPath(file).suffix != ".lean":
            return None
    if repo == "FormalChem":
        locations = [(registry.folder, registry[entry])] if registry is not None and entry in registry else []
    else:
        if not entry or any(part in ("", ".", "..") for part in entry.replace(".", "/").split("/")):
            return None
        locations = [(folder, entry.replace(".", "/")) for folder in sources.get(repo, [])]

    for folder, relative in locations:
        path = folder / relative
        module = path if repo == "FormalChem" else path.with_suffix(".lean")
        if module.suffix == ".lean" and module.is_file():
            if (module.resolve().is_relative_to(folder.resolve()) and
                    (file is None or file == module.relative_to(folder).as_posix())):
                return module
        if path.is_dir():
            if file is None:
                return None
            member = folder / file
            if (member.is_file() and path.resolve().is_relative_to(folder.resolve())
                    and member.is_relative_to(path) and member.resolve().is_relative_to(path.resolve())):
                return member
            return None
    return None


def proposition_declaration_line(file, lean, anchor=None, *, kind="theorem"):
    """Find a theorem/lemma, or an explicitly marked, parameter-free Prop definition."""
    parts = lean.split(".")
    spellings = ["_root_." + lean, *(".".join(parts[i:]) for i in range(len(parts)))]
    if anchor:
        if anchor not in spellings:
            return None
        spellings = [anchor]
    names = "(" + "|".join(map(re.escape, spellings)) + ")"
    if kind == "statement":
        pattern = re.compile(r"^\s*def\s+" + names + r"\s*:\s*Prop\s*:=")
    elif kind == "theorem":
        pattern = re.compile(r"^\s*(?:(?:private|protected|nonrec)\s+)*(?:theorem|lemma)\s+"
                             + names + r"(?=\s|[:({\[⦃]|$)")
    else:
        return None
    matches = {}
    for number, row in enumerate(file.read_text().splitlines(), 1):
        if match := pattern.match(row):
            matches.setdefault(match[1], number)
    return next((matches[name] for name in spellings if name in matches), None)


def valid_proposition_review(value):
    if not isinstance(value, str):
        return False
    name, _, stamp = value.rpartition(" ")
    if not name or name.strip() != name or "\r" in name or "\n" in name:
        return False
    try:
        return date.fromisoformat(stamp).isoformat() == stamp
    except ValueError:
        return False


def check_proposition_source(theory, prop, where, sources, registry):
    lean, src = prop["lean"], prop.get("source")
    kind = prop.get("kind", "theorem")
    if kind not in ("theorem", "statement"):
        return [f"{where}: kind must be theorem or statement"]
    if kind == "statement" and ("source" not in prop or theory.get("status") != "imported-statement"):
        return [f"{where}: a Prop definition requires an imported-statement source"]
    if "source" not in prop:
        if "file" in prop:
            return [f"{where}: file requires an upstream source"]
        if lean not in theory.get("lean", []):
            return [f"{where}: {lean} is not a local declaration"]
        if not theory.get("module") or theory.get("status") not in ("proved", "stated"):
            return [f"{where}: a local proposition needs a module and a proved or stated theory"]
        lib = "Coelestis" if theory["status"] == "proved" else "CoelestisStatements"
        path = ROOT / lib / (theory["module"].replace(".", "/") + ".lean")
        if not path.is_file() or proposition_declaration_line(path, lean) is None:
            return [f"{where}: {lean} not found in {path.relative_to(ROOT)}"]
        return []
    if not isinstance(src, str) or src not in theory.get("from", []):
        return [f"{where}: proposition source must be in from"]
    repo, _, entry = src.partition(":")
    entry, _, anchor = entry.partition("#")
    path = proposition_source_file(sources, registry, repo, entry, prop.get("file"))
    if path is None:
        return [f"{where}: no module or valid Lean file within proposition source {src}"]
    if anchor and lean != anchor.removeprefix("_root_.") and not lean.endswith("." + anchor):
        return [f"{where}: source anchor does not match {lean}"]
    if proposition_declaration_line(path, lean, anchor, kind=kind) is None:
        return [f"{where}: {lean} not found in {src} ({path.name})"]
    return []


def check_propositions(theory, where, sources, registry):
    propositions = theory["propositions"]
    if not isinstance(propositions, list) or not propositions:
        return [f"{where}: propositions must be a nonempty list"]

    errors, seen, mapped = [], set(), set()
    for prop in propositions:
        pid = prop.get("id") if isinstance(prop, dict) else None
        if not isinstance(theory.get("id"), str) or not graph.is_proposition_id(pid, theory["id"]) or pid in seen:
            errors.append(f"{where}: invalid or duplicate proposition id {pid!r}")
            continue
        seen.add(pid)
        loc = f"{where}:{pid}"
        if "retired" in prop:
            note = prop.get("note")
            if prop.keys() != {"id", "retired", "note"} or prop["retired"] is not True or not isinstance(note, str) or not note.strip():
                errors.append(f"{loc}: a retired proposition needs retired = true and a nonempty note")
            continue
        if missing := PROPOSITION_REQUIRED - prop.keys():
            errors.append(f"{loc}: missing proposition fields {sorted(missing)}")
        if extra := prop.keys() - PROPOSITION_REQUIRED - PROPOSITION_OPTIONAL:
            errors.append(f"{loc}: unknown proposition fields {sorted(extra)}")
        if "reviewed" in prop and not valid_proposition_review(prop["reviewed"]):
            errors.append(f'{loc}: reviewed must be "<name> YYYY-MM-DD"')
        name, lean = prop.get("name"), prop.get("lean")
        if not isinstance(name, str) or not name.strip() or not isinstance(lean, str) or not lean.strip():
            errors.append(f"{loc}: proposition needs a name and Lean declaration")
            continue
        if "file" in prop and not isinstance(prop["file"], str):
            errors.append(f"{loc}: file must be a library-relative Lean path")
            continue
        if lean in mapped:
            errors.append(f"{loc}: duplicate Lean mapping {lean}")
        mapped.add(lean)
        errors += check_proposition_source(theory, prop, loc, sources, registry)
    return errors


def check(catalogs, registry=None):
    errors, ids, entries, unbuilt = [], {}, [], []
    sources = imported_libraries()
    bib, bib_errors = load_bib()
    errors += bib_errors
    for f, cat in catalogs:
        if cat.get("direction") != int(f.name[:2]):
            errors.append(f"{f.name}: direction {cat.get('direction')} does not match the file name")
        if cat.get("phase") not in (1, 2, 3, 4):
            errors.append(f"{f.name}: phase must be 1-4 (see ROADMAP.md)")
        for key in ("title", "namespace", "theory"):
            if key not in cat:
                errors.append(f"{f.name}: missing {key}")
        for t in cat.get("theory", []):
            where = f"{f.name}:{t.get('id', '?')}"
            if missing := REQUIRED - t.keys():
                errors.append(f"{where}: missing {sorted(missing)}")
            if extra := t.keys() - REQUIRED - OPTIONAL:
                errors.append(f"{where}: unknown keys {sorted(extra)}")
            if t.get("id") in ids:
                errors.append(f"{where}: duplicate id (also in {ids[t['id']]})")
            ids[t.get("id")] = f.name
            if t.get("status") not in STATUS:
                errors.append(f"{where}: status {t.get('status')!r} not in {sorted(STATUS)}")
            if t.get("setting") not in SETTING:
                errors.append(f"{where}: setting {t.get('setting')!r} not in {sorted(SETTING)}")
            if str(t.get("status", "")).startswith("imported") and not t.get("from"):
                errors.append(f"{where}: an imported status needs a non-empty `from`")
            if t.get("from") and not (str(t.get("status", "")).startswith("imported") or t.get("status") == "proved"):
                errors.append(f"{where}: `from` is only for imported entries or proofs built on the source")
            if "contribution" in t:
                if t.get("status") != "proved" or t["contribution"] not in ("direct", "derived", "wrapper", "prior-project"):
                    errors.append(f"{where}: invalid local proof contribution")
                if t["contribution"] == "wrapper" and not t.get("from"):
                    errors.append(f"{where}: a wrapper needs its upstream source")
            if "propositions" in t:
                errors += check_propositions(t, where, sources, registry)
            if t.get("status") == "proved":
                errors += check_proved(where, t)
            ref = t.get("ref", [])
            if not isinstance(ref, list):
                errors.append(f"{where}: `ref` is a list of keys in catalog/refs/*.bib")
            else:
                errors += [f"{where}: ref {k!r} is not in catalog/refs/*.bib" for k in ref if k not in bib]
            for src in t.get("from", []):
                repo, _, entry = src.partition(":")
                entry, _, decl = entry.partition("#")
                if repo not in sources or not entry:
                    errors.append(f"{where}: `from` entry {src!r} is not <library>:<Module> for a library "
                                  "imported per census/libraries.toml (FormalChem uses its registry ids)")
                elif repo != "FormalChem" and not module_exists(sources[repo], entry):
                    errors.append(f"{where}: {repo} has no module or directory {entry}")
                elif repo == "FormalChem" and registry is not None and entry not in registry:
                    errors.append(f"{where}: {entry} is not in the FormalChem registry")
                elif decl and (file := anchored_file(sources, registry, repo, entry)) is not False and (
                        file is None or declaration_line(file, decl) is None):
                    errors.append(f"{where}: `#{decl}` needs a module file of {repo}:{entry} declaring "
                                  f"`theorem {decl}` or `lemma {decl}`")
                elif repo in BUILT_ON_IMPORT:
                    unbuilt += [(where, repo, m) for m in modules_under(sources[repo], entry)]
            entries.append((cat.get("direction"), cat.get("title"), t, cat.get("phase")))
    imported = set(re.findall(r"^import (\S+)", IMPORTS.read_text(), re.M)) if IMPORTS.is_file() else set()
    errors += [f"{where}: {repo} module {m} is not imported by {IMPORTS.name}, so `lake build` does not compile it"
               for where, repo, m in unbuilt if m not in imported]
    if not errors:  # links between theories: see scripts/graph.py
        theories = {t["id"]: {**t, "dir": d} for d, _, t, _ in entries}
        errors += graph.check_links(theories)[0]
        errors += graph.check_proposition_links(theories)
    return errors, entries


EXPLAIN = ROOT / "catalog" / "explain"
# Each explanation is catalog/explain/<catalogue stem>/<ID>.md: front matter with `id` and `reviewed`
# ("<name> YYYY-MM-DD" once a person has checked it), then `## English` and `## 中文`, each with the
# three bold parts below. References, links and Lean status come from the catalogue, not from this file.
EXPLAIN_PARTS = {"## English": ("**Statement.**", "**Why it matters.**", "**Assumptions and limits.**"),
                 "## 中文": ("**内容。**", "**意义。**", "**适用条件与局限。**")}


def check_explanations(catalogs, folder=EXPLAIN):
    """Errors, number of explanations, and the ids whose explanation has a `reviewed` record."""
    home = {t["id"]: f.stem for f, cat in catalogs for t in cat["theory"]}
    errors, count, reviewed = [], 0, []
    for path in sorted(folder.glob("*/*.md")) if folder.is_dir() else []:
        where = f"explain/{path.parent.name}/{path.name}"
        count += 1
        meta = re.match(r"---\nid: (\S+)\nreviewed: \"(.*)\"\n---\n", path.read_text(encoding="utf-8"))
        if not meta:
            errors.append(f"{where}: front matter must be `id:` and `reviewed: \"...\"` between --- lines")
            continue
        tid, review = meta.groups()
        if tid != path.stem or home.get(tid) != path.parent.name:
            errors.append(f"{where}: id {tid} must match the file name and its catalogue {home.get(tid)}")
        text = path.read_text(encoding="utf-8")
        for heading, parts in EXPLAIN_PARTS.items():
            section = text.partition(heading)[2].partition("\n## ")[0]
            if not section or any(part not in section for part in parts):
                errors.append(f"{where}: `{heading}` needs {', '.join(parts)}")
        if review and not re.fullmatch(r".+ \d{4}-\d{2}-\d{2}", review):
            errors.append(f"{where}: reviewed must be \"<name> YYYY-MM-DD\"")
        elif review:
            reviewed.append(tid)
    return errors, count, reviewed


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--formalchem", type=Path, help="FormalChem formalization.yaml (default: the vendored copy)")
    args = ap.parse_args()
    registry = None
    formalchem = args.formalchem or ROOT / "vendor/FormalChem/formalization.yaml"
    if formalchem.is_file():
        registry = Registry(formalchem_registry(formalchem))
        registry.folder = formalchem.parent
    catalogs = load()
    errors, entries = check(catalogs, registry)
    explain_errors, explained, explain_reviewed = check_explanations(catalogs)
    errors += explain_errors
    live = {t["id"] for _, _, t, _ in entries}
    for old, new in retired_ids().items():
        if old in live:
            errors.append(f"retired/theories.toml:{old}: retired id is in use again; assign a fresh id")
        if new not in live:
            errors.append(f"retired/theories.toml:{old}: merged_into {new} is not a catalogue entry")

    print(f"{'ph':>2} {'dir':>3}  {'title':45} {'total':>5} {'proved':>6} {'imported':>8} {'todo':>4}")
    by_dir = {}
    for d, title, t, ph in entries:
        by_dir.setdefault((ph, d, title), Counter())[t["status"]] += 1
    for (ph, d, title), c in sorted(by_dir.items()):
        imported = sum(v for k, v in c.items() if k.startswith("imported"))
        print(f"{ph:>2} {d:>3}  {title:45} {sum(c.values()):>5} {c['proved']:>6} {imported:>8} {c['todo']:>4}")
    unverified = sum(1 for _, _, t, _ in entries if not t.get("ref"))
    print(f"\n{len(entries)} theories; {unverified} without a verified reference.")
    print(f"Explanations: {explained}/{len(entries)} written, {len(explain_reviewed)} reviewed.")
    if registry is not None:
        used = {s.partition(":")[2].partition("#")[0] for _, _, t, _ in entries for s in t.get("from", []) if s.startswith("FormalChem:")}
        unmapped = [r for r in registry if r not in used]
        print(f"FormalChem registry: {len(registry)} entries, {len(unmapped)} not imported by any catalogue:")
        for r in unmapped:
            print(f"  {r}")
    awaiting = [t["id"] for _, _, t, _ in entries if t["status"] in ("stated", "proved") and not t.get("reviewed")]
    if awaiting:
        print(f"Awaiting statement review ({len(awaiting)}): {', '.join(awaiting)}")
    if not errors:
        awaiting = [p["id"] for _, _, t, _ in entries for p in t.get("propositions", [])
                    if not p.get("retired") and not p.get("reviewed")]
        if awaiting:
            print(f"Awaiting proposition review ({len(awaiting)}): {', '.join(awaiting)}")
    for e in errors:
        print(f"ERROR {e}", file=sys.stderr)
    sys.exit(1 if errors else 0)


if __name__ == "__main__":
    main()
