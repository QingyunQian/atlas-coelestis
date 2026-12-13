"""Check the hand-written Lean references in the star map against the sources they quote.

    python3 scripts/check_site_data.py

site/js/concordance.js, site/js/excerpts.js, site/js/lexicon.js and the `remoteChoices` of site/js/metamorphosis.js are
typed by hand: repository pins, file paths, line numbers, declaration text and identifier spellings. This
checks each of them against the vendored copy (vendor/<library>/, Mathlib under .lake/packages/), the
FormalChem archive site/formalchem.gz and census/libraries.toml, so an upstream bump or a typo fails here
instead of silently showing "No excerpt selected" on the page. A vendored file changed by a porting fix
(listed in that library's PORTING.md) may have moved lines: there only the text is required, not the line.
It also lists the imported entries that have no concordance selection yet. Exits non-zero on any error.
"""
import gzip
import json
import re
import tomllib
from pathlib import Path

from check_catalog import ROOT, lake_packages

SITE = ROOT / "site"
IDENT = r"[\w'′]"  # notation.js matches whole identifiers only


def js_object(path, start, end="\n};"):
    """The JSON-compatible object literal that follows `start` in a JS file."""
    _, marker, tail = path.read_text().partition(start)
    if not marker:
        raise SystemExit(f"ERROR site data: missing {start.strip()} in {path}")
    return json.loads(tail.split(end, 1)[0] + "\n}")


def ported(library):
    """Files a porting fix changed, from vendor/<library>/PORTING.md (their lines may differ upstream)."""
    notes = ROOT / "vendor" / library / "PORTING.md"
    return set(re.findall(r"^\| `([^`]+)`", notes.read_text(), re.M)) if notes.is_file() else set()


def utf16(text):
    """notation.js indexes declarations in UTF-16 code units (𝕜 counts twice), so the check does too."""
    return text.encode("utf-16-le")


def has_ident(text, name):
    return re.search(rf"(?<!{IDENT}){re.escape(name)}(?!{IDENT})", text) is not None


def statement(lines, index):
    """The declaration at lines[index] up to `:= by` or a line-final `:=` (provenance.js leanStatement)."""
    block = lines[index:index + 48]
    stop = next((k for k, row in enumerate(block) if k and (not row.strip() or not row[0].isspace())), len(block))
    text = "\n".join(block[:stop])
    end = re.search(r"\s:=(?=\s*by\b|[ \t]*$)", text, re.M)
    cut = end.start() if end else text.find(" :=")
    return text[:cut].rstrip() if cut >= 0 else None


def main():
    errors, notes = [], []
    try:
        pins = js_object(SITE / "js" / "concordance.js", "const concordancePins = ", "\n};")
        concordance = js_object(SITE / "js" / "concordance.js", "const concordance = ", "\n};")
        excerpts = js_object(SITE / "js" / "excerpts.js", "export const excerpts = ", "\n};")
        archive = json.loads(gzip.decompress((SITE / "formalchem.gz").read_bytes()))
        theories = {t["id"]: t for t in json.loads((SITE / "sky.json").read_text())["theories"]}
        libraries = {l["id"]: l for l in tomllib.loads((ROOT / "census/libraries.toml").read_text())["library"]}
        mathlib = lake_packages().get("mathlib")
        meta = (SITE / "js" / "metamorphosis.js").read_text()
        lexicon = (SITE / "js" / "lexicon.js").read_text()
    except (FileNotFoundError, IsADirectoryError) as exc:
        raise SystemExit(f"ERROR site data: missing input file {exc.filename}") from None
    if not mathlib or not mathlib.get("url") or not mathlib.get("rev"):
        raise SystemExit("ERROR site data: mathlib has no pin in lake-manifest.json")

    # Pins: the same repository and commit the source of truth records.
    for lib, source_pin in pins.items():
        if (not isinstance(source_pin, list) or len(source_pin) != 2 or
                not all(isinstance(value, str) and value for value in source_pin)):
            errors.append(f"concordancePins.{lib}: expected a repository URL and commit pin")
            continue
        repo, pin = source_pin
        if lib == "FormalChem" and pin != archive["commit"]:
            errors.append(f"concordancePins.FormalChem {pin[:10]} != formalchem.gz {archive['commit'][:10]}")
        if lib == "Mathlib":
            want = (mathlib["url"].removesuffix(".git"), mathlib["rev"])
        else:
            library = libraries.get(lib, {})
            want = (library.get("repo"), library.get("commit"))
            if not all(want):
                errors.append(f"concordancePins.{lib}: no repository and commit pin in census/libraries.toml")
                continue
        if (repo, pin) != want:
            errors.append(f"concordancePins.{lib} is {repo}@{pin}, expected {want[0]}@{want[1]}")
    if "FormalChem" not in pins:
        errors.append("concordancePins.FormalChem: missing pin for formalchem.gz")

    def source_text(where, lib, path):
        if lib == "FormalChem":
            file = archive["files"].get(path)
            if file is not None:
                return file["text"]
            errors.append(f"{where}: formalchem.gz has no file {path}")
        else:
            folder = ROOT / ".lake/packages" / mathlib["name"] if lib == "Mathlib" else ROOT / "vendor" / lib
            try:
                return (folder / path).read_text()
            except (FileNotFoundError, IsADirectoryError):
                errors.append(f"{where}: {lib} has no file {path}")
        return None

    def located(where, lib, path, line, text):
        """text is the vendored file's text at `line` (anywhere in it, for a file a porting fix changed)."""
        source = source_text(where, lib, path)
        if source is None:
            return
        if "\n".join(source.splitlines()[line - 1:]).startswith(text):
            return
        if path in ported(lib) and text in source:
            return notes.append(f"{where}: {path} was changed by porting; text found away from line {line}")
        errors.append(f"{where}: {lib}:{path}:{line} does not start with the quoted declaration")

    declarations = {}
    for tid, m in concordance.items():
        where = f"concordance {tid}"
        if tid not in theories:
            errors.append(f"{where}: no such catalogue entry")
            continue
        if m["lib"] not in pins:
            errors.append(f"{where}: library {m['lib']} has no pin")
            continue
        if m["lib"] == "FormalChem":
            source = source_text(where, m["lib"], m["path"])
            if source is None:
                continue
            tail = "\n".join(source.splitlines()[m["line"] - 1:])
            text = utf16(tail)[:2 * m["length"]].decode("utf-16-le")
            if not re.match(r"\s*:=", utf16(tail)[2 * m["length"]:].decode("utf-16-le")):
                errors.append(f"{where}: FormalChem {m['path']}:{m['line']} + {m['length']} chars is not followed by :=")
        else:
            text = excerpts.get(tid, [""])[0]
            if not text:
                errors.append(f"{where}: no excerpt in excerpts.js")
                continue
            located(where, m["lib"], m["path"], m["line"], text)
        if not any(text.startswith(f"{kind} {m['name']}") for kind in ("theorem", "lemma")):
            errors.append(f"{where}: the declaration does not start with theorem/lemma {m['name']}")
        if utf16(text)[2 * m["body"] - 2:2 * m["body"]].decode("utf-16-le", "replace") != ":":
            errors.append(f"{where}: `body` {m['body']} does not point at the colon before the statement")
        for word in m["math"].split():
            label, _, alias = word.partition("@")
            term = alias.replace("~", " ") if alias else ("-" if label == "−" else label)
            if alias and term not in text:
                errors.append(f"{where}: math term {term!r} is not in the declaration")
        declarations[tid] = text
    for tid in excerpts.keys() - concordance.keys():
        errors.append(f"excerpts {tid}: no concordance entry uses it")

    # The reading room quotes other entries (QM-02, QM-04) from their first source with a line
    # (research.js sourceOf): a local file's text, or the FormalChem archive.
    for tid, t in theories.items():
        s = next((s for s in t["sources"] if s.get("line") and (s.get("text") or s.get("path"))), None)
        if tid in declarations or not s:
            continue
        text = s.get("text") or source_text(f"reading room {tid}", "FormalChem", s["path"])
        if text is not None:
            declarations[tid] = statement(text.splitlines(), s["line"] - 1) or ""

    # Lean declaration excerpts metamorphosis.js quotes from lean_dft.
    remote = meta.split("const remoteChoices={", 1)[1].split("\n  };", 1)[0]
    remote_refs = re.findall(r"'([\w.]+)': \[(\d+),`([^`]*)`\]", remote)
    if remote_refs and "lean_dft" not in pins:
        errors.append("metamorphosis: library lean_dft has no pin")
    for module, line, text in remote_refs:
        path = module.replace(".", "/") + ("/Basic.lean" if module == "DFT.Lattice.HK" else ".lean")
        located(f"metamorphosis {module}", "lean_dft", path, int(line), text)

    # lexicon.js: links into a selected declaration and the identifiers it names.
    for tid, line, name in re.findall(r"proof:\['([A-Z]{2}-\d\d)',(\d+),'(\w+)'\]", lexicon):
        m = concordance.get(tid)
        if not m:
            errors.append(f"lexicon proof {tid}: {tid} has no concordance entry to link to")
            continue
        file = source_text(f"lexicon proof {tid}", m["lib"], m["path"])
        if file is None:
            continue
        rows = file.splitlines()
        if not re.match(rf"(theorem|lemma) {name}\b", rows[int(line) - 1] if int(line) <= len(rows) else ""):
            errors.append(f"lexicon proof {tid}: {m['path']}:{line} does not declare {name}")
    symbols = lexicon.split("const symbols=[", 1)[1].split("\n  ];", 1)[0]
    hypotheses = lexicon.split("const hypotheses=[", 1)[1].split("\n  ];", 1)[0]
    spellings = [(tid, name, "symbol") for tid, _, name in re.findall(r"'([A-Z]{2}-\d\d)':\['([^']*)','([^']*)'\]", symbols)]
    spellings += [(tid, name, "hypothesis") for tid, names in re.findall(r"'([A-Z]{2}-\d\d)':'([^']*)'", hypotheses)
                  for name in names.split(", ")]
    for tid, spelling, kind in spellings:
        if not spelling:
            continue  # an explicit physical reading outside the declaration
        if tid not in declarations:
            errors.append(f"lexicon {kind} {spelling!r} of {tid}: {tid} has no quoted declaration")
            continue
        # "Z → boltz": the notation Z is spelled `boltz` in Lean; only the Lean side is checked.
        for name in re.findall(rf"{IDENT}+(?:\.{IDENT}+)*", spelling.split("→")[-1]):
            if not has_ident(declarations[tid], name):
                errors.append(f"lexicon {kind} {spelling!r} of {tid}: {name!r} is not in its declaration")

    # Coverage, reported only: the README promises no selection per entry.
    missing = sorted(tid for tid, t in theories.items() if t["status"] == "imported" and tid not in concordance)
    imported = sum(t["status"] == "imported" for t in theories.values())
    print(f"site data: {len(concordance)} concordance entries, {len(excerpts)} excerpts, {len(spellings)} lexicon spellings checked")
    if missing:
        print(f"{len(missing)}/{imported} imported entries have no concordance selection: {' '.join(missing)}")
    for note in notes:
        print("note:", note)
    for error in errors:
        print("ERROR", error)
    raise SystemExit(1 if errors else 0)


if __name__ == "__main__":
    main()
