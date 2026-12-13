"""Static reading-room indexes from the catalogue and the original BibTeX records."""
import re
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def collections_data(theories, references, bib):
    libraries = []
    for lib in tomllib.loads((ROOT / "census/libraries.toml").read_text())["library"]:
        ids = [t["id"] for t in theories if any(
            src.partition(":")[0] == lib["id"] for src in t.get("from") or [])]
        if not ids and lib["plan"] not in ("vendored", "require", "porting"):
            continue
        record = {key: lib.get(key, "") for key in
                  ("id", "name", "repo", "license", "pin", "commit", "plan", "covers")}
        libraries.append({**record, "ids": ids})

    # Keep entry types, case braces and all original fields for BibTeX export.
    originals = {}
    for path in sorted((ROOT / "catalog/refs").glob("*.bib")):
        for chunk in re.split(r"^@", path.read_text(), flags=re.M)[1:]:
            key = chunk.partition("\n")[0].partition("{")[2].rstrip(",").strip()
            originals[key] = "@" + chunk[:chunk.rfind("}") + 1]
    papers = []
    for key, ids in references.items():
        fields = {k: bib[key].get(k, "") for k in ("title", "author", "year", "doi", "eprint", "isbn")}
        fields["title"] = fields["title"].replace("{", "").replace("}", "")
        papers.append({**fields, "key": key, "bibtex": originals[key], "ids": ids})
    return {"libraries": libraries, "papers": papers}
