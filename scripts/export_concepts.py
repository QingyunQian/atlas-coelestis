#!/usr/bin/env python3
"""Validate concepts/*.toml and export the scientific concepts to site/concepts.json."""
import argparse
import json
import re
import tomllib
from pathlib import Path

from graph import load as load_catalog

ROOT = Path(__file__).resolve().parent.parent
DEFAULT_OUT = ROOT / "site" / "concepts.json"
REQUIRED = {"id", "en", "zh", "definition", "theories", "propositions"}
OPTIONAL = {"symbol", "unit", "reviewed"}


def is_text(value):
    return isinstance(value, str) and bool(value.strip())


def load_concepts(root: Path = ROOT) -> list[dict]:
    """Return validated records in stable ID order."""
    theories = load_catalog(root / "catalog")
    propositions = {
        prop["id"] for theory in theories.values()
        for prop in theory.get("propositions", []) if not prop.get("retired")
    }
    concepts = {}
    for path in sorted((root / "concepts").glob("*.toml")):
        where = path.relative_to(root)
        try:
            data = tomllib.loads(path.read_text(encoding="utf-8"))
        except tomllib.TOMLDecodeError as exc:
            raise ValueError(f"{where}: {exc}") from exc
        if data.keys() != {"concept"} or not isinstance(data["concept"], list):
            raise ValueError(f"{where}: expected an array of concept tables")

        for index, record in enumerate(data["concept"], 1):
            location = f"{where}: concept #{index}"
            if not isinstance(record, dict) or not REQUIRED <= record.keys():
                raise ValueError(f"{location}: expected fields {', '.join(sorted(REQUIRED))}")
            concept_id = record["id"]
            if not is_text(concept_id) or not re.fullmatch(r"[a-z][a-z0-9]*(?:-[a-z0-9]+)*", concept_id):
                raise ValueError(f"{location}: invalid concept ID {concept_id!r}")
            location = f"{where}: {concept_id}"
            if concept_id in concepts:
                raise ValueError(f"{location}: duplicate concept ID")
            if unknown := record.keys() - REQUIRED - OPTIONAL:
                raise ValueError(f"{location}: unknown fields {', '.join(sorted(unknown))}")
            for field in ("en", "zh", "symbol", "unit", "reviewed"):
                if field in record and not is_text(record[field]):
                    raise ValueError(f"{location}: {field} must be nonempty text")
            definition = record["definition"]
            if not isinstance(definition, dict) or definition.keys() != {"en", "zh"} or not all(
                is_text(value) for value in definition.values()
            ):
                raise ValueError(f"{location}: definition must contain nonempty en and zh text")
            for field, active in (("theories", theories.keys()), ("propositions", propositions)):
                refs = record[field]
                if not isinstance(refs, list) or not all(is_text(ref) for ref in refs):
                    raise ValueError(f"{location}: {field} must be an array of IDs")
                if len(set(refs)) != len(refs):
                    raise ValueError(f"{location}: duplicate IDs in {field}")
                if unknown := set(refs) - active:
                    raise ValueError(f"{location}: unknown or retired IDs in {field}: {', '.join(sorted(unknown))}")
            if not record["theories"] and not record["propositions"]:
                raise ValueError(f"{location}: add at least one theory or proposition reference")
            concepts[concept_id] = record
    if not concepts:
        raise ValueError("concepts/: no concept records")
    return [concepts[concept_id] for concept_id in sorted(concepts)]


def write_concepts(path: Path) -> list[dict]:
    records = load_concepts()
    path.write_text(json.dumps(records, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=DEFAULT_OUT)
    args = parser.parse_args()
    try:
        records = write_concepts(args.out)
    except (OSError, ValueError) as exc:
        parser.exit(1, f"{exc}\n")
    print(f"{args.out}: {len(records)} concepts")


if __name__ == "__main__":
    main()
