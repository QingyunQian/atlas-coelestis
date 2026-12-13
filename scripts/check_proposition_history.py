#!/usr/bin/env python3
"""Keep explicit catalogue proposition IDs permanent across Git revisions.

    python3 scripts/check_proposition_history.py [--base HEAD] [--head REV]

Without --head, inspect the working tree. CI supplies the PR base or push-before
SHA and --head HEAD. An all-zero push-before SHA means an empty initial snapshot.
Only these snapshots are read; no Lean build or history traversal is required.

Historical theories without `propositions` reserve no inferred/ordinal IDs. Their
first explicit mappings establish identity. Thereafter an ID retains its parent,
Lean declaration, optional upstream source and exact source file. Adding or
removing an explicit `file` also changes identity: the history check cannot prove
that a previously implicit source resolves to the same file. Names, reviews and
prerequisites may change; list order does not matter.
Retire a mapping with {id="QM-02.1", retired=true, note="reason"};
keep this tombstone permanently. Retired IDs cannot become active again.
When a whole theory is merged away, its entry moves to catalog/retired/theories.toml
with tombstones for its propositions.
"""
import argparse
from dataclasses import dataclass
from pathlib import Path
import re
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parent.parent
CATALOG_PATH = re.compile(r"catalog/([0-9][0-9]_[^/]+|retired/theories)\.toml")


@dataclass(frozen=True)
class Proposition:
    parent: str
    lean: str | None
    source: str | None
    file: str | None
    kind: str
    retired: bool
    location: str

    @property
    def identity(self):
        return self.parent, self.lean, self.source, self.file


def git(root, *args):
    result = subprocess.run(["git", *args], cwd=root, capture_output=True, text=True,
                            encoding="utf-8")
    if result.returncode:
        raise ValueError(f"git {' '.join(args)}: {result.stderr.strip()}")
    return result.stdout


def catalogue_files(root, revision):
    if revision is None:
        return [(str(p.relative_to(root)), p.read_text(encoding="utf-8"))
                for p in sorted((root / "catalog").glob("[0-9][0-9]_*.toml"))
                + sorted((root / "catalog").glob("retired/theories.toml"))]
    if re.fullmatch(r"0{40}|0{64}", revision):
        return []
    # Resolve before constructing `REV:path`, including refs containing punctuation.
    tree = git(root, "rev-parse", "--verify", "--end-of-options", f"{revision}^{{tree}}").strip()
    paths = git(root, "ls-tree", "-r", "--name-only", "-z", tree, "--", "catalog").split("\0")
    return [(p, git(root, "show", f"{tree}:{p}"))
            for p in sorted(paths) if CATALOG_PATH.fullmatch(p)]


def snapshot(files, label):
    propositions, errors = {}, []
    for path, contents in files:
        try:
            catalogue = tomllib.loads(contents)
        except tomllib.TOMLDecodeError as exc:
            errors.append(f"{label}:{path}: invalid TOML: {exc}")
            continue
        theories = catalogue.get("theory", [])
        if not isinstance(theories, list):
            errors.append(f"{label}:{path}: theory must be a list")
            continue
        for theory in theories:
            if not isinstance(theory, dict) or not isinstance(theory.get("id"), str):
                errors.append(f"{label}:{path}: theory needs a string id")
                continue
            parent = theory["id"]
            mappings = theory.get("propositions", [])
            if not isinstance(mappings, list):
                errors.append(f"{label}:{path}:{parent}: propositions must be a list")
                continue
            for prop in mappings:
                location = f"{path}:{parent}"
                if not isinstance(prop, dict) or not isinstance(prop.get("id"), str):
                    errors.append(f"{label}:{location}: proposition needs a string id")
                    continue
                pid = prop["id"]
                if not re.fullmatch(re.escape(parent) + r"\.[1-9][0-9]*", pid):
                    errors.append(f"{label}:{location}: invalid proposition id {pid!r}")
                    continue
                retired = prop.get("retired") is True
                if retired:
                    if (set(prop) != {"id", "retired", "note"}
                            or not isinstance(prop.get("note"), str) or not prop["note"].strip()):
                        errors.append(f"{label}:{location}:{pid}: tombstone needs only id, retired=true and a nonempty note")
                        continue
                elif (not isinstance(prop.get("lean"), str) or not prop["lean"].strip()
                      or any(key in prop and (not isinstance(prop[key], str) or not prop[key].strip())
                             for key in ("source", "file"))):
                    errors.append(f"{label}:{location}:{pid}: active proposition needs a Lean declaration and, if present, nonempty source and file strings")
                    continue
                if pid in propositions:
                    errors.append(f"{label}:{location}: duplicate proposition id {pid}")
                    continue
                propositions[pid] = Proposition(parent, prop.get("lean"), prop.get("source"),
                                                 prop.get("file"), prop.get("kind", "theorem"), retired, location)
    return propositions, errors


def compare(base, current):
    errors = []
    previous_ids = {prop.identity: pid for pid, prop in base.items() if not prop.retired}
    for pid, old in sorted(base.items()):
        new = current.get(pid)
        if new is None:
            errors.append(f"{old.location}:{pid}: ID deleted; retain {{id=\"{pid}\", retired=true, note=\"reason\"}} in its parent theory")
        elif old.parent != new.parent:
            errors.append(f"{new.location}:{pid}: parent changed from {old.parent}; IDs cannot be reassigned")
        elif old.retired and not new.retired:
            errors.append(f"{new.location}:{pid}: retired ID reused; assign a fresh ID")
        elif not old.retired and not new.retired and old.kind != new.kind:
            errors.append(f"{new.location}:{pid}: declaration kind changed; retire the old ID and assign a fresh ID")
        elif not old.retired and not new.retired and old.file != new.file:
            errors.append(f"{new.location}:{pid}: source file changed from {old.file!r} to {new.file!r}; adding, removing or changing file changes permanent identity; retire the old ID and assign a fresh ID")
        elif not old.retired and not new.retired and old.identity != new.identity:
            errors.append(f"{new.location}:{pid}: declaration/source reassigned from {old.lean!r} ({old.source or 'local'}) to {new.lean!r} ({new.source or 'local'}); retire the old ID and assign a fresh ID")
    for pid, prop in sorted(current.items()):
        previous = previous_ids.get(prop.identity) if not prop.retired else None
        if previous is not None and previous != pid:
            errors.append(f"{prop.location}:{pid}: mapping previously identified as {previous}; retain its original ID instead of renumbering")
    return errors


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--base", default="HEAD", help="base revision (default: HEAD)")
    parser.add_argument("--head", help="current revision (default: working tree)")
    args = parser.parse_args()
    try:
        base, errors = snapshot(catalogue_files(ROOT, args.base), args.base)
        current, current_errors = snapshot(catalogue_files(ROOT, args.head), args.head or "working tree")
    except (ValueError, OSError) as exc:
        print(f"proposition history: {exc}", file=sys.stderr)
        print("Fetch the base revision before checking (CI uses fetch-depth: 0).", file=sys.stderr)
        return 1
    errors += current_errors
    if not errors:
        errors += compare(base, current)
    if errors:
        print("proposition history: FAILED", file=sys.stderr)
        for error in errors:
            print(f"  {error}", file=sys.stderr)
        return 1
    print(f"proposition history: ok ({len(base)} base IDs, {len(current)} current IDs; historical unmapped theories reserve no IDs)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
