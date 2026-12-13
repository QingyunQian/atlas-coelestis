#!/usr/bin/env python3
"""Capture catalogue states in first-parent Git history. Run in a full checkout."""
import io
import json
import subprocess
import tarfile
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def main():
    if git("rev-parse", "--is-shallow-repository").strip() == b"true":
        raise SystemExit("A full history is needed for catalogue snapshots.")
    revisions = git("log", "--first-parent", "--reverse", "--format=%H %cs", "--", "catalog/*.toml")
    editions = []
    for row in revisions.decode().splitlines():
        commit, date = row.split()
        statuses = {}
        with tarfile.open(fileobj=io.BytesIO(git("archive", commit, "catalog"))) as archive:
            for f in archive:
                if f.isfile() and Path(f.name).match("catalog/*.toml"):
                    data = tomllib.loads(archive.extractfile(f).read().decode())
                    statuses.update({t["id"]: t["status"] for t in data["theory"]})
        if statuses and (not editions or statuses != editions[-1]["statuses"]):
            editions.append(dict(commit=commit, date=date, statuses=statuses))
    (ROOT / "site/editions.json").write_text(json.dumps(editions, separators=(",", ":")))
    print([(e["commit"][:7], len(e["statuses"])) for e in editions])


if __name__ == "__main__":
    main()
