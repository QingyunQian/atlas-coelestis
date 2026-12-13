"""Assemble a local, review-only snapshot. Never contact a repository or a deposit service."""
import argparse
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
import tarfile
import zipfile

ROOT = Path(__file__).resolve().parents[1]
CORE = [
    "LICENSE", "ROADMAP.md", "lean-toolchain", "lakefile.toml", "lake-manifest.json",
    "Coelestis*.lean", "Coelestis/*.lean", "CoelestisTest/*.lean",
    "CoelestisStatements/*.lean", "catalog/*.toml", "catalog/refs/*.bib",
    "catalog/explain/*.md", "concepts/*.toml", "census/libraries.toml", "docs/imports.md",
    "vendor/*/LICENSE", "vendor/*/PORTING.md", "vendor/*/NOTICE",
    "vendor/FormalChem/vendor/openai-math-persistence/ATTRIBUTION.md",
    "vendor/biocore-lean/NOTICE.md",
    "vendor/crystallographic-restriction/LICENSES/PalomarSubmission-MIT.txt",
    "vendor/openmaterials-ai/THIRD_PARTY_NOTICES",
]
WEB_FILES = {
    "index.html", "source.html", "nocturne.html", "sky.json", "explain.json", "concepts.json",
    "js/atomic-storage.js", "js/layout.js", "js/spatial.js", "js/manuscript.js", "js/reading-notes.js", "css/reading-notes.css",
    "editions.json", "collections.json", "anatomia.json", "formalchem.gz", "interior.gz",
    "assets/moon.webp", "assets/nebula.webp", "assets/galactic-dust.webp", "assets/notebook-calf.webp", "assets/notebook-leaf.webp",
    "assets/observatory.webp", "assets/bibliotheca-hall.webp", "assets/scholars.webp",
    "fonts/pinyon.woff2", "fonts/pinyon-LICENSE.txt", "fonts/ma-shan-zheng.woff2",
    "fonts/ma-shan-zheng-LICENSE.txt",
}
WEB_MODULES = """
guide annals-scene stacks-scene desk-scene almanac anatomia artistry atlas bibliotheca branches celestial codex concordance cosmos
design editions excerpts experimentum folio foundations instruments ivy lexicon library lineage
metamorphosis modes nocturne notation plates provenance reader research scholars selection sky
skyflow study surfaces voyage
"""
WEB_FILES.update(f"{ext}/{stem}.{ext}" for stem in WEB_MODULES.split() for ext in ("js", "css"))


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def attachments(site):
    if site:
        if site.is_symlink() or not site.is_dir() or not (site / ".nojekyll").is_file():
            raise SystemExit("Use a fresh site directory produced by scripts/build_pages.sh.")
        paths = {}
        for path in site.rglob("*"):
            name = path.relative_to(site).as_posix()
            if path.is_symlink():
                raise SystemExit(f"Refusing symlink: {name}")
            if name == ".nojekyll" or (name in {"fonts", "assets", "js", "css"} and path.is_dir()):
                continue
            if name not in WEB_FILES or not path.is_file():
                raise SystemExit(f"Review unexpected build entry: {name}")
            paths[name] = path
        for name in ("index.html", "sky.json", "fonts/pinyon-LICENSE.txt", "fonts/ma-shan-zheng-LICENSE.txt"):
            if name not in paths:
                raise SystemExit(f"Missing site file: {name}")
        for name, path in sorted(paths.items()):
            yield "attachments/site/" + name, path.read_bytes()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="New local review directory")
    parser.add_argument("--site", type=Path, help="Explicit static build directory")
    args = parser.parse_args()
    commit = git("rev-parse", "--verify", "HEAD").decode().strip()
    content = git("archive", "--format=tar", commit, "--", *CORE)
    files = {}
    with tarfile.open(fileobj=io.BytesIO(content)) as archive:
        for item in archive:
            if item.isdir():
                continue
            if not item.isfile() or not re.fullmatch(r"[\w./-]+", item.name) or any(
                    part.startswith(".") for part in Path(item.name).parts):
                raise SystemExit(f"Review unexpected source entry: {item.name}")
            files["source/" + item.name] = archive.extractfile(item).read()
    files.update(attachments(args.site))
    review = {
        "state": "LOCAL WORK IN PROGRESS / 研究中",
        "source_commit": commit,
        "scope": ("Selected sources only, not a standalone build or verification package. "
                  "Upstream libraries, verification scripts, docs/formalchem-blobs.json and "
                  "vendor/FormalChem/formalization.yaml are omitted. No build or proof claim."),
        "attachments": ({
            "site": {
                "origin": "Caller-supplied local build directory; may include uncommitted changes.",
                "source_commit": None,
                "correspondence_to_source": "unverified",
            },
        } if args.site else {}),
        "deposit_review": dict.fromkeys(("title", "description", "creators", "resource_type",
                                         "publication_date", "version", "rights", "access", "related_identifiers")),
        "files": [{"path": name, "bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}
                  for name, data in sorted(files.items())],
    }
    manifest = (json.dumps(review, indent=2, ensure_ascii=False) + "\n").encode()
    args.output.mkdir(parents=True, exist_ok=False)
    name = f"atlas-draft-{commit[:12]}.zip"
    package = args.output / name
    with zipfile.ZipFile(package, "x") as out:
        for path, data in sorted(files.items()):
            out.writestr(zipfile.ZipInfo(path), data, compress_type=zipfile.ZIP_DEFLATED)
        out.writestr(zipfile.ZipInfo("REVIEW.json"), manifest, compress_type=zipfile.ZIP_DEFLATED)
    (args.output / "REVIEW.json").write_bytes(manifest)
    digest = hashlib.sha256(package.read_bytes()).hexdigest()
    (args.output / "SHA256SUMS").write_text(f"{digest}  {name}\n")
    print(f"Local draft only: {package} ({len(files)} payload files). Review rights and metadata.")
    if args.site:
        print(f"Selected sources are from {commit}. The attached site's source revision is unverified.")


if __name__ == "__main__":
    main()
