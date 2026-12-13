"""Re-elaborate selected proofs with trace_state in a temporary Lean file.

The lesson index in anatomia.js fixes the entry IDs and the number of annotated
top-level tactics. Imported declarations are replayed as anonymous examples
under their original namespace, using the modules built for this checkout.
"""
import json
import re
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LOCAL = Path("Coelestis/QuantumFoundations/Variational.lean")


def add_proof(lines, start, name, output, markers, *, local=False):
    """Only the selected proofs' two-space tactic layout is supported."""
    steps = []
    pattern = rf"^(?:private )?theorem {re.escape(name)}\b"
    if not re.match(pattern, lines[start]):
        raise ValueError(f"Check source anchor for {name}")
    body = False
    for number in range(start, len(lines)):
        line = lines[number]
        if number == start and not local:
            line = re.sub(pattern, "example", line)
        elif number > start and line and not line[0].isspace():
            break
        if body and re.match(r"  (?!--)\S", line):
            output.append("  trace_state")
            step = {"line": number + 1, "tactic": line.strip()}
            markers[len(output)] = step
            steps.append(step)
        elif body and steps and line.strip():
            steps[-1]["tactic"] += "\n" + line[2:]
        output.append(line)
        if line.rstrip().endswith(":= by"):
            body = True
    if not steps:
        raise ValueError(f"No top-level tactics found in {name}")
    return steps


def main():
    raw = (ROOT / "site/js/concordance.js").read_text().split("const concordance = ", 1)[1]
    index = json.loads(raw.strip().removesuffix(";"))
    js = (ROOT / "site/js/anatomia.js").read_text()
    lessons = json.loads(js.split("const notes = ", 1)[1].split(";\n", 1)[0])
    local = (ROOT / LOCAL).read_text().splitlines()
    output = [line for line in local if line.startswith("import ")]
    for key in lessons:
        if key in index:
            output.append("import " + index[key]["path"][:-5].replace("/", "."))
    entries, markers = {}, {}
    for key, notes in lessons.items():
        if key == "QM-02":
            lines, source, lib = local, LOCAL, "Coelestis"
            starts = {m[1]: i for i, line in enumerate(lines)
                      if (m := re.match(r"(?:private )?theorem (\w+)", line))}
        else:
            item = index[key]
            lib = item["lib"]
            source = Path("vendor") / lib / item["path"]
            lines = (ROOT / source).read_text().splitlines()
            starts = {item["name"]: item["line"] - 1}
        # These short lessons have a single namespace and no nested sections.
        prelude = lines[:min(starts.values())]
        namespace, = [line.split()[1] for line in prelude if line.startswith("namespace ")]
        output.append("namespace " + namespace)
        output.extend(line for line in prelude if line.startswith(("open ", "variable ")))
        proofs = {name: add_proof(lines, start, name, output, markers, local=source == LOCAL)
                  for name, start in starts.items()}
        if {n: len(v) for n, v in proofs.items()} != {n: len(v) for n, v in notes.items()}:
            raise ValueError(f"Review tactic boundaries and bilingual notes for {key}")
        entries[key] = dict(source=str(source), lib=lib, proofs=proofs)
        output.append("end " + namespace)
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "Trace.lean"
        path.write_text("\n".join(output) + "\n")
        result = subprocess.run(["lake", "env", "lean", "--json", str(path)],
                                cwd=ROOT, text=True, stdout=subprocess.PIPE)
    for line in result.stdout.splitlines():
        msg = json.loads(line)
        if msg["kind"] == "trace":
            markers.pop(msg["pos"]["line"])["before"] = msg["data"]
        elif msg["severity"] == "error" or "sorry" in msg["data"]:
            raise SystemExit(msg)
    if result.returncode or markers:
        raise SystemExit(f"Lean exited {result.returncode}, missing {len(markers)} states")
    data = dict(version=(ROOT / "lean-toolchain").read_text().strip(), entries=entries)
    (ROOT / "site/anatomia.json").write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n")


if __name__ == "__main__":
    main()
