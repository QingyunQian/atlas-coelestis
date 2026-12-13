"""Validate AI pre-review notes against the catalogue and the local Lean sources.

Run with Python 3.11. Optional --html produces a self-contained reading copy.
No record in this collection can sign off a scientific statement.
"""
import argparse
from collections import Counter
from html import escape
import json
from pathlib import Path

import check_catalog as catalog

ROOT = catalog.ROOT
FOLDER = ROOT / "docs/proposition-review"
BATCHES = ((1, 20), (21, 40), (41, 55))
LABELS = {"result": "理论结果（含特例）", "conditional": "条件性推论",
          "supporting": "辅助结果或实例", "uncertain": "需辨析", "statement": "仅陈述"}
FIELDS = {"id", "lean", "assumptions", "conclusion", "gap", "role", "evidence"}
# Title ratings judge each proposition's own name against its Lean declaration.
TITLES = {"accurate": "标题准确", "broad": "标题偏宽", "narrow": "标题偏窄", "wrong": "标题不符"}


def expected_records():
    sources = catalog.imported_libraries()
    registry = catalog.Registry(catalog.formalchem_registry())
    registry.folder = ROOT / "vendor/FormalChem"
    for _, group in catalog.load():
        for theory in group["theory"]:
            locations = set()
            for prop in theory.get("propositions", []):
                if prop.get("retired"):
                    continue
                anchor = None
                if "source" in prop:
                    repo, entry = prop["source"].split(":", 1)
                    entry, _, anchor = entry.partition("#")
                    path = catalog.proposition_source_file(sources, registry, repo, entry, prop.get("file"))
                else:
                    tree = "CoelestisStatements" if theory["status"] == "stated" else "Coelestis"
                    path = ROOT / tree / (theory["module"].replace(".", "/") + ".lean")
                kind = prop.get("kind", "theorem")
                line = path and catalog.proposition_declaration_line(path, prop["lean"], anchor, kind=kind)
                if not line:
                    raise ValueError(f"{prop['id']} has no matching Lean declaration")
                locations.add((path, line))
                yield prop["id"], (group["direction"], theory, prop, f"{path.relative_to(ROOT)}#L{line}")
            # A directory mapping and a module anchor can point to the same declaration.
            for src in theory.get("from", []):
                module, _, anchor = src.partition("#")
                if not anchor:
                    continue
                repo, entry = module.split(":", 1)
                path = catalog.proposition_source_file(sources, registry, repo, entry)
                line = path and catalog.declaration_line(path, anchor)
                if not line or (path, line) not in locations:
                    raise ValueError(f"{theory['id']}: unregistered declaration {src}")


def validate(row, expected, start, end):
    if not isinstance(row, dict) or row.keys() != FIELDS or not all(
            isinstance(v, str) and v.strip() for v in row.values()):
        raise ValueError(f"Malformed pre-review record: {row!r}")
    pid = row["id"]
    if pid not in expected:
        raise ValueError(f"{pid}: unknown or inactive ID")
    direction, _, prop, evidence = expected[pid]
    if not start <= direction <= end:
        raise ValueError(f"{pid}: wrong batch")
    if row["lean"] != prop["lean"] or row["evidence"] != evidence:
        raise ValueError(f"{pid}: check {prop['lean']} at {evidence}")
    if row["role"] not in LABELS:
        raise ValueError(f"{pid}: unknown role")
    if (row["role"] == "statement") != (prop.get("kind") == "statement"):
        raise ValueError(f"{pid}: Prop definition and theorem cannot be interchanged")


def load_notes(folder, expected):
    notes = {}
    for start, end in BATCHES:
        path = folder / f"directions-{start:02}-{end:02}.json"
        rows = json.loads(path.read_text(encoding="utf-8"))
        for row in rows:
            validate(row, expected, start, end)
            if row["id"] in notes:
                raise ValueError(f"Duplicate note for {row['id']}")
            notes[row["id"]] = row
    missing = expected.keys() - notes.keys()
    if missing:
        raise ValueError(f"Missing {len(missing)} notes: {sorted(missing)[:10]}")
    return notes


def load_titles(folder, expected):
    titles = {}
    for row in json.loads((folder / "titles.json").read_text(encoding="utf-8")):
        pid, rating = row.get("id"), row.get("title")
        if pid not in expected or pid in titles or rating not in TITLES:
            raise ValueError(f"Malformed title rating: {row!r}")
        keys = {"id", "title"} if rating == "accurate" else {"id", "title", "name", "suggested_name", "reason"}
        if row.keys() != keys or not all(isinstance(v, str) and v.strip() for v in row.values()):
            raise ValueError(f"Malformed title rating: {row!r}")
        # A rating keeps the name it judged; once the catalogue adopts the suggestion it is resolved.
        if rating != "accurate" and expected[pid][2]["name"] not in (row["name"], row["suggested_name"]):
            raise ValueError(f"{pid}: title rating refers to an older name")
        titles[pid] = row
    missing = expected.keys() - titles.keys()
    if missing:
        raise ValueError(f"Missing {len(missing)} title ratings: {sorted(missing)[:10]}")
    return titles


def reading_copy(notes, titles, expected):
    counts = Counter(r["role"] for r in notes.values())
    parts = ['''<!doctype html><html lang="zh-CN"><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>命题预审 · Atlas Coelestis</title>
<style>
body{margin:auto;max-width:55rem;padding:2rem 5%;background:#faf7ee;color:#262721;
font:17px/1.72 Georgia,"Songti SC",serif}h1{line-height:1.3;margin:.5rem 0}
header,small{color:#66492b}article{border-top:1px solid #cfc2a6;padding:1rem 0;overflow-wrap:anywhere}
h2{font-size:1.2rem;margin:.2rem 0}p{margin:.35rem 0}code{font-size:.85em}
input,select{font:inherit;padding:.35rem;max-width:100%;background:white;color:#24251e}
nav{position:sticky;top:0;background:#faf7ee;padding:.6rem 0}
b{color:#753d2d}small{display:block}@media print{nav{display:none}article{break-inside:avoid}}
</style><header>ATLAS COELESTIS　·　PHYSICAL SCIENCES</header>
<h1>命题科学预审</h1>
<p>AI 对照目录与 Lean 源码的工作底稿。未逐篇核对原始文献，按作用分组，并对照 Lean 声明评定每条标题，不代替人工审核。下方路径相对于项目根目录。</p>
<nav><input id="query" type="search" placeholder="编号、定理名、假设…" aria-label="搜索">
<select id="type" aria-label="命题作用"><option value="">全部分类</option>''']
    for key, label in LABELS.items():
        parts.append(f'<option value="{key}">{label} ({counts[key]})</option>')
    parts.append('</select>　<output id="total"></output></nav>')
    for pid, (direction, theory, prop, _) in expected.items():
        row = notes[pid]
        kind = row["role"]
        parts.append(f'<article id="{escape(pid)}" data-kind="{kind}"><small>{direction:02} · '
                     f'{escape(theory["name"])}　/　{LABELS[kind]}</small>'
                     f'<h2>{escape(pid)}　{escape(prop["name"])}</h2>')
        for field, label in (("assumptions", "条件"), ("conclusion", "结论"), ("gap", "边界")):
            parts.append(f'<p><b>{label}　</b>{escape(row[field])}</p>')
        title = titles[pid]
        if title["title"] != "accurate":
            adopted = title["suggested_name"] == prop["name"]
            parts.append(f'<p><b>{TITLES[title["title"]]}　</b>{escape(title["reason"])}'
                         + (f'原标题：{escape(title["name"])}</p>' if adopted
                            else f'建议：{escape(title["suggested_name"])}</p>'))
        parts.append(f'<code>{escape(row["lean"])}</code><small>{escape(row["evidence"])}</small></article>')
    parts.append('''<script>
const query=document.querySelector('#query'), filter=document.querySelector('#type');
const rows=Array.from(document.querySelectorAll('article'),el=>[el,el.textContent.toLowerCase()]);
function update(){
  let n=0;
  const s=query.value.toLowerCase().trim();
  for(const [el,text] of rows){
    el.hidden=!!((filter.value && el.dataset.kind!==filter.value)||!text.includes(s));
    if(!el.hidden)n++;
  }
  document.querySelector('#total').textContent=n+' / '+rows.length;
}
query.oninput=filter.onchange=update;update();
</script></html>''')
    return "\n".join(parts)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--html", type=Path, help="write a searchable, offline copy")
    args = parser.parse_args()
    expected = dict(expected_records())
    notes = load_notes(FOLDER, expected)
    titles = load_titles(FOLDER, expected)
    print(len(notes), "pre-review notes:", dict(Counter(r["role"] for r in notes.values())))
    print(len(titles), "title ratings:", dict(Counter(r["title"] for r in titles.values())))
    if args.html:
        args.html.parent.mkdir(parents=True, exist_ok=True)
        args.html.write_text(reading_copy(notes, titles, expected), encoding="utf-8")
