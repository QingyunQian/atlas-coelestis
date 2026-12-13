#!/usr/bin/env python3
"""The catalogue as a typed knowledge graph of theories.

Nodes are catalogue theories. Links are written on the theory they start from, as lists of ids:

    depends       A needs B: B must be stated (and is usually proved) before A      parent B -> child A
    generalizes   A contains B as a special case or limit, exactly                  parent A -> child B
    approximates  A is an approximation of B (truncation, model, asymptotic limit)  parent B -> child A
    equivalent    A and B are equivalent formulations; write it on one side only    no direction

The first three together form the derivation order: a parent comes before its children, so their
union must be acyclic. `from` adds source nodes (FormalChem:<id>, lean_dft:<Module>) with
`formalized_in` edges. Links are curated claims, like `who` and `year`; edges extracted from
compiled Lean proofs will be added as a separate kind, never mixed into these.
Propositions can have their own `depends` links to other active propositions. Those links
form an independent prerequisite graph and are validated by `check`.

    python3 scripts/graph.py check            errors (exit 1) and warnings
    python3 scripts/graph.py stats            counts, hubs, unlinked theories
    python3 scripts/graph.py up QM-07         everything QM-07 derives from
    python3 scripts/graph.py down QM-06       everything derived from QM-06
    python3 scripts/graph.py path QM-02 MF-02 one derivation path, if any
    python3 scripts/graph.py ready            todo theories whose prerequisites are all formalized
    python3 scripts/graph.py export OUT       node-link JSON for graph tools
"""
import json
import re
import sys
import tomllib
from collections import Counter, deque
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
# relation -> True if the edge points from child to parent (A rel B means B comes first)
LINKS = {"depends": True, "generalizes": False, "approximates": True, "equivalent": None}
DONE = {"proved", "imported"}          # counts as formalized for `ready`
PARTIAL = {"imported-partial", "imported-statement", "stated"}


def load(catalog=ROOT / "catalog"):
    """id -> theory (with `dir` added), in catalogue order."""
    theories = {}
    for f in sorted(catalog.glob("[0-9][0-9]_*.toml")):
        cat = tomllib.loads(f.read_text())
        for t in cat.get("theory", []):
            theories[t["id"]] = {**t, "dir": cat["direction"]}
    return theories


def edges(theories):
    """(source, relation, target) as written in the catalogue."""
    return [(a, rel, b) for a, t in theories.items() for rel in LINKS for b in t.get(rel, [])]


def derivation(theories):
    """parent -> {child: relation}, over the three directed relations."""
    kids = {i: {} for i in theories}
    for a, rel, b in edges(theories):
        if LINKS[rel] is None or b not in theories:
            continue
        parent, child = (b, a) if LINKS[rel] else (a, b)
        kids[parent][child] = rel
    return kids


def find_cycle(kids):
    color, stack = {}, []

    def visit(u):
        color[u] = 1
        stack.append(u)
        for v in kids[u]:
            if color.get(v) == 1:
                return stack[stack.index(v):] + [v]
            if v not in color and (c := visit(v)):
                return c
        color[u] = 2
        stack.pop()
        return None

    for u in kids:
        if u not in color and (c := visit(u)):
            return c
    return None


def check_links(theories):
    """Errors that make the graph wrong, and warnings that make it redundant."""
    errors, warnings, seen = [], [], {}
    for a, rel, b in edges(theories):
        where = f"{a} {rel} {b}"
        if b not in theories:
            errors.append(f"{where}: unknown theory {b}")
        elif a == b:
            errors.append(f"{where}: links to itself")
        pair = frozenset((a, b))
        if pair in seen:
            errors.append(f"{where}: {a} and {b} are already linked ({seen[pair]})")
        seen[pair] = where
    kids = derivation(theories)
    if cycle := find_cycle(kids):
        errors.append("derivation cycle: " + " -> ".join(cycle))
    else:  # a depends edge implied by a longer depends chain adds nothing
        for a, rel, b in edges(theories):
            if rel == "depends" and b in theories and a in reach(kids, b, skip=a, only="depends"):
                warnings.append(f"{a} depends {b}: already implied through another prerequisite")
    return errors, warnings


def is_proposition_id(pid, parent=None):
    """A permanent proposition id has its theory id followed by a positive integer."""
    return (isinstance(pid, str) and re.fullmatch(r"[^.\s]+\.[1-9][0-9]*", pid) is not None
            and (parent is None or pid.rpartition(".")[0] == parent))


def check_proposition_links(theories):
    """Check the spelling, targets, and acyclicity of explicit proposition dependencies."""
    active, retired = {}, set()
    for parent, theory in theories.items():
        propositions = theory.get("propositions", [])
        if not isinstance(propositions, list):
            continue  # detected by the catalogue schema checker
        for prop in propositions:
            if not isinstance(prop, dict) or not is_proposition_id(prop.get("id"), parent):
                continue
            if prop.get("retired") is True:
                retired.add(prop["id"])
            else:
                active[prop["id"]] = prop

    errors = []
    prerequisites = {pid: {} for pid in active}
    for pid, prop in active.items():
        depends = prop.get("depends", [])
        if not isinstance(depends, list):
            errors.append(f"{pid}: depends must be a list of proposition IDs")
            continue
        seen = set()
        for target in depends:
            if not is_proposition_id(target):
                errors.append(f"{pid}: invalid proposition dependency {target!r}")
                continue
            where = f"{pid} depends {target}"
            if target in seen:
                errors.append(f"{where}: duplicate proposition dependency")
            elif target == pid:
                errors.append(f"{where}: links to itself")
            elif target in retired:
                errors.append(f"{where}: retired proposition {target}")
            elif target not in active:
                errors.append(f"{where}: unknown proposition {target}")
            else:
                prerequisites[pid][target] = "depends"
            seen.add(target)
    if cycle := find_cycle(prerequisites):
        errors.append("proposition dependency cycle: " + " -> ".join(cycle))
    return errors


def reach(kids, start, skip=None, only=None):
    """Nodes reachable from start along kids, ignoring the direct edge start->skip."""
    seen, todo = set(), deque([start])
    while todo:
        u = todo.popleft()
        for v, rel in kids[u].items():
            if (u == start and v == skip) or (only and rel != only) or v in seen:
                continue
            seen.add(v)
            todo.append(v)
    return seen


def parents(kids):
    up = {i: {} for i in kids}
    for p, cs in kids.items():
        for c, rel in cs.items():
            up[c][p] = rel
    return up


def walk(graph, start):
    """Breadth-first closure with depth, for printing."""
    depth, todo = {start: 0}, deque([start])
    while todo:
        u = todo.popleft()
        for v in graph[u]:
            if v not in depth:
                depth[v] = depth[u] + 1
                todo.append(v)
    del depth[start]
    return depth


def path(kids, a, b):
    prev, todo = {a: None}, deque([a])
    while todo:
        u = todo.popleft()
        if u == b:
            out = []
            while u is not None:
                out.append(u)
                u = prev[u]
            return out[::-1]
        for v in kids[u]:
            if v not in prev:
                prev[v] = u
                todo.append(v)
    return None


def export(theories, out):
    nodes = [{"id": i, "kind": "theory", "name": t["name"], "dir": t["dir"], "status": t["status"]}
             for i, t in theories.items()]
    links = [{"source": a, "target": b, "rel": rel} for a, rel, b in edges(theories)]
    sources = sorted({s for t in theories.values() for s in t.get("from", [])})
    nodes += [{"id": s, "kind": "source", "repo": s.partition(":")[0]} for s in sources]
    links += [{"source": i, "target": s, "rel": "formalized_in"}
              for i, t in theories.items() for s in t.get("from", [])]
    data = {"directed": True, "multigraph": False,
            "relations": {**{k: ("child->parent" if v else "parent->child" if v is False else "undirected")
                             for k, v in LINKS.items()}, "formalized_in": "theory->source"},
            "nodes": nodes, "links": links}
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(data, ensure_ascii=False, separators=(",", ":")))
    return len(nodes), len(links)


def label(theories, i):
    t = theories[i]
    return f"{i:7} [{t['status']}] {t['name']}"


def main(argv):
    cmd, args = (argv[0] if argv else "stats"), argv[1:]
    theories = load()
    kids = derivation(theories)
    if unknown := [a for a in args if cmd in ("up", "down", "path") and a not in theories]:
        print(f"unknown theory: {', '.join(unknown)}", file=sys.stderr)
        return 2
    if cmd == "check":
        errors, warnings = check_links(theories)
        errors += check_proposition_links(theories)
        for w in warnings:
            print(f"warning {w}")
        for e in errors:
            print(f"ERROR {e}", file=sys.stderr)
        print(f"graph: {len(edges(theories))} links, {len(errors)} errors, {len(warnings)} warnings")
        return 1 if errors else 0
    if cmd == "stats":
        es = edges(theories)
        linked = {x for a, _, b in es for x in (a, b)}
        cross = sum(theories[a]["dir"] != theories[b]["dir"] for a, _, b in es if b in theories)
        print(f"{len(theories)} theories, {len(es)} links ({cross} across directions)")
        for rel, n in Counter(r for _, r, _ in es).most_common():
            print(f"  {rel:13} {n}")
        down = Counter({i: len(walk(kids, i)) for i in theories})
        print("most derived from:", ", ".join(f"{i} ({n})" for i, n in down.most_common(8)))
        lonely = [i for i in theories if i not in linked]
        print(f"unlinked: {len(lonely)}")
        for d, n in sorted(Counter(theories[i]["dir"] for i in lonely).items()):
            print(f"  direction {d:2}: {n}")
        return 0
    if cmd in ("up", "down") and args:
        graph = parents(kids) if cmd == "up" else kids
        for i, d in sorted(walk(graph, args[0]).items(), key=lambda x: (x[1], x[0])):
            print(f"{'  ' * d}{label(theories, i)}")
        return 0
    if cmd == "path" and len(args) == 2:
        p = path(kids, *args) or path(kids, *args[::-1])
        if not p:
            print("no derivation path")
            return 1
        for a, b in zip(p, p[1:]):
            print(f"{label(theories, a)}\n   -> {kids[a][b]}")
        print(label(theories, p[-1]))
        return 0
    if cmd == "ready":
        up = parents(kids)
        for i, t in theories.items():
            pre = [p for p, rel in up[i].items() if rel == "depends"]
            if t["status"] == "todo" and pre and all(theories[p]["status"] in DONE for p in pre):
                print(f"{label(theories, i)}   <- {', '.join(pre)}")
        return 0
    if cmd == "export":
        if not args:
            print("usage: graph.py export OUT")
            return 2
        out = Path(args[0])
        n, m = export(theories, out)
        print(f"graph: {n} nodes, {m} links -> {out.relative_to(ROOT) if out.is_relative_to(ROOT) else out}")
        return 0
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
