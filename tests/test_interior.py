"""Check the checked-in proof snapshot without building Lean."""
import gzip
import json
import unittest
from unittest.mock import patch

import sys
from pathlib import Path as _Path
sys.path.insert(0, str(_Path(__file__).resolve().parents[1] / 'scripts'))

import export_interior as export


class InteriorSnapshotTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with gzip.open(export.ROOT / "site/interior.gz", "rt", encoding="utf-8") as source:
            cls.snapshot = json.load(source)

    def test_active_theorems_have_exact_roots(self):
        expected = {
            prop["id"]: prop["lean"]
            for _, direction in export.catalog.load()
            for theory in direction["theory"]
            if theory["status"] == "proved" or theory["status"].startswith("imported")
            for prop in theory.get("propositions", [])
            if not prop.get("retired") and prop.get("kind") != "statement"
        }
        actual = self.snapshot["propositionRoots"]
        if actual != expected:
            missing = sorted(expected.keys() - actual.keys())
            extra = sorted(actual.keys() - expected.keys())
            changed = sorted(pid for pid in actual.keys() & expected.keys() if actual[pid] != expected[pid])
            self.fail(
                "site/interior.gz is stale. Run python3 scripts/export_interior.py after building the Lean modules.\n"
                f"Missing roots ({len(missing)}) {', '.join(missing)}\n"
                f"Extra roots ({len(extra)}) {', '.join(extra)}\n"
                f"Changed targets ({len(changed)}) {', '.join(changed)}"
            )
        for pid, module, name in export.proposition_entries():
            with self.subTest(proposition=pid):
                node = self.snapshot["nodes"][name]
                self.assertEqual((node["kind"], node["module"]), ("theorem", module))

    def test_theory_roots_begin_with_existing_selections(self):
        roots = self.snapshot["roots"]
        nodes = self.snapshot["nodes"]
        expected = {}
        for pid, module, spelling in export.theory_entries():
            matches = [name for name in roots[pid] if nodes[name]["module"] == module
                       and (name == spelling or name.endswith("." + spelling))]
            self.assertEqual(len(matches), 1, (pid, module, spelling))
            expected.setdefault(pid, []).extend(matches)
        for pid, name in self.snapshot["propositionRoots"].items():
            expected.setdefault(pid.rsplit(".", 1)[0], []).append(name)
        self.assertEqual(roots, {pid: list(dict.fromkeys(names)) for pid, names in expected.items()})

    def test_references_point_to_exported_theorems_or_axioms(self):
        nodes = self.snapshot["nodes"]
        self.assertEqual(self.snapshot["version"], (export.ROOT / "lean-toolchain").read_text().strip())
        self.assertNotIn("sorryAx", nodes)
        for name, node in nodes.items():
            self.assertIn(node["kind"], ("theorem", "axiom"), name)
            self.assertEqual(node["deps"], sorted(set(node["deps"])), name)
            self.assertLessEqual(set(node["deps"]), nodes.keys(), name)
        rayleigh = nodes[self.snapshot["propositionRoots"]["QM-02.1"]]
        self.assertIn("ChemPaperLib.QuantumChemistry.VariationalPrinciple.rayleigh_ge_groundEnergy",
                      rayleigh["deps"])

    def test_retired_and_pending_entries_are_skipped(self):
        current = {"id": "QM-02.1", "lean": "Coelestis.QuantumFoundations.rayleigh_ritz"}
        direction = {"theory": [
            {"status": "proved", "module": "QuantumFoundations.Variational",
             "propositions": [current, {"id": "QM-02.2", "retired": True}]},
            {"status": "stated", "propositions": [{"id": "QM-01.1"}]},
        ]}
        with patch.object(export.catalog, "load", return_value=[(None, direction)]):
            self.assertEqual(list(export.proposition_entries()), [
                ("QM-02.1", "Coelestis.QuantumFoundations.Variational", current["lean"]),
            ])


if __name__ == "__main__":
    unittest.main()
