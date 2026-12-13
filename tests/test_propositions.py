import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import sys
from pathlib import Path as _Path
sys.path.insert(0, str(_Path(__file__).resolve().parents[1] / 'scripts'))

import check_catalog
import export_sky
import graph


class PropositionSources(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.sources = {"testlib": [self.root]}
        self.directory = self.root / "Group"
        self.directory.mkdir()
        self.lean_file = self.directory / "Theorems.lean"
        self.lean_file.write_text(
            "theorem law : True := trivial\n"
            "theorem Scope.law : True := trivial\n"
            "  lemma _root_.Outside.answer: True := trivial\n"
        )

    def test_module_and_directory_sources(self):
        locate = check_catalog.proposition_source_file
        self.assertEqual(locate(self.sources, None, "testlib", "Group.Theorems"), self.lean_file)
        self.assertIsNone(locate(self.sources, None, "testlib", "Group"))
        self.assertEqual(
            locate(self.sources, None, "testlib", "Group", "Group/Theorems.lean"), self.lean_file
        )
        # A library may have both Group.lean and a Group/ directory.
        (self.root / "Group.lean").touch()
        self.assertEqual(
            locate(self.sources, None, "testlib", "Group", "Group/Theorems.lean"), self.lean_file
        )
        registry = check_catalog.Registry({"registry-id": "Group"})
        registry.folder = self.root
        self.assertEqual(
            locate({}, registry, "FormalChem", "registry-id", "Group/Theorems.lean"), self.lean_file
        )

    def test_file_must_be_inside_source_directory(self):
        outsider = self.root / "GroupAnother.lean"
        outsider.touch()
        (self.directory / "Escapes.lean").symlink_to(outsider)
        for path in ("GroupAnother.lean", "Group/Escapes.lean", "Group/../GroupAnother.lean",
                     "Group//Theorems.lean", self.lean_file.as_posix(), "Group\\Theorems.lean"):
            with self.subTest(path=path):
                self.assertIsNone(
                    check_catalog.proposition_source_file(self.sources, None, "testlib", "Group", path)
                )

    def test_source_line_prefers_dotted_declaration(self):
        line = check_catalog.proposition_declaration_line
        self.assertEqual(line(self.lean_file, "Library.Scope.law"), 2)
        self.assertEqual(line(self.lean_file, "Library.Scope.law", "law"), 1)
        self.assertIsNone(line(self.lean_file, "Library.Scope.law", "Other.law"))
        self.assertEqual(line(self.lean_file, "Outside.answer"), 3)
        self.assertIsNone(line(self.lean_file, "Library.unknown"))

    def test_statement_only_definition(self):
        self.lean_file.write_text("def Claim : Prop := True\ndef Count : Nat := 1\n")
        prop = {"id": "PS-01.1", "name": "Claim", "lean": "Lib.Claim",
                "source": "testlib:Group.Theorems", "kind": "statement"}
        theory = {"id": "PS-01", "status": "imported-statement",
                  "from": [prop["source"]], "propositions": [prop]}

        def errors():
            return check_catalog.check_propositions(theory, "fixture", self.sources, None)

        self.assertEqual(errors(), [])
        theory["status"] = "imported"
        self.assertTrue(errors())
        theory["status"] = "imported-statement"
        for kind in ("theorem", "unchecked", None):
            prop["kind"] = kind
            self.assertTrue(errors())
        prop.update(kind="statement", lean="Lib.Count")
        self.assertTrue(errors())
        prop.pop("kind")
        prop["lean"] = "Lib.Claim"
        self.assertTrue(errors())

    def test_active_and_retired_schema(self):
        source = "testlib:Group"
        active = {"id": "QM-01.2", "name": "Law", "lean": "Scope.law", "source": source,
                  "file": "Group/Theorems.lean", "reviewed": "A Researcher 2024-02-29"}
        retired = {"id": "QM-01.1", "retired": True, "note": "Duplicate"}
        theory = {"id": "QM-01", "from": [source], "propositions": [active, retired]}
        check = check_catalog.check_propositions
        self.assertEqual(check(theory, "fixture", self.sources, None), [])
        active["reviewed"] = "A Researcher 2025-02-29"
        active["unexpected"] = "value"
        retired["note"] = " "
        errors = check(theory, "fixture", self.sources, None)
        self.assertTrue(any("reviewed must be" in error for error in errors))
        self.assertTrue(any("unknown proposition fields" in error for error in errors))
        self.assertTrue(any("nonempty note" in error for error in errors))

    def test_local_declaration_lookup_matches_export(self):
        for base in ("Coelestis", "CoelestisStatements"):
            module = self.root / base / "Quantum" / "Test.lean"
            module.parent.mkdir(parents=True)
            module.write_text("-- header\n  protected lemma Scope.law : True := trivial\n")
        theory = {"id": "QM-01", "status": "proved", "module": "Quantum.Test",
                  "lean": ["Namespace.Scope.law"]}
        with patch.object(check_catalog, "ROOT", self.root), patch.object(export_sky, "ROOT", self.root):
            self.assertEqual(check_catalog.check_proved("fixture", theory), [])
            self.assertEqual(export_sky.source_links(theory, {}, {})[0]["line"], 2)
            theory["lean"] = ["Namespace.Scope.missing"]
            self.assertTrue(check_catalog.check_proved("fixture", theory))
            with self.assertRaisesRegex(ValueError, "Cannot locate"):
                export_sky.source_links(theory, {}, {})

    def test_partial_mapping_for_proved_theory(self):
        local = self.root / "Coelestis" / "Quantum"
        local.mkdir(parents=True)
        (local / "Test.lean").write_text("theorem law : True := trivial\n")
        theory = {"id": "QM-01", "status": "proved", "module": "Quantum.Test",
                  "lean": ["Quantum.law", "Quantum.second"],
                  "propositions": [{"id": "QM-01.1", "name": "Law", "lean": "Quantum.law"}]}
        with patch.object(check_catalog, "ROOT", self.root):
            self.assertEqual(check_catalog.check_propositions(theory, "fixture", {}, None), [])


class PropositionDependencies(unittest.TestCase):
    def test_valid_dependencies_do_not_change_theory_graph(self):
        theories = {
            "QM-01": {"propositions": [{"id": "QM-01.1"}]},
            "QM-02": {"depends": ["QM-01"], "propositions": [
                {"id": "QM-02.1", "depends": ["QM-01.1"]},
                {"id": "QM-02.2", "depends": ["QM-02.1"]},
            ]},
        }
        self.assertEqual(graph.check_proposition_links(theories), [])
        self.assertEqual(graph.edges(theories), [("QM-02", "depends", "QM-01")])

    def test_invalid_dependencies_and_cycle(self):
        theories = {
            "QM-01": {"propositions": [
                {"id": "QM-01.1", "depends": ["QM-02.1", "QM-02.1", "QM-01.1", "QM-01.2",
                                              "QM-02.9", "QM-02", {"id": "QM-02.1"}]},
                {"id": "QM-01.2", "retired": True},
            ]},
            "QM-02": {"propositions": [
                {"id": "QM-02.1", "depends": ["QM-01.1"]},
                {"id": "QM-02.2", "depends": "QM-02.1"},
            ]},
        }
        errors = graph.check_proposition_links(theories)
        self.assertEqual(len(errors), 8)
        for message in ("duplicate proposition dependency", "links to itself", "retired proposition QM-01.2",
                        "unknown proposition QM-02.9", "invalid proposition dependency 'QM-02'",
                        "invalid proposition dependency {", "depends must be a list",
                        "proposition dependency cycle: QM-01.1 -> QM-02.1 -> QM-01.1"):
            with self.subTest(message=message):
                self.assertTrue(any(message in error for error in errors))


if __name__ == "__main__":
    unittest.main()
