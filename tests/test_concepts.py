"""Exercise the concept exporter with disposable catalogue and concept inputs."""
import json
from pathlib import Path
import tempfile
import unittest

import sys
from pathlib import Path as _Path
sys.path.insert(0, str(_Path(__file__).resolve().parents[1] / 'scripts'))

from export_concepts import load_concepts, write_concepts


CATALOG = """\
direction = 1
[[theory]]
id = "QM-02"
propositions = [{id = "QM-02.1"}, {id = "QM-02.2", retired = true}]
[[theory]]
id = "QM-01"
"""

CONCEPT = """\
[[concept]]
id = "rayleigh-quotient"
en = "Rayleigh quotient"
zh = "瑞利商"
definition = {en = "Expectation in a normalized state.", zh = "归一化态下的期望值。"}
theories = ["QM-02"]
propositions = ["QM-02.1"]
"""


class ConceptsTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        (self.root / "catalog").mkdir()
        (self.root / "catalog/01_QuantumFoundations.toml").write_text(CATALOG, encoding="utf-8")
        (self.root / "concepts").mkdir()
        self.source = self.root / "concepts/first.toml"

    def write(self, text=CONCEPT):
        self.source.write_text(text, encoding="utf-8")

    def test_references_are_explicit(self):
        self.write()
        record, = load_concepts(self.root)
        self.assertEqual(record["theories"], ["QM-02"])
        self.assertEqual(record["propositions"], ["QM-02.1"])
        self.assertEqual(record["definition"]["zh"], "归一化态下的期望值。")

    def test_ids_are_sorted_across_files(self):
        self.write()
        (self.root / "concepts/second.toml").write_text(
            CONCEPT.replace("rayleigh-quotient", "ground-state-energy"), encoding="utf-8"
        )
        self.assertEqual(
            [record["id"] for record in load_concepts(self.root)],
            ["ground-state-energy", "rayleigh-quotient"],
        )

    def test_rejects_invalid_records(self):
        edits = (
            ("QM-02.1", "QM-02.2", "unknown or retired IDs in propositions"),
            ("QM-02.1", "QM-01.1", "unknown or retired IDs in propositions"),
            ('theories = ["QM-02"]', 'theories = ["QM-03"]', "unknown or retired IDs in theories"),
            ('["QM-02"]', '["QM-02", "QM-02"]', "duplicate IDs in theories"),
            ('["QM-02.1"]', '[1]', "propositions must be an array of IDs"),
            ('"归一化态下的期望值。"', '""', "definition must contain nonempty en and zh text"),
            ("rayleigh-quotient", "QM-02", "invalid concept ID"),
            ("[[concept]]", "[concept]", "expected an array of concept tables"),
        )
        for original, replacement, error in edits:
            with self.subTest(replacement=replacement):
                self.write(CONCEPT.replace(original, replacement))
                with self.assertRaisesRegex(ValueError, error):
                    load_concepts(self.root)

    def test_review_is_optional_and_must_be_text(self):
        self.write(CONCEPT + 'reviewed = "Reviewer 2026-12-12"\n')
        self.assertEqual(load_concepts(self.root)[0]["reviewed"], "Reviewer 2026-12-12")
        self.write(CONCEPT + "reviewed = false\n")
        with self.assertRaisesRegex(ValueError, "reviewed must be nonempty text"):
            load_concepts(self.root)

    def test_rejects_duplicate_concept_ids(self):
        self.write()
        (self.root / "concepts/second.toml").write_text(CONCEPT, encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "duplicate concept ID"):
            load_concepts(self.root)

    def test_export_is_a_deterministic_utf8_array(self):
        first = self.root / "first.json"
        second = self.root / "second.json"
        records = write_concepts(first)
        write_concepts(second)
        self.assertEqual(first.read_bytes(), second.read_bytes())
        raw = first.read_text(encoding="utf-8")
        self.assertEqual(json.loads(raw), records)
        self.assertIn("倒易晶格", raw)


if __name__ == "__main__":
    unittest.main()
