"""Regression tests for proof-graph export batching."""
import sys
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import export_interior


class InteriorExportTest(unittest.TestCase):
    def test_large_root_set_uses_one_environment_and_multiple_queries(self):
        entries = [(f"T-{i}", "Example.Module", f"Example.theorem{i}", True)
                   for i in range(129)]
        queries = []

        def run(command, **_kwargs):
            queries.append(Path(command[-1]).read_text())
            return SimpleNamespace(returncode=0, stdout="")

        with patch.object(export_interior.subprocess, "run", side_effect=run):
            export_interior.inspect(entries, {}, {})

        self.assertEqual(len(queries), 1)
        self.assertEqual(queries[0].count("import Example.Module\n"), 1)
        self.assertEqual(queries[0].count("#eval emitGraph #["), 2)
        self.assertIn('"Example.theorem128"', queries[0])


if __name__ == "__main__":
    unittest.main()
