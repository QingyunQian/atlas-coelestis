"""Regression checks for empty library charts and missing star-map inputs."""
from contextlib import redirect_stdout
import gzip
from io import StringIO
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch
from xml.etree import ElementTree

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import check_site_data
from readme_progress import shelf


class LibraryShelfTest(unittest.TestCase):
    def test_empty_and_zero_count_shelves_render(self):
        queue = (0, 0, 0, 0)
        for language in ("en", "zh"):
            with self.subTest(language=language):
                ElementTree.fromstring(shelf([], queue, language))
                svg = ElementTree.fromstring(
                    shelf([("ZeroLib", "vendored", [0, 0, 0], 0)], queue, language)
                )
                self.assertIn("ZeroLib", list(svg.itertext()))
                self.assertEqual(len(svg.findall(".//{*}rect")), 5)  # Frame and legend only.


class SiteDataTest(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.site = self.root / "site"
        self.js = self.site / "js"
        self.js.mkdir(parents=True)
        (self.root / "census").mkdir()
        (self.root / "census/libraries.toml").write_text(
            '[[library]]\nid = "TestLib"\nrepo = "example.org/TestLib"\ncommit = "abc"\n'
        )
        (self.site / "formalchem.gz").write_bytes(gzip.compress(b'{"commit":"abc","files":{}}'))
        (self.site / "sky.json").write_text('{"theories":[{"id":"QM-01","status":"imported","sources":[]}]}')
        (self.js / "excerpts.js").write_text('export const excerpts = {\n"QM-01": ["theorem test : True"]\n};\n')
        (self.js / "metamorphosis.js").write_text("const remoteChoices={\n  };\n")
        (self.js / "lexicon.js").write_text("proof:['QM-01',1,'test']\nconst symbols=[\n  ];\nconst hypotheses=[\n  ];\n")
        self.enterContext(patch.multiple(check_site_data, ROOT=self.root, SITE=self.site))
        self.enterContext(patch.object(check_site_data, "lake_packages", return_value={
            "mathlib": {"name": "mathlib", "url": "example.org/mathlib", "rev": "abc"},
        }))

    def test_missing_pin_and_quoted_file_report_their_sources(self):
        pins = {"TestLib": ["example.org/TestLib", "abc"], "Unknown": ["example.org/Unknown", "abc"]}
        concordance = {"QM-01": {"lib": "TestLib", "path": "Main.lean", "line": 1,
                                "name": "test", "math": "", "body": 14}}
        (self.js / "concordance.js").write_text(
            f"const concordancePins = {json.dumps(pins, indent=2)};\n"
            f"const concordance = {json.dumps(concordance, indent=2)};\n"
        )
        output = StringIO()
        with redirect_stdout(output), self.assertRaises(SystemExit) as exc:
            check_site_data.main()
        self.assertEqual(exc.exception.code, 1)
        self.assertIn("concordancePins.FormalChem: missing pin", output.getvalue())
        self.assertIn("concordancePins.Unknown: no repository and commit pin", output.getvalue())
        self.assertIn("lexicon proof QM-01: TestLib has no file Main.lean", output.getvalue())

    def test_missing_input_file_reports_its_name(self):
        with self.assertRaisesRegex(SystemExit, r"ERROR site data: missing input file .*concordance\.js"):
            check_site_data.main()
