"""Check the reference strings used in theory details."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from export_sky import cite


class CitationTest(unittest.TestCase):
    def test_openalex_only_reference_uses_its_work_id(self):
        bib = {"reference": {"title": "{Original} article", "year": "1915", "openalex": "W1234"}}
        self.assertEqual(cite(["reference"], bib), "Original article (1915), OpenAlex:W1234")

    def test_existing_identifiers_keep_priority(self):
        entry = {"title": "Article", "year": "1915", "openalex": "W1234"}
        for field, value, formatted in (("doi", "10.1/sample", "doi:10.1/sample"),
                                        ("eprint", "1234.5678", "arXiv:1234.5678"),
                                        ("isbn", "1234567890", "ISBN 1234567890")):
            with self.subTest(field=field):
                bib = {"reference": {**entry, field: value}}
                self.assertEqual(cite(["reference"], bib), f"Article (1915), {formatted}")
