import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


class ComparatorSelectionTest(unittest.TestCase):
    def test_unknown_id_fails_without_running_lean(self):
        result = subprocess.run(
            [sys.executable, 'scripts/comparator.py', '--run', 'NOT-A-THEORY'],
            cwd=ROOT, capture_output=True, text=True,
        )
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('NOT-A-THEORY', result.stderr)


if __name__ == '__main__':
    unittest.main()
