"""The static build must reject stale proof snapshots before creating output."""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]


class BuildPagesPreflightTest(unittest.TestCase):
    def run_build(self, base, preflight_exit, existing=False):
        base = Path(base)
        output = base / 'site'
        if existing:
            output.mkdir()
            (output / 'keep').write_text('untouched')
        calls = base / 'calls'
        fake_python = base / 'fake-python'
        fake_python.write_text(
            '#!/bin/sh\n'
            f'printf "%s\\n" "$*" >> "{calls}"\n'
            'if [ "$1" = "-m" ]; then\n'
            f'  exit {preflight_exit}\n'
            'fi\n'
            'exit 73\n'
        )
        fake_python.chmod(0o755)
        result = subprocess.run(
            ['bash', 'scripts/build_pages.sh', str(output)], cwd=ROOT,
            env={**os.environ, 'PYTHON': str(fake_python)}, capture_output=True, text=True,
        )
        return result, output, calls

    def test_failed_preflight_leaves_no_output(self):
        with tempfile.TemporaryDirectory() as base:
            result, output, calls = self.run_build(base, preflight_exit=1)
            self.assertNotEqual(result.returncode, 0)
            self.assertFalse(output.exists())
            self.assertIn('Proof snapshot validation failed', result.stderr)
            self.assertEqual(calls.read_text().splitlines(), [
                '-m unittest discover -s tests -p test_interior.py',
            ])

    def test_existing_output_is_untouched_without_preflight(self):
        with tempfile.TemporaryDirectory() as base:
            result, output, calls = self.run_build(base, preflight_exit=0, existing=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual((output / 'keep').read_text(), 'untouched')
            self.assertFalse(calls.exists())

    def test_successful_preflight_reaches_export(self):
        with tempfile.TemporaryDirectory() as base:
            result, output, calls = self.run_build(base, preflight_exit=0)
            self.assertEqual(result.returncode, 73)
            self.assertEqual(calls.read_text().splitlines(), [
                '-m unittest discover -s tests -p test_interior.py',
                f'scripts/export_sky.py --out {output}/sky.json',
            ])


if __name__ == '__main__':
    unittest.main()
