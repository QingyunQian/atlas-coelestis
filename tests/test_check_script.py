"""Check shell orchestration in an isolated fixture, without running Lean."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest


SCRIPT = Path(__file__).resolve().parents[1] / "scripts" / "check.sh"


class CheckScriptTest(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        scripts = self.root / "scripts"
        scripts.mkdir()
        (self.root / "tests").mkdir()
        (self.root / "tests" / "test_interior.py").write_text(
            "import os, unittest\n"
            "class SnapshotTest(unittest.TestCase):\n"
            "    def test_current(self): self.assertNotIn('STALE_SNAPSHOT', os.environ)\n"
        )
        shutil.copyfile(SCRIPT, scripts / "check.sh")
        for name in ("check_catalog", "check_proposition_review", "export_sky",
                     "check_site_data", "readme_progress"):
            (scripts / f"{name}.py").write_text("")
        (scripts / "comparator.py").write_text(
            "import json, pathlib, sys\n"
            "pathlib.Path('comparator_args.json').write_text(json.dumps(sys.argv[1:]))\n"
        )
        for name in ("Coelestis", "CoelestisStatements", "CoelestisTest"):
            (self.root / name).mkdir()
        bindir = self.root / "bin"
        bindir.mkdir()
        lake = bindir / "lake"
        lake.write_text(
            f"#!{sys.executable}\n"
            "import os, pathlib, sys\n"
            "with pathlib.Path('lake_calls').open('a') as calls:\n"
            "    calls.write(' '.join(sys.argv[1:]) + '\\n')\n"
            "prefix = 'STATEMENTS' if 'CoelestisStatements' in sys.argv else 'BUILD'\n"
            "print(os.environ.get(prefix + '_OUTPUT', 'Build completed successfully.'))\n"
            "sys.exit(int(os.environ.get(prefix + '_STATUS', '0')))\n"
        )
        lake.chmod(0o755)
        self.env = {**os.environ, "PATH": f"{bindir}{os.pathsep}{os.environ['PATH']}",
                    "TMPDIR": str(self.root)}

    def run_check(self, *args, **env):
        return subprocess.run(["bash", "scripts/check.sh", *args], cwd=self.root,
                              env={**self.env, **env}, text=True, capture_output=True)

    def assert_failed_log(self, result, label, status, contents):
        output = result.stdout + result.stderr
        self.assertEqual(result.returncode, status, output)
        match = re.search(rf"{label}: build failed \(log: ([^)]+)\)", output)
        self.assertIsNotNone(match, output)
        self.assertIn(contents, Path(match.group(1)).read_text())
        self.assertNotIn(f"{label}: ok", output)
        self.assertFalse((self.root / "comparator_args.json").exists())

    def test_main_build_failure_without_recognized_error_prefix(self):
        result = self.run_check("--lean", BUILD_STATUS="17", BUILD_OUTPUT="compiler unavailable")
        self.assert_failed_log(result, "lean", 17, "compiler unavailable")
        self.assertEqual((self.root / "lake_calls").read_text(), "build\n")

    def test_statement_build_failure_without_recognized_error_prefix(self):
        result = self.run_check("--lean", STATEMENTS_STATUS="23",
                                STATEMENTS_OUTPUT="statement compiler unavailable")
        self.assert_failed_log(result, "statements", 23, "statement compiler unavailable")

    def test_failure_with_error_prefix_preserves_status(self):
        result = self.run_check("--lean", BUILD_STATUS="7", BUILD_OUTPUT="error: failed")
        self.assert_failed_log(result, "lean", 7, "error: failed")
        self.assertIn("error: failed", result.stdout)

    def test_success_runs_both_builds_and_forwards_comparator_option(self):
        result = self.run_check("--lean", "--no-sandbox")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("lean: ok", result.stdout)
        self.assertIn("statements: ok", result.stdout)
        self.assertEqual((self.root / "lake_calls").read_text(),
                         "build\nbuild CoelestisStatements\n")
        self.assertEqual(json.loads((self.root / "comparator_args.json").read_text()),
                         ["--run", "--no-sandbox"])

    def test_sorry_warning_still_blocks_main_build(self):
        result = self.run_check("--lean", BUILD_OUTPUT="warning: declaration uses 'sorry'")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("lean: sorry found", result.stdout)
        self.assertEqual((self.root / "lake_calls").read_text(), "build\n")

    def test_axiom_declaration_still_blocks_main_build(self):
        (self.root / "Coelestis" / "Example.lean").write_text("axiom example : True\n")
        result = self.run_check("--lean")
        self.assertEqual(result.returncode, 1, result.stdout + result.stderr)
        self.assertIn("lean: axiom declared", result.stdout)
        self.assertEqual((self.root / "lake_calls").read_text(), "build\n")

    def test_stale_snapshot_blocks_check(self):
        result = self.run_check(STALE_SNAPSHOT="1")
        self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("test_current", result.stderr)
        self.assertFalse((self.root / "lake_calls").exists())

    def test_lightweight_checks_do_not_invoke_lean(self):
        result = self.run_check()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertFalse((self.root / "lake_calls").exists())
        self.assertFalse((self.root / "comparator_args.json").exists())


if __name__ == "__main__":
    unittest.main()
