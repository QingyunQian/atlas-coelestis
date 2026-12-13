"""Exercise the history checker against disposable Git repositories, without Lean."""
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest


SCRIPT = Path(__file__).resolve().parents[1] / "scripts" / "check_proposition_history.py"


def active(pid="QM-02.1", lean="Example.bound", **extra):
    return dict(id=pid, name="Bound", lean=lean, **extra)


def retired(pid="QM-02.1"):
    return dict(id=pid, retired=True, note="Superseded statement")


class PropositionHistoryTest(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        (self.root / "scripts").mkdir()
        (self.root / "catalog").mkdir()
        shutil.copyfile(SCRIPT, self.root / "scripts" / SCRIPT.name)
        self.git("init", "-q")
        self.git("config", "user.name", "Fixture")
        self.git("config", "user.email", "fixture@example.invalid")

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.root, text=True,
                                       stderr=subprocess.PIPE).strip()

    def write(self, propositions):
        lines = ['[[theory]]', 'id = "QM-02"']
        if propositions is not None:
            for prop in propositions:
                lines.append("[[theory.propositions]]")
                for key, value in prop.items():
                    lines.append(f"{key} = {json.dumps(value)}")
        (self.root / "catalog" / "01_QuantumFoundations.toml").write_text("\n".join(lines) + "\n")

    def commit(self):
        self.git("add", ".")
        self.git("commit", "-qm", "fixture")
        return self.git("rev-parse", "HEAD")

    def check(self, *args, succeeds=True, message=None):
        result = subprocess.run([sys.executable, "scripts/check_proposition_history.py", *args],
                                cwd=self.root, text=True, capture_output=True)
        output = result.stdout + result.stderr
        self.assertEqual(result.returncode, 0 if succeeds else 1, output)
        if message:
            self.assertIn(message, output)
        return output

    def baseline(self, propositions=None):
        self.write([active()] if propositions is None else propositions)
        return self.commit()

    def test_definition_cannot_silently_become_theorem(self):
        self.baseline([active(kind="statement")])
        self.write([active()])
        self.check(succeeds=False, message="declaration kind changed")

    def test_unchanged(self):
        self.baseline()
        self.check()

    def test_name_edit_and_reordering_are_allowed(self):
        first, second = active(), active("QM-02.2", "Example.attained")
        self.baseline([first, second])
        first["name"] = "Sharper description"
        self.write([second, first])
        self.check()

    def test_new_id_allowed_without_ordinal_reassignment(self):
        self.baseline()
        self.write([active("QM-02.7", "Example.other"), active()])
        self.check()

    def test_deleted_id_requires_tombstone(self):
        self.baseline()
        self.write([])
        self.check(succeeds=False, message='ID deleted; retain {id="QM-02.1", retired=true')

    def test_deleted_catalogue_still_rejects_deletion(self):
        self.baseline()
        (self.root / "catalog" / "01_QuantumFoundations.toml").unlink()
        self.check(succeeds=False, message="ID deleted")

    def test_retirement_allowed(self):
        self.baseline()
        self.write([retired()])
        self.check()

    def test_tombstone_remains_reserved(self):
        self.baseline([retired()])
        self.write([])
        self.check(succeeds=False, message="ID deleted")

    def test_retired_id_cannot_be_reactivated(self):
        self.baseline([retired()])
        self.write([active()])
        self.check(succeeds=False, message="retired ID reused")

    def test_declaration_cannot_be_reassigned(self):
        self.baseline()
        self.write([active(lean="Example.other")])
        self.check(succeeds=False, message="declaration/source reassigned")

    def test_source_cannot_be_reassigned(self):
        self.baseline([active(source="library:First.Module")])
        self.write([active(source="library:Second.Module")])
        self.check(succeeds=False, message="declaration/source reassigned")

    def test_directory_source_file_cannot_be_reassigned(self):
        self.baseline([active(source="library:Directory", file="Directory/First.lean")])
        self.write([active(source="library:Directory", file="Directory/Second.lean")])
        self.check(succeeds=False, message="source file changed from 'Directory/First.lean' to 'Directory/Second.lean'")

    def test_adding_file_to_existing_mapping_requires_fresh_id(self):
        self.baseline([active(source="library:First.Module")])
        self.write([active(source="library:First.Module", file="First/Module.lean")])
        self.check(succeeds=False, message="adding, removing or changing file changes permanent identity")

    def test_removing_source_file_requires_fresh_id(self):
        self.baseline([active(source="library:First.Module", file="First/Module.lean")])
        self.write([active(source="library:First.Module")])
        self.check(succeeds=False, message="source file changed from 'First/Module.lean' to None")

    def test_source_file_identity_allows_review_and_dependency_edits(self):
        self.baseline([active(source="library:Directory", file="Directory/First.lean")])
        self.write([active(source="library:Directory", file="Directory/First.lean",
                           reviewed="Reviewer 2026-12-12", depends=["QM-01"])])
        self.check()

    def test_renumbering_explicit_file_mapping_is_rejected(self):
        self.baseline([active(source="library:Directory", file="Directory/First.lean")])
        self.write([retired(), active("QM-02.2", source="library:Directory", file="Directory/First.lean")])
        self.check(succeeds=False, message="mapping previously identified as QM-02.1")

    def test_non_string_source_file_fails_without_traceback(self):
        self.baseline()
        self.write([active(source="library:Directory", file=["Directory/First.lean"])])
        self.check(succeeds=False, message="nonempty source and file strings")

    def test_renumbering_is_rejected_even_with_tombstone(self):
        self.baseline()
        self.write([retired(), active("QM-02.2")])
        self.check(succeeds=False, message="mapping previously identified as QM-02.1")

    def test_historical_missing_metadata_has_no_inferred_ids(self):
        self.write(None)
        base = self.commit()
        self.write([active("QM-02.7")])
        output = self.check("--base", base)
        self.assertIn("0 base IDs, 1 current IDs", output)

    def test_new_file_and_initial_push(self):
        self.baseline()
        self.check("--base", "0" * 40, "--head", "HEAD", message="0 base IDs")

    def test_revision_head_does_not_read_worktree(self):
        base = self.baseline()
        self.write([active("QM-02.2", "Example.other"), active()])
        head = self.commit()
        self.write([])
        self.check("--base", base, "--head", head)
        self.check("--base", base, succeeds=False, message="ID deleted")

    def test_invalid_base_fails_actionably(self):
        self.baseline()
        self.check("--base", "does-not-exist", succeeds=False, message="Fetch the base revision")

    def test_invalid_toml_and_metadata_fail_without_traceback(self):
        self.baseline()
        path = self.root / "catalog" / "01_QuantumFoundations.toml"
        path.write_text("invalid = [")
        self.check(succeeds=False, message="invalid TOML")
        self.write([dict(id="QM-02.1", retired=True)])
        self.check(succeeds=False, message="tombstone needs only id")
        self.write([active(), active()])
        self.check(succeeds=False, message="duplicate proposition id")


if __name__ == "__main__":
    unittest.main()
