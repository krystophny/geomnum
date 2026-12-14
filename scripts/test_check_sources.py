import os
import tempfile
import unittest

from check_sources import check

ROOT = "import Geomnum.A\n"
CLEAN = """import Mathlib
/-! Docs mention sorry and admit. /- nested axiom -/ still a comment -/
-- sorry in a line comment
def msg : String := "sorry, axiom"
theorem t : True := trivial
#print axioms t
"""


class CheckSourcesTest(unittest.TestCase):
    def tree(self, files):
        root = tempfile.mkdtemp()
        for rel, text in files.items():
            path = os.path.join(root, rel)
            os.makedirs(os.path.dirname(path), exist_ok=True)
            with open(path, "w", encoding="utf-8") as f:
                f.write(text)
        return root

    def test_clean_tree_passes(self):
        root = self.tree({"Geomnum.lean": ROOT, "Geomnum/A.lean": CLEAN})
        self.assertEqual(check(root), [])

    def test_unimported_probe_fails_coverage_and_placeholder(self):
        root = self.tree({
            "Geomnum.lean": ROOT,
            "Geomnum/A.lean": CLEAN,
            "Geomnum/Probe.lean": "def probe : Nat := by admit\n",
        })
        self.assertEqual(check(root), [
            "Geomnum/Probe.lean:1: admit",
            "Geomnum/Probe.lean: not imported by Geomnum.lean",
        ])

    def test_sorry_and_axiom_after_comment_fail(self):
        root = self.tree({
            "Geomnum.lean": ROOT,
            "Geomnum/A.lean": "/- -/\ntheorem t : 1 = 2 := sorry\naxiom bad : False\n",
        })
        self.assertEqual(check(root), ["Geomnum/A.lean:2: sorry", "Geomnum/A.lean:3: axiom"])

    def test_downstream_import_fails(self):
        root = self.tree({"Geomnum.lean": ROOT, "Geomnum/A.lean": "import Cred.Core\n"})
        self.assertEqual(check(root), ["Geomnum/A.lean: imports Cred.Core outside the allowed roots"])

    def test_paper_library_may_import_geomnum(self):
        root = self.tree({
            "Paper.lean": "import Paper.A\n",
            "Paper/A.lean": "import Geomnum.Symplectic.Linear\n",
            "Paper/B.lean": "theorem t : True := trivial\n",
        })
        self.assertEqual(check(root, "Paper"), ["Paper/B.lean: not imported by Paper.lean"])

    def test_exempt_challenge_keeps_other_checks(self):
        files = {
            "Paper.lean": "import Paper.A\n",
            "Paper/A.lean": "theorem t : True := trivial\n",
            "Challenge.lean": "import Mathlib\ntheorem c : True := by sorry\n",
            "Other.lean": "theorem o : True := sorry\n",
        }
        root = self.tree(files)
        self.assertEqual(check(root, "Paper", ("Challenge.lean",)), ["Other.lean:1: sorry"])


if __name__ == "__main__":
    unittest.main()
