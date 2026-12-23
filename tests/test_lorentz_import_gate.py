"""lean-lorentz's import gate can fail: each forbidden import is caught, each allowed one passes."""
import importlib.util
import os
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SPEC = importlib.util.spec_from_file_location(
    "lorentz_import_gate", os.path.join(ROOT, "lean-lorentz", "scripts", "causal_import_gate.py"))
gate = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(gate)


class LorentzImportGate(unittest.TestCase):
    def bad(self, src, rel="Lorentz/A.lean"):
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, rel)
            os.makedirs(os.path.dirname(path))
            with open(path, "w", encoding="utf-8") as fh:
                fh.write(src)
            return gate.violations(d)[0]

    def test_forbidden_imports_fail(self):
        for src in ("import Causal\n", " import Causal\n", "meta import Causal\n", "public import Causal\n",
                    "import all Causal\n", "import Mathlib.Order.Basic import Causal\n", "import CausalScaffold.X\n",
                    "import GX.BTZ\n", "import LorentzOther\n", "import LorentzScaffold.Basic\n"):
            self.assertTrue(self.bad(src), src)

    def test_allowed_imports_pass(self):
        self.assertEqual(self.bad("import Causal.Causality\nimport Mathlib.Order.Basic\nimport Lorentz.Metric\n"
                                  "/-! never `import Causal` -/\n-- import GX\n"), [])
        self.assertEqual(self.bad("import LorentzScaffold.Basic\n", "scaffold/LorentzScaffold/B.lean"), [])

    def test_no_file_fails(self):
        with tempfile.TemporaryDirectory() as d:
            self.assertTrue(gate.violations(d)[0])

    def test_the_package_passes(self):
        self.assertEqual(gate.violations(gate.HERE)[0], [])


if __name__ == "__main__":
    unittest.main()
