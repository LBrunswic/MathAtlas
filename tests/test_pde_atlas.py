#!/usr/bin/env python3
"""The check of the catalogue of equations (tools/pde_atlas.py, programme/pde).

The shipped files pass: this is where `make check` runs the check, as tests/test_programme.py does for
the ladder. Each rule fails on a breakage of them (tools/fixtures/pde), and the reading of names
and of sources is shown on hand-built text.
"""
import importlib.util
import os
import subprocess
import sys
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "tools"))
import binder as bd  # noqa: E402
import pde_atlas as pa  # noqa: E402

FIX = os.path.join(ROOT, "tools", "fixtures", "pde")
spec = importlib.util.spec_from_file_location("pde_breakages", os.path.join(FIX, "pde_breakages.py"))
br = importlib.util.module_from_spec(spec)
spec.loader.exec_module(br)


class Files(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.names, cls.texts = bd.lean_names(), pa.load()

    def test_shipped_files_pass(self):
        errs, c = pa.check(self.texts, self.names)
        self.assertEqual(errs, [])
        self.assertTrue(all(c[k] > 0 for k in ("results", "pdes", "names", "sources")), c)

    def test_each_breakage_is_its_violation_alone(self):
        for name, (want, files) in br.breakages(self.texts).items():
            with self.subTest(name):
                errs, _ = pa.check(dict(self.texts, **files), self.names)
                self.assertEqual(len(errs), 1, errs)
                self.assertIn(want, errs[0])

    def test_no_declaration_read_fails(self):
        self.assertIn("no Lean declaration was read", pa.check(self.texts, set())[0][0])

    def test_a_violation_gives_its_line(self):
        text = self.texts[pa.QUESTIONS] + "\n`Causal.zz_fixture`\n"
        errs, _ = pa.check(dict(self.texts, **{pa.QUESTIONS: text}), self.names)
        self.assertTrue(errs[0].startswith("line %d (QUESTIONS.md): " % (len(text.split("\n")) - 1)), errs)

    def test_run_sh_bites(self):
        r = subprocess.run(["bash", os.path.join(FIX, "run.sh")], capture_output=True, text=True,
                           env={**os.environ, "LEANARTICLES_HUB": ROOT})
        self.assertEqual(r.returncode, 1, r.stdout + r.stderr)
        self.assertIn("every breakage fails the check", r.stdout)


class Reading(unittest.TestCase):
    NAMES = {"Causal.foo", "Causal.foo'", "Causal.N.bar", "Causal.ι₁", "Causal.fooγ"}

    def read(self, text):
        return [(x, ok) for _, x, ok in pa.full_names(text, self.NAMES)]

    def test_what_is_not_part_of_a_name(self):
        for text in ("Causal.foo.1", "Causal.foo. Then", "(Causal.foo)", "Causal.fooσ", "`Causal.foo`", "Causal.foo?"):
            self.assertEqual(self.read(text), [("Causal.foo", True)], text)

    def test_what_is_part_of_a_name(self):
        for x in ("Causal.foo'", "Causal.ι₁", "Causal.fooγ", "Causal.N.bar"):
            self.assertEqual(self.read(x + ", and"), [(x, True)])
        self.assertEqual(self.read("'Causal.foo'"), [("Causal.foo'", True)])
        self.assertEqual(self.read("'Causal.N.bar'"), [("Causal.N.bar", True)])

    def test_a_name_resolves_with_its_namespace_only(self):
        for x in ("Causal.bar", "Causal.foo₂", "Causal.N", "Causal.N.bar'"):
            self.assertEqual(self.read(x), [(x, False)])

    def test_what_is_not_a_full_name(self):
        for text in ("half_axis", ".exists_equiv", "CausalScaffold.foo", "Mathlib.Causal.foo", "Causal/Foo.lean", "Causal.*"):
            self.assertEqual(self.read(text), [], text)

    def test_sources_cited(self):
        keys = lambda s: [k for _, k in pa.cited_keys(s)]
        self.assertEqual(keys("[LL] [LL, Theorem 1.6] [Dep, abstract and introduction] [Kru*, Daf*] [Met\\*] [DSP1, p. 2]"),
                         ["LL", "LL", "Dep", "Kru*", "Daf*", "Met*", "DSP1"])
        self.assertEqual(keys("[LL, LRR] [CG Example 1.11]"), ["LL", "LRR", "CG"])
        self.assertEqual(keys("[a,b] [0,T] ]-1,0[ [(a+c)/2, (c+b)/2] [r₁,r₀]"), [])

    def test_source_rows(self):
        rows = pa.source_rows("**[LL]** A, quoted in [GP].\n- [LL, p. 9] says\n- [DL\\*] B; [Amb\\*] C, from [DSP1].\n")
        self.assertEqual(rows, {"LL", "DL*", "Amb*"})


if __name__ == "__main__":
    unittest.main()
