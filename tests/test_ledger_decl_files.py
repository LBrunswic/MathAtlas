#!/usr/bin/env python3
"""The ledger finds the file of a declaration by itself (T-tool-ledger-decl-files).

A curated decl that no listed file declares is looked up, by its full name, in the configured Lean
roots. One file: it joins `lean_files`, is named in the output, and moves no status. None or several:
`check` fails. No Lean needed: three files in a temporary directory.
"""
import contextlib
import io
import json
import os
import shutil
import sys
import tempfile
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "tools"))
import ledger  # noqa: E402

TEX = r"""\documentclass{article}
\begin{document}
\begin{theorem}\label{thm:a} A. \end{theorem}
\begin{proof} Trivial. \end{proof}
\begin{lemma}\label{lem:b} B. \end{lemma}
\begin{proof} Trivial. \end{proof}
\begin{theorem}\label{thm:short} A again. \end{theorem}
\end{document}
"""

CFG = """[paper]
root = "../legacy"
document = "p.tex"
twins = { "thm:short" = "thm:a" }
[lean]
root = "../../pa"
strict = ["A"]
scaffold = ["S"]
[output]
render = false
"""


class DeclFiles(unittest.TestCase):
    def setUp(self):
        self.t = tempfile.mkdtemp()
        self.addCleanup(shutil.rmtree, self.t)
        self.w("paper/legacy/p.tex", TEX)
        self.cfg = self.w("paper/ledger/ledger.toml", CFG)
        self.json = os.path.join(self.t, "paper/ledger/ledger.json")
        self.w("pa/A/Main.lean", "/-! **`thm:a`** -/\ntheorem A.main : True := trivial\n")
        self.w("pa/A/Tool.lean", "namespace A\ntheorem tool : True := trivial\n"
                                 "theorem twice : True := trivial\nstructure P where\n  x : Nat\nend A\n")
        self.w("pa/S/Draft.lean", "namespace A\ntheorem twice : True := trivial\n"
                                  "theorem draft : True := trivial\nend A\n")
        self.run_ledger("build")

    def w(self, rel, text):
        p = os.path.join(self.t, rel)
        os.makedirs(os.path.dirname(p), exist_ok=True)
        with open(p, "w", encoding="utf-8") as fh:
            fh.write(text)
        return p

    def run_ledger(self, *cmd):
        with contextlib.redirect_stdout(io.StringIO()) as out:
            rc = ledger.main(["-c", self.cfg, *cmd])
        return rc, out.getvalue()

    def rows(self):
        with open(self.json, encoding="utf-8") as fh:
            return {s["label"]: s for s in json.load(fh)["statements"]}

    def curate(self, label, **kw):
        with open(self.json, encoding="utf-8") as fh:
            led = json.load(fh)
        next(s for s in led["statements"] if s["label"] == label).update(kw)
        with open(self.json, "w", encoding="utf-8") as fh:
            json.dump(led, fh)
        out = self.run_ledger("build")[1]
        return self.rows()[label], out

    def test_found_file_is_added_and_said(self):
        row, out = self.curate("thm:a", decls=["A.main", "A.tool", "A.P.mk", "A.P.x"])
        self.assertEqual(row["lean_files"], ["A/Main.lean", "A/Tool.lean"])
        self.assertEqual(row["decl_files_found"],
                         {d: "A/Tool.lean" for d in ("A.tool", "A.P.mk", "A.P.x")})
        self.assertIn("found: thm:a: A.tool in A/Tool.lean", out)
        rc, out = self.run_ledger("check")
        self.assertEqual(rc, 0, out)
        self.assertIn("found: thm:a: A.tool in A/Tool.lean", out)

    def test_found_file_moves_no_status(self):
        keys = ("lean_stated", "lean_proved", "bucket", "in_lean_scope", "scope_notes")
        before = self.rows()["lem:b"]
        row, _ = self.curate("lem:b", decls=["A.tool"])       # a strict file, and no mark
        self.assertEqual(row["lean_files"], ["A/Tool.lean"])
        self.assertEqual((row["lean_stated"], row["lean_proved"]), ("none", "none"))
        self.assertEqual({k: row[k] for k in keys}, {k: before[k] for k in keys})
        self.assertEqual(self.run_ledger("check")[0], 0)
        # Listed by hand, the same file still calls the row closed, and check still refuses it.
        row, _ = self.curate("lem:b", extra_lean_files=["A/Tool.lean"])
        self.assertEqual(row["lean_proved"], "closed")
        self.assertNotIn("decl_files_found", row)
        self.assertIn("lem:b: closed by default", self.run_ledger("check")[1])

    def test_a_mark_does_not_become_strict_by_a_found_file(self):
        self.w("pa/S/B.lean", "/-! **`lem:b`** -/\ntheorem b : True := trivial\n")
        row, _ = self.curate("lem:b", decls=["b", "A.tool"])
        self.assertEqual((row["lean_stated"], row["lean_proved"]), ("scaffold", "none"))

    def test_unknown_declaration_fails(self):
        for d in ("A.nope", "tool", "B.tool"):
            row, _ = self.curate("thm:a", decls=[d])
            self.assertNotIn("decl_files_found", row)
            rc, out = self.run_ledger("check")
            self.assertEqual(rc, 1)
            self.assertIn("thm:a: declaration %s is defined in no file of the Lean roots read (A, S)"
                          % d, out)

    def test_ambiguous_declaration_fails_until_listed(self):
        row, _ = self.curate("lem:b", decls=["A.twice"])
        self.assertEqual(row["lean_files"], [])
        rc, out = self.run_ledger("check")
        self.assertEqual(rc, 1)
        self.assertIn("lem:b: declaration A.twice is ambiguous", out)
        self.assertIn("A/Tool.lean:3, S/Draft.lean:2", out)
        self.curate("lem:b", extra_lean_files=["S/Draft.lean"])
        self.assertEqual(self.run_ledger("check")[0], 0)

    def test_closed_row_on_a_found_scaffold_file_fails(self):
        row, _ = self.curate("thm:a", decls=["A.main", "A.draft"])
        self.assertEqual(row["lean_proved"], "closed")        # by its mark, in A/Main.lean
        rc, out = self.run_ledger("check")
        self.assertEqual(rc, 1)
        self.assertIn("thm:a: closed, but its declaration A.draft was found in the scaffold file "
                      "S/Draft.lean", out)

    def test_a_moved_declaration_needs_only_a_rebuild(self):
        self.curate("thm:a", decls=["A.main", "A.tool"])
        os.rename(os.path.join(self.t, "pa/A/Tool.lean"), os.path.join(self.t, "pa/A/Moved.lean"))
        self.assertIn("is not what `build` would write", self.run_ledger("check")[1])
        self.run_ledger("build")
        self.assertEqual(self.rows()["thm:a"]["decl_files_found"], {"A.tool": "A/Moved.lean"})
        self.assertEqual(self.run_ledger("check")[0], 0)

    def test_a_twin_carries_the_files_of_its_full_form(self):
        self.curate("thm:a", decls=["A.main", "A.tool"])
        self.run_ledger("build")                              # idempotent once the twin has the decls
        short = self.rows()["thm:short"]
        self.assertEqual(short["lean_files"], ["A/Main.lean", "A/Tool.lean"])
        self.assertEqual(short["decl_files_found"], {"A.tool": "A/Tool.lean"})
        rc, out = self.run_ledger("check")
        self.assertEqual(rc, 0, out)
        self.assertEqual(out.count("found:"), 1)

    def test_extra_lean_files_entries_are_checked(self):
        self.curate("thm:a", decls=["A.main"], extra_lean_files=["A/Tool.lean"])
        rc, out = self.run_ledger("check")
        self.assertEqual(rc, 0, out)
        self.assertIn("note: 1 extra_lean_files entries declare no name of their row's decls: "
                      "A/Tool.lean (thm:a)", out)
        self.curate("thm:a", extra_lean_files=["A/Gone.lean"])
        rc, out = self.run_ledger("check")
        self.assertEqual(rc, 1)
        self.assertIn("thm:a: extra_lean_files names A/Gone.lean, which does not exist", out)


if __name__ == "__main__":
    unittest.main()
