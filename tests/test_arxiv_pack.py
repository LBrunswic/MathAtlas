"""tools/arxiv_pack.py cuts out what is for the author, and refuses what it did not cut; tools/outside_build.py moves one pin only."""
import json
import os
import sys
import tempfile
import tomllib
import unittest

HUB = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HUB, "tools"))
import arxiv_pack  # noqa: E402
import outside_build  # noqa: E402

TEXT = r"""A theorem.
% a private comment
\subsection*{Notes for the author on Chapter~\ref{ch:x}}

\begin{forauthor} This page is not part of the notes.
\begin{itemize}\item May we? (\question{OQ-1})\end{itemize}
\end{forauthor}
The end, 50\% of it.
"""


class Pack(unittest.TestCase):
    def test_clean(self):
        t = arxiv_pack.clean(TEXT)
        self.assertEqual(t.split("\n"), ["A theorem.", "The end, 50\\% of it.", ""])
        self.assertEqual(arxiv_pack.leftovers(t), [])

    def test_leftovers_are_seen(self):
        for bad in ("\\begin{forauthor}", "(OQ-200)", "ruled by DEC-395", "in your paper", "\\question{x}"):
            self.assertTrue(arxiv_pack.leftovers("Text " + bad), bad)

    def test_metadata(self):
        with open(os.path.join(HUB, "lectures/ett/arxiv.toml"), "rb") as f:
            good = tomllib.load(f)
        self.assertEqual(arxiv_pack.check_metadata(good), [])
        self.assertTrue(arxiv_pack.check_metadata(dict(good, abstract="a" * 1921)))
        self.assertTrue(arxiv_pack.check_metadata(dict(good, title="Léo")))
        self.assertTrue(arxiv_pack.check_metadata(dict(good, msc="")))


class Outside(unittest.TestCase):
    def test_one_pin_moves(self):
        with tempfile.TemporaryDirectory() as d:
            for n in ("lakefile.toml", "lake-manifest.json"):
                with open(os.path.join(HUB, "lean-lorentz", n)) as f, open(os.path.join(d, n), "w") as g:
                    g.write(f.read())
            with open(os.path.join(d, "lake-manifest.json")) as f:
                before = json.load(f)["packages"]
            outside_build.rewrite(d)
            with open(os.path.join(d, "lake-manifest.json")) as f:
                after = json.load(f)["packages"]
            self.assertEqual([p for p in before if p["name"] != "Causal"], [p for p in after if p["name"] != "Causal"])
            with open(os.path.join(d, "lakefile.toml"), "rb") as f:
                req = {r["name"]: r for r in tomllib.load(f)["require"]}
            self.assertEqual(req["Causal"], {"name": "Causal", "path": "../lean-causal"})
            self.assertEqual(req["mathlib"]["rev"], "v4.31.0")
            with self.assertRaises(SystemExit):
                outside_build.rewrite(d)


if __name__ == "__main__":
    unittest.main()
