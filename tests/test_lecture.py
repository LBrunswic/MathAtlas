"""tools/lecture.py refuses each thing it says it refuses."""
import glob, os, re, shutil, subprocess, sys, tempfile, unittest

HUB = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def _name():
    """A Lean name which stands alone in its \\lean, once in Chapter 1: read there, because the notes change."""
    t = open(os.path.join(HUB, "lectures", "ett", "01-causalities.tex"), encoding="utf-8").read()
    return next(n for n in re.findall(r"\\lean\{([\w.]+)\}", t) if t.count(n) == 1)


NAME = _name()


class Lecture(unittest.TestCase):
    def run_on(self, old=None, new=None, env=None):
        with tempfile.TemporaryDirectory() as d:
            for p in glob.glob(os.path.join(HUB, "lectures/ett/*.tex")) + [os.path.join(HUB, "lectures/ett/lecture.toml")]:
                shutil.copy(p, d)
            if old is not None:
                p = os.path.join(d, "01-causalities.tex")
                s = open(p, encoding="utf-8").read()
                self.assertIn(old, s)
                open(p, "w", encoding="utf-8").write(s.replace(old, new, 1))
            r = subprocess.run([sys.executable, os.path.join(HUB, "tools/lecture.py"), "check", d],
                               capture_output=True, text=True, env={**os.environ, **(env or {})})
        return r.returncode, r.stdout + r.stderr

    def refused(self, why, *a, **k):
        code, out = self.run_on(*a, **k)
        self.assertEqual(code, 1, out)
        self.assertIn(why, out)

    def test_the_notes_pass(self):
        code, out = self.run_on()
        self.assertEqual(code, 0, out)

    def test_statement_without_lean(self):
        self.refused("none of", r"\lean{%s}" % NAME, "")

    def test_unknown_name(self):
        self.refused("no strict file declares", NAME, "Causal.pushUp_of_wishful_thinking")

    def test_strict_name_as_scaffold(self):
        self.refused("is strict now", r"\lean{%s}" % NAME, r"\scaffold{%s}{OQ-1}" % NAME)

    def test_exercise_without_solution(self):
        self.refused("no solution", r"\solution{ex:discrete}", "")

    def test_answered_question(self):
        with tempfile.NamedTemporaryFile("w", suffix=".md") as f:
            f.write("| OQ-196 | 2026 | text | rows | RULED (DEC-1) |\n")
            f.flush()
            self.refused("is not an open question", env={"LECTURES_REGISTER": f.name})

    def test_legacy_prose(self):
        words = ("We propose a notion of topological spacetime a second countable Hausdorff space endowed with a sheaf "
                 "of pairs of relations")
        self.refused("shares", r"\subsection{Exercises}", words + "\n" + r"\subsection{Exercises}")

    def test_structure_resting_on_an_example(self):
        self.refused("rests on ex:mink", r"\begin{theorem}[Causalities form a sheaf]\label{thm:gluing}",
                     r"\begin{theorem}[Causalities form a sheaf]\label{thm:gluing} (See \ref{ex:mink}.)")

    def test_structural_point_used_nowhere(self):
        self.refused("nothing rests on it", r"\begin{proposition}\label{prop:plain-pushup}",
                     "\\begin{structural}\n\\begin{definition}\\label{def:idle}A \\defn{quux}.\\end{definition}\n\\end{structural}\n"
                     r"\begin{proposition}\label{prop:plain-pushup}")


if __name__ == "__main__":
    unittest.main()
