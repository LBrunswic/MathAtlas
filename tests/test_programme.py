#!/usr/bin/env python3
"""The ETT programme's tools: the ladder's rules, the binder's links, the leases' ownership.

Each rule is shown to fail on a hand-built input that breaks it, and the shipped files to pass.
"""
import os
import re
import subprocess
import sys
import tempfile
import tomllib
import unittest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "tools"))
import binder as bd  # noqa: E402
import ladder as ld  # noqa: E402
import lease as ls  # noqa: E402

NAMES = {"P.a", "P.b", "P.c", "a_to_b", "B.toC", "cex_a_not_c", "P.closedJ"}


def prop(i):
    return {"id": i, "lean": "P." + i, "what": i}


def lad(**kw):
    d = {"property": [prop("a"), prop("b"), prop("c")],
         "implies": [{"from": ["a"], "to": "b", "witness": "a_to_b", "status": "checked"}]}
    d.update(kw)
    return d


class Ladder(unittest.TestCase):
    def test_shipped_ladder_passes(self):
        self.assertEqual(ld.check(ld.load()), [])

    def test_good_ladder_passes(self):
        self.assertEqual(ld.check(lad(), NAMES), [])

    def test_unresolved_witness_fails(self):
        d = lad(implies=[{"from": ["a"], "to": "b", "witness": "nowhere", "status": "seed"}])
        self.assertTrue(any("witness not found" in e for e in ld.check(d, NAMES)))

    def test_contradiction_fails(self):
        d = lad(implies=[{"from": ["a"], "to": "b", "witness": "a_to_b", "status": "checked"},
                         {"from": ["b"], "to": "c", "witness": "B.toC", "status": "checked"}],
                fails=[{"from": "a", "to": "c", "witness": "cex_a_not_c", "status": "checked"}])
        self.assertTrue(any("contradiction" in e for e in ld.check(d, NAMES)))

    def test_counterexample_propagates(self):
        d = lad(fails=[{"from": "a", "to": "c", "witness": "cex_a_not_c", "status": "checked"}])
        m = ld.matrix(d)
        self.assertEqual(m[("a", "b")], "implied")
        self.assertEqual(m[("a", "c")], "fails")
        self.assertEqual(m[("b", "c")], "fails")     # the counterexample has a, hence b, and lacks c
        self.assertEqual(m[("c", "a")], "unknown")

    def test_settled_open_fails(self):
        d = lad(open=[{"from": "a", "to": "b", "note": "?"}])
        self.assertTrue(any("already settled" in e for e in ld.check(d, NAMES)))

    def test_emit_only_checked_edges(self):
        # A seed edge is neither a rule nor a skipped line; a checked one whose witness the index
        # knows is a rule line (not merely a mention: the old form of this test passed on a
        # `-- skipped a_to_b ... not found` comment).
        out = ld.emit_lean(ladder5([edge(["a"], "b", "w_ab"),
                                    edge(["b"], "c", "w_bc", status="seed")]), index())
        self.assertIn(FWD + "w_ab\n", out)
        self.assertNotIn("w_bc", out)


CC, PC = "Causal.Causality.", "Causal.Precausality."
FWD = "attribute [aesop safe forward (rule_sets := [CausalLadder])] "


def cprop(i, lean=None, **kw):
    d = {"id": i, "lean": lean or CC + i.upper(), "what": i}
    d.update(kw)
    return d


def edge(frm, to, w, **kw):
    d = {"from": frm, "to": to, "witness": w, "status": "checked"}
    d.update(kw)
    return d


def index(**extra):
    """A hand-built lean_index: Causal.Base and Causal.Conj are ETT-layer, Causal.UsesModel
    reaches the model module Causal.Flat.Form through Causal.Mid."""
    decls = {CC + x: "Causal.Base" for x in "ABCDE"}
    decls.update({PC + "E": "Causal.Base", CC + "Two": "Causal.Base", CC + "Far": "Causal.UsesModel",
                  "w_ab": "Causal.Base", "w_bc": "Causal.Base", "w_conj": "Causal.Conj",
                  "w_model": "Causal.UsesModel", "w_geo": "Causal.Base"})
    sigs = {CC + x: ([], "Prop") for x in "ABCDE"}
    sigs.update({PC + "E": (["Q : Precausality M"], "Prop"),
                 CC + "Two": (["C : Causality M", "D : Causality N"], "Prop"),
                 CC + "Far": ([], "Prop")})
    ix = {"decls": decls, "sigs": sigs,
          "imports": {"Causal.Base": [], "Causal.Conj": ["Causal.Base"],
                      "Causal.UsesModel": ["Causal.Mid"], "Causal.Mid": ["Causal.Flat.Form"],
                      "Causal.Flat.Form": []}}
    for k, v in extra.items():
        ix[k].update(v)
    return ix


def ladder5(implies, **kw):
    d = {"property": [cprop(x) for x in "abcde"], "implies": implies}
    d.update(kw)
    return d


class LadderEmit(unittest.TestCase):
    """emit-lean: which checked edges become CausalLadder rules, and the tests written with them."""

    def test_emit_skips_every_edge_with_under(self):
        d = ladder5([edge(["a"], "b", "w_ab"),
                     edge(["b"], "c", "w_bc", under="M is T1 ([T1Space M])")])
        out = ld.emit_lean(d, index())
        self.assertIn(FWD + "w_ab\n", out)
        self.assertNotIn(FWD + "w_bc", out)
        self.assertIn("-- skipped w_bc (b ⇒ c): under: M is T1 ([T1Space M])", out)

    def test_emit_conjunction_is_one_forward_rule(self):
        out = ld.emit_lean(ladder5([edge(["a", "d"], "e", "w_conj")]), index())
        self.assertIn(FWD + "w_conj\n", out)
        self.assertIn("-- a ∧ d ⇒ e", out)
        self.assertNotIn("apply", out)

    def test_emit_imports_the_witness_modules_only(self):
        out = ld.emit_lean(ladder5([edge(["a", "d"], "e", "w_conj"),
                                    edge(["a"], "c", "w_model")]), index())
        imports = [x for x in out.splitlines() if x.startswith("import ")]
        self.assertEqual(imports, ["import Causal.Ladder.Basic", "import Causal.Conj"])

    def test_emit_skips_a_witness_whose_module_imports_a_model(self):
        out = ld.emit_lean(ladder5([edge(["a"], "c", "w_model")]), index())
        self.assertNotIn(FWD + "w_model", out)
        self.assertIn("-- skipped w_model (a ⇒ c): layer: w_model lives in Causal.UsesModel, which "
                      "imports a model (Causal.UsesModel → Causal.Mid → Causal.Flat.Form)", out)

    def test_model_layer(self):
        imp = {"Causal.X": ["Causal.MinkowskiMeasure"], "Causal.MinkowskiMeasure": ["Causal.Minkowski"]}
        for m in ("Causal.Minkowski", "Causal.Static", "Causal.SingularFlat", "Causal.Flat.Form",
                  "Causal.Model.Cone", "Causal.Port.GXBasic"):
            self.assertTrue(ld.is_model(m), m)
        for m in ("Causal.MinkowskiMeasure", "Causal.StaticX", "Causal.Flatness", "Causal.Properties"):
            self.assertFalse(ld.is_model(m), m)
        self.assertEqual(ld.model_path("Causal.X", imp),
                         ["Causal.X", "Causal.MinkowskiMeasure", "Causal.Minkowski"])
        self.assertIsNone(ld.model_path("Causal.Properties", imp))

    def test_emit_skips_geometry_sort_and_unlocated_witnesses(self):
        d = ladder5([edge(["a"], "b", "w_geo"), edge(["c"], "d", "nowhere")])
        d["property"][1]["sort"] = "geometry"
        out = ld.emit_lean(d, index())
        self.assertNotIn("attribute", out)
        self.assertIn("-- skipped w_geo (a ⇒ b): sort:", out)
        self.assertIn("-- skipped nowhere (c ⇒ d): not found:", out)

    def test_emit_ignores_seed_edges(self):
        out = ld.emit_lean(ladder5([edge(["a"], "b", "w_ab", status="seed")]), index())
        self.assertNotIn("w_ab", out)

    def examples(self, text):
        """{(premises, conclusion): 'derived' | 'not derived'} read off a generated Test.lean."""
        out, lines = {}, text.splitlines()
        for x, nxt in zip(lines, lines[1:]):
            if x.startswith("-- ") and nxt.startswith("example"):
                kind = "not derived" if "⇏" in x else "derived"
                lhs, rhs = x[3:].split(" ⇏ " if kind == "not derived" else " ⇒ ")
                out[(tuple(lhs.split(" ∧ ")), rhs.split(" (")[0])] = kind
        return out

    def test_emit_test_is_the_closure_of_the_emitted_edges(self):
        d = ladder5([edge(["a"], "b", "w_ab"), edge(["b"], "c", "w_bc", under="local push-up"),
                     edge(["a", "d"], "e", "w_conj")])
        text = ld.emit_test(d, index())
        ex = self.examples(text)
        derived = {k for k, v in ex.items() if v == "derived"}
        self.assertEqual(derived, {(("a",), "b"), (("a", "d"), "b"), (("a", "d"), "e")})
        self.assertEqual(ex[(("a",), "c")], "not derived")      # chained only through `under`
        self.assertEqual(ex[(("d",), "e")], "not derived")      # a conjunctive rule needs every premise
        self.assertEqual(len([k for k in ex if len(k[0]) == 1]), 5 * 4)
        self.assertIn("-- a ⇏ c (matrix: the matrix chains it through an edge not emitted)", text)
        self.assertIn("example (_h0 : Causal.Causality.A C) (_h1 : Causal.Causality.D C) : "
                      "Causal.Causality.E C := by causal_ladder", text)
        self.assertIn("  fail_if_success have : Causal.Causality.C C := by causal_ladder", text)
        self.assertIn("throwError", text)                         # the layer guard

    def test_emit_test_drops_each_premise_of_a_conjunction(self):
        ex = self.examples(ld.emit_test(ladder5([edge(["a", "c", "d"], "e", "w_conj")]), index()))
        self.assertEqual(ex[(("a", "c", "d"), "e")], "derived")
        for src in (("c", "d"), ("a", "d"), ("a", "c")):
            self.assertEqual(ex[(src, "e")], "not derived", src)

    def test_emit_test_fails_on_a_refuted_pair(self):
        d = ladder5([edge(["a"], "b", "w_ab")],
                    fails=[{"from": "a", "to": "c", "witness": "cex", "status": "checked"}])
        self.assertIn("-- a ⇏ c (matrix: refuted by a counterexample)", ld.emit_test(d, index()))

    def test_emit_test_writes_only_predicates_on_one_causality(self):
        d = {"property": [cprop("a"), cprop("e", PC + "E"), cprop("two", CC + "Two"),
                          cprop("far", CC + "Far"), cprop("g", CC + "B", sort="geometry")],
             "implies": [edge(["a"], "e", "w_ab")]}
        text = ld.emit_test(d, index())
        self.assertIn("Causal.Precausality.E C.toPrecausality := by causal_ladder", text)
        self.assertIn("-- no example for two: Causal.Causality.Two is not a predicate on one causality", text)
        self.assertIn("-- no example for far: Causal.Causality.Far lives in Causal.UsesModel", text)
        self.assertNotIn("for g:", text)                          # another sort: not a test subject
        self.assertNotIn("Causal.Causality.B", text)
        imports = [x for x in text.splitlines() if x.startswith("import ")]
        self.assertEqual(imports, ["import Causal.Ladder.Rules", "import Causal.Base"])

    def test_lean_index_reads_namespaces_imports_and_signatures(self):
        import tempfile
        with tempfile.TemporaryDirectory() as root:
            os.makedirs(os.path.join(root, "Causal", "Sub"))
            foo = os.path.join(root, "Causal", "Sub", "Foo.lean")
            bar = os.path.join(root, "Causal", "Bar.lean")
            with open(foo, "w") as fh:
                fh.write(
                    "import Causal.Bar\nimport Mathlib.Topology.Basic\n\n"
                    "/-! # Foo\ntheorem notADecl : True -/\n"
                    "namespace Causal\nnamespace Causality\nvariable (C : Causality M)\n"
                    "def Prop1 : Prop := True\n"
                    "-- theorem commented : True\n"
                    "@[simp, aesop safe (rule_sets := [X])] theorem Prop1.toTwo (h : C.Prop1) : True := trivial\n"
                    "section Inner\n"
                    "def Prop2 (D : Precausality M)\n    (U : Opens M) : Prop :=\n  True\n"
                    "end Inner\n"
                    "theorem _root_.rootThm : True := trivial\n"
                    "end Causality\n"
                    "def Causality.Prop3 {M : Type*} [TopologicalSpace M] (C : Causality M) : Prop := True\n"
                    "end Causal\n")
            with open(bar, "w") as fh:
                fh.write("namespace Causal.Bar\ndef baz : Nat := 0\nend Causal.Bar\n")
            ix = ld.lean_index(root)
        self.assertEqual(ix["imports"], {"Causal.Sub.Foo": ["Causal.Bar"], "Causal.Bar": []})
        self.assertEqual(ix["decls"], {"Causal.Causality.Prop1": "Causal.Sub.Foo",
                                       "Causal.Causality.Prop1.toTwo": "Causal.Sub.Foo",
                                       "Causal.Causality.Prop2": "Causal.Sub.Foo",
                                       "rootThm": "Causal.Sub.Foo",
                                       "Causal.Causality.Prop3": "Causal.Sub.Foo",
                                       "Causal.Bar.baz": "Causal.Bar"})
        self.assertEqual(ix["sigs"]["Causal.Causality.Prop1"], ([], "Prop"))
        self.assertEqual(ix["sigs"]["Causal.Causality.Prop2"], (["D : Precausality M", "U : Opens M"], "Prop"))
        self.assertEqual(ix["sigs"]["Causal.Causality.Prop3"], (["C : Causality M"], "Prop"))
        self.assertEqual(ix["sigs"]["Causal.Bar.baz"], ([], "Nat"))

    def test_shipped_index_resolves_the_ladder(self):
        ix, d = ld.lean_index(), ld.load()
        names = [p["lean"] for p in d["property"]] + [
            e["witness"] for k in ("implies", "fails", "consequence") for e in d.get(k, [])]
        self.assertEqual([n for n in names if n not in ix["decls"]], [])

    def test_shipped_rules_and_tests_are_generated(self):
        """Causal/Ladder/Rules.lean and Test.lean are emit-lean's output, never edited by hand:
        after a change to programme/ladder.toml, run `python3 tools/ladder.py emit-lean`."""
        ix, d = ld.lean_index(), ld.load()
        for path, text in ((ld.RULES, ld.emit_lean(d, ix)), (ld.TEST, ld.emit_test(d, ix))):
            with open(path, encoding="utf-8") as fh:
                self.assertEqual(fh.read(), text, "%s is stale or hand-edited: run "
                                 "python3 tools/ladder.py emit-lean" % os.path.relpath(path, ROOT))



class LadderArgs(unittest.TestCase):
    """T-tool-ladder-emit-args (kb/0252): an argument a subcommand does not take is refused (exit 2),
    and -h/--help prints the usage, before anything is read or written. Under the old main, which
    read only --file, `emit-lean --help` and `emit-lean --bogus` rewrote Rules.lean and Test.lean:
    the mtime checks below fail on it."""
    TOOL = os.path.join(ROOT, "tools", "ladder.py")

    def run_tool(self, *args):
        return subprocess.run([sys.executable, "-B", self.TOOL, *args], capture_output=True, text=True)

    def stamps(self):
        return [os.stat(p).st_mtime_ns for p in (ld.RULES, ld.TEST)]

    def test_help_writes_nothing(self):
        before = self.stamps()
        for args in (("emit-lean", "--help"), ("emit-lean", "-h"), ("--help",), ("check", "-h")):
            r = self.run_tool(*args)
            self.assertEqual(r.returncode, 0, (args, r.stderr))
            self.assertIn("python3 tools/ladder.py emit-lean", r.stdout)
        self.assertEqual(self.stamps(), before)

    def test_unknown_argument_is_refused_and_writes_nothing(self):
        before = self.stamps()
        for args in (("emit-lean", "--bogus"), ("emit-lean", "--file", "x"), ("check", "--nope"),
                     ("matrix", "extra"), ("frobnicate",), ("check", "--file")):
            r = self.run_tool(*args)
            self.assertEqual(r.returncode, 2, (args, r.stdout, r.stderr))
        self.assertEqual(self.stamps(), before)

    def test_dry_run_writes_nothing(self):
        before = self.stamps()
        r = self.run_tool("emit-lean", "--dry-run")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertRegex(r.stdout, r"Rules\.lean (unchanged|would change)")
        self.assertEqual(self.stamps(), before)

    def test_parse_args(self):
        self.assertEqual(ld.parse_args(["check", "--file", "f.toml"]), ("check", {"--file": "f.toml"}))
        self.assertEqual(ld.parse_args(["emit-lean", "--dry-run"]), ("emit-lean", {"--dry-run": True}))
        self.assertEqual(ld.parse_args(["dot"]), ("dot", {}))


LABELS = {"def:x"}


def chk(d, names=NAMES, labels=LABELS):
    return ld.check(d, names, labels)


def imp(frm, to, w="a_to_b", **kw):
    d = {"from": frm, "to": to, "witness": w, "status": "checked"}
    d.update(kw)
    return d


def has(errs, text):
    return any(text in e for e in errs)


class LadderStanding(unittest.TestCase):
    """`standing`: separation and countability hypotheses, read by the closure against the ambient
    (ETT's spacetimes: T2, second countable), and a counterexample read on its own space."""

    def test_standing_within_the_ambient_is_implied(self):
        d = lad(implies=[imp(["a"], "b", standing=["T1"])])
        self.assertEqual(chk(d), [])
        self.assertEqual(ld.matrix(d)[("a", "b")], "implied")      # T1 follows from the ambient T2

    def test_standing_beyond_the_ambient_is_implied_under_standing_only(self):
        d = lad(implies=[imp(["a"], "b", standing=["connected"])])
        self.assertEqual(chk(d), [])
        self.assertEqual(ld.matrix(d)[("a", "b")], "implied-standing")
        s = ld.summary(d)
        self.assertEqual((s["classified"], s["implied_standing"]), (0, 1))

    def test_declared_ambient(self):
        d = lad(implies=[imp(["a"], "b", standing=["T2"])], ambient={"standing": ["T1"]})
        self.assertEqual(chk(d), [])
        self.assertEqual(ld.matrix(d)[("a", "b")], "implied-standing")
        d["ambient"] = {"standing": ["metrizable"]}                # metrizable gives T2
        self.assertEqual(ld.matrix(d)[("a", "b")], "implied")
        d["ambient"] = {"standing": ["Hausdorff"]}
        self.assertTrue(has(chk(d), "ambient: unknown standing word 'Hausdorff'"))
        d["ambient"] = {"standing": ["T2"], "label": "def:y"}
        self.assertTrue(has(chk(d), "ambient: label def:y is not a label"))

    def test_legacy_under_is_chained_as_before(self):
        d = lad(implies=[imp(["a"], "b", under="M is T1 ([T1Space M])")])
        self.assertEqual(chk(d), [])
        self.assertEqual(ld.matrix(d)[("a", "b")], "implied")

    def test_r1_is_in_the_ambient(self):
        # T-tool-ladder-r1-standing: Mathlib's T2Space.r1Space and RegularSpace's R1Space instance
        self.assertIn("R1", ld.vocab_closure(ld.AMBIENT))
        self.assertIn("R1", ld.vocab_closure(["regular"]))
        self.assertNotIn("R1", ld.vocab_closure(["T1"]))
        d = lad(implies=[imp(["a"], "b", standing=["R1", "locally_compact"])])
        self.assertEqual(chk(d), [])
        self.assertEqual(ld.matrix(d)[("a", "b")], "implied-standing")   # locally_compact is not ambient
        d = lad(implies=[imp(["a"], "b", standing=["R1"])])
        self.assertEqual(ld.matrix(d)[("a", "b")], "implied")            # R1 follows from the ambient T2

    def test_unknown_standing_word_fails(self):
        self.assertTrue(has(chk(lad(implies=[imp(["a"], "b", standing=["Hausdorff"])])),
                            "unknown standing word 'Hausdorff'"))

    def test_standing_must_be_a_list(self):
        self.assertTrue(has(chk(lad(implies=[imp(["a"], "b", standing="T1")])), "standing must be a list"))

    def test_counterexample_is_read_on_its_space(self):
        # b ⇒ c on Hausdorff spaces. A counterexample with a and without c, one of ETT's spacetimes,
        # lacks b too; a non-Hausdorff one (space T1, a branching line) says nothing of b.
        imps = [imp(["b"], "c", "B.toC", standing=["T2"])]
        f = {"from": "a", "to": "c", "witness": "cex_a_not_c", "status": "checked"}
        self.assertEqual(ld.matrix(lad(implies=imps, fails=[f]))[("a", "b")], "fails")
        d = lad(implies=imps, fails=[dict(f, space=["T1"])])
        self.assertEqual(chk(d), [])
        self.assertEqual(ld.matrix(d)[("a", "b")], "unknown")
        self.assertEqual(ld.matrix(d)[("a", "c")], "fails-off")   # a T1 space is no ETT spacetime
        self.assertTrue(has(chk(lad(implies=imps, fails=[dict(f, space=["hausdorff"])])),
                            "unknown space word 'hausdorff'"))

    def test_a_counterexample_off_the_ambient_refutes_nothing_on_it(self):
        # T-tool-ladder-space: the vee (three points, T0 and not T1) is absolutely minimal, locally
        # push-up and not push-up, while absolutely_minimal ∧ locally_push_up ⇒ push_up holds on every
        # T1 space; it must not make a ⇏ c `fails` on ETT's spacetimes.
        imps = [imp(["a", "b"], "c", "B.toC", standing=["T1"])]
        vee = {"from": ["a", "b"], "to": "c", "witness": "cex_a_not_c", "status": "checked", "space": ["T0"]}
        d = lad(implies=imps, fails=[vee])
        self.assertEqual(chk(d), [])
        m = ld.matrix(d)
        self.assertEqual((m[("a", "c")], m[("b", "c")]), ("fails-off", "fails-off"))
        self.assertEqual(ld.off_spaces(d, "a", "c"), [("T0",)])
        s = ld.summary(d)
        self.assertEqual(s["fails_off"], 2)
        self.assertEqual(s["classified"], sum(1 for v in m.values() if v in ld.CLASSIFIED))
        self.assertNotIn(("a", "c"), ld.refuted(d))
        self.assertIn(("a", "c"), ld.refuted(d, off=True))
        # an [[open]] entry for a pair refuted only off the ambient stays legal
        self.assertEqual(chk(dict(d, open=[{"from": "a", "to": "c", "note": "x"}])), [])
        # the same counterexample with no space, or a space implying the ambient's words, is on it
        for sp in (None, ["T2", "second_countable"], ["metrizable", "second_countable"]):
            f = {k: v for k, v in vee.items() if k != "space"}
            if sp:
                f["space"] = sp
            e = lad(implies=[imp(["a", "b"], "c", "B.toC", standing=["connected"])], fails=[f])
            self.assertEqual(ld.matrix(e)[("a", "c")], "fails", sp)
            self.assertTrue(has(chk(dict(e, open=[{"from": "a", "to": "c", "note": "x"}])), "already settled"), sp)

    def test_a_counterexample_is_read_backwards_through_a_conjunctive_edge(self):
        # T-tool-ladder-py-2: a ∧ b ⇒ c; a counterexample with a and without c lacks b
        imps = [imp(["a", "b"], "c", "B.toC")]
        f = {"from": "a", "to": "c", "witness": "cex_a_not_c", "status": "checked"}
        d = lad(implies=imps, fails=[f])
        self.assertEqual(chk(d), [])
        self.assertEqual(ld.matrix(d)[("a", "b")], "fails")
        has_, lacks = ld.counterexample(d, f)
        self.assertEqual((has_, lacks & {"b", "c"}), ({"a"}, {"b", "c"}))
        # an [[open]] entry for the pair is now settled
        self.assertTrue(has(chk(dict(d, open=[{"from": "a", "to": "b", "note": "x"}])), "already settled"))
        # an edge invalid on the counterexample's space is not read backwards
        e = lad(implies=[imp(["a", "b"], "c", "B.toC", standing=["T2"])], fails=[dict(f, space=["T1"])])
        self.assertNotEqual(ld.matrix(e)[("a", "b")], "fails")

    def test_a_fact_holds_on_every_space_of_its_sort(self):
        # T-tool-ladder-py-2: a premise-free fact (every local model is rigid) classifies each pair
        # into it implied, and a counterexample lacking it is a contradiction
        fact = {"property": "c", "witness": "B.toC", "status": "checked"}
        d = lad(implies=[], fact=[fact])
        self.assertEqual(chk(d), [])
        m = ld.matrix(d)
        self.assertEqual((m[("a", "c")], m[("b", "c")], m[("c", "a")]), ("implied", "implied", "unknown"))
        f = {"from": "a", "to": "c", "witness": "cex_a_not_c", "status": "checked"}
        self.assertTrue(has(chk(dict(d, fails=[f])), "contradiction"))
        # a fact with standing beyond the ambient is implied under standing only
        e = lad(implies=[], fact=[dict(fact, standing=["connected"])])
        self.assertEqual(ld.matrix(e)[("a", "c")], "implied-standing")
        self.assertEqual(ld.needed_standing(("a",), "c", ld.edges_on(e, None) + ld.fact_edges(e, "a"),
                                            ld.ambient(e)), ["connected"])
        self.assertEqual(chk(dict(e, fails=[f])), [])            # not a contradiction on the ambient
        # schema
        self.assertTrue(has(chk(lad(fact=[dict(fact, property="zz")])), "unknown property 'zz'"))
        self.assertTrue(has(chk(lad(fact=[dict(fact, witness="nope")])), "witness not found"))
        self.assertTrue(has(chk(lad(fact=[dict(fact, status="maybe")])), "status must be one of"))
        self.assertTrue(has(chk(lad(fact=[dict(fact, sideways=1)])), "unknown key 'sideways'"))

    def test_a_contradiction_off_the_ambient_is_still_one(self):
        # check reads every counterexample on its own space, on the ambient or off it
        f = {"from": "a", "to": "b", "witness": "cex_a_not_c", "status": "checked", "space": ["T0"]}
        self.assertTrue(has(chk(lad(fails=[f])), "contradiction"))

    def test_contradiction_is_read_on_the_counterexample_space(self):
        imps = [imp(["a"], "c", standing=["T2"])]
        f = {"from": "a", "to": "c", "witness": "cex_a_not_c", "status": "checked"}
        self.assertTrue(has(chk(lad(implies=imps, fails=[f])), "contradiction"))
        self.assertEqual(chk(lad(implies=imps, fails=[dict(f, space=["T1"])])), [])

    def test_refuted_with_a_given_closure(self):
        # the reading of older callers (reports/blueprint/build.py): one closure for every counterexample
        d = lad(fails=[{"from": "a", "to": "c", "witness": "cex_a_not_c", "status": "checked"}])
        self.assertEqual(ld.refuted(d, ld.closure(d)), {("a", "c"), ("b", "c")})
        self.assertEqual(ld.refuted(d, ld.closure(d)), ld.refuted(d))

    def test_needed_standing_is_irredundant_and_closed(self):
        es = [imp(["a"], "b", standing=["T1"]), imp(["b"], "c", standing=["T2", "second_countable"])]
        self.assertEqual(ld.needed_standing(("a",), "b", es), ["T1"])
        self.assertEqual(ld.needed_standing(("a",), "c", es), ["T2", "second_countable"])
        self.assertEqual(ld.vocab_closure(["T2", "second_countable"]),
                         {"T0", "T1", "R1", "T2", "second_countable", "first_countable", "separable"})


class LadderNames(unittest.TestCase):
    """Lean names resolve namespace-exactly: a declared full name, not a dotted suffix."""

    def test_resolution_is_namespace_exact(self):
        full = "Causal.Causality.StronglyCausal.isCausal"
        self.assertTrue(ld.resolves(full, {full}))
        for n in ("StronglyCausal.isCausal", "isCausal", "Causal.Other.StronglyCausal.isCausal",
                  "X." + full):
            self.assertFalse(ld.resolves(n, {full}), n)
        self.assertFalse(ld.resolves(full, {"StronglyCausal.isCausal"}))   # the old suffix rule

    def test_check_refuses_suffix_names(self):
        d = lad(implies=[imp(["a"], "b", "Causal.a_to_b")])
        self.assertTrue(has(chk(d), "witness not found"))
        d = lad()
        d["property"][0]["lean"] = "a"                                        # P.a is declared
        self.assertTrue(has(chk(d), "Lean definition a not found"))

    def test_lean_names_are_full_names(self):
        with tempfile.TemporaryDirectory() as root:
            os.makedirs(os.path.join(root, "Causal"))
            with open(os.path.join(root, "Causal", "A.lean"), "w") as fh:
                fh.write("namespace Causal.Causality\n-- theorem commented : True\n"
                         "theorem StronglyCausal.isCausal : True := trivial\nend Causal.Causality\n")
            names = ld.lean_names(root)
        self.assertEqual(names, {"Causal.Causality.StronglyCausal.isCausal"})


class LadderSchema(unittest.TestCase):
    """Unknown keys and tables, conjunctive `at`, labels against papers/ett's ledger."""

    def test_unknown_key_fails(self):
        self.assertTrue(has(chk(lad(implies=[imp(["a"], "b", standnig=["T1"])])), "unknown key 'standnig'"))

    def test_unknown_table_fails(self):
        self.assertTrue(has(chk(lad(implication=[imp(["a"], "b")])), "unknown table 'implication'"))

    def test_a_table_of_the_wrong_shape_fails(self):
        self.assertTrue(has(chk({"property": prop("a")}), "property: must be an array of tables"))
        self.assertTrue(has(chk(lad(implies=["a"])), "implies: must be an array of tables"))

    def test_consequence_at_is_an_id_or_a_conjunction(self):
        c = {"statement": "s", "witness": "a_to_b", "status": "checked"}
        self.assertEqual(chk(lad(consequence=[dict(c, at="a")])), [])
        self.assertEqual(chk(lad(consequence=[dict(c, at=["a", "c"])])), [])
        self.assertTrue(has(chk(lad(consequence=[dict(c, at=["a", "zz"])])), "unknown property 'zz'"))
        self.assertTrue(has(chk(lad(consequence=[dict(c, at=[])])), "missing at"))
        self.assertTrue(has(chk(lad(consequence=[dict(c, at=[1])])), "at must be an id or a list"))
        self.assertTrue(has(chk(lad(consequence=[dict(c, at=["a", "a"])])), "repeated"))

    def test_label_is_an_ett_label(self):
        d = lad()
        d["property"][0]["label"] = "def:x"
        self.assertEqual(chk(d), [])
        d["property"][0]["label"] = "def:y"
        self.assertTrue(has(chk(d), "label def:y is not a label of papers/ett/ledger/ledger.json"))

    def test_label_without_the_ett_ledger_fails(self):
        d = lad()
        d["property"][0]["label"] = "def:x"
        saved, ld.ETT_LEDGER = ld.ETT_LEDGER, os.path.join(ROOT, "no-such-dir", "ledger.json")
        try:
            errs = ld.check(d, NAMES)
        finally:
            ld.ETT_LEDGER = saved
        self.assertTrue(has(errs, "cannot be checked: no ETT ledger"))


class LadderSorts(unittest.TestCase):
    """`sort` read by check and matrix: pairs within one sort are classified, the others ill-typed;
    `fails` with a list `from`."""

    def sorted5(self, **kw):
        d = {"property": [prop("a"), prop("b"), prop("c"), dict(prop("g"), sort="geometry"),
                          dict(prop("h"), sort="geometry")],
             "implies": [imp(["a"], "b")]}
        d.update(kw)
        return d

    def test_cross_sort_pairs_are_ill_typed_and_not_counted(self):
        d = self.sorted5(open=[{"from": "g", "to": "h", "note": "?"}])
        m = ld.matrix(d)
        self.assertEqual((m[("a", "g")], m[("g", "a")], m[("g", "h")]), ("ill-typed", "ill-typed", "open"))
        s = ld.summary(d)
        self.assertEqual((s["pairs"], s["within"], s["ill_typed"], s["classified"]), (20, 8, 12, 2))

    def test_entries_joining_two_sorts_fail(self):
        names = NAMES | {"P.g", "P.h"}
        cases = {"implies": imp(["a"], "g"),
                 "fails": {"from": "a", "to": "g", "witness": "cex_a_not_c", "status": "checked"},
                 "open": {"from": "a", "to": "g", "note": "?"},
                 "consequence": {"at": ["a", "g"], "statement": "s", "witness": "a_to_b", "status": "checked"}}
        self.assertEqual(chk(self.sorted5(), names), [])
        for kind, e in cases.items():
            d = self.sorted5()
            d.setdefault(kind, []).append(e)
            self.assertTrue(has(chk(d, names), "joins two sorts"), kind)

    def test_unknown_sort_fails(self):
        d = lad()
        d["property"][2]["sort"] = "spacetime"
        self.assertTrue(has(chk(d), "sort 'spacetime' is not one of"))

    def test_check_line_is_parseable(self):
        d = self.sorted5()
        line = ld.check_line(ld.summary(d))
        m = re.match(r"ladder: (\d+) properties, (\d+) implications, (\d+) counterexamples, (\d+) consequences; "
                     r"(\d+) of (\d+) ordered pairs classified \(within one sort\), (\d+) ill-typed \(across sorts\), "
                     r"(\d+) implied under standing only, (\d+) refuted off the ambient only, (\d+) transfers$", line)
        self.assertIsNotNone(m, line)
        self.assertEqual([int(x) for x in m.groups()], [5, 1, 0, 0, 1, 8, 12, 0, 0, 0])
        self.assertTrue(ld.check_line(ld.summary(d, ["x", "y"])).endswith("consequences; 2 violation(s)"))

    def five(self, **kw):
        d = {"property": [prop(x) for x in "abcde"], "implies": [imp(["a", "d"], "e")]}
        d.update(kw)
        return d

    def test_fails_with_a_list_from(self):
        f = {"from": ["a", "d"], "to": "c", "witness": "cex_a_not_c", "status": "checked"}
        d = self.five(fails=[f])
        self.assertEqual(chk(d, NAMES | {"P.d", "P.e"}), [])
        m = ld.matrix(d)
        for a in "ade":       # the counterexample has a and d, hence e, and lacks c
            self.assertEqual(m[(a, "c")], "fails", a)
        self.assertEqual(ld.matrix(self.five(fails=[dict(f, **{"from": "a"})]))[("e", "c")], "unknown")

    def test_fails_with_a_list_from_contradiction(self):
        d = self.five(fails=[{"from": ["a", "d"], "to": "e", "witness": "cex_a_not_c", "status": "checked"}])
        self.assertTrue(has(chk(d, NAMES | {"P.d", "P.e"}), "contradiction: counterexample cex_a_not_c has a ∧ d"))
        d = self.five(fails=[{"from": [], "to": "e", "witness": "cex_a_not_c", "status": "checked"}])
        self.assertTrue(has(chk(d, NAMES | {"P.d", "P.e"}), "empty premise"))


class LadderTransfer(unittest.TestCase):
    """[[transfer]]: what a nesting (sort pair) carries between the wider and the narrower causality."""
    NAMES = NAMES | {"P.n", "P.k", "w_tr", "cex_tr"}

    def tl(self, *transfers):
        return {"property": [prop("a"), prop("b"), prop("c"), dict(prop("n"), sort="pair"),
                             dict(prop("k"), sort="pair")],
                "implies": [imp(["a"], "b"), imp(["n"], "k", "B.toC")], "transfer": list(transfers)}

    def w(self, pair="k", prop_="a", **kw):
        d = {"pair": pair, "property": prop_, "witness": "w_tr", "status": "checked"}
        d.update(kw)
        return d

    def c(self, pair="n", prop_="a", **kw):
        d = {"pair": pair, "property": prop_, "counterexample": "cex_tr", "status": "checked"}
        d.update(kw)
        return d

    def errs(self, *transfers):
        return chk(self.tl(*transfers), self.NAMES)

    def test_good_transfers_pass(self):
        self.assertEqual(self.errs(self.w(), self.w(direction="to_wider", narrower=["c"]),
                                   self.c(prop_="c")), [])
        self.assertEqual(ld.summary(self.tl(self.w()))["transfers"], 1)

    def test_transfer_sorts(self):
        self.assertTrue(has(self.errs(self.w(pair="a")), "pair a is of sort causality, not pair"))
        self.assertTrue(has(self.errs(self.w(prop_="n")), "property n is of sort pair, not causality"))
        self.assertTrue(has(self.errs(self.w(narrower=["k"])), "narrower id k is of sort pair"))
        self.assertTrue(has(self.errs(self.w(wider=["zz"])), "unknown property 'zz'"))

    def test_transfer_needs_exactly_one_of_witness_and_counterexample(self):
        self.assertTrue(has(self.errs(self.w(counterexample="cex_tr")), "exactly one of witness"))
        bare = self.w()
        del bare["witness"]
        self.assertTrue(has(self.errs(bare), "exactly one of witness"))
        self.assertTrue(has(self.errs(self.w(witness="tr")), "witness not found"))

    def test_transfer_direction(self):
        self.assertTrue(has(self.errs(self.w(direction="down")), "direction must be one of"))

    def test_transfer_vacuous(self):
        self.assertTrue(has(self.errs(self.w(narrower=["a"])), "vacuous"))
        self.assertEqual(self.errs(self.w(wider=["c"])), [])

    def test_transfer_contradiction(self):
        # the counterexample is ≤-nested along n, hence along k (n ⇒ k): the proved transfer applies
        self.assertTrue(has(self.errs(self.w(), self.c()), "contradiction: transfer w_tr"))
        self.assertEqual(self.errs(self.w(pair="n"), self.c(pair="k")), [])        # k does not give n
        self.assertEqual(self.errs(self.w(narrower=["c"]), self.c()), [])         # the target lacks c
        self.assertTrue(has(self.errs(self.w(narrower=["c"]), self.c(narrower=["c"])), "contradiction"))
        self.assertEqual(self.errs(self.w(), self.c(direction="to_wider")), [])   # the other direction
        self.assertEqual(self.errs(self.w(standing=["T2"]), self.c(space=["T1"])), [])
        self.assertTrue(has(self.errs(self.w(standing=["T2"]), self.c()), "contradiction"))
        # T-tool-ladder-py-2: a transfer proved only under a condition in words is conditional, kept
        # out of the contradiction check (the counterexample need not meet the condition)
        self.assertEqual(self.errs(self.w(under="closed diamonds"), self.c()), [])

    def test_transfer_counterexample_whose_target_has_the_property(self):
        self.assertTrue(has(self.errs(self.c(prop_="b", narrower=["a"])), "its target has a, hence b"))

    def test_transfer_fields_of_the_other_kind(self):
        self.assertTrue(has(self.errs(self.w(space=["T1"])), "space is a counterexample's field"))
        self.assertTrue(has(self.errs(self.c(standing=["T1"])), "standing is a witness's field"))


class LadderEmitStanding(unittest.TestCase):
    """emit-lean: standing edges are rules whose tests carry the instances; an edge with a property
    without a Lean form is skipped."""

    def test_emit_skips_an_edge_with_a_formless_property(self):
        d = {"property": [cprop("a"), cprop("two", CC + "Two"), cprop("far", CC + "Far")],
             "implies": [edge(["a"], "two", "w_ab"), edge(["a"], "far", "w_bc")]}
        out = ld.emit_lean(d, index())
        self.assertNotIn("attribute", out)
        self.assertIn("-- skipped w_ab (a ⇒ two): no Lean form: two (Causal.Causality.Two is not a "
                      "predicate on one causality", out)
        self.assertIn("-- skipped w_bc (a ⇒ far): no Lean form: far (Causal.Causality.Far lives in "
                      "Causal.UsesModel, which imports a model)", out)

    def test_emit_standing_edge_is_a_rule(self):
        out = ld.emit_lean(ladder5([edge(["a"], "b", "w_ab", standing=["T1"])]), index())
        self.assertIn("-- a ⇒ b (standing: T1)\n" + FWD + "w_ab\n", out)

    def test_emit_skips_standing_with_under_and_unknown_words(self):
        out = ld.emit_lean(ladder5([edge(["a"], "b", "w_ab", standing=["T1"], under="local push-up"),
                                    edge(["b"], "c", "w_bc", standing=["Hausdorff"])]), index())
        self.assertNotIn("attribute", out)
        self.assertIn("-- skipped w_ab (a ⇒ b): under: local push-up", out)
        self.assertIn("-- skipped w_bc (b ⇒ c): standing: Hausdorff not in the vocabulary", out)

    def test_emit_test_carries_the_instances(self):
        d = ladder5([edge(["a"], "b", "w_ab", standing=["T1"]),
                     edge(["b"], "c", "w_bc", standing=["T2", "second_countable"]), edge(["c"], "d", "w_geo")])
        text = ld.emit_test(d, index())
        A, B, C_, D = ("Causal.Causality.%s C" % x for x in "ABCD")
        self.assertIn("-- a ⇒ b (standing: T1)\nexample [T1Space M] (_h0 : %s) : %s := by causal_ladder" % (A, B), text)
        self.assertIn("-- a ⇒ d (standing: T2, second_countable)\nexample [T2Space M] [SecondCountableTopology M] "
                      "(_h0 : %s) : %s := by causal_ladder" % (A, D), text)
        self.assertIn("-- c ⇒ d\nexample (_h0 : %s) : %s := by causal_ladder" % (C_, D), text)
        self.assertIn("-- a ⇏ b (standing dropped: T1)\nexample (_h0 : %s) : True := by\n"
                      "  fail_if_success have : %s := by causal_ladder" % (A, B), text)
        self.assertIn("-- b ⇏ d (standing dropped: T2, second_countable)", text)
        ex = LadderEmit.examples(None, text)
        self.assertEqual(ex[(("a",), "e")], "not derived")

    def test_emit_test_conjunction_with_standing(self):
        text = ld.emit_test(ladder5([edge(["a", "d"], "e", "w_conj", standing=["T1"])]), index())
        self.assertIn("-- a ∧ d ⇒ e (standing: T1)\nexample [T1Space M] (_h0 : Causal.Causality.A C) "
                      "(_h1 : Causal.Causality.D C) : Causal.Causality.E C := by causal_ladder", text)
        self.assertIn("-- d ⇏ e (a dropped from w_conj)\nexample [T1Space M] (_h0 : Causal.Causality.D C) : True", text)
        self.assertIn("-- a ∧ d ⇏ e (standing dropped: T1)\nexample (_h0 : Causal.Causality.A C) "
                      "(_h1 : Causal.Causality.D C) : True", text)


APPLY = "attribute [aesop safe apply (rule_sets := [CausalLadder])] "


def findex():
    """index() with the theorems a [[fact]] can name (tsigs), a module importing Causal.Ladder.Rules
    (Causal.Down, through Causal.Mid2), and Causal.Ladder.Dual."""
    ix = index()
    ix["decls"].update({"w_fact": "Causal.Base", "w_factD": "Causal.Base", "w_two": "Causal.Base",
                        "w_none": "Causal.Base", "w_down": "Causal.Down", "w_cyc": "Causal.Down",
                        "w_fmodel": "Causal.UsesModel"})
    ix["tsigs"] = {"w_fact": (["C : Causality M"], "C.C"), "w_factD": (["D : Causal.Causality M"], "D.C"),
                   "w_two": (["C : Causality M", "U : Opens M"], "C.C"), "w_none": ([], "C.C"),
                   "w_down": (["C : Causality M"], "C.C"), "w_fmodel": (["C : Causality M"], "C.C"),
                   "w_ab": ([], "C.B"), "w_cyc": ([], "C.B")}
    ix["imports"].update({"Causal.Down": ["Causal.Mid2"], "Causal.Mid2": ["Causal.Ladder.Rules"],
                          "Causal.Ladder.Rules": ["Causal.Ladder.Basic"], "Causal.Ladder.Basic": [],
                          "Causal.Ladder.Dual": ["Causal.Ladder.Basic", "Causal.Base"]})
    return ix


def fact(p, w, **kw):
    d = {"property": p, "witness": w, "status": "checked"}
    d.update(kw)
    return d


class LadderEmitFacts(unittest.TestCase):
    """emit-lean (T-tac-ladder-integration): Rules.lean imports Causal.Ladder.Dual; a [[fact]] is a
    safe apply rule under its standing (and forward, with the pattern of its causality, when an
    emitted edge reads it); a fact whose witness's module imports Rules is registered in Test.lean
    only; Test.lean derives a fact with exactly its standing and not with any word dropped."""

    def test_fact_is_an_apply_rule_under_its_standing(self):
        out = ld.emit_lean(ladder5([edge(["a"], "b", "w_ab")], fact=[fact("c", "w_fact", standing=["T1"])]),
                           findex())
        self.assertIn("-- fact: c (standing: T1)\n" + APPLY + "w_fact\n", out)
        self.assertNotIn("forward (pattern", out)                # nothing reads c
        self.assertNotIn("\n-- skipped", out)

    def test_fact_read_by_an_edge_is_also_forward_on_its_binder(self):
        d = ladder5([edge(["c", "d"], "e", "w_conj")], fact=[fact("c", "w_factD")])
        out = ld.emit_lean(d, findex())
        self.assertIn("-- fact: c, a premise above: also forward\n" + APPLY + "w_factD\n"
                      "attribute [aesop safe forward (pattern := D) (rule_sets := [CausalLadder])] w_factD\n", out)

    def test_fact_skips(self):
        d = ladder5([], fact=[fact("a", "w_two"), fact("b", "w_none"), fact("c", "w_ab"),
                              fact("d", "w_fmodel"), fact("e", "nowhere"), fact("zz", "w_fact"),
                              fact("a", "w_fact", standing=["Hausdorff"]), fact("b", "w_fact", status="seed")])
        d["property"].append(cprop("g", sort="geometry"))
        d["property"].append(cprop("two", CC + "Two"))
        d["fact"] += [fact("g", "w_fact"), fact("two", "w_fact")]
        out = ld.emit_lean(d, findex())
        self.assertNotIn("attribute", out)
        for line in ("-- skipped fact w_two (a): shape: w_two does not take exactly one explicit causality",
                     "-- skipped fact w_none (b): shape: w_none does not take exactly one explicit causality "
                     "(explicit binders none)",
                     "-- skipped fact w_ab (c): shape: w_ab does not take exactly one explicit causality",
                     "-- skipped fact w_fmodel (d): layer: w_fmodel lives in Causal.UsesModel, which imports a model",
                     "-- skipped fact nowhere (e): not found:",
                     "-- skipped fact w_fact (zz): not a property of the ladder",
                     "-- skipped fact w_fact (a): standing: Hausdorff not in the vocabulary",
                     "-- skipped fact w_fact (g): sort: g is not of the sort causality",
                     "-- skipped fact w_fact (two): no Lean form: two"):
            self.assertIn(line, out)
        self.assertNotIn("(b): standing", out)                   # a seed fact is ignored
        self.assertEqual(len([x for x in out.splitlines() if x.startswith("-- skipped fact")]), 9)
        # a theorem's name is not enough: a def of that name is not a witness
        self.assertEqual(ld.fact_binder("Causal.Causality.A", findex())[0], None)

    def test_a_cycle_skips_an_edge_and_sends_a_fact_to_test(self):
        d = ladder5([edge(["a"], "b", "w_cyc")], fact=[fact("c", "w_down", standing=["T1", "second_countable"])])
        ix = findex()
        out = ld.emit_lean(d, ix)
        self.assertNotIn("attribute", out)
        self.assertNotIn("import Causal.Down", out)
        self.assertIn("-- skipped w_cyc (a ⇒ b): cycle: w_cyc lives in Causal.Down, which imports "
                      "Causal.Ladder.Rules (Causal.Down → Causal.Mid2 → Causal.Ladder.Rules)", out)
        self.assertIn("-- skipped fact w_down (c): cycle: w_down lives in Causal.Down, which imports "
                      "Causal.Ladder.Rules (Causal.Down → Causal.Mid2 → Causal.Ladder.Rules); "
                      "Causal.Ladder.Test registers it locally", out)
        text = ld.emit_test(d, ix)
        self.assertIn("import Causal.Down\n", text)
        main, local = text.split("/-! ## Facts whose witness's module imports")
        self.assertNotIn("local aesop", main)
        C3 = "Causal.Causality.C C"
        # the shipped tactic lacks it, even with its standing
        self.assertIn("-- ⊤ ⇏ c (a [[fact]] whose rule is not in Causal.Ladder.Rules: Causal.Down imports it)\n"
                      "example [T1Space M] [SecondCountableTopology M] : True := by\n"
                      "  fail_if_success have : %s := by causal_ladder" % C3, main)
        self.assertIn("-- a ⇏ c (matrix: implied through a [[fact]] whose rule is not in Causal.Ladder.Rules", main)
        # registered locally, inside its own section, and tested there
        self.assertTrue(local.rstrip().endswith("end\n\nend"))
        self.assertIn("attribute [local aesop safe apply (rule_sets := [CausalLadder])] w_down\n", local)
        self.assertIn("-- a ⇒ c (standing: T1, second_countable)\nexample [T1Space M] [SecondCountableTopology M] "
                      "(_h0 : Causal.Causality.A C) : %s := by causal_ladder" % C3, local)
        self.assertIn("-- ⊤ ⇒ c (standing: T1, second_countable)\nexample [T1Space M] [SecondCountableTopology M] "
                      ": %s := by causal_ladder" % C3, local)
        self.assertIn("-- ⊤ ⇒ c of C.dual (standing: T1, second_countable)\nexample [T1Space M] "
                      "[SecondCountableTopology M] : Causal.Causality.C C.dual := by causal_ladder", local)
        self.assertIn("-- ⊤ ⇏ c (standing dropped: T1, second_countable)\nexample : True := by\n", local)
        self.assertIn("-- ⊤ ⇏ c (standing dropped: T1, of w_down)\nexample [SecondCountableTopology M] : True", local)
        self.assertIn("-- ⊤ ⇏ c (standing dropped: second_countable, of w_down)\nexample [T1Space M] : True", local)

    def test_rules_imports_dual_unless_it_is_a_cycle(self):
        d = ladder5([edge(["a"], "b", "w_ab")])
        ix = findex()
        out = ld.emit_lean(d, ix)
        self.assertEqual([x for x in out.splitlines() if x.startswith("import ")],
                         ["import Causal.Ladder.Basic", "import Causal.Ladder.Dual", "import Causal.Base"])
        self.assertIn("This module imports `Causal.Ladder.Dual`", out)
        ix["imports"]["Causal.Ladder.Dual"] = ["Causal.Mid2"]
        out = ld.emit_lean(d, ix)
        self.assertNotIn("import Causal.Ladder.Dual", out)
        self.assertNotIn("This module imports `Causal.Ladder.Dual`", out)
        self.assertIn("-- not imported: Causal.Ladder.Dual imports Causal.Ladder.Rules (Causal.Ladder.Dual → "
                      "Causal.Mid2 → Causal.Ladder.Rules)", out)
        self.assertNotIn("Causal.Ladder.Dual", ld.emit_lean(d, index()))   # no such module: no import

    def test_emit_test_derives_a_shipped_fact_with_exactly_its_standing(self):
        d = ladder5([edge(["c", "d"], "e", "w_conj", standing=["T1"])],
                    fact=[fact("c", "w_fact", standing=["T2", "second_countable"])])
        text = ld.emit_test(d, findex())
        self.assertNotIn("local aesop", text)
        self.assertIn("-- ⊤ ⇒ c (standing: T2, second_countable)\nexample [T2Space M] "
                      "[SecondCountableTopology M] : Causal.Causality.C C := by causal_ladder", text)
        self.assertIn("-- ⊤ ⇒ c of C.dual (standing: T2, second_countable)", text)
        self.assertIn("-- a ⇒ c (standing: T2, second_countable)", text)
        # the fact feeds the conjunctive edge: d alone gives e, with both standings
        self.assertIn("-- d ⇒ e (standing: T2, second_countable)\nexample [T2Space M] [SecondCountableTopology M] "
                      "(_h0 : Causal.Causality.D C) : Causal.Causality.E C := by causal_ladder", text)
        self.assertIn("-- d ⇏ e (standing dropped: T2, second_countable)", text)
        self.assertIn("-- ⊤ ⇏ c (standing dropped: T2, of w_fact)\nexample [SecondCountableTopology M] : True", text)
        self.assertIn("-- ⊤ ⇏ c (standing dropped: second_countable, of w_fact)\nexample [T2Space M] : True", text)
        self.assertNotIn("matrix: implied through a [[fact]]", text)

    def test_emit_test_drops_each_standing_word_of_an_edge(self):
        text = ld.emit_test(ladder5([edge(["b"], "c", "w_bc", standing=["T2", "second_countable"])]), index())
        self.assertIn("-- b ⇏ c (standing dropped: T2, of w_bc)\nexample [SecondCountableTopology M] "
                      "(_h0 : Causal.Causality.B C) : True", text)
        self.assertIn("-- b ⇏ c (standing dropped: second_countable, of w_bc)\nexample [T2Space M] "
                      "(_h0 : Causal.Causality.B C) : True", text)
        one = ld.emit_test(ladder5([edge(["b"], "c", "w_bc", standing=["T1"])]), index())
        self.assertNotIn(", of w_bc)", one)                      # one word: the bare drop says it all

    def test_lean_index_reads_theorem_signatures(self):
        with tempfile.TemporaryDirectory() as root:
            os.makedirs(os.path.join(root, "Causal"))
            with open(os.path.join(root, "Causal", "Fact.lean"), "w") as fh:
                fh.write("namespace Causal\nnamespace Causality\n"
                         "theorem holds [T1Space M] [SecondCountableTopology M]\n    (C : Causality M) : "
                         "C.CurvesExtend :=\n  sorry\n"
                         "lemma two (C : Causality M) (W : Opens M) : C.P W := sorry\n"
                         "def NotAThm (C : Causality M) : Prop := True\n"
                         "end Causality\nend Causal\n")
            ix = ld.lean_index(root)
        self.assertEqual(ix["tsigs"]["Causal.Causality.holds"], (["C : Causality M"], "C.CurvesExtend"))
        self.assertEqual(ix["tsigs"]["Causal.Causality.two"], (["C : Causality M", "W : Opens M"], "C.P W"))
        self.assertNotIn("Causal.Causality.NotAThm", ix["tsigs"])
        self.assertNotIn("Causal.Causality.holds", ix["sigs"])   # lean_form still reads defs only
        self.assertEqual(ld.fact_binder("Causal.Causality.holds", ix), ("C", None))
        self.assertIsNone(ld.fact_binder("Causal.Causality.two", ix)[0])

    def test_import_chain(self):
        imp = {"A": ["B", "C"], "B": ["D"], "C": ["D"], "D": []}
        self.assertEqual(ld.import_chain("A", imp, "D"), ["A", "B", "D"])
        self.assertEqual(ld.import_chain("D", imp, "D"), ["D"])
        self.assertIsNone(ld.import_chain("D", imp, "A"))

    def test_shipped_rules_import_dual_and_the_fact_is_tested(self):
        """On the shipped ladder: Rules imports Dual, and curves_extend's fact is tested: a rule of Rules
        since T-tac-curves-fact-rule, or, if its module ever reaches Rules again, registered locally in
        Test with its standing T1, second countable."""
        ix, d = ld.lean_index(), ld.load()
        rules, test = ld.emit_lean(d, ix), ld.emit_test(d, ix)
        self.assertIn("\nimport Causal.Ladder.Dual\n", rules)
        self.assertIsNone(ld.import_chain(ld.DUAL_MODULE, ix["imports"], ld.RULES_MODULE))
        facts, local, _ = ld.emitted_facts(d, ix)
        for f, mod, *_ in facts + local:
            self.assertIsNone(ld.model_path(mod, ix["imports"]), mod)
        if any(f["property"] == "curves_extend" for f, *_ in local):
            self.assertIn("attribute [local aesop safe apply (rule_sets := [CausalLadder])] "
                          "Causal.Causality.curvesExtend_of_t1_secondCountable", test)
            self.assertIn("example [T1Space M] [SecondCountableTopology M] : Causal.Causality.CurvesExtend C "
                          ":= by causal_ladder", test)
        else:
            self.assertIn(APPLY + "Causal.Causality.curvesExtend_of_t1_secondCountable", rules)


class LadderFixture(unittest.TestCase):
    """tools/fixtures/ladder: each breakage of the shipped ladder fails `check` with its violation."""
    DIR = os.path.join(ROOT, "tools", "fixtures", "ladder")

    def test_each_breakage_fails_with_its_violation(self):
        ns = {"__name__": "ladder_breakages"}
        path = os.path.join(self.DIR, "breakages.py")
        with open(path, encoding="utf-8") as fh:
            exec(compile(fh.read(), path, "exec"), ns)
        with open(ld.FILE, encoding="utf-8") as fh:
            text = fh.read()
        names, labels = ld.lean_names(), ld.ett_labels()
        self.assertEqual(ld.check(tomllib.loads(text), names, labels), [])
        self.assertGreaterEqual(len(ns["BREAKAGES"]), 20)
        for name, (want, _) in ns["BREAKAGES"].items():
            errs = ld.check(tomllib.loads(ns["broken"](text, name)), names, labels)
            self.assertTrue(has(errs, want), (name, want, errs))

    def test_run_sh_bites(self):
        r = subprocess.run(["bash", os.path.join(self.DIR, "run.sh")], capture_output=True, text=True,
                           env={**os.environ, "LEANARTICLES_HUB": ROOT})
        self.assertNotEqual(r.returncode, 0, r.stdout)
        self.assertIn("every breakage fails the check", r.stdout)


def dindex():
    """findex() with time-reversal lemmas of every shape (Causal.Rev), two pair relations (R on an
    open set, L), a geometry def, and lemmas a dual key may not name (in Causal.Down, which imports
    Causal.Ladder.Rules; in Causal.UsesModel; in Causal.Ladder.Dual itself)."""
    ix = findex()
    rev = {"dual_A": ([], "C.dual.A ↔ C.A"), "B.dual": (["h : C.B"], "C.dual.B"),
           "dual_C": ([], "C.dual.C ↔ C.C"), "c_iff": ([], "C.C ↔ C.D ∧ C.dual.D"),
           "mkC": (["hf : C.E", "hp : C.dual.E"], "C.C"),
           "dual_R": ([], "R C.dual C'.dual W ↔ R C C' W"), "dual_L": ([], "L C.dual C'.dual ↔ L C C'"),
           "a_imp_b": (["h : C.A"], "C.B"), "dual_A'": ([], "C.A ↔ C.dual.A")}
    for n, sig in rev.items():
        ix["decls"][CC + n] = "Causal.Rev"
        ix["tsigs"][CC + n] = sig
    for n, mod in (("dual_down", "Causal.Down"), ("dual_far", "Causal.UsesModel"), ("dual_in", "Causal.Ladder.Dual")):
        ix["decls"][CC + n] = mod
        ix["tsigs"][CC + n] = ([], "C.dual.A ↔ C.A")
    ix["decls"].update({CC + "R": "Causal.Base", CC + "L": "Causal.Base", "Causal.CBG.G": "Causal.Base"})
    ix["sigs"].update({CC + "R": (["C C' : Causality M", "W : Opens M"], "Prop"),
                       CC + "L": (["C C' : Causality M"], "Prop"), "Causal.CBG.G": ([], "Prop")})
    ix["imports"]["Causal.Rev"] = ["Causal.Base"]
    return ix


def dladder(**keys):
    """ladder5 with the pair nodes r, l and the geometry node g, the `dual` keys given by id."""
    d = ladder5([edge(["a"], "b", "w_ab"), edge(["c", "d"], "e", "w_conj")])
    d["property"] += [cprop("r", sort="pair"), cprop("l", sort="pair"), cprop("g", "Causal.CBG.G", sort="geometry")]
    for p in d["property"]:
        if p["id"] in keys:
            p["dual"] = keys[p["id"]]
    return d


GOOD = {"a": CC + "dual_A", "b": CC + "B.dual", "c": CC + "dual_C",
        "d": {"introduces": "c", "lemma": CC + "c_iff"}, "e": {"introduces": "c", "lemma": CC + "mkC"},
        "r": CC + "dual_R", "l": CC + "dual_L"}
PAT = "attribute [aesop safe forward (pattern := Causal.Causality.dual C) (rule_sets := [CausalLadder])] "


def dchk(d, ix=None):
    ix = dindex() if ix is None else ix
    return ld.check(d, set(ix["decls"]), LABELS, ix)


class LadderDualKeys(unittest.TestCase):
    """T-tac-ladder-dual-key: the `dual` key of a [[property]] (a two-sided node's time-reversal lemma,
    a one-sided node's introduction), its checks, and the rules and tests emit-lean writes from it."""

    def test_no_key_no_dual_emission(self):
        d = dladder()
        self.assertFalse(ld.has_dual_keys(d))
        self.assertIsNone(ld.emit_dual(d, dindex()))
        self.assertIsNone(ld.emit_dual_test(d, dindex()))
        self.assertEqual(dchk(d), [])

    def test_good_keys_pass(self):
        self.assertEqual(dchk(dladder(**GOOD)), [])
        rev, intro, faults = ld.dual_keys(dladder(**GOOD), dindex())
        self.assertEqual(faults, [])
        self.assertEqual({r["id"]: r["shape"] for r in rev}, {"a": "iff", "b": "imp", "c": "iff", "r": "iff", "l": "iff"})
        self.assertEqual({i["id"]: (i["target"], i["shape"]) for i in intro}, {"d": ("c", "iff"), "e": ("c", "builder")})

    def test_keys_leave_rules_and_test_unchanged_while_dual_is_hand_written(self):
        ix = dindex()                    # Causal.Ladder.Dual is in the tree and not generated
        bare, keyed = dladder(), dladder(**GOOD)
        self.assertFalse(ld.dual_generated(keyed, ix))
        self.assertEqual(ld.emit_lean(keyed, ix), ld.emit_lean(bare, ix))
        self.assertEqual(ld.emit_test(keyed, ix), ld.emit_test(bare, ix))
        self.assertIn("the hand-written time-reversal rules", ld.emit_lean(keyed, ix))

    def test_a_generated_or_absent_dual_is_written_and_imported(self):
        keyed = dladder(**GOOD)
        ix = dindex()
        ix["generated"] = {ld.DUAL_MODULE}
        self.assertTrue(ld.dual_generated(keyed, ix))
        out = ld.emit_lean(keyed, ix)
        self.assertIn("\nimport Causal.Ladder.Dual\n", out)
        self.assertIn("generated\nwith it from the ladder's `dual` keys", out)
        del ix["imports"][ld.DUAL_MODULE]          # removed for the switch: still imported
        self.assertTrue(ld.dual_generated(keyed, ix))
        self.assertIn("\nimport Causal.Ladder.Dual\n", ld.emit_lean(keyed, ix))
        self.assertNotIn("import Causal.Ladder.Dual", ld.emit_lean(dladder(), ix))   # no key, no module

    def test_emit_dual_rules(self):
        out = ld.emit_dual(dladder(**GOOD), dindex())
        self.assertTrue(out.startswith(ld.GENERATED + "\nimport Causal.Ladder.Basic\nimport Causal.Base\n"
                                       "import Causal.Rev\n"))
        self.assertIn("\nnamespace Causal.LadderDual\n", out)
        self.assertTrue(out.endswith("\nend Causal.LadderDual\n"))
        A, B, Cc, D, E = ("Causal.Causality.%s" % x for x in "ABCDE")
        for block in (
                # an iff
                "theorem a_of_dual (h : %s C.dual) : %s C :=\n  %sdual_A.1 h\n"
                "theorem a_dual (h : %s C) : %s C.dual :=\n  %sdual_A.2 h\n%sa_of_dual\n%sa_dual\n" % (
                    A, A, CC, A, A, CC, FWD, PAT),
                # an implication, read at C.dual by the type ascription
                "theorem b_of_dual (h : %s C.dual) : %s C :=\n  (%sB.dual h :)\n"
                "theorem b_dual (h : %s C) : %s C.dual :=\n  %sB.dual h\n" % (B, B, CC, B, B, CC),
                # the introductions: an iff, and a builder (the second one of c gets its own name)
                "theorem c_of_future_of_past (hf : %s C) (hp : %s C.dual) : %s C :=\n  %sc_iff.2 ⟨hf, hp⟩\n"
                "%sc_of_future_of_past\n" % (D, D, Cc, CC, FWD),
                "theorem c_of_e_of_past (hf : %s C) (hp : %s C.dual) : %s C :=\n  %smkC hf hp\n" % (E, E, Cc, CC),
                # pair nodes, with and without an open set
                "theorem r_of_dual (h : %sR C.dual C'.dual W) : %sR C C' W :=\n  %sdual_R.1 h\n" % (CC, CC, CC),
                "theorem l_dual (h : %sL C C') : %sL C.dual C'.dual :=\n  %sdual_L.2 h\n%sl_of_dual\n%sl_dual\n" % (
                    CC, CC, CC, FWD, PAT)):
            self.assertIn(block, out)
        self.assertEqual(out.count("\ntheorem "), 12)
        self.assertNotIn("-- skipped", out)

    def test_emit_dual_definition_introduction(self):
        d = dladder(c=CC + "dual_C", d={"introduces": "c", "lemma": CC + "C"})
        out = ld.emit_dual(d, dindex())
        self.assertIn("theorem c_of_future_of_past (hf : %sD C) (hp : %sD C.dual) : %sC C :=\n  ⟨hf, hp⟩\n" % (
            CC, CC, CC), out)
        self.assertIn("(the definition of the two-sided node)", out)

    def test_faults(self):
        cases = [
            ({"a": CC + "nowhere"}, "a", "lemma 'Causal.Causality.nowhere' not found in lean-causal (a full name)"),
            ({"g": CC + "dual_A"}, "g", "a geometry node has no time reversal"),
            ({"a": CC + "dual_far"}, "a", "lives in Causal.UsesModel, which imports a model (Causal.UsesModel → "
                                          "Causal.Mid → Causal.Flat.Form)"),
            ({"a": CC + "dual_down"}, "a", "lives in Causal.Down, which imports Causal.Ladder.Rules (Causal.Down → "
                                           "Causal.Mid2 → Causal.Ladder.Rules)"),
            ({"a": CC + "dual_in"}, "a", "lives in Causal.Ladder.Dual, which is Causal.Ladder.Dual"),
            ({"a": CC + "a_imp_b"}, "a", "is neither `C.dual.P ↔ C.P` nor `C.P → C.dual.P`"),
            ({"a": CC + "dual_A'"}, "a", "is neither"),                 # the iff the wrong way round
            ({"b": CC + "dual_A"}, "b", "for a P other than Causal.Causality.B"),   # another node's lemma
            ({"a": "w_none"}, "a", "is neither"),
            ({"a": "w_ab"}, "a", "is neither"),
            ({"a": CC + "A"}, "a", "lemma Causal.Causality.A is not a theorem"),
            ({"c": CC + "dual_C", "d": {"introduces": "c", "lemma": CC + "c_iff"},
              "e": {"introduces": "d", "lemma": CC + "mkC"}}, "e",
             "introduces d, a one-sided node (its own key is an introduction)"),
            ({"d": {"introduces": "c", "lemma": CC + "c_iff"}}, "d", "introduces c, which carries no two-sided dual key"),
            ({"d": {"introduces": "zz", "lemma": CC + "c_iff"}}, "d", "introduces 'zz', which is not a property"),
            ({"d": {"introduces": "d", "lemma": CC + "c_iff"}}, "d", "introduces itself"),
            ({"r": CC + "dual_R", "d": {"introduces": "r", "lemma": CC + "c_iff"}}, "d", "introduces r, of sort pair"),
            ({"r": {"introduces": "c", "lemma": CC + "c_iff"}, "c": CC + "dual_C"}, "r",
             "an introduction is the key of a one-sided node of sort causality"),
            ({"c": CC + "dual_C", "d": {"introduces": "c"}}, "d", "an introduction is a table {introduces"),
            ({"a": 3}, "a", "must be the full name of a time-reversal lemma"),
            ({"c": CC + "dual_C", "d": {"introduces": "c", "lemma": CC + "dual_A"}}, "d", "is none of"),
            ({"c": CC + "dual_C", "d": {"introduces": "c", "lemma": CC + "B"}}, "d", "is neither a theorem"),
        ]
        for keys, pid, want in cases:
            d = dladder(**keys)
            errs = dchk(d)
            self.assertTrue(has(errs, "property %s: dual: " % pid) and has(errs, want), (keys, want, errs))
            self.assertIn("-- skipped dual key of %s: " % pid, ld.emit_dual(d, dindex()))
        d = dladder(a=CC + "dual_A")
        d["property"][0]["lean"] = CC + "Far"                         # the node's own def outside the layer
        self.assertTrue(has(dchk(d), "property a: dual: no Lean form: Causal.Causality.Far lives in"))

    def test_the_node_name_ends_where_it_matches(self):
        """T-tac-ladder-dual-key's audit: the lemma of a node whose name the node's only starts is
        another node's (StronglyCausalOpen for StronglyCausal); the form on an open set, `On`, at ⊤
        is the node's own (CausallyArcConnectedOn for CausallyArcConnected)."""
        ix = dindex()
        for n, sig in (("dual_AOpen", ([], "C.dual.AOpen ↔ C.AOpen")), ("dual_AOn", ([], "C.dual.AOn W ↔ C.AOn W")),
                       ("AOpen.dual", (["h : C.AOpen"], "C.dual.AOpen")),
                       ("aOpen_iff", ([], "C.AOpen ↔ C.D ∧ C.dual.D"))):
            ix["decls"][CC + n] = "Causal.Rev"
            ix["tsigs"][CC + n] = sig
        for key, want in ((CC + "dual_AOpen", "is `C.dual.P ↔ C.P` for a P other than Causal.Causality.A"),
                          (CC + "AOpen.dual", "is `C.P → C.dual.P` for a P other than Causal.Causality.A")):
            errs = dchk(dladder(a=key), ix)
            self.assertEqual(len(errs), 1, errs)
            self.assertIn("property a: dual: lemma %s: " % key, errs[0])
            self.assertIn(want, errs[0])
        self.assertEqual(dchk(dladder(a=CC + "dual_AOn"), ix), [])
        # (a one-letter synthetic name C would match the causality variable C: the target is A)
        errs = dchk(dladder(a=CC + "dual_A", d={"introduces": "a", "lemma": CC + "aOpen_iff"}), ix)
        self.assertEqual(len(errs), 1, errs)
        self.assertIn("is `C.Q ↔ C.P ∧ C.dual.P` for a P other than Causal.Causality.D or a Q other than "
                      "Causal.Causality.A", errs[0])
        for typ, lean, shape in (("C.dual.StronglyCausalOpen ↔ C.StronglyCausalOpen", "StronglyCausal", None),
                                 ("C.dual.IsCausalChain S ↔ C.IsCausalChain S", "IsCausal", None),
                                 ("C.dual.CausallyArcConnectedOn W ↔ C.CausallyArcConnectedOn W",
                                  "CausallyArcConnected", "iff"),
                                 ("C.dual.StronglyCausalOpen ↔ C.StronglyCausalOpen", "StronglyCausalOpen", "iff"),
                                 ("C.dual.AbsolutelyMinimal ↔ C.AbsolutelyMinimal", "AbsolutelyMinimal", "iff")):
            self.assertEqual(ld.reversal_shape(([], typ), CC + lean)[0], shape, (typ, lean))

    def test_a_key_is_checked_against_the_counterexamples(self):
        # c two-sided and d one-sided introducing it: a counterexample with c ∧ ... lacking nothing is
        # fine; one that has a two-sided b, b ⇒ d on both sides, and lacks c is a contradiction
        d = dladder(**GOOD)
        d["implies"].append(edge(["b"], "d", "w_bc"))
        self.assertEqual(dchk(d), [])
        d["fails"] = [{"from": "b", "to": "c", "witness": "cex_a_not_c", "status": "checked"}]
        ix = dindex()
        ix["decls"]["cex_a_not_c"] = "Causal.Base"
        errs = ld.check(d, set(ix["decls"]), LABELS, ix)
        self.assertTrue(has(errs, "contradiction across time reversal: counterexample cex_a_not_c has b, hence by "
                                  "the dual keys c of C"), errs)
        self.assertEqual(ld.check(dladder(), set(ix["decls"]), LABELS, ix), [])   # no key: no reading
        d2 = dladder()
        d2["implies"].append(edge(["b"], "d", "w_bc"))
        d2["fails"] = d["fails"]
        self.assertEqual(ld.check(d2, set(ix["decls"]), LABELS, ix), [])

    def test_emit_dual_test(self):
        d = dladder(**GOOD)
        d["fails"] = [{"from": "a", "to": "c", "witness": "cex_a_not_c", "status": "checked"},
                      {"from": "d", "to": "c", "witness": "cex_d", "status": "checked"}]
        text = ld.emit_dual_test(d, dindex())
        A, B, Cc, D, E = ("Causal.Causality.%s" % x for x in "ABCDE")
        self.assertTrue(text.startswith(ld.GENERATED + "\nimport Causal.Ladder.Rules\nimport Causal.Ladder.Dual\n"
                                        "import Causal.Base\n"))
        for line in (
                "-- a(C) ⇒ b(C.dual)\nexample (_h0 : %s C) : %s C.dual := by causal_ladder" % (A, B),
                "-- a(C.dual) ⇒ a(C)\nexample (_h0 : %s C.dual) : %s C := by causal_ladder" % (A, A),
                # the conjunctive edge on C.dual, its two-sided premise c given on C
                "-- c(C) ∧ d(C.dual) ⇒ e(C.dual) (w_conj on C.dual)\nexample (_h0 : %s C) (_h1 : %s C.dual) : "
                "%s C.dual := by causal_ladder" % (Cc, D, E),
                "-- d(C) ∧ d(C.dual) ⇒ c(C.dual) (c_of_future_of_past)\nexample (_h0 : %s C) (_h1 : %s C.dual) : "
                "%s C.dual := by causal_ladder" % (D, D, Cc),
                "-- r(C, C') ⇒ r(C.dual, C'.dual)\nexample (W : TopologicalSpace.Opens M) (_h0 : %sR C C' W) : "
                "%sR C.dual C'.dual W := by causal_ladder" % (CC, CC),
                "-- l(C.dual, C'.dual) ⇒ l(C, C')\nexample (_h0 : %sL C.dual C'.dual) : %sL C C' := by causal_ladder" % (
                    CC, CC),
                # refuted: the counterexample has a (hence b, on both sides) and lacks c (on both sides)
                "-- a(C) ⇏ c(C.dual) (refuted: cex_a_not_c)\nexample (_h0 : %s C) : True := by\n"
                "  fail_if_success have : %s C.dual := by causal_ladder" % (A, Cc),
                # one-sided d: lacking c, the counterexample lacks d of C.dual (the one-way membrane)
                "-- d(C) ⇏ d(C.dual) (refuted: cex_d)\nexample (_h0 : %s C) : True := by\n"
                "  fail_if_success have : %s C.dual := by causal_ladder" % (D, D),
                "-- d(C.dual) ⇏ d(C) (refuted: cex_d, time-reversed)"):
            self.assertIn(line, text)
        # d is one-sided: d(C) does not give d(C.dual), and is not written as derived
        self.assertNotIn("-- d(C) ⇒ d(C.dual)", text)
        self.assertNotIn("-- a(C.dual) ⇏ c(C)", text)            # two-sided ends: the mirror is not repeated

    def test_dual_close(self):
        two, one = ["a", "c"], {"d": "c"}
        edges = [edge(["a"], "b", "w"), {"from": [], "to": "e"}]
        got = ld.dual_close({("a", 0)}, edges, two, one)
        self.assertEqual(got, {("a", 0), ("a", 1), ("b", 0), ("b", 1), ("e", 0), ("e", 1)})
        self.assertIn(("c", 1), ld.dual_close({("d", 0), ("d", 1)}, [], two, one))
        self.assertNotIn(("d", 1), ld.dual_close({("d", 0)}, [], two, one))

    def test_shapes(self):
        self.assertEqual(ld.reversal_shape(([], "C.dual.CausallyArcConnectedOn W ↔ C.CausallyArcConnectedOn W"),
                                           CC + "CausallyArcConnected")[0], "iff")
        self.assertEqual(ld.reversal_shape((["h : C.CurvesExtend"], "C.dual.CurvesExtend"), CC + "CurvesExtend")[0], "imp")
        self.assertIsNone(ld.reversal_shape((["h : C.CurvesExtend"], "C.dual.CurvesExtend ↔ C.CurvesExtend"),
                                            CC + "CurvesExtend")[0])
        self.assertEqual(ld.intro_shape(CC + "causallyOpen_iff",
                                        ([], "C.CausallyOpen ↔ C.CausallyOpenFuture ∧ C.dual.CausallyOpenFuture"),
                                        CC + "CausallyOpenFuture", CC + "CausallyOpen")[0], "iff")
        self.assertEqual(ld._top_split("(a ↔ b) ↔ c ∧ (d ∧ e)", "↔"), ["(a ↔ b)", "c ∧ (d ∧ e)"])

    def test_dry_run_with_a_key_keeps_the_hand_written_dual(self):
        """With a key on the shipped ladder and the hand-written Dual.lean in the tree, emit-lean
        --dry-run says Rules.lean and Test.lean are unchanged and keeps Dual.lean and DualTest.lean."""
        import contextlib
        import io
        if ld.DUAL_MODULE in ld.lean_index().get("generated", ()):
            self.skipTest("Causal/Ladder/Dual.lean is generated: the switch is done")
        with open(ld.FILE, encoding="utf-8") as fh:
            text = fh.read()
        if "\ndual = " in text:
            self.skipTest("the shipped ladder carries dual keys")
        keyed = text.replace('\nid = "is_causal"\n', '\nid = "is_causal"\ndual = "Causal.Causality.dual_isCausal"\n', 1)
        self.assertNotEqual(keyed, text)
        paths = (ld.RULES, ld.TEST, ld.DUAL, ld.DUAL_TEST)
        before = [os.stat(p).st_mtime_ns for p in paths]
        with tempfile.TemporaryDirectory() as tmp:
            f = os.path.join(tmp, "ladder.toml")
            with open(f, "w", encoding="utf-8") as fh:
                fh.write(keyed)
            self.assertEqual(ld.check(ld.load(f)), [])
            out, saved = io.StringIO(), ld.FILE
            try:
                ld.FILE = f
                with contextlib.redirect_stdout(out):
                    ld.main(["emit-lean", "--dry-run"])
            finally:
                ld.FILE = saved
        lines = out.getvalue().splitlines()
        self.assertEqual(lines[:2], ["ladder: lean-causal/Causal/Ladder/Rules.lean unchanged",
                                     "ladder: lean-causal/Causal/Ladder/Test.lean unchanged"])
        self.assertEqual(lines[2:], ["ladder: lean-causal/Causal/Ladder/%s.lean is hand-written: kept (emit-lean "
                                     "writes it from the dual keys once it is removed)" % x for x in ("Dual", "DualTest")])
        self.assertEqual([os.stat(p).st_mtime_ns for p in paths], before)

    def test_shipped_dual_modules(self):
        """Causal/Ladder/Dual.lean and DualTest.lean are hand-written (T-tac-ladder-dual) until
        T-tac-dual-generated, and emit-lean's output from then on."""
        ix, d = ld.lean_index(), ld.load()
        for mod, path, emit in ((ld.DUAL_MODULE, ld.DUAL, ld.emit_dual), (ld.DUAL_TEST_MODULE, ld.DUAL_TEST,
                                                                          ld.emit_dual_test)):
            with open(path, encoding="utf-8") as fh:
                cur = fh.read()
            if mod in ix["generated"]:
                self.assertEqual(cur, emit(d, ix), "%s is stale: run python3 tools/ladder.py emit-lean" % path)
            else:
                self.assertFalse(cur.startswith(ld.GENERATED))
        if not ld.has_dual_keys(d):
            self.assertIsNone(ld.emit_dual(d, ix))


class Binder(unittest.TestCase):
    def setUp(self):
        self.lp = os.path.join(ROOT, "papers", "zz-binder-test", "ledger")
        os.makedirs(self.lp, exist_ok=True)
        open(os.path.join(self.lp, "ledger.json"), "w").write('{"statements": [{"label": "thm:x"}]}')

    def tearDown(self):
        import shutil
        shutil.rmtree(os.path.join(ROOT, "papers", "zz-binder-test"))

    def errs(self, rows):
        return bd.check("zz-binder-test", {"bind": rows}, NAMES, {"a", "b"}, {"T-abs-x"})

    def test_good_binder_passes(self):
        r = {"label": "thm:x", "ett": ["T-abs-x"], "localisation": ["a"],
             "geometric": [{"model": "minkowski", "proves": ["a"], "by": ["a_to_b"]}]}
        self.assertEqual(self.errs([r]), [])

    def test_unbound_localisation_fails(self):
        r = {"label": "thm:x", "ett": ["T-abs-x"], "localisation": ["a"]}
        self.assertTrue(any("provided by no geometric" in e for e in self.errs([r])))

    def test_declared_open_localisation_passes(self):
        r = {"label": "thm:x", "ett": ["T-abs-x"], "localisation": ["a"], "open_localisation": ["a"]}
        self.assertEqual(self.errs([r]), [])

    def test_lean_names_resolve_namespace_exactly(self):
        for x in ("toC", "Causal.B.toC"):        # B.toC is declared: a suffix either way
            r = {"label": "thm:x", "ett": [x]}
            self.assertTrue(any("ett %s resolves to neither" % x in e for e in self.errs([r])), x)
        self.assertEqual(self.errs([{"label": "thm:x", "ett": ["B.toC"]}]), [])

    def test_unknown_label_and_target_fail(self):
        e = self.errs([{"label": "thm:none", "ett": ["T-abs-missing"]}])
        self.assertTrue(any("not a ledger label" in x for x in e))
        self.assertTrue(any("resolves to neither" in x for x in e))


class LadderEdgeHypotheses(unittest.TestCase):
    """T-tool-ladder-edge-hypotheses: the [[edge_hypothesis]] table is checked (ids disjoint from the
    properties', Lean names resolve, the required keys) and ignored by the matrix; tools/binder.py
    accepts its ids as localisation ids."""
    BASE = {"property": [{"id": "a", "lean": "P.a", "what": "a"}, {"id": "b", "lean": "P.b", "what": "b"}]}

    def with_eh(self, **eh):
        d = dict(self.BASE)
        d["edge_hypothesis"] = [dict({"id": "eh", "lean": "P.c", "what": "x"}, **eh)]
        return d

    def test_a_good_entry_passes_and_moves_no_pair(self):
        d = self.with_eh(reads="a causality and an open set", note="n")
        self.assertEqual(chk(d), [])
        self.assertEqual(ld.matrix(d), ld.matrix(dict(self.BASE)))

    def test_violations(self):
        self.assertTrue(has(chk(self.with_eh(id="a")), "id is a [[property]] id"))
        self.assertTrue(has(chk(self.with_eh(lean="Causal.Nope")), "Lean definition Causal.Nope not found"))
        self.assertTrue(has(chk(self.with_eh(what="")), "edge_hypothesis eh: missing what"))
        self.assertTrue(has(chk(self.with_eh(reads=["x"])), "reads must be words"))
        self.assertTrue(has(chk(self.with_eh(colour="red")), "unknown key 'colour'"))
        d = self.with_eh()
        d["edge_hypothesis"].append(dict(d["edge_hypothesis"][0]))
        self.assertTrue(has(chk(d), "edge_hypothesis eh: duplicate id"))


class LadderEdgeConsequences(unittest.TestCase):
    """T-tool-ladder-edge-consequences: a [[consequence]] names the [[edge_hypothesis]] ids it is a
    consequence of in edge_hypotheses, and may then omit `at`. check resolves the witness
    namespace-exactly, checks the ids (an unknown one and a property id told apart), keeps `at` of one
    sort and reads `standing` as before; matrix, emit-lean and the summary line ignore the entries
    (summary() counts them apart)."""
    NAMES = NAMES | {CC + "A", CC + "B", CC + "C", CC + "D", CC + "E", "P.eh", "P.eh2", "w_cons"}
    LINE = re.compile(r"ladder: \d+ properties, \d+ implications, \d+ counterexamples, (\d+) consequences; "
                      r"\d+ of \d+ ordered pairs classified \(within one sort\), \d+ ill-typed \(across sorts\), "
                      r"\d+ implied under standing only, \d+ refuted off the ambient only, \d+ transfers$")

    def base(self, *cons):
        d = ladder5([edge(["a"], "b", "w_ab"), edge(["c", "d"], "e", "w_conj")],
                    fails=[{"from": "a", "to": "c", "witness": "cex_a_not_c", "status": "checked"}],
                    edge_hypothesis=[{"id": "eh", "lean": "P.eh", "what": "x"},
                                     {"id": "eh2", "lean": "P.eh2", "what": "y"}])
        d["property"].append(cprop("g", "P.g", sort="geometry"))
        if cons:
            d["consequence"] = [dict({"statement": "s", "witness": "w_cons", "status": "checked"}, **c)
                                for c in cons]
        return d

    def chk(self, d):
        return ld.check(d, self.NAMES | {"w_ab", "w_conj", "P.g"}, LABELS)

    GOOD = ({"edge_hypotheses": ["eh"]}, {"edge_hypotheses": "eh"}, {"edge_hypotheses": ["eh", "eh2"]},
            {"edge_hypotheses": ["eh"], "at": "a"}, {"edge_hypotheses": "eh2", "at": ["a", "c"]},
            {"edge_hypotheses": ["eh"], "at": "g"},
            {"edge_hypotheses": ["eh"], "standing": ["T2", "connected"], "under": "eh, in words"},
            {"at": "a"})

    def test_good_forms_pass(self):
        self.assertEqual(self.chk(self.base()), [])
        for c in self.GOOD:
            self.assertEqual(self.chk(self.base(c)), [], c)
        self.assertEqual(self.chk(self.base(*self.GOOD)), [])

    def test_each_violation_is_one_and_named(self):
        cases = [
            ("unknown edge hypothesis 'zz' (the [[edge_hypothesis]] ids: eh, eh2)", {"edge_hypotheses": ["zz"]}),
            ("edge_hypotheses: 'a' is a [[property]] id, not an edge hypothesis", {"edge_hypotheses": ["a"]}),
            ("edge_hypotheses: 'g' is a [[property]] id", {"edge_hypotheses": "g", "at": "a"}),
            ("consequence Q.w_cons: witness not found in lean-causal (a full name)",
             {"edge_hypotheses": ["eh"], "witness": "Q.w_cons"}),
            ("missing witness", {"edge_hypotheses": ["eh"], "witness": ""}),
            ("unknown property 'eh' (an [[edge_hypothesis]] id, no node", {"at": ["eh"]}),
            ("unknown property 'eh' (an [[edge_hypothesis]] id, no node", {"at": ["a", "eh"], "edge_hypotheses": "eh2"}),
            ("at is empty (omit it", {"edge_hypotheses": ["eh"], "at": []}),
            ("edge_hypotheses is empty (omit the key)", {"edge_hypotheses": [], "at": "a"}),
            ("edge_hypotheses is empty (omit the key)", {"edge_hypotheses": []}),
            ("an edge-hypothesis id is repeated", {"edge_hypotheses": ["eh", "eh"]}),
            ("edge_hypotheses must be an id or a list of ids", {"edge_hypotheses": [1], "at": "a"}),
            ("edge_hypotheses must be an id or a list of ids", {"edge_hypotheses": {"id": "eh"}}),
            ("joins two sorts", {"edge_hypotheses": ["eh"], "at": ["a", "g"]}),
            ("unknown standing word 'Hausdorff'", {"edge_hypotheses": ["eh"], "standing": ["Hausdorff"]}),
            ("standing must be a list of words", {"edge_hypotheses": ["eh"], "standing": "T2"}),
            ("status must be one of", {"edge_hypotheses": ["eh"], "status": "proved"}),
            ("missing statement", {"edge_hypotheses": ["eh"], "statement": ""}),
            ("unknown key 'edge_hypothesis'", {"edge_hypothesis": ["eh"], "at": "a"}),
            ("missing at", {}),                         # without the key, as before
            ("missing at", {"at": []}),
        ]
        for want, c in cases:
            errs = self.chk(self.base(c))
            self.assertEqual(len(errs), 1, (c, errs))
            self.assertIn(want, errs[0], (c, errs))
        # the hint appears only for an edge-hypothesis id
        self.assertEqual(self.chk(self.base({"at": ["zz"]})), ["consequence w_cons: unknown property 'zz'"])

    def test_an_edge_hypothesis_id_where_a_property_is_asked_is_hinted(self):
        hint = "unknown property 'eh' (an [[edge_hypothesis]] id, no node"
        for kind, e in (("implies", edge(["eh"], "b", "w_ab")), ("fact", {"property": "eh", "witness": "w_ab",
                        "status": "checked"}), ("open", {"from": "a", "to": "eh", "note": "?"})):
            d = self.base()
            d.setdefault(kind, []).append(e)
            self.assertTrue(has(self.chk(d), hint), kind)

    def test_matrix_emit_and_line_ignore_them(self):
        bare, keyed = self.base({"at": "a"}), self.base({"at": "a"}, *self.GOOD[:-1])
        self.assertEqual(self.chk(keyed), [])
        self.assertEqual(ld.matrix(keyed), ld.matrix(bare))
        ix = findex()
        ix["decls"].update({"w_cons": "Causal.Base", "P.eh": "Causal.Base", "P.eh2": "Causal.Base"})
        self.assertEqual(ld.emitted(keyed, ix), ld.emitted(bare, ix))
        self.assertEqual(ld.emit_lean(keyed, ix), ld.emit_lean(bare, ix))
        self.assertEqual(ld.emit_test(keyed, ix), ld.emit_test(bare, ix))
        sb, sk = ld.summary(bare), ld.summary(keyed)
        self.assertEqual((sb["edge_consequences"], sk["edge_consequences"]), (0, 7))
        self.assertEqual((sb["edge_hypotheses"], sk["edge_hypotheses"]), (2, 2))
        self.assertEqual((sb["consequences"], sk["consequences"]), (1, 8))
        lb, lk = ld.check_line(sb), ld.check_line(sk)
        self.assertEqual([self.LINE.match(x).group(1) for x in (lb, lk)], ["1", "8"], (lb, lk))
        self.assertEqual(lk.replace(" 8 consequences;", " 1 consequences;"), lb)
        self.assertEqual({k: v for k, v in sk.items() if k not in ("consequences", "edge_consequences")},
                         {k: v for k, v in sb.items() if k not in ("consequences", "edge_consequences")})

    def test_summary_survives_a_malformed_table(self):
        d = self.base({"edge_hypotheses": "eh"})
        d["edge_hypothesis"] = 3
        errs = ld.check(d, self.NAMES, LABELS)
        self.assertTrue(has(errs, "edge_hypothesis: must be an array of tables"))
        self.assertEqual(ld.summary(d, errs)["edge_hypotheses"], 0)

    def test_shipped_ladder_with_the_key_on_every_citing_consequence(self):
        """In memory: the shipped ladder, the key added to every consequence whose `under` cites an
        edge-hypothesis id as a word, and one consequence without `at` per edge hypothesis. check
        passes, the line differs only by the count C, the matrix and emit-lean's text are the same."""
        ix, base = ld.lean_index(), ld.load()
        names, labels = set(ix["decls"]), ld.ett_labels()
        keyed = ld.load()
        eids = [e["id"] for e in keyed["edge_hypothesis"]]
        cited = 0
        for c in keyed["consequence"]:
            got = [i for i in eids if re.search(r"(?<!\w)%s(?!\w)" % re.escape(i), c.get("under", ""))]
            if got:
                c["edge_hypotheses"] = got
                cited += 1
        w = keyed["consequence"][0]["witness"]
        keyed["consequence"] += [{"edge_hypotheses": i, "statement": "probe", "witness": w, "status": "seed"}
                                 for i in eids]
        self.assertGreater(cited, 0)
        self.assertEqual(ld.check(keyed, names, labels), [])
        sb, sk = ld.summary(base, []), ld.summary(keyed, [])
        self.assertEqual(sk["edge_consequences"], cited + len(eids))
        self.assertEqual(ld.check_line(sk).replace(" %d consequences;" % sk["consequences"],
                                                   " %d consequences;" % sb["consequences"]), ld.check_line(sb))
        self.assertEqual(ld.matrix(keyed), ld.matrix(base))
        self.assertEqual(ld.emit_lean(keyed, ix), ld.emit_lean(base, ix))
        self.assertEqual(ld.emit_test(keyed, ix), ld.emit_test(base, ix))

    def test_each_edge_breakage_fails_with_its_one_violation(self):
        ns = {"__name__": "ladder_breakages"}
        path = os.path.join(ROOT, "tools", "fixtures", "ladder", "breakages.py")
        with open(path, encoding="utf-8") as fh:
            exec(compile(fh.read(), path, "exec"), ns)
        with open(ld.FILE, encoding="utf-8") as fh:
            text = fh.read()
        names, labels = ld.lean_names(), ld.ett_labels()
        self.assertGreaterEqual(len(ns["EDGE_BREAKAGES"]), 3)
        for name, (want, _) in ns["EDGE_BREAKAGES"].items():
            errs = ld.check(tomllib.loads(ns["broken"](text, name)), names, labels)
            self.assertEqual(len(errs), 1, (name, errs))
            self.assertIn(want, errs[0], name)


class BinderEdgeHypotheses(unittest.TestCase):
    def setUp(self):
        self.lp = os.path.join(ROOT, "papers", "zz-binder-eh-test", "ledger")
        os.makedirs(self.lp, exist_ok=True)
        open(os.path.join(self.lp, "ledger.json"), "w").write('{"statements": [{"label": "thm:x"}]}')

    def tearDown(self):
        import shutil
        shutil.rmtree(os.path.join(ROOT, "papers", "zz-binder-eh-test"))

    def errs(self, rows, edge_ids=frozenset({"eh"})):
        return bd.check("zz-binder-eh-test", {"bind": rows}, NAMES, {"a", "b"}, {"T-abs-x"}, edge_ids)

    def test_edge_hypothesis_id_is_a_localisation_id(self):
        r = {"label": "thm:x", "ett": ["T-abs-x"], "localisation": ["a", "eh"], "open_localisation": ["eh"],
             "geometric": [{"model": "minkowski", "proves": ["a"], "by": ["a_to_b"]}]}
        self.assertEqual(self.errs([r]), [])
        r2 = dict(r, open_localisation=[], geometric=[{"model": "minkowski", "proves": ["a", "eh"], "by": ["a_to_b"]}])
        self.assertEqual(self.errs([r2]), [])

    def test_unknown_id_is_refused_and_edge_ids_are_needed(self):
        r = {"label": "thm:x", "ett": ["T-abs-x"], "localisation": ["eh"], "open_localisation": ["eh"]}
        self.assertTrue(any("not a ladder property or edge hypothesis" in e for e in self.errs([r], frozenset())))
        r = {"label": "thm:x", "ett": ["T-abs-x"], "localisation": ["nope"], "open_localisation": ["nope"]}
        self.assertTrue(any("'nope' is not a ladder property or edge hypothesis" in e for e in self.errs([r])))


class Lease(unittest.TestCase):
    def test_covers_is_a_path_prefix(self):
        self.assertTrue(ls.covers("lean-causal", "lean-causal/Causal/X.lean"))
        self.assertFalse(ls.covers("lean-causal", "lean-causal-extra/X.lean"))
        self.assertTrue(ls.overlap("lean-causal/Causal", "lean-causal"))

    def test_holder(self):
        held = {"atlas": {"pid": 1, "paths": ["lean-gx"]}, "prog": {"pid": 2, "paths": ["programme"]}}
        self.assertEqual(ls.holder("programme/roadmap.toml", held), "prog")
        self.assertIsNone(ls.holder("lean-causal/Causal.lean", held))


if __name__ == "__main__":
    unittest.main()
