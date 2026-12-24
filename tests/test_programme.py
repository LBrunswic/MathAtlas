#!/usr/bin/env python3
"""The ETT programme's tools: the ladder's rules, the binder's links, the leases' ownership.

Each rule is shown to fail on a hand-built input that breaks it, and the shipped files to pass.
"""
import json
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
        self.assertEqual(ld.check(tomllib.loads(text), names, labels, text=text), [])
        self.assertGreaterEqual(len(ns["BREAKAGES"]), 20)
        keyless = set()
        for name, (want, _) in ns["BREAKAGES"].items():
            bad = ns["broken"](text, name)       # with its text: the line-reference lint reads it
            errs = ld.check(tomllib.loads(bad), names, labels, text=bad)
            self.assertTrue(has(errs, want), (name, want, errs))
            if has(errs, "no dual key, on a keyed ladder ("):
                keyless.add(name)
        # T-tool-ladder-dual-coverage: the breakages that leave a causality- or pair-sort node keyless
        # are its own and the two that append a keyless node for a rule of their own
        self.assertEqual(keyless, {"label", "dual-introduces-keyless"} | set(ns["COVERAGE_BREAKAGES"]))

    def test_each_coverage_breakage_fails_alone(self):
        """T-tool-ladder-dual-coverage: a two-sided node's key deleted, a one-sided node's deleted (one
        line each, the node found by what the ladder says of it), a keyless pair node appended: each
        is exactly one violation, on that node."""
        ns = {"__name__": "ladder_breakages"}
        path = os.path.join(self.DIR, "breakages.py")
        with open(path, encoding="utf-8") as fh:
            exec(compile(fh.read(), path, "exec"), ns)
        with open(ld.FILE, encoding="utf-8") as fh:
            text = fh.read()
        names, labels, ix = ld.lean_names(), ld.ett_labels(), ld.lean_index()
        p = ns["picks"](tomllib.loads(text))
        node = {"dual-key-removed": ns["two_sided_free"](p), "dual-introduction-removed": ns["one_sided"](p),
                "dual-pair-keyless": "zz_fixture"}
        self.assertEqual(set(ns["COVERAGE_BREAKAGES"]), set(node))
        self.assertEqual(ns["EDIT_BREAKAGES"], {"dual-key-removed", "dual-introduction-removed"})
        for name, (want, _) in ns["COVERAGE_BREAKAGES"].items():
            bad = ns["broken"](text, name)
            if name in ns["EDIT_BREAKAGES"]:
                self.assertEqual(len(bad.split("\n")), len(text.split("\n")) - 1, name)
                self.assertNotIn(node[name], {q["id"] for q in tomllib.loads(bad)["property"] if "dual" in q})
            errs = ld.check(tomllib.loads(bad), names, labels, ix, text=bad)
            self.assertEqual(len(errs), 1, (name, errs))
            self.assertTrue(errs[0].startswith("property %s: %s" % (node[name], ns["COVERAGE"])), (name, errs))
            self.assertIn(want, errs[0])
        self.assertIn("a pair node names its time-reversal lemma", errs[0])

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
NOKEY = "no dual key, on a keyed ladder ("


def all_keyed(**keys):
    """dladder keyed on every causality- and pair-sort node (GOOD), `keys` overriding GOOD's; a key
    given as None leaves its node keyless. T-tool-ladder-dual-coverage: on a keyed ladder a keyless
    node of those sorts is a violation of its own, so a fixture about one key keys every other."""
    return dladder(**{k: v for k, v in {**GOOD, **keys}.items() if v is not None})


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
        d = all_keyed(d={"introduces": "c", "lemma": CC + "C"})
        self.assertEqual(dchk(d), [])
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
            # c keyless: e, which introduces c too, has the same fault, and c the coverage violation
            ({"c": None, "d": {"introduces": "c", "lemma": CC + "c_iff"}}, "d",
             "introduces c, which carries no two-sided dual key"),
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
            d = all_keyed(**keys)                # every other node keyed (T-tool-ladder-dual-coverage)
            errs = dchk(d)
            self.assertEqual(sum(1 for e in errs if e.startswith("property %s: dual: " % pid) and want in e), 1,
                             (keys, want, errs))
            # nothing else but the same fault elsewhere, and the keyless nodes the case asks for
            unkeyed = ["property %s" % k for k, v in keys.items() if v is None]
            self.assertEqual([e.split(":")[0] for e in errs if NOKEY in e], unkeyed, (keys, errs))
            self.assertTrue(all(want in e or NOKEY in e for e in errs), (keys, want, errs))
            self.assertIn("-- skipped dual key of %s: " % pid, ld.emit_dual(d, dindex()))
        d = all_keyed()
        d["property"][0]["lean"] = CC + "Far"                         # the node's own def outside the layer
        errs = dchk(d)
        self.assertEqual(len(errs), 1, errs)
        self.assertTrue(errs[0].startswith("property a: dual: no Lean form: Causal.Causality.Far lives in"), errs)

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
            errs = dchk(all_keyed(a=key), ix)
            self.assertEqual(len(errs), 1, errs)
            self.assertIn("property a: dual: lemma %s: " % key, errs[0])
            self.assertIn(want, errs[0])
        self.assertEqual(dchk(all_keyed(a=CC + "dual_AOn"), ix), [])
        # (a one-letter synthetic name C would match the causality variable C: the target is A)
        errs = dchk(all_keyed(d={"introduces": "a", "lemma": CC + "aOpen_iff"}), ix)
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

    def _dry_run(self, index=None):
        """emit-lean --dry-run on the shipped ladder (with `lean_index` returning `index` if given): its
        printed lines, after checking that it touched none of the four Ladder files."""
        import contextlib
        import io
        paths = (ld.RULES, ld.TEST, ld.DUAL, ld.DUAL_TEST)
        before = [os.stat(p).st_mtime_ns for p in paths]
        out, saved = io.StringIO(), ld.lean_index
        try:
            if index is not None:
                ld.lean_index = lambda root=ld.LEAN_ROOT: index
            with contextlib.redirect_stdout(out):
                ld.main(["emit-lean", "--dry-run"])
        finally:
            ld.lean_index = saved
        self.assertEqual([os.stat(p).st_mtime_ns for p in paths], before)
        return out.getvalue().splitlines()

    def test_dry_run_on_the_shipped_tree_reports_all_four_unchanged(self):
        """Since T-tac-dual-generated the shipped Dual.lean and DualTest.lean are generated, so
        emit-lean --dry-run on the shipped ladder (which carries its keys, T-lad-dual-keys) prints one
        line per module it writes, all four unchanged, and touches no file."""
        ix, d = ld.lean_index(), ld.load()
        self.assertTrue(ld.has_dual_keys(d))
        self.assertTrue({ld.DUAL_MODULE, ld.DUAL_TEST_MODULE} <= ix["generated"])
        self.assertTrue(ld.dual_generated(d, ix))
        self.assertEqual(self._dry_run(), ["ladder: lean-causal/Causal/Ladder/%s.lean unchanged" % x
                                           for x in ("Rules", "Test", "Dual", "DualTest")])

    def test_dry_run_with_a_hand_written_dual_keeps_it(self):
        """The hand-written branch, kept for a tree whose Dual.lean and DualTest.lean are not emit-lean's
        (as before T-tac-dual-generated): with the shipped index patched so that neither is generated,
        the dry run keeps both, says Rules.lean would change (in the two docstring lines that call
        Dual generated, which then call it hand-written), Test.lean unchanged, and touches no file."""
        import copy
        ix = copy.deepcopy(ld.lean_index())
        ix["generated"] -= {ld.DUAL_MODULE, ld.DUAL_TEST_MODULE}
        self.assertFalse(ld.dual_generated(ld.load(), ix))
        rules = ld.emit_lean(ld.load(), ix).split("\n")
        with open(ld.RULES, encoding="utf-8") as fh:
            shipped = fh.read().split("\n")
        self.assertEqual(len(rules), len(shipped))
        diff = [(a, b) for a, b in zip(shipped, rules) if a != b]
        self.assertEqual(diff, [
            ("This module imports `Causal.Ladder.Dual`, the time-reversal rules of the same rule set, generated",
             "This module imports `Causal.Ladder.Dual`, the hand-written time-reversal rules of the same rule"),
            ("with it from the ladder's `dual` keys, so every user of `causal_ladder` reasons across `C.dual`.",
             "set, so every user of `causal_ladder` reasons across `C.dual` (T-tac-ladder-dual).")])
        lines = self._dry_run(ix)
        self.assertEqual(lines[:2], ["ladder: lean-causal/Causal/Ladder/Rules.lean would change",
                                     "ladder: lean-causal/Causal/Ladder/Test.lean unchanged"])
        self.assertEqual(lines[2:], ["ladder: lean-causal/Causal/Ladder/%s.lean is hand-written: kept (emit-lean "
                                     "writes it from the dual keys once it is removed)" % x for x in ("Dual", "DualTest")])

    def test_shipped_dual_modules(self):
        """Causal/Ladder/Dual.lean and DualTest.lean were hand-written (T-tac-ladder-dual) until
        T-tac-dual-generated, and are emit-lean's output since: both equal the emitter's text on the
        shipped ladder and index, and start with the generated line."""
        ix, d = ld.lean_index(), ld.load()
        self.assertTrue(ld.has_dual_keys(d))
        for mod, path, emit in ((ld.DUAL_MODULE, ld.DUAL, ld.emit_dual), (ld.DUAL_TEST_MODULE, ld.DUAL_TEST,
                                                                          ld.emit_dual_test)):
            with open(path, encoding="utf-8") as fh:
                cur = fh.read()
            self.assertIn(mod, ix["generated"])
            self.assertEqual(cur, emit(d, ix), "%s is stale: run python3 tools/ladder.py emit-lean" % path)

    def test_dual_texts_name_dual_examples_only_when_the_index_has_it(self):
        """T-tac-dual-emitter-examples: the module docstrings of Dual.lean and DualTest.lean name the
        hand-written Causal.Ladder.DualExamples when the index has that module, and say nothing of it
        otherwise (a tree without it is not sent to a missing module); the two texts differ inside the
        module docstring (/-! … -/) only. On the synthetic ladder, whose dindex() has no such module
        until one is added, and on the shipped ladder, whose index has it until it is removed."""
        import copy
        ex = "Causal.Ladder.DualExamples"

        def split(text):              # (imports, module docstring, the rest): the docstring's lines
            head, rest = text.split("\n/-!\n", 1)
            doc, tail = rest.split("\n-/\n", 1)
            return head, doc, tail
        bare, added = dindex(), dindex()
        self.assertNotIn(ex, bare["imports"])
        added["imports"][ex] = [ld.RULES_MODULE]
        shipped = copy.deepcopy(ld.lean_index())
        self.assertIn(ex, shipped["imports"])
        removed = copy.deepcopy(shipped)
        del removed["imports"][ex]
        said = {ld.emit_dual: "The hand-written `%s` holds the\nexamples beyond it: more than one time "
                              "reversal, rules with standing instances, and the shapes\n" % ex,
                ld.emit_dual_test: "(kb/0264); `%s`\n  has examples with more than one.\n" % ex}
        unsaid = {ld.emit_dual: "`Causal.Ladder.DualTest`, generated with it, shows what they derive and what "
                                "they do not.\n",
                  ld.emit_dual_test: "transitively, as in `Causal.Ladder.Test`.\n\n## SCOPE"}
        for d, without, with_ in ((dladder(**GOOD), bare, added), (ld.load(), removed, shipped)):
            for emit in (ld.emit_dual, ld.emit_dual_test):
                no, yes = emit(d, without), emit(d, with_)
                self.assertNotIn("DualExamples", no)
                self.assertIn(unsaid[emit], no)
                self.assertIn(said[emit], yes)
                self.assertNotIn(unsaid[emit], yes)
                (h0, d0, t0), (h1, d1, t1) = split(no), split(yes)
                self.assertEqual((h0, t0), (h1, t1))
                self.assertNotEqual(d0, d1)
        for path in (ld.DUAL, ld.DUAL_TEST):     # the shipped tree has the module: its files name it
            with open(path, encoding="utf-8") as fh:
                self.assertIn("`%s`" % ex, split(fh.read())[1])


class LadderDualCoverage(unittest.TestCase):
    """T-tool-ladder-dual-coverage: once a [[property]] carries a `dual` key (any, even one check
    refuses), check refuses each node of sort causality or pair without one: a two-sided node names
    its time-reversal lemma, a one-sided node the node it introduces. A geometry node takes none, and
    a ladder with no key is valid as before. The rule is check's alone: dual_keys, and so emit-lean's
    text, reads a partly keyed ladder as before."""
    CAUSALITY = ('property a: no dual key, on a keyed ladder (6 of the 7 causality- and pair-sort nodes carry '
                 'one): a two-sided node names its time-reversal lemma, dual = "<full name>", and a one-sided '
                 'node the two-sided node it introduces, dual = { introduces = "<id>", lemma = "<full name>" }')
    PAIR = ("property r: no dual key, on a keyed ladder (6 of the 7 causality- and pair-sort nodes carry one): "
            "a pair node names its time-reversal lemma (R C.dual C'.dual ↔ R C C'), dual = \"<full name>\"")

    def test_each_keyless_node_is_one_violation(self):
        self.assertEqual(dchk(all_keyed(a=None)), [self.CAUSALITY])
        self.assertEqual(dchk(all_keyed(r=None)), [self.PAIR])
        for x in "bdel":            # two-sided by an implication, one-sided (an iff, a builder), a pair
            errs = dchk(all_keyed(**{x: None}))
            self.assertEqual(len(errs), 1, errs)
            self.assertTrue(errs[0].startswith("property %s: %s6 of the 7 " % (x, NOKEY)), errs)
        # c keyless: the introductions d and e lose their target too, each a fault of its own key
        errs = dchk(all_keyed(c=None))
        self.assertEqual([e.split(":")[0] for e in errs], ["property d", "property e", "property c"], errs)
        self.assertTrue(all("introduces c, which carries no two-sided dual key" in e for e in errs[:2]), errs)
        self.assertIn(NOKEY, errs[2])

    def test_in_the_ladders_order_and_counted(self):
        d = dladder(a=CC + "dual_A")                     # one key of seven
        errs = dchk(d)
        self.assertEqual([e.split(":")[0] for e in errs], ["property %s" % x for x in "bcderl"], errs)
        self.assertTrue(all(NOKEY + "1 of the 7 " in e for e in errs), errs)
        self.assertEqual(ld.dual_coverage(d), errs)
        self.assertTrue(ld.check_line(ld.summary(d, errs)).endswith("; 6 violation(s)"))

    def test_geometry_takes_none_and_an_unknown_sort_is_refused_for_its_sort(self):
        d = all_keyed()
        self.assertNotIn("dual", next(p for p in d["property"] if p["id"] == "g"))
        self.assertEqual(dchk(d), [])
        d["property"].append(cprop("s", CC + "A", sort="spacetime"))
        errs = dchk(d)
        self.assertEqual(len(errs), 1, errs)
        self.assertIn("property s: sort 'spacetime' is not one of", errs[0])

    def test_any_key_makes_the_ladder_keyed_and_none_leaves_it_valid(self):
        self.assertEqual(dchk(dladder()), [])           # no key: as before the key existed
        self.assertEqual(ld.dual_coverage(dladder()), [])
        errs = dchk(dladder(g=CC + "dual_A"))           # the one key, on a geometry node, refused
        self.assertEqual([e.split(":")[0] for e in errs], ["property %s" % x for x in "gabcderl"], errs)
        self.assertIn("property g: dual: a geometry node has no time reversal", errs[0])
        self.assertTrue(all(NOKEY + "0 of the 7 " in e for e in errs[1:]), errs)

    def test_check_only(self):
        """dual_keys reads no coverage: a partly keyed ladder's Dual.lean has the rules of its keys and
        no `-- skipped` line for the keyless nodes (a mutant listing them among the faults fails)."""
        d = dladder(a=CC + "dual_A", r=CC + "dual_R", d={"introduces": "c", "lemma": CC + "c_iff"})
        rev, intro, faults = ld.dual_keys(d, dindex())
        self.assertEqual([r["id"] for r in rev], ["a", "r"])
        self.assertEqual(intro, [])
        self.assertEqual(faults, [("d", "introduces c, which carries no two-sided dual key: the node an "
                                        "introduction concludes is two-sided, its key naming its time-reversal lemma")])
        out = ld.emit_dual(d, dindex())
        self.assertEqual(out.count("\ntheorem "), 4)
        self.assertEqual([x for x in out.splitlines() if x.startswith("-- skipped")],
                         ["-- skipped dual key of d: " + faults[0][1]])
        # check: d's fault first, then the keyless b, c, e and l, in the ladder's order
        self.assertEqual([e.split(":")[0] for e in dchk(d)], ["property %s" % x for x in "dbcel"])

    def test_a_keyless_node_is_a_schema_fault(self):
        """It gates the semantic checks as every schema fault does: the contradiction across time
        reversal of test_a_key_is_checked_against_the_counterexamples is reported once l is keyed."""
        d = all_keyed(l=None)
        d["implies"].append(edge(["b"], "d", "w_bc"))
        d["fails"] = [{"from": "b", "to": "c", "witness": "cex_a_not_c", "status": "checked"}]
        ix = dindex()
        ix["decls"]["cex_a_not_c"] = "Causal.Base"
        self.assertEqual([e.split(":")[0] for e in dchk(d, ix)], ["property l"])
        next(p for p in d["property"] if p["id"] == "l")["dual"] = GOOD["l"]
        errs = dchk(d, ix)
        self.assertEqual(len(errs), 1, errs)
        self.assertIn("contradiction across time reversal: counterexample cex_a_not_c", errs[0])

    def test_the_shipped_ladder_keys_every_node(self):
        d = ld.load()
        nodes = [p for p in d["property"] if p.get("sort", "causality") in ld.DUAL_SORTS]
        self.assertTrue(nodes and all("dual" in p for p in nodes), [p["id"] for p in nodes if "dual" not in p])
        self.assertEqual(ld.dual_coverage(d), [])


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

    def test_a_binder_resolves_lorentz_names_and_the_ladder_does_not(self):
        import binder as bd
        name = "Lorentz.TimeOrientation.causality_tarentin"
        self.assertIn(name, bd.lean_names())
        self.assertIn("Causal.CBG.cbg", bd.lean_names())
        self.assertNotIn(name, ld.lean_names())
        self.assertFalse(bd.ref_ok("TimeOrientation.causality_tarentin", bd.lean_names(), set()))
        self.assertFalse(bd.ref_ok("Lorentz.no_such_theorem", bd.lean_names(), set()))
        self.assertEqual(sorted({k[0] for k in ld._INDEX}), ["Causal", "Lorentz"])    # one entry each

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
    (summary() counts them apart). Since T-tool-ladder-under-names its `under` names every id of the
    key: base() writes one naming both ids where an entry gives none."""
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
            d["consequence"] = [dict({"statement": "s", "witness": "w_cons", "status": "checked",
                                      "under": "eh and eh2, in words"}, **c)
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

    def test_under_names_every_id_of_the_key(self):
        """T-tool-ladder-under-names: a missing `under`, or one that does not name each id of the key
        as a whole word, is one violation, naming the ids it lacks."""
        both = ["eh", "eh2"]
        lost = "consequence w_cons: under does not name %s, in edge_hypotheses (by id, as a whole word)"
        for key, under in (("eh", "eh (hstep)"), (["eh"], "x; eh's existential"), (["eh"], "it takes eh."),
                           (["eh"], "`eh`: on U"), (["eh"], "eh_2, then eh"), (both, "eh2,\neh"),
                           (both, "eh/eh2")):
            for at in ({}, {"at": "a"}):
                self.assertEqual(self.chk(self.base(dict(at, edge_hypotheses=key, under=under))), [], under)
        for key, under, ids in (("eh", "in words only", "eh"), (["eh"], "eh2", "eh"), (["eh"], "Eh", "eh"),
                                (["eh"], "eh_on, on_eh, eh-like, non-eh, P.eh, eh.mono, ehé", "eh"),
                                (both, "eh", "eh2"), (both, "eh2", "eh"), (both, "neither", "eh, eh2")):
            for at in ({}, {"at": "a"}, {"at": "a", "status": "seed"}):
                self.assertEqual(self.chk(self.base(dict(at, edge_hypotheses=key, under=under))),
                                 [lost % ids], under)
        for under in ("", "  ", None, 3):
            errs = self.chk(self.base({"edge_hypotheses": both, "under": under}))
            self.assertEqual(len(errs), 1, errs)
            self.assertIn("consequence w_cons: missing under", errs[0])
            self.assertIn("eh, eh2", errs[0])
        d = self.base({"edge_hypotheses": "eh"})
        del d["consequence"][0]["under"]
        self.assertEqual(len(self.chk(d)), 1)
        # without the key nothing is asked of `under`
        self.assertEqual(self.chk(self.base({"at": "a", "under": "in words"})), [])

    def test_under_may_cite_an_id_absent_from_the_key(self):
        """The converse is no violation: such a citation says what the witness does not take, or
        takes only in part. The shipped ladder has both."""
        self.assertEqual(self.chk(self.base({"edge_hypotheses": "eh", "under": "eh; no eh2"},
                                            {"at": "a", "under": "eh's existential"})), [])
        d = ld.load()
        eids = [e["id"] for e in d["edge_hypothesis"]]
        self.assertTrue(any(ld._names_id(c.get("under", ""), i) and i not in ld.ids_of(c["edge_hypotheses"])
                            for c in d["consequence"] if "edge_hypotheses" in c for i in eids))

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
        keyed["consequence"] += [{"edge_hypotheses": i, "statement": "probe", "witness": w, "status": "seed",
                                  "under": i}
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
            bad = ns["broken"](text, name)
            errs = ld.check(tomllib.loads(bad), names, labels, text=bad)
            self.assertEqual(len(errs), 1, (name, errs))
            self.assertIn(want, errs[0], name)


class LadderStandingSpace(unittest.TestCase):
    """T-tool-ladder-standing-space: on a [[consequence]] without `at` the standing stays a list of
    words, each a class on one or more of the spaces its edge hypotheses read, its `under` saying which; a
    class on a space they do not read (the gluing of correspondingCompact_of_t2Space) takes no word,
    and `under` says it. A convention of the docstring, with no form keyed by space: these tests pin
    both, so that a per-space form cannot arrive without the docstring that says it."""
    UNDER = "eh; compact on Y only, locally_compact on X only; the gluing Hausdorff, in words only"

    def ladder(self, **c):
        d = ladder5([edge(["a"], "b", "w_ab")],
                    edge_hypothesis=[{"id": "eh", "lean": "P.eh", "what": "x", "reads": "X and Y"}])
        d["consequence"] = [dict({"edge_hypotheses": "eh", "statement": "s", "witness": "w_cons",
                                  "status": "checked", "under": self.UNDER}, **c)]
        return d

    def chk(self, d):
        return ld.check(d, NAMES | {CC + x for x in "ABCDE"} | {"P.eh", "w_cons", "w_ab"}, LABELS)

    def test_the_docstring_states_the_convention(self):
        doc = " ".join(ld.__doc__.split())
        for phrase in ("The standing of a consequence without `at` (T-tool-ladder-standing-space). "
                       "It stays a list of words",
                       "each word is a class on one or more of the spaces its edge hypotheses read",
                       "its `under` says which",
                       "A class on a space the edge hypotheses do not read takes no word, and `under` "
                       "says it",
                       "Causal.Gluing.correspondingCompact_of_t2Space",
                       "No form keys the words by space"):
            self.assertIn(phrase, doc)

    def test_the_list_is_the_one_form(self):
        # words on two spaces in one list, and no word at all: valid, read as written
        for words in (["compact", "locally_compact"], ["T2"], []):
            d = self.ladder(standing=words)
            self.assertEqual(self.chk(d), [], words)
            self.assertEqual(ld.standing(d["consequence"][0]), words)
        d = self.ladder()
        self.assertEqual((self.chk(d), ld.standing(d["consequence"][0])), ([], []))
        # a table keyed by space, or a word qualified by one, is refused as any other value
        for bad, want in (({"Y": ["compact"], "X": ["locally_compact"]}, "standing must be a list of words"),
                          (["Y.compact"], "unknown standing word 'Y.compact'"),
                          (["gluing:T2"], "unknown standing word 'gluing:T2'")):
            errs = self.chk(self.ladder(standing=bad))
            self.assertEqual(len(errs), 1, (bad, errs))
            self.assertIn(want, errs[0], bad)
        self.assertEqual(ld.standing({"standing": {"Y": ["compact"]}}), [])

    def test_the_closure_of_a_list_is_the_union_of_its_closures(self):
        """Every implication of the vocabulary has one premise, so closing a list of words on two
        spaces loses only which space a word is on (the docstring's soundness of the one list)."""
        self.assertTrue(all(isinstance(imp, tuple) and all(w in ld.STANDING for w in imp)
                            for _, imp in ld.STANDING.values()))
        for u in ld.STANDING:
            for v in ld.STANDING:
                self.assertEqual(ld.vocab_closure([u, v]), ld.vocab_closure([u]) | ld.vocab_closure([v]), (u, v))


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


# T-tool-ladder-lineref-lint. Excerpts of programme/ladder.toml at 5a3b096a, so that a keeper's edit does
# not stale them. HEAD_DATED: its lines 454-456, 502-507 and 603-610, verbatim. HEAD_TEXT_REFS: the text
# references of the target's survey, its lines 787, 1605, 5171-5173, 5647, 5664, 5769-5771, 5822 and
# 5834, verbatim but for [1], the note of line 1605 cut after "keeps it apart" and closed there with a
# quote (the note runs on; the cut keeps its ghd_02_19.tex:880). This said "verbatim excerpts" until
# T-tool-ladder-lineref-near.
HEAD_DATED = {
    "meets-cauchy": (
        "# Both signatures were read from the source (Causal/PastInextensibleMeetsCauchy.lean:513, :520), with\n"
        "# no build (lines at fb728e2b; :191, :198 since b5b0a37d, refreshed by T-lad-meets-cauchy-refresh;\n"
        "# by name since T-lad-lineref-names).\n"),
    "sub-arc": (
        "# * Stale line references. T-abs-end-pieces-one-sided (b5b0a37d) moved the one-sided end pieces out\n"
        "#   of Causal/PastInextensibleMeetsCauchy.lean, so its theorems moved up: the (2.4) block's comments\n"
        "#   now cite :147, :162, :174, :182, :108, :191 and :198 (each re-read today; lines at 4a78ce34), and\n"
        "#   Causal.Causality.PastInextensible.of_retraction at its new home,\n"
        "#   Causal/CExtConnexeCauchy/SubArc.lean:568 (at 4a78ce34). The dated line of the paragraph of\n"
        "#   T-lad-record-past-inextensible-meets-cauchy above keeps :513, :520 as history, annotated.\n"),
    "ppcm": (
        "# * The 28 stale references come first. The block of ERS Thm 4.82 over a solution predicate cited\n"
        "#   Causal/Ers482Solution.lean by bare line, as read at a4fb5a09. bdc22114\n"
        "#   (T-abs-ers-4-82-restart-separation) added two lines after its :107 and two after its :556, so\n"
        "#   each of the 27 was 2 or 4 lines off. Each now names its declaration. Where the comment already\n"
        "#   names it, the line number is dropped. Where the comment heads the entry whose witness it cited,\n"
        "#   the module (Causal.Ers482Solution) replaces it; the restart entry's comment, which gave two lines\n"
        "#   only, names its two witnesses on the line. The 28th is Causal.Causality.Jplus_inter_Jminus_eq,\n"
        "#   cited at Causal/CBG/Ppcm.lean:188 (aa3af230) and at :192 since; it now cites the module.\n"),
}
HEAD_TEXT_REFS = (
    "#   form. It is Step 2's \"γ([0,1]) ⊆ U₂\" (ghd_02_19.tex:880). Layer 3: T-loc-quasilinear-frontier.\n",
    "note = \"ERS Thm 4.64 Step 2, its U₂ half: 'γ([0,1]) ⊆ U₂' (ghd_02_19.tex:880). DEC-162 keeps it apart\"\n",
    "# Causal.CauchyDual, with no model. No statement of ETT.tex is behind it, so there is no label. It is\n"
    "# the last step of Sbierski's Thm 1.5 (references/sbierski/text/sbierski2023c.txt:356–358,\n"
    "# :1139–1144). Each signature was read from the source, with no build (closers hold lean-causal), and\n",
    "statement = \"future one-connectedness reads ≪ only: a causality D on M with the same relations ≪_U as C "
    "on every open U is future one-connected iff C is (Sbierski's conformal invariance, :845, at layer 1)\"\n",
    "# Confinement, the curve form (Causal/DiamondConfinement.lean; Sbierski Thm 4.11, :1623):\n",
    "# The precompact chart diamonds (Causal/DiamondConfinement.lean; Sbierski Thm 3.1 Step 1.2, :528,\n"
    "# and Thm 4.11's \"its closure\n"
    "# in M̃ is contained in Õ\", :1625): [LocallyCompactSpace M] [R1Space M] (h : C.LocallyStronglyCausal)\n",
    "# The given-curve form (the hypothesis of Thms 4.10, 4.11, :785–793): [LocallyCompactSpace M]\n",
    "# The assembly, the target's form (Thm 3.1 and Thm 4.9, §1 :145–158): [PreconnectedSpace M]\n",
)
def undate(text):
    """`text` with every commit annotation replaced by a word that is none."""
    return ld.COMMIT.sub("someday", text)


class LadderLineRefs(unittest.TestCase):
    """T-tool-ladder-lineref-lint: a Lean line reference in a paragraph of the ladder's prose with no
    commit annotation is a violation (tools/ladder.py's docstring, "Line references")."""

    def lint(self, src):
        return ld.lineref_violations(src)

    def refs(self, src):
        return [r for _, _, _, lines in ld.prose_paragraphs(src) for _, r in ld.lean_line_refs(lines)]

    def test_shipped_ladder_passes_and_load_keeps_its_text(self):
        with open(ld.FILE, encoding="utf-8") as fh:
            text = fh.read()
        self.assertEqual(self.lint(text), [])
        data = ld.load()
        self.assertEqual(data.text, text)
        self.assertEqual(data, tomllib.loads(text))
        import copy
        self.assertEqual(copy.deepcopy(data).text, text)      # kb/0276's simulations keep it
        self.assertEqual(ld.summary(data), ld.summary(tomllib.loads(text)))

    def test_check_lints_the_text_of_load_and_the_text_given(self):
        good = ('[[property]]\nid = "a"\nlean = "P.a"\nwhat = "a"\n\n[[property]]\nid = "b"\nlean = "P.b"\n'
                'what = "b"\n\n# a_to_b reads Causal/X.lean:12.\n[[implies]]\nfrom = ["a"]\nto = "b"\n'
                'witness = "a_to_b"\nstatus = "checked"\n')
        with tempfile.TemporaryDirectory() as d:
            path = os.path.join(d, "ladder.toml")
            with open(path, "w", encoding="utf-8") as fh:
                fh.write(good)
            errs = ld.check(ld.load(path), NAMES, LABELS)       # as `check --file` and the blueprint read it
            r = subprocess.run([sys.executable, "-B", os.path.join(ROOT, "tools", "ladder.py"), "check",
                                "--file", path], capture_output=True, text=True)
        self.assertEqual(len(errs), 1, errs)
        self.assertTrue(errs[0].startswith("line 11: a Lean line reference with no commit annotation within 3 "
                                           "lines of it in its paragraph (comment, line 11): Causal/X.lean:12; "
                                           "date it"), errs)     # no annotation: no nearest one is named
        self.assertEqual(ld.check(tomllib.loads(good), NAMES, LABELS), [])   # no text, no lint
        self.assertEqual(ld.check(tomllib.loads(good), NAMES, LABELS, text=good), errs)
        self.assertEqual(r.returncode, 1, r.stdout)          # the CLI resolves names in lean-causal: P.a is
        self.assertIn("ladder: " + errs[0] + "\n", r.stdout)  # not found there, so it says more, and this
        fixed = good.replace("Causal/X.lean:12.", "Causal/X.lean:12 (lines at fb728e2b).")
        self.assertEqual(ld.check(tomllib.loads(fixed), NAMES, LABELS, text=fixed), [])

    def test_the_dated_shipped_references_pass_and_fail_undated(self):
        for name, src in HEAD_DATED.items():
            self.assertTrue(self.refs(src), name)
            self.assertEqual(self.lint(src), [], name)
            self.assertEqual(len(self.lint(undate(src))), 1, name)
        self.assertEqual(self.refs(HEAD_DATED["meets-cauchy"]),
                         ["Causal/PastInextensibleMeetsCauchy.lean:513", ":520", ":191", ":198"])
        self.assertEqual(self.refs(HEAD_DATED["ppcm"]), ["Causal/CBG/Ppcm.lean:188", ":192"])
        # the dated paragraph's bare :147 … follow a path with no line: not references (below)
        self.assertEqual(self.refs(HEAD_DATED["sub-arc"]),
                         ["Causal/CExtConnexeCauchy/SubArc.lean:568", ":513", ":520"])

    def test_text_references_are_not_lean_references(self):
        for src in HEAD_TEXT_REFS:
            self.assertEqual(self.refs(src), [], src)
            self.assertEqual(self.lint(undate(src)), [], src)
        self.assertEqual(self.refs("# ETT.tex:255–260, :270; Causal/X.lean, :9; ghd_02_19.tex:1 then :2\n"), [])
        # a TeX path ends the run of a Lean one, and a Lean path with no line ends it too
        self.assertEqual(self.refs("# Causal/X.lean:5, :6 and ghd_02_19.tex:880, :881\n"),
                         ["Causal/X.lean:5", ":6"])
        self.assertEqual(self.refs("# Causal/X.lean:5 and Causal/Y.lean, its :7\n"), ["Causal/X.lean:5"])

    def test_what_a_reference_is(self):
        for src, want in (("# Causal/X.lean:12\n", ["Causal/X.lean:12"]),
                          ("# (lean-causal/Causal/A/B.lean:3–9)\n", ["lean-causal/Causal/A/B.lean:3–9"]),
                          ("# scaffold/CausalScaffold/X.lean:4-5\n", ["scaffold/CausalScaffold/X.lean:4-5"]),
                          ("# Rules.lean:40, :41\n", ["Rules.lean:40", ":41"]),
                          ("# Mathlib/Order/Basic.lean:30\n", ["Mathlib/Order/Basic.lean:30"]),
                          ("# blob/main/Causal/X.lean#L513\n", ["blob/main/Causal/X.lean#L513"]),
                          ("# Causal.Ers482Solution:107, :556\n", ["Causal.Ers482Solution:107", ":556"]),
                          ("# Causal/X.lean: 12, Causal/X.lean, a File.lean:N, 12:30, (x :ℝ)\n", []),
                          ("# Causal.Causality.foo and Causal/X.lean by name\n", [])):
            self.assertEqual(self.refs(src), want, src)
        # the documented gap: a Lean path with no line, then a bare line, reads as Sbierski's :1623 does
        self.assertEqual(self.refs("# Causal/Ers482Solution.lean added two lines after its :107\n"), [])

    def test_what_an_annotation_is(self):
        for note in ("lines at fb728e2b", "(aa3af230)", "since b5b0a37d", "as read at a4fb5a09",
                     "strict since 7923138", "at 4a78ce34.", "HEAD 5a3b096a6b7c", "c" * 39 + "1"):
            self.assertEqual(self.lint("# Causal/X.lean:12, %s\n" % note), [], note)
        for note in ("at abc123", "on 2026-11-28", "defaced", "at FB728E2B", "T-x_fb728e2b", "fb728e2bz",
                     "1" * 41, "Causal.foo_4a78ce34"):
            self.assertEqual(len(self.lint("# Causal/X.lean:12, %s\n" % note)), 1, note)

    def test_what_a_paragraph_is(self):
        passes = (
            "# read at Causal/X.lean:12, with\n# no build (lines at fb728e2b)\n",          # the next line
            "# (lines at fb728e2b)\n# then Causal/X.lean:12\n",                              # the line before
            "# * an item, Causal/X.lean:12, its\n#   continuation (at fb728e2b)\n",
            "# * an item at fb728e2b:\n#   - a sub-item, Causal/X.lean:12\n",
            "# * an item at fb728e2b,\n#   - a sub-item,\n#     Causal/X.lean:12\n",
            "# Read at fb728e2b:\n# Causal/X.lean:12\n",
        )
        fails = (
            "# dated at fb728e2b\n#\n# Causal/X.lean:12\n",                                # an empty `#` line
            "# dated at fb728e2b\n\n# Causal/X.lean:12\n",                                 # a blank line
            "# dated at fb728e2b\nx = 1\n# Causal/X.lean:12\n",                            # a TOML line
            "# Read at fb728e2b:\n# * Causal/X.lean:12\n",                                 # an item starts one
            "# * at fb728e2b\n# * Causal/X.lean:12\n",                                     # so does the next
            "# * Causal/X.lean:12, its\n# Dated at fb728e2b.\n",                           # the item's indent ended
            "#   - at fb728e2b\n#   - Causal/X.lean:12\n",
            "# Causal/X.lean:12 is read\nx = 1  # at fb728e2b\n",                           # a trailing comment
            "# lines at fb728e2b\nnote = \"Causal/X.lean:12\"\n",                          # a comment, a string
            'note = """\nCausal/X.lean:12\n\nat fb728e2b"""\n',                            # a blank line
        )
        for src in passes:
            self.assertEqual(self.lint(src), [], src)
        for src in fails:
            self.assertEqual(len(self.lint(src)), 1, src)
        self.assertEqual(self.lint('note = """\nCausal/X.lean:12\nat fb728e2b"""\n'), [])

    def test_the_carriers_and_the_source_lines(self):
        src = ('# a comment\n[ambient]\nnote = "Causal/A.lean:1"\n\n[[property]]\nid = "p"  # Causal/B.lean:2\n'
               'what = \'Causal/C.lean:3\'\ndual = { introduces = "q", lemma = "Causal/D.lean:4" }\n'
               'statement = """\nfirst\n\nCausal/E.lean:5"""\n"quoted key" = "Causal/F.lean:6"\n'
               'under = "a # in a string is no comment, Causal/G.lean:7"\n')
        errs = self.lint(src)
        self.assertEqual([e.split(": a Lean line reference")[0] for e in errs],
                         ["line 3", "line 6", "line 7", "line 8", "line 12", "line 13", "line 14"], errs)
        self.assertEqual([e.split("in its paragraph (")[1].split(", line")[0] for e in errs],
                         ["note of [ambient]", "comment", "what of [[property]]", "lemma of [[property]]",
                          "statement of [[property]]", "quoted key of [[property]]", "under of [[property]]"])
        self.assertIn("(statement of [[property]], line 12): Causal/E.lean:5;", errs[4])
        two = self.lint("# Causal/X.lean:513, :520, with\n# no build; :191, :198 since\n")
        self.assertEqual(len(two), 1, two)
        self.assertIn("(comment, lines 1–2): Causal/X.lean:513, :520 (line 1); :191, :198 (line 2);", two[0])
        comments, strings = ld.toml_prose(src)
        self.assertEqual([(ln, full) for ln, _, full in comments], [(1, True), (6, False)])
        self.assertEqual(len(strings), 8)            # p, q and the six values above; the quoted key is none
        self.assertEqual(strings[-3][2], [(9, ""), (10, "first"), (11, ""), (12, "Causal/E.lean:5")])

    def test_toml_prose_reads_every_string_of_the_shipped_ladder(self):
        """The lexer's strings, unescaped by tomllib, are exactly tomllib's (as multisets), and its
        full-line comments are the lines that start with `#`."""
        with open(ld.FILE, encoding="utf-8") as fh:
            text = fh.read()
        comments, strings = ld.toml_prose(text)
        vals = []

        def walk(x):
            if isinstance(x, str):
                vals.append(x)
            elif isinstance(x, list):
                for y in x:
                    walk(y)
            elif isinstance(x, dict):
                for y in x.values():
                    walk(y)
        walk(tomllib.loads(text))
        got = [tomllib.loads('x = """%s"""' % "\n".join(t for _, t in parts))["x"] for _, _, parts in strings]
        self.assertEqual(sorted(got), sorted(vals))
        self.assertEqual([ln for ln, _, full in comments if full],
                         [k + 1 for k, x in enumerate(text.split("\n")) if x.lstrip().startswith("#")])

    def test_each_lineref_breakage_fails_alone_and_passes_dated(self):
        ns = {"__name__": "ladder_breakages"}
        path = os.path.join(ROOT, "tools", "fixtures", "ladder", "breakages.py")
        with open(path, encoding="utf-8") as fh:
            exec(compile(fh.read(), path, "exec"), ns)
        with open(ld.FILE, encoding="utf-8") as fh:
            text = fh.read()
        names, labels = ld.lean_names(), ld.ett_labels()
        self.assertEqual(set(ns["LINEREF_BREAKAGES"]),
                         {"lineref-comment", "lineref-note", "lineref-statement", "lineref-far"})
        for name, (want, _) in ns["LINEREF_BREAKAGES"].items():
            bad = ns["broken"](text, name)
            errs = ld.check(tomllib.loads(bad), names, labels, text=bad)
            self.assertEqual(len(errs), 1, (name, errs))
            self.assertIn(want, errs[0], name)
            self.assertIn("Causal/Ladder/Basic.lean:12, :20", errs[0], name)
            self.assertEqual(ld.check(tomllib.loads(bad), names, labels), [], name)    # the lint alone
            for dated in (bad.replace("read at", "read at fb728e2b,"),
                          bad.replace("Causal/Ladder/Basic.lean:12", "ghd_02_19.tex:12")):
                self.assertEqual(ld.check(tomllib.loads(dated), names, labels, text=dated), [], name)


class LadderLineRefNear(unittest.TestCase):
    """T-tool-ladder-lineref-near: a Lean line reference is dated only by a commit annotation of its
    paragraph on a file line at most LINEREF_NEAR = 3 from the reference's, either way (tools/ladder.py's
    docstring, "Line references": near, violation). Before it, one sha anywhere in a paragraph dated
    every reference of it."""

    SHA = "fb728e2b"

    def lint(self, src):
        return ld.lineref_violations(src)

    def para(self, gap, above=True, ref="Causal/X.lean:12"):
        """One comment paragraph: the reference and the only annotation `gap` lines apart."""
        if gap == 0:
            return "# read at %s, dated %s.\n" % (ref, self.SHA)
        lines = ["# filler %d," % k for k in range(gap - 1)]
        a, r = "# dated %s," % self.SHA, "# read at %s." % ref
        return "\n".join([a] + lines + [r] if above else [r] + lines + [a]) + "\n"

    def test_the_bound_is_three_lines_either_way(self):
        self.assertEqual(ld.LINEREF_NEAR, 3)
        self.assertIn("at most LINEREF_NEAR = 3 lines away", ld.__doc__)
        for gap in range(8):
            for above in (True, False):
                src = self.para(gap, above)
                self.assertEqual(len(ld.prose_paragraphs(src)), 1, src)          # one paragraph each time
                errs = self.lint(src)
                if gap <= 3:
                    self.assertEqual(errs, [], src)
                    continue
                ref, sha = (gap + 1, 1) if above else (1, gap + 1)
                self.assertEqual(len(errs), 1, src)
                self.assertTrue(errs[0].startswith(
                    "line %d: a Lean line reference with no commit annotation within 3 lines of it in its "
                    "paragraph (comment, lines 1–%d): Causal/X.lean:12; the paragraph's nearest annotation, "
                    "%s at line %d, is %d lines away; date it (a commit within 3 lines, e.g. \"lines at "
                    "<sha>\") or cite the declaration by name" % (ref, gap + 1, self.SHA, sha, gap)), errs)

    def test_the_distance_is_between_the_two_tokens_lines(self):
        # the annotation's own line counts, not the line its sentence starts on: 4 lines, though the
        # sentence that dates the history starts on the reference's next line
        self.assertEqual(len(self.lint("# Causal/X.lean:12. Its\n# history is\n# long\n# and\n# dated %s.\n"
                                       % self.SHA)), 1)
        # nor the line the paragraph starts on: the item's marker is 5 lines above, its sha 3 below
        self.assertEqual(self.lint("# * an item,\n#   a\n#   b\n#   c\n#   d\n#   Causal/X.lean:12,\n#   e\n"
                                   "#   f\n#   at %s\n" % self.SHA), [])
        # two annotations: the near one dates it; both far, the nearest is named (above on a tie)
        two = "# at 1234567\n# a\n# b\n# c\n# d\n# Causal/X.lean:12\n# e\n# f\n%s# g %s\n"
        self.assertEqual(self.lint(two % ("", self.SHA)), [])
        errs = self.lint(two % ("# h\n", self.SHA))
        self.assertEqual(len(errs), 1, errs)
        self.assertIn("nearest annotation, %s at line 10, is 4 lines away;" % self.SHA, errs[0])
        tie = self.lint("# at 1234567\n# a\n# b\n# c\n# Causal/X.lean:12\n# d\n# e\n# f\n# g %s\n" % self.SHA)
        self.assertIn("nearest annotation, 1234567 at line 1, is 4 lines away;", tie[0])
        # the paragraph still bounds it: 2 lines away, across an empty `#` line, and no nearest is named
        errs = self.lint("# Causal/X.lean:12\n#\n# %s\n" % self.SHA)
        self.assertEqual(len(errs), 1, errs)
        self.assertNotIn("nearest", errs[0])

    def test_each_reference_is_measured_from_its_own_line(self):
        head = "# Causal/X.lean:12 (at %s), then\n# a\n# b\n# c\n# its :20\n" % self.SHA
        errs = self.lint(head)
        self.assertEqual(len(errs), 1, errs)
        self.assertTrue(errs[0].startswith("line 5: "), errs)
        self.assertIn("(comment, lines 1–5): :20; the paragraph's nearest annotation, %s at line 1, is 4 "
                      "lines away;" % self.SHA, errs[0])
        self.assertEqual(self.lint(head.replace("# c\n", "")), [])          # :20 3 lines below: dated
        bare = self.lint("# Causal/X.lean:12, then\n# a\n# b\n# c\n# its :20 (at %s)\n" % self.SHA)
        self.assertIn("(comment, lines 1–5): Causal/X.lean:12; the paragraph's", bare[0])
        many = self.lint("# Causal/X.lean:12,\n# Causal/Y.lean:3,\n# a\n# b\n# c\n# Causal/Z.lean:4\n# at %s\n"
                         % self.SHA)
        self.assertEqual(len(many), 1, many)                                # one per paragraph
        self.assertIn("): Causal/X.lean:12 (line 1); Causal/Y.lean:3 (line 2); the paragraph's nearest "
                      "annotation, %s at line 7, is 6 lines away;" % self.SHA, many[0])

    def test_a_string_uses_its_own_lines(self):
        long = " ".join("word" for _ in range(1500))
        self.assertEqual(self.lint('note = "Causal/X.lean:12, %s, read at %s"\n' % (long, self.SHA)), [])
        # an escaped newline is no line: one source line, distance 0
        self.assertEqual(self.lint('note = "Causal/X.lean:12\\n\\n\\n\\n\\nat %s"\n' % self.SHA), [])
        for q in ('"""', "'''"):
            far = '[ambient]\nnote = %s\nCausal/X.lean:12\na\nb\nc\nat %s%s\n' % (q, self.SHA, q)
            errs = self.lint(far)
            self.assertEqual(len(errs), 1, (q, errs))
            self.assertTrue(errs[0].startswith("line 3: "), errs)              # the file's line
            self.assertIn("(note of [ambient], lines 3–7): Causal/X.lean:12; the paragraph's nearest "
                          "annotation, %s at line 7, is 4 lines away;" % self.SHA, errs[0])
            self.assertEqual(self.lint(far.replace("\nc\n", "\n")), [], q)
        # a comment right above the string is another paragraph: it never dates it, near or not
        self.assertEqual(len(self.lint('# at %s\nnote = "Causal/X.lean:12"\n' % self.SHA)), 1)

    def test_a_long_run_is_no_longer_dated_by_one_sha(self):
        """The shape of the ladder's 265-line change-log run: five shas, a reference 30 lines from the
        nearest. One paragraph, dated; the reference fails, and passes 3 lines from a sha."""
        shas = {10: "82a2f330", 60: "5654963", 120: "04727ec4", 200: "bdce0bdd", 260: "aa3af230"}

        def run(ref_at):
            return "".join("# %s line %d of the change log\n" % (
                ("at " + shas[k]) if k in shas else ("Causal/Ladder/Dual.lean:12, read" if k == ref_at else "a"),
                k) for k in range(1, 266))
        src = run(150)
        (para,) = ld.prose_paragraphs(src)
        self.assertEqual((para[1], para[2]), (1, 265))
        self.assertEqual(sum(1 for _, t in para[3] if ld.COMMIT.search(t)), 5)
        errs = self.lint(src)
        self.assertEqual(len(errs), 1, errs)
        self.assertIn("line 150: ", errs[0])
        self.assertIn("04727ec4 at line 120, is 30 lines away", errs[0])
        self.assertEqual(self.lint(run(123)), [])
        self.assertEqual(len(self.lint(run(124))), 1)
        self.assertEqual(self.lint(run(57)), [])

    def test_the_shipped_dated_excerpts_are_within_three_lines(self):
        def dist(src):
            out = []
            for _, _, _, lines in ld.prose_paragraphs(src):
                dates = [ln for ln, t in lines for _ in ld.COMMIT.finditer(t)]
                out += [min(abs(ln - d) for d in dates) for ln, _ in ld.lean_line_refs(lines)]
            return out
        self.assertEqual({k: dist(v) for k, v in HEAD_DATED.items()},
                         {"meets-cauchy": [1, 1, 0, 0], "sub-arc": [0, 1, 1], "ppcm": [0, 0]})
        # Ppcm.lean:188 dated only by its own (aa3af230): the paragraph's other shas are 6 lines up
        src = HEAD_DATED["ppcm"]
        cut = src.replace(" (aa3af230)", "")
        self.assertEqual(cut.count("\n"), src.count("\n"))
        self.assertTrue(ld.COMMIT.search(cut))                                # still a dated paragraph
        errs = self.lint(cut)
        self.assertEqual(len(errs), 1, errs)
        self.assertIn("line 8: ", errs[0])
        self.assertIn("): Causal/CBG/Ppcm.lean:188, :192; the paragraph's nearest annotation, a4fb5a09 at "
                      "line 2, is 6 lines away;", errs[0])
        # SubArc.lean:568 and its :513, :520 without line 5's sha: 2 and 3 lines from line 3's, dated;
        # without line 3's too, 4 and 5 from line 1's b5b0a37d
        one = HEAD_DATED["sub-arc"].replace(" (at 4a78ce34)", "")
        self.assertEqual(self.lint(one), [])
        two = one.replace("; lines at 4a78ce34", "")
        self.assertNotEqual(two, one)
        errs = self.lint(two)
        self.assertEqual(len(errs), 1, errs)
        self.assertIn("Causal/CExtConnexeCauchy/SubArc.lean:568 (line 5); :513, :520 (line 6); the paragraph's "
                      "nearest annotation, b5b0a37d at line 1, is 4 lines away;", errs[0])

    def test_which_words_date_a_reference(self):
        """The docstring's annotation, as corrected: every 7-40 hex word with a digit counts, a commit
        or not (a compact date, a word after `-`); a dashed date does not."""
        for word in ("20261128", "1234567", "T-abc1234", "DEC-1234567", self.SHA):
            self.assertEqual(self.lint("# Causal/X.lean:12, %s\n" % word), [], word)
            self.assertIn(word if word != self.SHA else "fb728e2b", ld.__doc__)
        for word in ("2026-11-28", "defaced", "FB728E2B", "abc123", "1" * 41, "fb728e2bz", "Causal.foo_4a78ce34"):
            self.assertEqual(len(self.lint("# Causal/X.lean:12, %s\n" % word)), 1, word)
        self.assertIn("2026-11-28", ld.__doc__)
        self.assertNotIn("calendar date is not one", " ".join(ld.__doc__.split()))

    def test_the_far_breakage_fails_and_passes_three_lines_away(self):
        ns = {"__name__": "ladder_breakages"}
        path = os.path.join(ROOT, "tools", "fixtures", "ladder", "breakages.py")
        with open(path, encoding="utf-8") as fh:
            exec(compile(fh.read(), path, "exec"), ns)
        with open(ld.FILE, encoding="utf-8") as fh:
            text = fh.read()
        names, labels = ld.lean_names(), ld.ett_labels()
        bad = ns["broken"](text, "lineref-far")
        end = text.rstrip("\n").count("\n") + 1                       # the shipped ladder's last line
        (para,) = [p for p in ld.prose_paragraphs(bad) if p[1] > end and ld.lean_line_refs(p[3])]
        self.assertEqual(len([m for _, t in para[3] for m in ld.COMMIT.finditer(t)]), 1)   # dated, once
        errs = ld.check(tomllib.loads(bad), names, labels, text=bad)
        self.assertEqual(len(errs), 1, errs)
        self.assertIn("(comment, lines %d–%d): Causal/Ladder/Basic.lean:12, :20; the paragraph's nearest "
                      "annotation, fb728e2b at line %d, is 4 lines away;" % (para[1], para[2], para[1]), errs[0])
        self.assertEqual(para[2] - para[1], 4)
        filler = ns["LINEREF_FAR_FILLER"]
        self.assertEqual(bad.count(filler), 1)
        near = bad.replace(filler, "")
        self.assertEqual(ld.check(tomllib.loads(near), names, labels, text=near), [])  # 3 lines away


def _load_coverage():
    """lean-causal/scripts/dual_rule_coverage.py as a module (it lives outside tools/, beside sorry_count.py)."""
    import importlib.util
    spec = importlib.util.spec_from_file_location(
        "dual_rule_coverage", os.path.join(ROOT, "lean-causal", "scripts", "dual_rule_coverage.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


drc = _load_coverage()
DCFIX = os.path.join(ROOT, "tools", "fixtures", "ladder", "dual-coverage")


def dc_examples():
    """A DualTest-shaped text with three derived examples (a's two diagonals, b's first) and one refuted."""
    return "\n".join([
        "import Causal.Ladder.Rules", "", "variable {M : Type u} [TopologicalSpace M] (C C' : Causal.Causality M)", "",
        "/-! ## Derived across time reversal, from one property -/", "",
        "-- a(C) ⇒ a(C.dual)", "example (_h0 : A C) : A C.dual := by causal_ladder",
        "-- a(C.dual) ⇒ a(C)", "example (_h0 : A C.dual) : A C := by causal_ladder",
        "-- b(C) ⇒ b(C.dual)", "example (_h0 : B C) : B C.dual := by causal_ladder", "",
        "/-! ## Not derived across time reversal: refuted pairs -/", "",
        "-- a(C) ⇏ c(C.dual) (refuted: w)", "example (_h0 : A C) : True := by",
        "  fail_if_success have : Cc C.dual := by causal_ladder", "  trivial", ""])


def dc_msg(line, data, severity="error"):
    return json.dumps({"pos": {"line": line, "column": 2}, "severity": severity, "data": data})


class DualRuleCoverage(unittest.TestCase):
    """T-tac-dual-rule-coverage: lean-causal/scripts/dual_rule_coverage.py, kb/0264's erase-and-fail
    check made mechanical. No test runs Lean: the texts it reads, the scratch files it writes and
    its verdict on Lean's messages are tested here, the verdict on stubbed messages and on two
    recorded outputs of the script on node1 (tools/fixtures/ladder/dual-coverage: is_causal's file
    erasing its own rules, covered, and erasing tarentin's instead, the fixture on which it fails)."""

    @classmethod
    def setUpClass(cls):
        with open(ld.DUAL, encoding="utf-8") as fh:
            cls.keys = drc.parse_dual(fh.read())
        with open(ld.DUAL_TEST, encoding="utf-8") as fh:
            cls.dual_test = fh.read()
        cls.dt = drc.parse_dual_test(cls.dual_test)
        with open(ld.RULES, encoding="utf-8") as fh:
            cls.facts = drc.parse_facts(fh.read())
        cls.ix, cls.data = ld.lean_index(), ld.load()
        cls.edges = ld.dual_lits(cls.data, cls.ix)[4]

    def _by(self, kid):
        return next(k for k in self.keys if k["id"] == kid)

    def _rules(self, partner):
        """The rules of an EXCEPTION's partner: a dual key's, or a fact's (`fact:<id>`)."""
        if partner.startswith(drc.FACT):
            return set(self.facts[partner[len(drc.FACT):]])
        return {r["name"] for r in self._by(partner)["rules"]}

    def test_the_keys_and_rules_read_off_dual_are_the_emitters(self):
        rev, intro, faults = ld.dual_keys(self.data, self.ix)
        self.assertEqual(faults, [])
        ns = "Causal.LadderDual."
        want = [(r["id"], "two", None, sorted([ns + r["name"] + "_dual", ns + r["name"] + "_of_dual"]))
                for r in rev if r["sort"] == "causality"]
        want += [(i["id"], "intro", i["target"], [ns + i["name"]]) for i in intro]
        want += [(r["id"], "pair", None, sorted([ns + r["name"] + "_dual", ns + r["name"] + "_of_dual"]))
                 for r in rev if r["sort"] == "pair"]
        got = [(k["id"], k["kind"], k["target"], sorted(r["name"] for r in k["rules"])) for k in self.keys]
        self.assertEqual(got, want)
        self.assertEqual((len(self.keys), sum(len(k["rules"]) for k in self.keys)), (26, 49))
        for k in self.keys:          # the patterned rule is the one into C.dual
            for r in k["rules"]:
                self.assertEqual(r["dir"], "intro" if k["kind"] == "intro" else
                                 "of" if r["name"].endswith("_of_dual") else "to", r["name"])

    def test_the_derived_examples_and_each_keys_own(self):
        exs = self.dt["examples"]
        kinds = [e["kind"] for e in exs]
        # what the ladder's model says DualTest derives, read here off dual_close (not off the text), so
        # that an example the parser drops or misreads fails whatever the ladder's size
        forms, ids, two, one, edges = ld.dual_lits(self.data, self.ix)
        single = [([(a, s)], (b, 1 - s)) for a in ids for s in (0, 1) for b in ids
                  if (b, 1 - s) in ld.dual_close({(a, s)}, edges, two, one)]
        conj = [([(x, 0 if x in two else 1) for x in e["from"]], (e["to"], 1)) for e in edges
                if isinstance(e["from"], list) and len(e["from"]) > 1 and set(e["from"]) & set(two)]
        self.assertEqual([(e["lhs"], e["rhs"]) for e in exs if e["kind"] == "single"], single)
        self.assertEqual([(e["lhs"], e["rhs"]) for e in exs if e["kind"] == "conj"], conj)
        self.assertTrue(single and conj)
        self.assertEqual([kinds.count(k) for k in ("intro", "pair")],
                         [2 * sum(1 for k in self.keys if k["kind"] == x) for x in ("intro", "pair")])
        self.assertEqual(len(exs), self.dual_test.count(drc.PROBE_TAIL) - self.dual_test.count("fail_if_success"))
        self.assertTrue(all(e["text"] == self.dual_test.split("\n")[e["line"] - 1] for e in exs))
        for k in self.keys:
            mine = drc.own(k, exs)
            self.assertEqual(len(mine), 2, k["id"])
            got = sorted(exs[n - 1]["comment"] for n in mine)
            if k["kind"] == "intro":
                f, t = "%s(C) ∧ %s(C.dual)" % (k["id"], k["id"]), k["target"]
                self.assertEqual(got, ["%s ⇒ %s(C) (%s)" % (f, t, k["rules"][0]["name"].split(".")[-1]),
                                       "%s ⇒ %s(C.dual) (%s)" % (f, t, k["rules"][0]["name"].split(".")[-1])])
            else:
                a, b = ("C, C'", "C.dual, C'.dual") if k["kind"] == "pair" else ("C", "C.dual")
                self.assertEqual(got, sorted(["%s(%s) ⇒ %s(%s)" % (k["id"], a, k["id"], b),
                                              "%s(%s) ⇒ %s(%s)" % (k["id"], b, k["id"], a)]))
                to, of = drc.own(k, exs, "to"), drc.own(k, exs, "of")
                self.assertEqual(sorted(to + of), mine)
                self.assertEqual(exs[to[0] - 1]["lhs"], [(k["id"], 0)])

    def test_an_unknown_format_is_refused(self):
        with self.assertRaises(drc.Unreadable):
            drc.parse_dual_test(dc_examples().replace("/-! ## Not derived", "/-! ## Something else"))
        with self.assertRaises(drc.Unreadable):
            drc.parse_dual_test(dc_examples().replace("-- a(C.dual) ⇒ a(C)\n", "\n"))
        with self.assertRaises(drc.Unreadable):
            drc.parse_dual("namespace Causal.LadderDual\n/-! ## Two-sided nodes -/\n-- p: L (an iff)\n"
                           "attribute [aesop safe forward (rule_sets := [CausalLadder])] p_of_dual\n")   # no p_dual
        with self.assertRaises(drc.Unreadable):
            drc.split_example("example (h : A C) := by causal_ladder")

    def test_the_probe_is_dualtests_refuted_form(self):
        pair = next(e for e in self.dt["examples"] if e["kind"] == "pair" and "Opens" in e["hyps"])
        self.assertTrue(pair["hyps"].startswith("(W : TopologicalSpace.Opens M) (_h0 : "))
        self.assertEqual(pair["text"], "example %s : %s := by causal_ladder" % (pair["hyps"], pair["goal"]))
        lines = drc.probe_lines(pair, "probe")
        self.assertEqual(lines[0], "-- [probe %d] %s" % (pair["n"], pair["comment"]))
        refuted = re.search(r"\nexample (\(.*\)) : True := by\n  fail_if_success have : (.*) := by causal_ladder\n"
                            r"  trivial\n", self.dual_test)
        self.assertIsNotNone(refuted)                   # DualTest's own negative form, which the probe copies
        self.assertEqual(lines[1:], ["example %s : True := by" % pair["hyps"],
                                     "  fail_if_success have : %s := by causal_ladder" % pair["goal"], "  trivial"])

    def test_the_shipped_plan(self):
        runs = drc.plan(self.keys, self.dt, edges=self.edges, facts=self.facts)
        self.assertEqual([n for n, *_ in runs][:3], ["baseline", "is_causal", "strongly_causal"])
        self.assertEqual(len(runs), 1 + 26 + sum(len(p) for _, p in drc.EXCEPTIONS.values()))
        name, _, text, meta = next(r for r in runs if r[0] == "causally_open")
        bl = drc.blocks(text)
        roles = [b[0] for b in bl]
        self.assertEqual([roles.count(r) for r in ("pre", "own", "probe", "control")],
                         [2, 2, len(self.dt["examples"]) - 2, 1])
        lines = text.split("\n")
        erase = next(i + 1 for i, x in enumerate(lines) if x.startswith("erase_aesop_rules"))
        self.assertEqual(lines[erase - 1], "erase_aesop_rules [Causal.LadderDual.causallyOpen_of_dual (rule_sets := "
                         "[CausalLadder]), Causal.LadderDual.causallyOpen_dual (rule_sets := [CausalLadder])]")
        self.assertTrue(all(b[3] < erase for b in bl if b[0] == "pre"))
        self.assertTrue(all(b[2] > erase for b in bl if b[0] != "pre"))
        self.assertEqual(bl[-1][0], "control")
        self.assertTrue(all(t.endswith("\nend\n\n%s\n" % drc.SENTINEL_LINE) for _, _, t, _ in runs))
        self.assertEqual(lines.index(drc.SENTINEL_LINE) + 1, len(lines) - 1)     # the last line, after `end`
        ex = {e["n"]: e for e in self.dt["examples"]}
        for role, n, first, last in bl:
            self.assertTrue(lines[first - 1].startswith("-- [%s %d] %s" % (role, n, ex[n]["comment"])))
            self.assertEqual(lines[first:last], [ex[n]["text"]] if role in ("pre", "control") else
                             drc.probe_lines(ex[n], role)[1:])
        ctl = meta["control"]                         # another key's own example, which the erasure keeps
        self.assertNotIn(ctl, meta["own"])
        self.assertIn(ctl, meta["predicted_closing"])
        base = drc.blocks(runs[0][2])
        n = len(self.dt["examples"])
        self.assertEqual(([b[0] for b in base].count("probe"), len(base)), (n, n))
        self.assertNotIn("erase_aesop_rules", runs[0][2])
        rules = drc.plan(self.keys, self.dt, per_rule=True, edges=self.edges, facts=self.facts)
        self.assertEqual(len(rules), 1 + 49 + sum(len(self._by(k)["rules"]) * len(p)
                                                 for k, (_, p) in drc.EXCEPTIONS.items()))
        joint = [r for r in runs if r[3].get("joint")]
        self.assertEqual({(r[3]["key"], r[3]["joint"]) for r in joint},
                         {(k, p) for k, (_, ps) in drc.EXCEPTIONS.items() for p in ps})
        for _, _, _, m in joint:
            self.assertEqual(set(m["erased"]), self._rules(m["key"]) | self._rules(m["joint"]))
        fix = drc.plan(self.keys, self.dt, only={"is_causal"}, erase_instead="tarentin", edges=self.edges,
                       facts=self.facts)
        self.assertEqual([r[3]["erased"] for r in fix[1:]], [[r["name"] for r in self._by("tarentin")["rules"]]])

    def _scratch(self, owns=(1,), control=3, erased=("R.a_of_dual", "R.a_dual")):
        dt = drc.parse_dual_test(dc_examples())
        return drc.scratch(dt, "t", list(erased), list(owns), control)

    def _lines(self, text):
        return {(b[0], b[1]): b[2] + 1 for b in drc.blocks(text)}      # the example's first line

    def _end(self, text):
        """The sentinel's message, at the line of the scratch text's `#print`."""
        return dc_msg(text.split("\n").index(drc.SENTINEL_LINE) + 1, drc.SENTINEL, "information")

    def test_verdicts_on_stubbed_messages(self):
        text = self._scratch()
        at = self._lines(text)
        self.assertTrue(text.endswith("\nend\n\n%s\n" % drc.SENTINEL_LINE))
        close2 = [dc_msg(at[("probe", 2)] + 1, drc.SUCCEEDED + ":\n  have …")]   # probe 2 still closes, own 1 not
        ok = close2 + [self._end(text)]
        v = drc.verdict(text, drc.messages("\n".join(ok)), 1)
        self.assertEqual((v["status"], v["own"], v["probe"], v["pre"], v["control"], v["anomalies"]),
                         ("covered", {1: False}, {2: True, 3: False}, {1: True}, {3: True}, []))
        # the simulated "erasure leaves the example closing": own 1 closes too
        bad = close2 + [dc_msg(at[("own", 1)] + 1, drc.SUCCEEDED + ":\n  have …"), self._end(text)]
        v = drc.verdict(text, drc.messages("\n".join(bad)), 1)
        self.assertEqual((v["status"], v["own"]), ("uncovered", {1: True}))
        cases = {   # each makes the run unreadable
            "control fails": close2 + [dc_msg(at[("control", 3)], drc.AESOP_FAILED + ", failed to prove the goal"),
                                       self._end(text)],
            "pre fails": [dc_msg(at[("pre", 1)], drc.AESOP_FAILED + ", failed to prove the goal")] + ok,
            "outside": [dc_msg(text.split("\n").index(next(x for x in text.split("\n")
                                                           if x.startswith("erase_aesop"))) + 1,
                               "unknown identifier: R.a_dual")] + ok,
            "other error": [dc_msg(at[("probe", 2)], "unknown identifier 'B'"), self._end(text)],
            "warning": close2 + [dc_msg(at[("own", 1)], "unused variable", "warning"), self._end(text)],
            "not json": ok + ["error: something"],
        }
        for why, ms in cases.items():
            v = drc.verdict(text, drc.messages("\n".join(ms)), 1)
            self.assertEqual(v["status"], "invalid", why)
            self.assertTrue(v["anomalies"], why)
        self.assertEqual(drc.verdict(text, [], 1)["status"], "invalid")          # a crash: no message
        self.assertEqual(drc.verdict(text, drc.messages("\n".join(ok)), 0)["status"], "invalid")
        v = drc.verdict(text, drc.messages(self._end(text)), 0)                 # every probe fails: still read
        self.assertEqual((v["status"], v["anomalies"]), ("covered", []))
        base = drc.scratch(drc.parse_dual_test(dc_examples()), "b", [], [], None)
        bat = self._lines(base)
        every = [dc_msg(bat[("probe", n)] + 1, drc.SUCCEEDED) for n in (1, 2, 3)]
        self.assertEqual(drc.verdict(base, drc.messages("\n".join(every + [self._end(base)])), 1)["status"],
                         "baseline-ok")
        v = drc.verdict(base, drc.messages("\n".join(every[:2] + [self._end(base)])), 1)
        self.assertEqual((v["status"], v["not_closing"]), ("baseline-failed", [3]))
        self.assertEqual(drc.verdict(base, drc.messages("\n".join(every)), 1)["status"], "baseline-failed")

    def test_a_killed_truncated_or_capped_run_is_never_covered(self):
        """Fix round 1 (AUDIT-1 findings[0]): a compile that stops after the closing probes have reported
        and before the own probes and the control would leave them silent, which reads 'fails' and
        'closes': covered. The exit status and the sentinel make every such run invalid."""
        text = self._scratch()
        at = self._lines(text)
        close2 = [dc_msg(at[("probe", 2)] + 1, drc.SUCCEEDED + ":\n  have …")]
        cases = {
            "killed, rc -9, no sentinel": (close2, -9),
            "killed, rc -9, sentinel printed": (close2 + [self._end(text)], -9),
            "rc 137": (close2 + [self._end(text)], 137),
            "rc 2": (close2 + [self._end(text)], 2),
            "rc 1, the sentinel missing": (close2, 1),
            "rc 0, the sentinel missing": ([], 0),
            "a message after the sentinel": ([self._end(text)] + close2, 1),
            "two sentinels": (close2 + [self._end(text)] * 2, 1),
            "a sentinel at another line": (close2 + [dc_msg(at[("control", 3)], drc.SENTINEL, "information")], 1),
            "capped at maxErrors": (close2 + [dc_msg(at[("probe", 3)] + 1, "maximum number of errors (100; from "
                                                     "option `maxErrors`) reached, exiting")], 1),
        }
        for why, (ms, rc) in cases.items():
            v = drc.verdict(text, drc.messages("\n".join(ms)), rc)
            self.assertEqual(v["status"], "invalid", why)
            self.assertTrue(v["anomalies"], why)
        v = drc.verdict(text.replace(drc.SENTINEL_LINE + "\n", ""), drc.messages("\n".join(close2)), 1)
        self.assertIn("the scratch file has 0 end-of-file sentinels, not one", v["anomalies"])
        # the recorded covered output (real Lean output), cut before its last messages, or with a signal's status
        with open(os.path.join(DCFIX, "covered", "Erase_is_causal.lean"), encoding="utf-8") as fh:
            real = fh.read()
        with open(os.path.join(DCFIX, "covered", "Erase_is_causal.out"), encoding="utf-8") as fh:
            rc, out = drc.read_out(fh.read())
        lines = [x for x in out.split("\n") if x.strip()]
        self.assertEqual(drc.verdict(real, drc.messages("\n".join(lines)), rc)["status"], "covered")
        for cut in (1, 2, 40):
            self.assertEqual(drc.verdict(real, drc.messages("\n".join(lines[:-cut])), rc)["status"], "invalid", cut)
        self.assertEqual(drc.verdict(real, drc.messages("\n".join(lines)), -9)["status"], "invalid")
        self.assertEqual(drc.verdict(real, drc.messages("\n".join(lines[:-1] + [lines[-1][:40]])), rc)["status"],
                         "invalid")                                     # a last line cut mid-write

    def test_the_lean_and_lake_commands(self):
        """Fix round 1 (AUDIT-1 findings[1]): freshness is Lake's `--no-build` verdict, not mtimes; and
        Lean runs without its error cap."""
        cmd = drc.compile_command("/tmp/x.lean", "0-11")
        self.assertEqual(cmd[cmd.index("lake"):], ["lake", "env", "lean", "-DmaxErrors=0", "--json", "/tmp/x.lean"])
        fresh = drc.fresh_command("0-11")
        self.assertEqual(fresh[fresh.index("lake"):], ["lake", "build", "--no-build", "Causal.Ladder.Rules",
                                                       "Causal.Ladder.Dual", "Causal.Ladder.DualTest"])
        if fresh[0] == "taskset":
            self.assertEqual(fresh[:3], ["taskset", "-c", "0-11"])
        self.assertIsNone(drc.freshness_problem(0, "All targets up-to-date (3139 jobs)."))
        stale, other = drc.freshness_problem(3, "error: target is out-of-date"), drc.freshness_problem(1, "error: bad")
        self.assertIsNotNone(stale)
        self.assertIsNotNone(other)
        self.assertIn("out of date", stale)
        self.assertIn("exited 1", other)
        self.assertFalse(hasattr(drc, "stale_oleans"))
        with open(drc.__file__, encoding="utf-8") as fh:
            self.assertNotIn("getmtime", fh.read())

    def _run(self, status, key="a", **kw):
        own = {1: status == "uncovered"}
        return {"name": kw.pop("name", key), "key": key, "verdict": {"status": status, "own": own, "anomalies": []},
                "comments": {1: "a(C) ⇒ a(C.dual)"}, **kw}

    def test_exit_status(self):
        good = {"verdict": {"status": "baseline-ok", "anomalies": []}}
        self.assertEqual(drc.exit_status([self._run("covered")], good, {})[:2], (0, []))
        st, why, _ = drc.exit_status([self._run("uncovered")], good, {})
        self.assertEqual(st, 1)
        self.assertEqual(why, ["a: not covered: its erasure leaves [1] a(C) ⇒ a(C.dual) closing"])
        self.assertEqual(drc.exit_status([self._run("invalid")], good, {})[0], 1)
        self.assertEqual(drc.exit_status([self._run("covered")], None, {})[0], 1)
        self.assertEqual(drc.exit_status([], {"verdict": {"status": "baseline-failed", "anomalies": [],
                                                           "not_closing": [3]}}, {})[0], 1)
        exc = {"a": ("its route", ("b",))}
        st, why, notes = drc.exit_status([self._run("uncovered"), self._run("covered", name="a+b", joint="b")], good, exc)
        self.assertEqual((st, why), (0, []))
        self.assertIn("an EXCEPTION", notes[0])
        self.assertIn("its route", notes[0])
        for bad in ([self._run("covered")],                                  # a stale exception
                    [self._run("uncovered", name="a+b", joint="b")],         # the reason does not hold
                    [self._run("uncovered", erase_instead="b")]):            # the fixture is never excepted
            self.assertEqual(drc.exit_status(bad, good, exc)[0], 1, bad)
        with self.assertRaises(drc.Unreadable):
            drc.plan(self.keys, self.dt, exceptions={"nosuch": ("r", ("is_causal",))})
        with self.assertRaises(drc.Unreadable):
            drc.plan(self.keys, self.dt, exceptions={"is_causal": ("r", ())})

    def test_the_recorded_fixture_fails_and_its_twin_passes(self):
        """The two files differ in their erasure only (and the title naming it): is_causal's own
        rules (covered) and tarentin's (the fixture: is_causal's examples close, the check fails)."""
        got = {}
        for case in ("covered", "uncovered"):
            d = os.path.join(DCFIX, case)
            with open(os.path.join(d, "Erase_is_causal.lean"), encoding="utf-8") as fh:
                text = fh.read()
            with open(os.path.join(d, "Erase_is_causal.out"), encoding="utf-8") as fh:
                rc, out = drc.read_out(fh.read())
            ms = drc.messages(out)
            self.assertEqual((ms[-1]["severity"], ms[-1]["data"]), ("information", drc.SENTINEL))
            self.assertTrue(all(m["severity"] == "error" and m["data"].startswith(drc.SUCCEEDED) for m in ms[:-1]))
            v = drc.verdict(text, ms, rc)
            got[case] = (text, v)
            run = {"name": "is_causal", "key": "is_causal", "verdict": v, "erase_instead": "tarentin" * (case != "covered"),
                   "comments": {n: "" for n in v["own"]}}
            self.assertEqual(drc.exit_status([run], {"verdict": {"status": "baseline-ok"}})[0],
                             0 if case == "covered" else 1)
        (t0, v0), (t1, v1) = got["covered"], got["uncovered"]
        diff = [i for i, (a, b) in enumerate(zip(t0.split("\n"), t1.split("\n"))) if a != b]
        self.assertEqual(len(diff), 2)
        self.assertTrue(t1.split("\n")[diff[1]].startswith("erase_aesop_rules [Causal.LadderDual.tarentin_of_dual"))
        self.assertEqual((v0["status"], v0["own"], v0["pre"], v0["control"]),
                         ("covered", {1: False, 2: False}, {1: True, 2: True}, {3: True}))
        self.assertEqual((v1["status"], v1["own"]), ("uncovered", {1: True, 2: True}))
        self.assertEqual(sorted(n for n, c in v1["probe"].items() if not c), [41, 42])   # tarentin's own, lost

    def test_dry_run_problems(self):
        lines = ["ladder: lean-causal/Causal/Ladder/%s.lean unchanged" % m for m in ("Rules", "Test", "Dual", "DualTest")]
        self.assertEqual(drc.dry_run_problems("\n".join(lines)), [])
        self.assertEqual(drc.dry_run_problems("\n".join(lines[:1] + lines[2:])), [])     # Test.lean is not read
        stale = [x.replace("DualTest.lean unchanged", "DualTest.lean would change") for x in lines]
        self.assertEqual(drc.dry_run_problems("\n".join(stale)), ["ladder: lean-causal/Causal/Ladder/DualTest.lean "
                                                                  "would change"])
        kept = lines[:2] + ["ladder: lean-causal/Causal/Ladder/Dual.lean is hand-written: kept (…)"]
        self.assertEqual(len(drc.dry_run_problems("\n".join(kept))), 2)                   # Dual kept, DualTest absent
        r = subprocess.run([sys.executable, "-B", ld.__file__, "emit-lean", "--dry-run"], cwd=ROOT,
                           capture_output=True, text=True)
        self.assertEqual(drc.dry_run_problems(r.stdout), [], r.stdout)

    def test_the_model_is_dual_close_and_predicts_each_key_but_the_exceptions(self):
        forms, ids, two, one, edges = ld.dual_lits(self.data, self.ix)
        for e in self.dt["examples"]:
            if e["kind"] in ("single", "conj"):
                self.assertEqual(drc.model_close(set(e["lhs"]), edges, set(two), set(two), one),
                                 ld.dual_close(set(e["lhs"]), edges, two, one), e["comment"])
        exs = self.dt["examples"]
        self.assertEqual(drc.predicted_closing(exs, self.edges, self.keys, set()), {e["n"] for e in exs})
        for k in self.keys:
            keep = drc.predicted_closing(exs, self.edges, self.keys, {r["name"] for r in k["rules"]})
            mine = set(drc.own(k, exs))
            self.assertEqual(mine <= keep, k["id"] in drc.EXCEPTIONS, k["id"])
            self.assertEqual(bool(mine & keep), k["id"] in drc.EXCEPTIONS, k["id"])
            for p in drc.EXCEPTIONS.get(k["id"], ("", ()))[1]:
                gone = self._rules(k["id"]) | self._rules(p)
                self.assertFalse(mine & drc.predicted_closing(exs, self.edges, self.keys, gone), (k["id"], p))

    def test_the_facts_read_off_rules_are_the_emitters(self):
        """The rules an EXCEPTION's `fact:<id>` partner erases: each emitted [[fact]]'s witness, read off
        Rules.lean; a text whose fact lines moved is refused, never read as a fact without rules."""
        emitted = ld.emitted_facts(self.data, self.ix)[0]
        self.assertEqual(self.facts, {f["property"]: [f["witness"]] for f, *_ in emitted})
        self.assertIn("absolutely_minimal", self.facts)
        rule = "attribute [aesop safe %s (rule_sets := [CausalLadder])] %s"
        text = "\n".join(["-- a ⇒ b", rule % ("forward", "L.ab"), "-- fact: p, a premise above: also forward",
                          rule % ("apply", "L.p"), rule % ("forward (pattern := C)", "L.p"),
                          "-- fact: q (standing: T1)", rule % ("apply", "L.q"), "-- skipped fact L.r (r): sort: …"])
        self.assertEqual(drc.parse_facts(text), {"p": ["L.p"], "q": ["L.q"]})
        for bad in (text.replace(rule % ("apply", "L.q"), ""),                       # a fact without a rule
                    text.replace("[aesop safe apply", "[aesop norm apply"),           # a rule of another form
                    text.replace(rule % ("forward (pattern := C)", "L.p"), rule % ("forward (pattern := C)", "L.z"))):
            with self.assertRaises(drc.Unreadable):
                drc.parse_facts(bad)

    def test_a_fact_partner_is_erased_with_the_key_and_must_be_needed(self):
        """An exception made redundant by a fact is justified by a joint run erasing the fact's rules with
        the key's: the run is planned so, the model says the pair is needed, a fact that is not on the
        key's route leaves the joint run uncovered (the check fails), and one that is no rule of
        Rules.lean, or facts not read at all, are refused."""
        am = drc.FACT + "absolutely_minimal"
        self.assertEqual(drc.EXCEPTIONS["absolutely_minimal"][1], (am,))
        run = next(r for r in drc.plan(self.keys, self.dt, only={"absolutely_minimal"}, edges=self.edges,
                                       facts=self.facts) if r[3].get("joint"))
        self.assertEqual((run[0], run[1]), ("absolutely_minimal+" + am,
                                            "Erase_absolutely_minimal_with_fact_absolutely_minimal.lean"))
        self.assertIn("Causal.Causality.absolutelyMinimal (rule_sets := [CausalLadder])", next(
            x for x in run[2].split("\n") if x.startswith("erase_aesop_rules")))
        self.assertFalse(set(run[3]["own"]) & set(run[3]["predicted_closing"]))
        self.assertIn(run[3]["control"], run[3]["predicted_closing"])
        exc = {"globally_hyperbolic": ("not its route", (am,))}
        off = next(r for r in drc.plan(self.keys, self.dt, only={"globally_hyperbolic"}, edges=self.edges,
                                       exceptions=exc, facts=self.facts) if r[3].get("joint"))
        self.assertTrue(set(off[3]["own"]) <= set(off[3]["predicted_closing"]))
        good = {"verdict": {"status": "baseline-ok", "anomalies": []}}
        self.assertEqual(drc.exit_status([self._run("uncovered", key="globally_hyperbolic", name=off[0],
                                                    joint=am)], good, exc)[0], 1)
        for facts, partner in ((self.facts, drc.FACT + "nosuch"), (self.facts, "nosuch"), (None, am)):
            with self.assertRaises(drc.Unreadable):
                drc.plan(self.keys, self.dt, edges=self.edges, facts=facts,
                         exceptions={"absolutely_minimal": ("r", (partner,))})

    def test_the_cli_plans_on_the_shipped_tree_and_writes_nothing_there(self):
        script = drc.__file__
        self.assertFalse(any(drc._inside(script, os.path.join(ROOT, "lean-causal", d)) for d in ("Causal", "scaffold")))
        lad = os.path.dirname(ld.DUAL)
        before = {n: os.stat(os.path.join(lad, n)).st_mtime_ns for n in os.listdir(lad)}
        with tempfile.TemporaryDirectory() as tmp:
            r = subprocess.run([sys.executable, "-B", script, "--plan", "--keep", tmp], capture_output=True, text=True)
            self.assertEqual(r.returncode, 0, r.stdout + r.stderr)
            self.assertIn("26 keys, 49 rules (Dual.lean); %d derived examples (DualTest.lean); 26 runs"
                          % len(self.dt["examples"]), r.stdout)
            self.assertIn("nothing compiled", r.stdout)
            self.assertIn("freshness not checked (--plan compiles nothing and runs no lake)", r.stdout)
            files = sorted(os.listdir(tmp))
            self.assertEqual(len(files), 1 + 26 + sum(len(p) for _, p in drc.EXCEPTIONS.values()))
            self.assertIn("Baseline.lean", files)
        after = {n: os.stat(os.path.join(lad, n)).st_mtime_ns for n in os.listdir(lad)}
        self.assertEqual(after, before)
        for argv in (["--bogus"], ["--keep", os.path.join(ROOT, "lean-causal", "Causal", "x"), "--plan"],
                     ["--plan", "--key", "nosuch"]):
            r = subprocess.run([sys.executable, "-B", script] + argv, capture_output=True, text=True)
            self.assertEqual(r.returncode, 2, (argv, r.stdout, r.stderr))
        self.assertFalse(os.path.exists(os.path.join(ROOT, "lean-causal", "Causal", "x")))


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
