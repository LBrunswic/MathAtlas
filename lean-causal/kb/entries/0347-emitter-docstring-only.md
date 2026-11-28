---
id: 0347
title: Showing an emitter change touches docstrings only; testing a tree-conditional text
kind: pattern
created: 2026-11-28
---
To show a change of `tools/ladder.py`'s emitters (`emit_dual`, `emit_dual_test`, `emit_lean`) changes only docstring lines of the generated modules: diff the generated file against HEAD and check that every hunk lies inside `/-! … -/` (difflib over the line ranges of the module docstring), that Rules.lean and Test.lean keep their sha256 (emit-lean rewrites all four files, so mtimes move, not bytes), and that a constant dump of `Causal.Ladder.*` is byte-identical before and after (T-tac-dual-emitter-examples, `campaign/T-tac-dual-emitter-examples/scratch/`). A text that depends on the tree (here: name `Causal.Ladder.DualExamples` only when `"Causal.Ladder.DualExamples" in index["imports"]`) is tested both ways on `copy.deepcopy(ld.lean_index())` with the module removed or present, never on the memoised dict itself, and the test is shown to fail with the condition forced to True and to False.
