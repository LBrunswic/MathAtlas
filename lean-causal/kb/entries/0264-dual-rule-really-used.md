---
id: 0264
title: Show a dual rule is really used: erase it and watch examples fail
kind: pitfall
created: 2026-11-23
---
To check a new `causal_ladder` rule pair is what closes its examples, erase the pair and confirm the examples fail (T-tac-dual-has-chronal-neighbour: exactly 4 DualTest examples). Beware positives that close without it: `C.dual.dual` is `C` by `rfl`, so aesop's builtin `assumption` can close a goal about `C.dual.dual` from a hypothesis about `C`; write the positives with an odd number of reversals. Since T-tac-dual-generated, `Causal/Ladder/DualTest.lean` is written by `python3 tools/ladder.py emit-lean` from the ladder's `dual` keys, with Rules.lean, so every emit-lean keeps it in step (before, `campaign/T-tac-ladder-dual/dual_closure.py` generated it); the hand-written examples (more than one reversal, standing instances, the witnesses' shapes) are in `Causal/Ladder/DualExamples.lean`. To erase a pair in a scratch file importing `Causal.Ladder.Rules`: `erase_aesop_rules [Causal.LadderDual.p_dual (rule_sets := [CausalLadder]), Causal.LadderDual.p_of_dual (rule_sets := [CausalLadder])]` (T-tac-dual-generated did so for inextensible_nested's pair: both its DualTest examples fail, a control still closes). Since T-tac-dual-rule-coverage the check is mechanical: `python3 lean-causal/scripts/dual_rule_coverage.py` (kb/0348).
