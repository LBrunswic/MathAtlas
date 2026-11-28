import Causal.Ladder.Rules

/-! T-tac-dual-generated (scratch, imported by nothing): kb/0264's check for the one new rule pair.
With the rules, `causal_ladder` closes DualTest's two `inextensible_nested` examples; with the pair
erased from `CausalLadder`, it fails on both, so the pair is what closes them. -/

section
universe u
variable {M : Type u} [TopologicalSpace M] (C C' : Causal.Causality M)

example (W : TopologicalSpace.Opens M) (_h0 : Causal.Causality.InextensibleNestedOn C C' W) :
    Causal.Causality.InextensibleNestedOn C.dual C'.dual W := by causal_ladder
example (W : TopologicalSpace.Opens M) (_h0 : Causal.Causality.InextensibleNestedOn C.dual C'.dual W) :
    Causal.Causality.InextensibleNestedOn C C' W := by causal_ladder

erase_aesop_rules [Causal.LadderDual.inextensibleNestedOn_dual (rule_sets := [CausalLadder]),
  Causal.LadderDual.inextensibleNestedOn_of_dual (rule_sets := [CausalLadder])]

example (W : TopologicalSpace.Opens M) (_h0 : Causal.Causality.InextensibleNestedOn C C' W) : True := by
  fail_if_success have : Causal.Causality.InextensibleNestedOn C.dual C'.dual W := by causal_ladder
  trivial
example (W : TopologicalSpace.Opens M) (_h0 : Causal.Causality.InextensibleNestedOn C.dual C'.dual W) :
    True := by
  fail_if_success have : Causal.Causality.InextensibleNestedOn C C' W := by causal_ladder
  trivial
-- control: the rest of the rule set still works after the erasure
example (h : Causal.Causality.LeNested C C') : Causal.Causality.LeNested C.dual C'.dual := by causal_ladder
example (h : Causal.Causality.CausallyOpen C) : Causal.Causality.CausallyOpenFuture C.dual := by causal_ladder
end
