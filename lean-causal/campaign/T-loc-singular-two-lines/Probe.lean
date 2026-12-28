import Causal.Remarks.SingularTwoLines

/-! Probe of `T-loc-singular-two-lines`: the statements, their axioms, and no scaffold module below them. -/

open Causal Set SingularGeneral SingularCBG

#check @TwoLines.exists_two_lines
#check @TwoLines.exists_not_surjective_two_lines
#check @TwoLines.Dbl.mem_sing_iff
#check @Causality.GloballyHyperbolic.of_finite_proper

/-- `exists_not_surjective` itself, at the massive point. -/
example : ∃ W : TopologicalSpace.Opens TwoLines.Dbl, TwoLines.Dbl.bp ∈ W ∧ W ≠ ⊤ ∧ IsMassSpacetime (Ici 0) (GluedCausality.onOpen TwoLines.Dbl.causality W) ∧
    IsMassCauchyEmbedding (GluedCausality.onOpen TwoLines.Dbl.causality W) TwoLines.Dbl.causality (Subtype.val : W → TwoLines.Dbl) :=
  exists_not_surjective TwoLines.Dbl.isMassSpacetime TwoLines.Dbl.globallyHyperbolic _

/-- The projection is branched: `(p, w)` and `(p, -w)` have the same image. -/
example : ∃ x y : TwoLines.Dbl, x ≠ y ∧ TwoLines.Dbl.pr x = TwoLines.Dbl.pr y :=
  ⟨TwoLines.btz, ⟨(((1 : ℝ), (0 : ℂ)), -1), by norm_num, by rw [TwoLines.zeta_axis]; norm_num⟩,
    fun h ↦ by have := congrArg TwoLines.Dbl.rt h; simp only [TwoLines.btz, TwoLines.Dbl.rt] at this; norm_num at this, rfl⟩

#print axioms TwoLines.exists_two_lines
#print axioms TwoLines.exists_not_surjective_two_lines
#print axioms TwoLines.isMassSpacetime_two_lines_iff
#print axioms TwoLines.Dbl.mem_sing_iff
#print axioms Causality.GloballyHyperbolic.of_finite_proper
#print axioms SingularCBG.exists_not_surjective_of_isCompact

#print axioms TwoLines.Dbl.sing_zero_eq
#print axioms TwoLines.Dbl.sing_four_pi_eq
#print axioms TwoLines.Dbl.isEmbedding_btzLine
#print axioms TwoLines.Dbl.disjoint_btzLine

open Lean Elab Command in
run_cmd do
  let mods := (← getEnv).header.moduleNames.filter fun n ↦ n.getRoot == `CausalScaffold
  logInfo m!"other scaffold modules: {mods}"
