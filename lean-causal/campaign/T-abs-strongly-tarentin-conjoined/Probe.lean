import Causal.StronglyTarentinWitnesses
import Causal.Model.StronglyTarentinWitnessE0

/-! Probe for T-abs-strongly-tarentin-conjoined: statements and axioms of every declaration, and
what `causal_ladder` does and does not do. Not built by lake. -/

open Causal

#check @Causality.ChronalFutureNeighbours.stronglyTarentinFuture
#check @Causality.stronglyTarentinFuture_iff_chronalFutureNeighbours
#check @lightlikeLine_separates_stronglyTarentinFuture
#check @notchedCausality_dual_stronglyTarentinFuture
#check @notchedCausality_not_stronglyTarentinFuture
#check @notchedCausality_separates_stronglyTarentinFuture
#check @notchedCausality_dual_separates_stronglyTarentinFuture
#check @E0.stronglyTarentinFuture
#check @E0.not_dual_stronglyTarentinFuture
#check @E0.separates_stronglyTarentinFuture

#print axioms Causality.ChronalFutureNeighbours.stronglyTarentinFuture
#print axioms Causality.stronglyTarentinFuture_iff_chronalFutureNeighbours
#print axioms lightlikeLine_separates_stronglyTarentinFuture
#print axioms notchedCausality_dual_stronglyTarentinFuture
#print axioms notchedCausality_not_stronglyTarentinFuture
#print axioms notchedCausality_separates_stronglyTarentinFuture
#print axioms notchedCausality_dual_separates_stronglyTarentinFuture
#print axioms E0.stronglyTarentinFuture
#print axioms E0.not_dual_stronglyTarentinFuture
#print axioms E0.separates_stronglyTarentinFuture

-- `ChronalFutureNeighbours` is no node: no rule gives the node from it
example : notchedCausality.dual.StronglyTarentinFuture := by
  have := Causality.dual_chronalFutureNeighbours.2 notchedCausality_chronalPastNeighbours
  fail_if_success causal_ladder
  exact this.stronglyTarentinFuture

/-! The `from` ids of each `[[fails]]` entry, and the negated `to`, read off the one declaration. -/

example : lightlikeLine.GloballyHyperbolic ∧ lightlikeLine.PushUp ∧ lightlikeLine.CausallyOpen ∧
    lightlikeLine.CausallyArcConnected ∧ lightlikeLine.Tarentin ∧
    ¬ lightlikeLine.StronglyTarentinFuture := by
  have := lightlikeLine_separates_stronglyTarentinFuture
  tauto

example : let C := notchedCausality
    C.HasChronalNeighbourEverywhere ∧ C.AbsolutelyMinimal ∧ C.CausallyArcConnected ∧
    C.CausallyPlain ∧ C.PushUp ∧ C.LocallyPushUp ∧ C.CausallyOpenFuture ∧
    C.LocallyCausallyOpenFuture ∧ C.IsCausal ∧ C.CausallyCompact ∧ C.GloballyHyperbolic ∧
    C.StronglyCausalOpen ∧ C.StronglyCausal ∧ C.HasTimeFunction ∧ C.CurvesExtend ∧
    ¬ C.StronglyTarentinFuture := by
  have := notchedCausality_separates_stronglyTarentinFuture
  tauto

example : let C := notchedCausality.dual
    C.StronglyTarentinFuture ∧ C.HasChronalNeighbourEverywhere ∧ C.AbsolutelyMinimal ∧
    C.CausallyArcConnected ∧ C.CausallyPlain ∧ C.PushUp ∧ C.LocallyPushUp ∧ C.IsCausal ∧
    C.CausallyCompact ∧ C.GloballyHyperbolic ∧ C.StronglyCausalOpen ∧ C.StronglyCausal ∧
    C.HasTimeFunction ∧ C.CurvesExtend ∧ ¬ C.Tarentin := by
  have := notchedCausality_dual_separates_stronglyTarentinFuture
  tauto

example : let C := E0.causality
    C.StronglyTarentinFuture ∧ C.HasChronalNeighbourEverywhere ∧ C.Tarentin ∧
    C.AbsolutelyMinimal ∧ C.CausallyArcConnected ∧ C.IsCausal ∧ C.PushUp ∧ C.CausallyPlain ∧
    C.GloballyHyperbolic ∧ C.StronglyCausal ∧ C.StronglyCausalOpen ∧ C.CurvesExtend ∧
    ¬ C.ChronalNeighbours := by
  have := E0.separates_stronglyTarentinFuture
  tauto
