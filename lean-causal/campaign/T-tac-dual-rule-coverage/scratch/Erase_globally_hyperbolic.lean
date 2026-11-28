-- dual_rule_coverage.py scratch (T-tac-dual-rule-coverage): imported by nothing, never built
import Causal.Ladder.Rules
import Causal.Ladder.Dual
import Causal.ArcConnected
import Causal.CauchyExtension
import Causal.ChronalNeighbourBridge
import Causal.CurvesExtend
import Causal.DiamondConfinement
import Causal.Generated
import Causal.LadderLocal
import Causal.NestedCausalities
import Causal.Properties
import Causal.TimelikeHomotopy

/-! dual_rule_coverage: globally_hyperbolic, erasing `Causal.LadderDual.globallyHyperbolic_of_dual`, `Causal.LadderDual.globallyHyperbolic_dual`. Before the erasure its own examples close (pre); after it every derived DualTest example is probed (own, probe: an error says it still closes), and another key's example must close (control). -/

section

universe u

variable {M : Type u} [TopologicalSpace M] (C C' : Causal.Causality M)

-- [pre 14] globally_hyperbolic(C) ⇒ globally_hyperbolic(C.dual)
example (_h0 : Causal.Causality.GloballyHyperbolic C) : Causal.Causality.GloballyHyperbolic C.dual := by causal_ladder
-- [pre 17] globally_hyperbolic(C.dual) ⇒ globally_hyperbolic(C)
example (_h0 : Causal.Causality.GloballyHyperbolic C.dual) : Causal.Causality.GloballyHyperbolic C := by causal_ladder

erase_aesop_rules [Causal.LadderDual.globallyHyperbolic_of_dual (rule_sets := [CausalLadder]), Causal.LadderDual.globallyHyperbolic_dual (rule_sets := [CausalLadder])]

-- [probe 1] is_causal(C) ⇒ is_causal(C.dual)
example (_h0 : Causal.Causality.IsCausal C) : True := by
  fail_if_success have : Causal.Causality.IsCausal C.dual := by causal_ladder
  trivial
-- [probe 2] is_causal(C.dual) ⇒ is_causal(C)
example (_h0 : Causal.Causality.IsCausal C.dual) : True := by
  fail_if_success have : Causal.Causality.IsCausal C := by causal_ladder
  trivial
-- [probe 3] strongly_causal(C) ⇒ strongly_causal(C.dual)
example (_h0 : Causal.Causality.StronglyCausal C) : True := by
  fail_if_success have : Causal.Causality.StronglyCausal C.dual := by causal_ladder
  trivial
-- [probe 4] strongly_causal(C) ⇒ locally_strongly_causal(C.dual)
example (_h0 : Causal.Causality.StronglyCausal C) : True := by
  fail_if_success have : Causal.Causality.LocallyStronglyCausal C.dual := by causal_ladder
  trivial
-- [probe 5] strongly_causal(C.dual) ⇒ strongly_causal(C)
example (_h0 : Causal.Causality.StronglyCausal C.dual) : True := by
  fail_if_success have : Causal.Causality.StronglyCausal C := by causal_ladder
  trivial
-- [probe 6] strongly_causal(C.dual) ⇒ locally_strongly_causal(C)
example (_h0 : Causal.Causality.StronglyCausal C.dual) : True := by
  fail_if_success have : Causal.Causality.LocallyStronglyCausal C := by causal_ladder
  trivial
-- [probe 7] strongly_causal_open(C) ⇒ strongly_causal(C.dual)
example (_h0 : Causal.Causality.StronglyCausalOpen C) : True := by
  fail_if_success have : Causal.Causality.StronglyCausal C.dual := by causal_ladder
  trivial
-- [probe 8] strongly_causal_open(C) ⇒ strongly_causal_open(C.dual)
example (_h0 : Causal.Causality.StronglyCausalOpen C) : True := by
  fail_if_success have : Causal.Causality.StronglyCausalOpen C.dual := by causal_ladder
  trivial
-- [probe 9] strongly_causal_open(C) ⇒ locally_strongly_causal(C.dual)
example (_h0 : Causal.Causality.StronglyCausalOpen C) : True := by
  fail_if_success have : Causal.Causality.LocallyStronglyCausal C.dual := by causal_ladder
  trivial
-- [probe 10] strongly_causal_open(C.dual) ⇒ strongly_causal(C)
example (_h0 : Causal.Causality.StronglyCausalOpen C.dual) : True := by
  fail_if_success have : Causal.Causality.StronglyCausal C := by causal_ladder
  trivial
-- [probe 11] strongly_causal_open(C.dual) ⇒ strongly_causal_open(C)
example (_h0 : Causal.Causality.StronglyCausalOpen C.dual) : True := by
  fail_if_success have : Causal.Causality.StronglyCausalOpen C := by causal_ladder
  trivial
-- [probe 12] strongly_causal_open(C.dual) ⇒ locally_strongly_causal(C)
example (_h0 : Causal.Causality.StronglyCausalOpen C.dual) : True := by
  fail_if_success have : Causal.Causality.LocallyStronglyCausal C := by causal_ladder
  trivial
-- [probe 13] globally_hyperbolic(C) ⇒ is_causal(C.dual)
example (_h0 : Causal.Causality.GloballyHyperbolic C) : True := by
  fail_if_success have : Causal.Causality.IsCausal C.dual := by causal_ladder
  trivial
-- [own 14] globally_hyperbolic(C) ⇒ globally_hyperbolic(C.dual)
example (_h0 : Causal.Causality.GloballyHyperbolic C) : True := by
  fail_if_success have : Causal.Causality.GloballyHyperbolic C.dual := by causal_ladder
  trivial
-- [probe 15] globally_hyperbolic(C) ⇒ causally_compact(C.dual)
example (_h0 : Causal.Causality.GloballyHyperbolic C) : True := by
  fail_if_success have : Causal.Causality.CausallyCompact C.dual := by causal_ladder
  trivial
-- [probe 16] globally_hyperbolic(C.dual) ⇒ is_causal(C)
example (_h0 : Causal.Causality.GloballyHyperbolic C.dual) : True := by
  fail_if_success have : Causal.Causality.IsCausal C := by causal_ladder
  trivial
-- [own 17] globally_hyperbolic(C.dual) ⇒ globally_hyperbolic(C)
example (_h0 : Causal.Causality.GloballyHyperbolic C.dual) : True := by
  fail_if_success have : Causal.Causality.GloballyHyperbolic C := by causal_ladder
  trivial
-- [probe 18] globally_hyperbolic(C.dual) ⇒ causally_compact(C)
example (_h0 : Causal.Causality.GloballyHyperbolic C.dual) : True := by
  fail_if_success have : Causal.Causality.CausallyCompact C := by causal_ladder
  trivial
-- [probe 19] causally_compact(C) ⇒ causally_compact(C.dual)
example (_h0 : Causal.Causality.CausallyCompact C) : True := by
  fail_if_success have : Causal.Causality.CausallyCompact C.dual := by causal_ladder
  trivial
-- [probe 20] causally_compact(C.dual) ⇒ causally_compact(C)
example (_h0 : Causal.Causality.CausallyCompact C.dual) : True := by
  fail_if_success have : Causal.Causality.CausallyCompact C := by causal_ladder
  trivial
-- [probe 21] push_up(C) ⇒ push_up(C.dual)
example (_h0 : Causal.Causality.PushUp C) : True := by
  fail_if_success have : Causal.Causality.PushUp C.dual := by causal_ladder
  trivial
-- [probe 22] push_up(C) ⇒ locally_push_up(C.dual)
example (_h0 : Causal.Causality.PushUp C) : True := by
  fail_if_success have : Causal.Causality.LocallyPushUp C.dual := by causal_ladder
  trivial
-- [probe 23] push_up(C.dual) ⇒ push_up(C)
example (_h0 : Causal.Causality.PushUp C.dual) : True := by
  fail_if_success have : Causal.Causality.PushUp C := by causal_ladder
  trivial
-- [probe 24] push_up(C.dual) ⇒ locally_push_up(C)
example (_h0 : Causal.Causality.PushUp C.dual) : True := by
  fail_if_success have : Causal.Causality.LocallyPushUp C := by causal_ladder
  trivial
-- [probe 25] causally_open(C) ⇒ causally_open(C.dual)
example (_h0 : Causal.Causality.CausallyOpen C) : True := by
  fail_if_success have : Causal.Causality.CausallyOpen C.dual := by causal_ladder
  trivial
-- [probe 26] causally_open(C) ⇒ causally_open_future(C.dual)
example (_h0 : Causal.Causality.CausallyOpen C) : True := by
  fail_if_success have : Causal.Causality.CausallyOpenFuture C.dual := by causal_ladder
  trivial
-- [probe 27] causally_open(C) ⇒ locally_causally_open_future(C.dual)
example (_h0 : Causal.Causality.CausallyOpen C) : True := by
  fail_if_success have : Causal.Causality.LocallyCausallyOpenFuture C.dual := by causal_ladder
  trivial
-- [probe 28] causally_open(C) ⇒ locally_causally_open(C.dual)
example (_h0 : Causal.Causality.CausallyOpen C) : True := by
  fail_if_success have : Causal.Causality.LocallyCausallyOpen C.dual := by causal_ladder
  trivial
-- [probe 29] causally_open(C.dual) ⇒ causally_open(C)
example (_h0 : Causal.Causality.CausallyOpen C.dual) : True := by
  fail_if_success have : Causal.Causality.CausallyOpen C := by causal_ladder
  trivial
-- [probe 30] causally_open(C.dual) ⇒ causally_open_future(C)
example (_h0 : Causal.Causality.CausallyOpen C.dual) : True := by
  fail_if_success have : Causal.Causality.CausallyOpenFuture C := by causal_ladder
  trivial
-- [probe 31] causally_open(C.dual) ⇒ locally_causally_open_future(C)
example (_h0 : Causal.Causality.CausallyOpen C.dual) : True := by
  fail_if_success have : Causal.Causality.LocallyCausallyOpenFuture C := by causal_ladder
  trivial
-- [probe 32] causally_open(C.dual) ⇒ locally_causally_open(C)
example (_h0 : Causal.Causality.CausallyOpen C.dual) : True := by
  fail_if_success have : Causal.Causality.LocallyCausallyOpen C := by causal_ladder
  trivial
-- [probe 33] absolutely_minimal(C) ⇒ absolutely_minimal(C.dual)
example (_h0 : Causal.Precausality.AbsolutelyMinimal C.toPrecausality) : True := by
  fail_if_success have : Causal.Precausality.AbsolutelyMinimal C.dual.toPrecausality := by causal_ladder
  trivial
-- [probe 34] absolutely_minimal(C.dual) ⇒ absolutely_minimal(C)
example (_h0 : Causal.Precausality.AbsolutelyMinimal C.dual.toPrecausality) : True := by
  fail_if_success have : Causal.Precausality.AbsolutelyMinimal C.toPrecausality := by causal_ladder
  trivial
-- [probe 35] causally_arc_connected(C) ⇒ absolutely_minimal(C.dual)
example (_h0 : Causal.Causality.CausallyArcConnected C) : True := by
  fail_if_success have : Causal.Precausality.AbsolutelyMinimal C.dual.toPrecausality := by causal_ladder
  trivial
-- [probe 36] causally_arc_connected(C) ⇒ causally_arc_connected(C.dual)
example (_h0 : Causal.Causality.CausallyArcConnected C) : True := by
  fail_if_success have : Causal.Causality.CausallyArcConnected C.dual := by causal_ladder
  trivial
-- [probe 37] causally_arc_connected(C.dual) ⇒ absolutely_minimal(C)
example (_h0 : Causal.Causality.CausallyArcConnected C.dual) : True := by
  fail_if_success have : Causal.Precausality.AbsolutelyMinimal C.toPrecausality := by causal_ladder
  trivial
-- [probe 38] causally_arc_connected(C.dual) ⇒ causally_arc_connected(C)
example (_h0 : Causal.Causality.CausallyArcConnected C.dual) : True := by
  fail_if_success have : Causal.Causality.CausallyArcConnected C := by causal_ladder
  trivial
-- [probe 39] causally_plain(C) ⇒ causally_plain(C.dual)
example (_h0 : Causal.Causality.CausallyPlain C) : True := by
  fail_if_success have : Causal.Causality.CausallyPlain C.dual := by causal_ladder
  trivial
-- [probe 40] causally_plain(C.dual) ⇒ causally_plain(C)
example (_h0 : Causal.Causality.CausallyPlain C.dual) : True := by
  fail_if_success have : Causal.Causality.CausallyPlain C := by causal_ladder
  trivial
-- [probe 41] tarentin(C) ⇒ tarentin(C.dual)
example (_h0 : Causal.Causality.Tarentin C) : True := by
  fail_if_success have : Causal.Causality.Tarentin C.dual := by causal_ladder
  trivial
-- [probe 42] tarentin(C.dual) ⇒ tarentin(C)
example (_h0 : Causal.Causality.Tarentin C.dual) : True := by
  fail_if_success have : Causal.Causality.Tarentin C := by causal_ladder
  trivial
-- [probe 43] time_function(C) ⇒ is_causal(C.dual)
example (_h0 : Causal.Causality.HasTimeFunction C) : True := by
  fail_if_success have : Causal.Causality.IsCausal C.dual := by causal_ladder
  trivial
-- [probe 44] time_function(C) ⇒ time_function(C.dual)
example (_h0 : Causal.Causality.HasTimeFunction C) : True := by
  fail_if_success have : Causal.Causality.HasTimeFunction C.dual := by causal_ladder
  trivial
-- [probe 45] time_function(C) ⇒ curves_extend(C.dual)
example (_h0 : Causal.Causality.HasTimeFunction C) : True := by
  fail_if_success have : Causal.Causality.CurvesExtend C.dual := by causal_ladder
  trivial
-- [probe 46] time_function(C.dual) ⇒ is_causal(C)
example (_h0 : Causal.Causality.HasTimeFunction C.dual) : True := by
  fail_if_success have : Causal.Causality.IsCausal C := by causal_ladder
  trivial
-- [probe 47] time_function(C.dual) ⇒ time_function(C)
example (_h0 : Causal.Causality.HasTimeFunction C.dual) : True := by
  fail_if_success have : Causal.Causality.HasTimeFunction C := by causal_ladder
  trivial
-- [probe 48] time_function(C.dual) ⇒ curves_extend(C)
example (_h0 : Causal.Causality.HasTimeFunction C.dual) : True := by
  fail_if_success have : Causal.Causality.CurvesExtend C := by causal_ladder
  trivial
-- [probe 49] curves_extend(C) ⇒ curves_extend(C.dual)
example (_h0 : Causal.Causality.CurvesExtend C) : True := by
  fail_if_success have : Causal.Causality.CurvesExtend C.dual := by causal_ladder
  trivial
-- [probe 50] curves_extend(C.dual) ⇒ curves_extend(C)
example (_h0 : Causal.Causality.CurvesExtend C.dual) : True := by
  fail_if_success have : Causal.Causality.CurvesExtend C := by causal_ladder
  trivial
-- [probe 51] locally_push_up(C) ⇒ locally_push_up(C.dual)
example (_h0 : Causal.Causality.LocallyPushUp C) : True := by
  fail_if_success have : Causal.Causality.LocallyPushUp C.dual := by causal_ladder
  trivial
-- [probe 52] locally_push_up(C.dual) ⇒ locally_push_up(C)
example (_h0 : Causal.Causality.LocallyPushUp C.dual) : True := by
  fail_if_success have : Causal.Causality.LocallyPushUp C := by causal_ladder
  trivial
-- [probe 53] locally_causally_open(C) ⇒ locally_causally_open_future(C.dual)
example (_h0 : Causal.Causality.LocallyCausallyOpen C) : True := by
  fail_if_success have : Causal.Causality.LocallyCausallyOpenFuture C.dual := by causal_ladder
  trivial
-- [probe 54] locally_causally_open(C) ⇒ locally_causally_open(C.dual)
example (_h0 : Causal.Causality.LocallyCausallyOpen C) : True := by
  fail_if_success have : Causal.Causality.LocallyCausallyOpen C.dual := by causal_ladder
  trivial
-- [probe 55] locally_causally_open(C.dual) ⇒ locally_causally_open_future(C)
example (_h0 : Causal.Causality.LocallyCausallyOpen C.dual) : True := by
  fail_if_success have : Causal.Causality.LocallyCausallyOpenFuture C := by causal_ladder
  trivial
-- [probe 56] locally_causally_open(C.dual) ⇒ locally_causally_open(C)
example (_h0 : Causal.Causality.LocallyCausallyOpen C.dual) : True := by
  fail_if_success have : Causal.Causality.LocallyCausallyOpen C := by causal_ladder
  trivial
-- [probe 57] chronal_neighbours(C) ⇒ tarentin(C.dual)
example (_h0 : Causal.Causality.ChronalNeighbours C) : True := by
  fail_if_success have : Causal.Causality.Tarentin C.dual := by causal_ladder
  trivial
-- [probe 58] chronal_neighbours(C) ⇒ chronal_neighbours(C.dual)
example (_h0 : Causal.Causality.ChronalNeighbours C) : True := by
  fail_if_success have : Causal.Causality.ChronalNeighbours C.dual := by causal_ladder
  trivial
-- [probe 59] chronal_neighbours(C) ⇒ has_chronal_neighbour(C.dual)
example (_h0 : Causal.Causality.ChronalNeighbours C) : True := by
  fail_if_success have : Causal.Causality.HasChronalNeighbourEverywhere C.dual := by causal_ladder
  trivial
-- [probe 60] chronal_neighbours(C.dual) ⇒ tarentin(C)
example (_h0 : Causal.Causality.ChronalNeighbours C.dual) : True := by
  fail_if_success have : Causal.Causality.Tarentin C := by causal_ladder
  trivial
-- [probe 61] chronal_neighbours(C.dual) ⇒ chronal_neighbours(C)
example (_h0 : Causal.Causality.ChronalNeighbours C.dual) : True := by
  fail_if_success have : Causal.Causality.ChronalNeighbours C := by causal_ladder
  trivial
-- [probe 62] chronal_neighbours(C.dual) ⇒ has_chronal_neighbour(C)
example (_h0 : Causal.Causality.ChronalNeighbours C.dual) : True := by
  fail_if_success have : Causal.Causality.HasChronalNeighbourEverywhere C := by causal_ladder
  trivial
-- [probe 63] has_chronal_neighbour(C) ⇒ has_chronal_neighbour(C.dual)
example (_h0 : Causal.Causality.HasChronalNeighbourEverywhere C) : True := by
  fail_if_success have : Causal.Causality.HasChronalNeighbourEverywhere C.dual := by causal_ladder
  trivial
-- [probe 64] has_chronal_neighbour(C.dual) ⇒ has_chronal_neighbour(C)
example (_h0 : Causal.Causality.HasChronalNeighbourEverywhere C.dual) : True := by
  fail_if_success have : Causal.Causality.HasChronalNeighbourEverywhere C := by causal_ladder
  trivial
-- [probe 65] future_one_connected(C) ⇒ future_one_connected(C.dual)
example (_h0 : Causal.Causality.FutureOneConnected C) : True := by
  fail_if_success have : Causal.Causality.FutureOneConnected C.dual := by causal_ladder
  trivial
-- [probe 66] future_one_connected(C.dual) ⇒ future_one_connected(C)
example (_h0 : Causal.Causality.FutureOneConnected C.dual) : True := by
  fail_if_success have : Causal.Causality.FutureOneConnected C := by causal_ladder
  trivial
-- [probe 67] locally_strongly_causal(C) ⇒ locally_strongly_causal(C.dual)
example (_h0 : Causal.Causality.LocallyStronglyCausal C) : True := by
  fail_if_success have : Causal.Causality.LocallyStronglyCausal C.dual := by causal_ladder
  trivial
-- [probe 68] locally_strongly_causal(C.dual) ⇒ locally_strongly_causal(C)
example (_h0 : Causal.Causality.LocallyStronglyCausal C.dual) : True := by
  fail_if_success have : Causal.Causality.LocallyStronglyCausal C := by causal_ladder
  trivial
-- [probe 69] strongly_causal(C) ∧ causally_open(C) ⇒ strongly_causal_open(C.dual) (Causal.Causality.StronglyCausal.stronglyCausalOpen_of_causallyOpen on C.dual)
example (_h0 : Causal.Causality.StronglyCausal C) (_h1 : Causal.Causality.CausallyOpen C) : True := by
  fail_if_success have : Causal.Causality.StronglyCausalOpen C.dual := by causal_ladder
  trivial
-- [probe 70] causally_arc_connected(C) ∧ locally_push_up(C) ⇒ push_up(C.dual) (Causal.Causality.CausallyArcConnected.pushUp_of_locallyPushUp on C.dual)
example (_h0 : Causal.Causality.CausallyArcConnected C) (_h1 : Causal.Causality.LocallyPushUp C) : True := by
  fail_if_success have : Causal.Causality.PushUp C.dual := by causal_ladder
  trivial
-- [probe 71] push_up(C) ∧ chronal_neighbours(C) ⇒ causally_open(C.dual) (Causal.Causality.PushUp.causallyOpen_of_chronalNeighbours on C.dual)
example (_h0 : Causal.Causality.PushUp C) (_h1 : Causal.Causality.ChronalNeighbours C) : True := by
  fail_if_success have : Causal.Causality.CausallyOpen C.dual := by causal_ladder
  trivial
-- [probe 72] push_up(C) ∧ chronal_neighbours(C) ⇒ causally_plain(C.dual) (Causal.Causality.PushUp.causallyPlain_of_chronalNeighbours on C.dual)
example (_h0 : Causal.Causality.PushUp C) (_h1 : Causal.Causality.ChronalNeighbours C) : True := by
  fail_if_success have : Causal.Causality.CausallyPlain C.dual := by causal_ladder
  trivial
-- [probe 73] absolutely_minimal(C) ∧ locally_causally_open_future(C.dual) ⇒ causally_open_future(C.dual) (Causal.Causality.AbsolutelyMinimal.causallyOpenFuture_of_locallyCausallyOpenFuture on C.dual)
example (_h0 : Causal.Precausality.AbsolutelyMinimal C.toPrecausality) (_h1 : Causal.Causality.LocallyCausallyOpenFuture C.dual) : True := by
  fail_if_success have : Causal.Causality.CausallyOpenFuture C.dual := by causal_ladder
  trivial
-- [probe 74] absolutely_minimal(C) ∧ locally_causally_open(C) ⇒ causally_open(C.dual) (Causal.Causality.AbsolutelyMinimal.causallyOpen_of_locallyCausallyOpen on C.dual)
example (_h0 : Causal.Precausality.AbsolutelyMinimal C.toPrecausality) (_h1 : Causal.Causality.LocallyCausallyOpen C) : True := by
  fail_if_success have : Causal.Causality.CausallyOpen C.dual := by causal_ladder
  trivial
-- [probe 75] is_causal(C) ∧ causally_compact(C) ⇒ globally_hyperbolic(C.dual) (Causal.Causality.IsCausal.globallyHyperbolic on C.dual)
example (_h0 : Causal.Causality.IsCausal C) (_h1 : Causal.Causality.CausallyCompact C) : True := by
  fail_if_success have : Causal.Causality.GloballyHyperbolic C.dual := by causal_ladder
  trivial
-- [probe 76] causally_open_future(C) ∧ causally_open_future(C.dual) ⇒ causally_open(C) (causallyOpen_of_future_of_past)
example (_h0 : Causal.Causality.CausallyOpenFuture C) (_h1 : Causal.Causality.CausallyOpenFuture C.dual) : True := by
  fail_if_success have : Causal.Causality.CausallyOpen C := by causal_ladder
  trivial
-- [probe 77] causally_open_future(C) ∧ causally_open_future(C.dual) ⇒ causally_open(C.dual) (causallyOpen_of_future_of_past)
example (_h0 : Causal.Causality.CausallyOpenFuture C) (_h1 : Causal.Causality.CausallyOpenFuture C.dual) : True := by
  fail_if_success have : Causal.Causality.CausallyOpen C.dual := by causal_ladder
  trivial
-- [probe 78] locally_causally_open_future(C) ∧ locally_causally_open_future(C.dual) ⇒ locally_causally_open(C) (locallyCausallyOpen_of_future_of_past)
example (_h0 : Causal.Causality.LocallyCausallyOpenFuture C) (_h1 : Causal.Causality.LocallyCausallyOpenFuture C.dual) : True := by
  fail_if_success have : Causal.Causality.LocallyCausallyOpen C := by causal_ladder
  trivial
-- [probe 79] locally_causally_open_future(C) ∧ locally_causally_open_future(C.dual) ⇒ locally_causally_open(C.dual) (locallyCausallyOpen_of_future_of_past)
example (_h0 : Causal.Causality.LocallyCausallyOpenFuture C) (_h1 : Causal.Causality.LocallyCausallyOpenFuture C.dual) : True := by
  fail_if_success have : Causal.Causality.LocallyCausallyOpen C.dual := by causal_ladder
  trivial
-- [probe 80] le_nested(C, C') ⇒ le_nested(C.dual, C'.dual)
example (_h0 : Causal.Causality.LeNested C C') : True := by
  fail_if_success have : Causal.Causality.LeNested C.dual C'.dual := by causal_ladder
  trivial
-- [probe 81] le_nested(C.dual, C'.dual) ⇒ le_nested(C, C')
example (_h0 : Causal.Causality.LeNested C.dual C'.dual) : True := by
  fail_if_success have : Causal.Causality.LeNested C C' := by causal_ladder
  trivial
-- [probe 82] curve_nested(C, C') ⇒ curve_nested(C.dual, C'.dual)
example (W : TopologicalSpace.Opens M) (_h0 : Causal.Causality.CurveNestedOn C C' W) : True := by
  fail_if_success have : Causal.Causality.CurveNestedOn C.dual C'.dual W := by causal_ladder
  trivial
-- [probe 83] curve_nested(C.dual, C'.dual) ⇒ curve_nested(C, C')
example (W : TopologicalSpace.Opens M) (_h0 : Causal.Causality.CurveNestedOn C.dual C'.dual W) : True := by
  fail_if_success have : Causal.Causality.CurveNestedOn C C' W := by causal_ladder
  trivial
-- [probe 84] inextensible_nested(C, C') ⇒ inextensible_nested(C.dual, C'.dual)
example (W : TopologicalSpace.Opens M) (_h0 : Causal.Causality.InextensibleNestedOn C C' W) : True := by
  fail_if_success have : Causal.Causality.InextensibleNestedOn C.dual C'.dual W := by causal_ladder
  trivial
-- [probe 85] inextensible_nested(C.dual, C'.dual) ⇒ inextensible_nested(C, C')
example (W : TopologicalSpace.Opens M) (_h0 : Causal.Causality.InextensibleNestedOn C.dual C'.dual W) : True := by
  fail_if_success have : Causal.Causality.InextensibleNestedOn C C' W := by causal_ladder
  trivial

-- [control 19] causally_compact(C) ⇒ causally_compact(C.dual)
example (_h0 : Causal.Causality.CausallyCompact C) : Causal.Causality.CausallyCompact C.dual := by causal_ladder

end

#print "dual_rule_coverage: end of file"
