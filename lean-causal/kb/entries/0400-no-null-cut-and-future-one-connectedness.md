---
id: 0400
title: "No null cut, and what future one-connectedness says about it"
kind: pattern
created: 2026-12-24
---
`Causal.Causality.NoNullCut` (`Causal.LadderLocal`; ladder `no_null_cut`): `x ≤_W y` and `x ≪ y` give `x ≪_W y`, for every open `W`.
`Causal.NoNullCut`, `Causal.Model.NoNullCut`.

**Who has it.** Every causality with `≪` empty (`noNullCut_of_forall_not_lt`); `ℝ × E`, `E` strictly convex (`static_noNullCut`);
its open subsets (`NoNullCut.toSubtype`). In lean-lorentz it is `Lorentz.HasLocalNullCones`, the same statement: Minkowski space, FLRW with
`K = -1`. The static closed cylinder lacks it.

**Future one-connectedness does not give it.** `wideMinkowski` has the chronology of Minkowski space and the wider causal cones
`‖dx‖ ≤ 2 dt` (`Causality.withChronology`: `≤` of one causality, `≪` of another; it glues because each half does). Future
one-connectedness reads `≪` only, so it holds. The example lacks push-up, hence causal plainness.

**What it gives.** With global hyperbolicity, tarentin, causal arc-connectedness, push-up and chronal future neighbours, there is no null
cut at `(x, y)` when `closure J_W(x, y) ⊆ W` (`GloballyHyperbolic.lt_of_le_of_futureOneConnected`). A homotopy that leaves a neighbourhood
of the diamond has a curve that touches its boundary (`ChronalHomotopyOn.exists_touching`), and limits of causal curves of a compact set are
causal (`GloballyHyperbolicOn.closure_reachedIn_subset`, `Causal.ChartReentry`; use it in place of a limit curve theorem).

**Used backwards** it proves that a spacetime with a null cut is not future one-connected, with no winding number
(`cylinder_separates_noNullCut`).
