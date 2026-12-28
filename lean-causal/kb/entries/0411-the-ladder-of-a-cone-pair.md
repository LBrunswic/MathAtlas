---
id: 0411
title: "The ladder of a cone pair: 8 properties from the cones alone, 15 that can fail for matching cones"
kind: fact
created: 2026-12-28
---
`Causal.Cone.Ladder`, `Causal.Model.ConeFieldLadder` (DEC-343). `P.causality` for a cone pair `P`.

**From the cones alone.** Every pair: absolutely minimal, causally arc-connected; curves extend on a T1, second countable manifold
(`ConePair.ladder_always`). An open cone at every point: chronal neighbours, a chronal neighbour at every point, tarentin, strongly tarentin in the
future (`ladder_of_nonempty`; full cones allowed). No full cone, finite dimension: locally strongly causal (`ConePair.locallyStronglyCausal`; empty
cones allowed).

**The 15 others can fail**, even for matching cones (`ConePair.IsMatched`: in each fibre causal + timelike is timelike) without full cone.
- `bubblePair`: no push-up, not plain, not causally open, a null cut. It is globally hyperbolic. So global hyperbolicity does not repair push-up.
- `turningPair`: not causal, hence not strongly causal, not globally hyperbolic, no time function; and not causally compact.
- `offOriginPair`: not future one-connected.

**In groups.** Hyperbolic with an open cone at every point gives the causal ones (`ladder_of_isHyperbolic`). Push-up with an open cone at every point gives
plainness and causal openness (`ladder_of_pushUp`).

**Matching is more than « hull and interior ».** `IsMatched` gives `P = ofOpen P.timelike` and `interior P.causal = P.timelike`; an open field that
jumps, with its hull, has both and does not match at the jump.

**To refute a relation of a cone field**, find a function monotone along its curves: `IsLipCurve.monotoneOn_comp`, `IsTimeArc.strictMonoOn_comp`. For the
bubble, `√u - x` where `u > 0` and `√(-u) + x` where `u < 0`. To refute push-up, refute causal openness in the future, and let `causal_ladder`
conclude from the chronal neighbours.
