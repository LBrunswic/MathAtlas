---
id: 0379
title: "Relations without curves: rational jumps along leaves keep a causality gluing, plain and strongly causal"
kind: pattern
created: 2026-12-23
---
`Causal.JumpLeaves.causality` (`Causal.PlainNotArc`) adds to a causality the rises between rational positions of a leaf.
It asks two things: a coordinate `leaf` that increases strictly along `≪`, and `≪_U` absorbing on both sides a rise of
`U` along a leaf. Then, with no more proof:

- it glues (on a leaf it is `Causal.rationalLine`), has push-up and is causal;
- a causal curve with both ends on one leaf is constant, so no non-empty open set is causally arc-connected;
- chronal neighbours and future one-connectedness pass from the old causality: they read `≪` only.

It is never causally compact, so it cannot separate anything from `causally_compact` or `globally_hyperbolic`.

`FutureOneConnected` does not pass by `rfl` between two causalities with the same `≪`: `ChronalHomotopyOn` is a structure
over the causality. Rebuild it field by field (`JumpLeaves.causality_futureOneConnected`).
