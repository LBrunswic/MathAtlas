---
id: 0362
title: "A causality cut out of the timelike line glues by the timelike line's chains, without curves"
kind: pattern
created: 2026-12-23
---
`timelikeLinePre_glues` (`Causal.Lines`) gives, for `x ≤_V y` or `x ≪_V y`, a chain through the members of any cover.

- On ℝ, prove by induction on that chain that each point stays where the relation holds: after `-1`
  (`halfChronoLinePre_glues`), in `[0, ∞)` (`halfLightLinePre_glues`).
- When the relation is the timelike one in a smaller open set, glue there: `V ∖ {0}` (`isolatedLinePre_glues`).
- On a subspace, take the traces on ℝ of the cover and add an open set covering the complement: a chain from a point
  of the subspace never enters it (`closedHalfLinePre_glues`).
- The other routes are in kb/0231. These proofs rest on no causality, as step 1 of `docs/GLUING-DESIGN.md` asks.
