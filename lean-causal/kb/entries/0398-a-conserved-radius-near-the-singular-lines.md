---
id: 0398
title: "A conserved radius near the singular lines: curves which follow a closed line for ever, whatever the holonomy; and a singular model modulo a translation"
kind: pattern
created: 2026-12-24
---
`Causal.Remarks.SingularCauchyCausal` and its modules, `Causal.TimeChart`, `Causal.GXSingularGlue` (`theo:geroch_sing`, unmarked).

**Follow a singular line without developing it.** At a singular point two model charts differ by a screw, so `|z|²` and the vertical
field agree near that point, and only there. Glue germs by a partition of unity: near a singular `p` only charts whose `tsupport`
contains `p` count, so the sum is `|z|²` near `p` (`exists_radius`). Then choose the field of `lem:vecteur` with `dR(X) = 0` on a closed
neighbourhood of `Sing(M)`, a convex condition (`exists_flow_radius`). An orbit near a compact singular component, with `R` smaller than
on the frontier of a compact neighbourhood, stays there for ever. It is still inextensible: a limit of an orbit would be a fixed point.

**A Cauchy surface makes a singular flat spacetime causal** (`isCausal_of_isCauchySurface`): do not assume `IsCausal` beside a Cauchy
surface on an `E_{≥0}`-manifold. Avoidance (kb/0390) fails at a closed BTZ line, so the proof there uses curves that miss the line.

**With no causality assumed**: a time chart increases along every causal flow (`IsTimeChart.increasesAlong_of_isCausalFlow`); the past of a
BTZ point is the part of its orbit before it (`exists_flow_eq_of_le`); a time chart gives a chronal detour at each of its points, singular
ones included (`IsTimeChart.hasChronalDetourAt`).

**A quotient to test claims on**: `exists_closedModel`, `E_α` modulo `t ↦ t + 1`, `α ≥ 0`, `α ≠ 2π`: Hausdorff, second countable,
connected, not causal, no Cauchy surface. It is built by `exists_singularGXStructure_of_charts` (charts into a singular manifold whose
changes are a.e. isomorphism charts).
