---
id: 0039
title: The causal IsRigid is satisfiable on a connected, non-trivial base
kind: pitfall
created: 2026-11-20
---
`DensWitness.bigCausality` on ℝ (U fills half of ]x,y] in measure, or y − x ≥ 1) is rigid, because
its morphisms preserve midpoints locally (`Causal.NoGluing.Dens`). It does not glue, so it is a precausality:
test against it a claim on precausalities that assumes `IsRigid`. For causalities, the rigid ones in Lean are
the point and `LongWitness.longCausality` (`Causal.LongRayPgcd`), rigid for want of connected open sets
(T-ett-subextension, DEC-60).
