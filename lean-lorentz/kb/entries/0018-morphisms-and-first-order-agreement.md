---
id: 0018
title: "Morphisms of Lorentzian manifolds and first-order agreement"
kind: pattern
created: 2026-12-23
---
- `TimeOrientation.IsMorOn n W f`, for `f` given on the open `W` only; pass to the manifold `W` with
  `isMorOn_iff`, `Metric.isIsometricOn_iff`.
- First-order agreement: state it in the tangent bundle (`FirstOrderEqAt`), read it with
  `firstOrderEqAt_iff`. The tangent bundle of a Hausdorff manifold is Hausdorff by `t2Space_tangentBundle`,
  absent from mathlib at the pin.
- A lemma that asks `T2Space` of the source (`exp`) and has a local conclusion: apply it in a chart's domain.
- A global `TimeOrientation` does not glue on a space that is not Hausdorff. On a Hausdorff preconnected one it
  does: `LorentzStructure.glue`, the field `Causal.CBG.Geometry.glue` as pinned.
