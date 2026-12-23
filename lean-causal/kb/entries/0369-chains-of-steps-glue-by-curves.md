---
id: 0369
title: "A relation defined by chains of steps glues once each step is realised by a curve"
kind: pattern
created: 2026-12-23
---
`CurveOn.exists_of_transGen` then `Precausality.glues_of_curves` (`Causal.GluingCurves`): `arcPrecausality_glues`,
`oneWayMembranePre_glues`, `notchedPrecausality_glues`.

- `CurveOn.exists_const` serves a reflexive clause; `CurveOn.imp` turns a curve for `≪` into one for `≤`.
- State the lemma on one step with `CurveOn fooPre.le`. The form on `CausalCurveOn` of the causality is the same term.
- It fails when a step is realised by no curve: subdivide each step instead (`rationalJumpPlanePre_glues`).
