---
id: 0375
title: "A curve for a local relation is not yet a curve for the relation it defines"
kind: pitfall
created: 2026-12-23
---
When `x ≤_U y` means that a curve for a relation `r` joins `x` to `y` in `U`, `Precausality.glues_of_curves` still asks
that such a curve be a `CurveOn` for `≤`.

- Prove it by restricting the curve to a parameter interval that it spends in `N`: `Causal.E0.curveOn_cle` and
  `curveOn_clt`, `Causal.curveOn_galileoCurveLt`. When the relation is "joined by a curve for `r` over `[0, 1]`", it is
  proved once: `CurveOn.curveOn_joined` (`Causal.PuncturedPlaneCurve`).
- Then `CurveOn.exists_unit` runs it over `[0, 1]` (kb/0372).
