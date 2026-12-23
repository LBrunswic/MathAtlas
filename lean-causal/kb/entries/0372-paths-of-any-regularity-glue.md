---
id: 0372
title: "A causality given by paths of any regularity glues with no subdivision by hand"
kind: pattern
created: 2026-12-23
---
Model: `LipschitzMetric.precausality_glues` (`Causal.PlainnessModels.LipschitzModel`), for Lipschitz and C¹ paths.

- Show that a path is a `CurveOn fooPre.le`: continuity gives the parameter interval that stays in `N`, and the
  restriction of the path gives the relation.
- `CurveOn.exists_unit` runs it over `[0, 1]`; a degenerate path, `a = b`, goes through `CurveOn.exists_const`.
- `CurveOn.exists_of_transGen` concatenates a chain; split a `ReflTransGen` with `reflTransGen_iff_eq_or_transGen`.
- Then `Precausality.glues_of_curves`. See also kb/0369.
- For ℝ × X no geodesic hypothesis is needed (`staticPre_glues`): `GeodesicSpace` serves the openness of `≪` only.
