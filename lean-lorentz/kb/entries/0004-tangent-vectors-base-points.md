---
id: 0004
title: "Tangent vectors at different base points: compare in TangentBundle, or read them in a chart"
kind: pattern
created: 2026-12-23
---
- State an equality of velocities in `TangentBundle` (`Lorentz.velocity_chart_symm`), not between two
  `TangentSpace` fibres; a predicate on velocities then transports by `rw`.
- Read a metric in a chart with `Metric.coordIn e` and `Metric.val_eq_coordIn`. Name the chart's
  derivative as an endomorphism of `E` (`Metric.dsymm`), so that rewriting the base point meets no
  dependent type.
- Continuity of `g(v, w)` on the tangent bundle: `Continuous.clm_bundle_apply₂` with
  `E₃ := Bundle.Trivial M ℝ` and the base map given, then `Lorentz.continuous_of_trivial_bundle`.
- On `TangentSpace` of `ℝ`, use a lemma quantified over `r : ℝ` applied to the vector: `simpa` leaves
  an equality in `TangentSpace` against one in `ℝ`.
