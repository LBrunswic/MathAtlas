---
id: 0037
title: "Timelike curves of a continuous metric, and Sbierski's definitions"
kind: pattern
created: 2026-12-23
---
- For a continuous metric `≪_W` is given by timelike curves of any class: `causality_lt_iff_exists_curveOn_Icc` gives a piecewise C^n curve of W over a given [a, b], n ≠ 0. Use it in place of `exists_isPiecewiseTimelike_of_lt`, which needs a C² metric.
- Sbierski's printed definitions (1507.00601, § 2.1–2.2) are in `Lorentz/C0Curves/`. To use one, convert with `isFutureDirectedCurve_iff`, `curveLt_iff`, `restrict_curveLt_iff` and work with `IsPiecewiseTimelike` and `τ.causality`.
- `Metric.IsPiecewiseTimelikeCurve` has corners and asks no time orientation; `Metric.IsTimelikeCurve` has no corner.
- Inextendible (Def 2.10, no continuous extension) implies ETT's Inextensible (`inextensible_of_inextendible`). The converse is `not_isFutureEnd_of_inextensible`, for a C² metric with a C¹ causal field and ≤ antisymmetric; for a continuous metric it is open. Rem 2.11 is not a counterexample to it.
- A timelike curve of Minkowski space with a null end tangent: `nullBend`. A connected open set where `≪_U` is smaller than `≪_M`: `slitSpace`.
