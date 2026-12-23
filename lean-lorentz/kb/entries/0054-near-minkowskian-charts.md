---
id: 0054
title: "Near-Minkowskian charts of a continuous metric, the cone sandwich, and extending a curve past its end"
kind: pattern
created: 2026-12-23
---
- The chart: `Metric.exists_nearMinkowskiChart` at a point with a given timelike direction, `Metric.sbierski_lemma_2_4` along a timelike curve. Take `δ = coneDelta d` for the cones.
- The cones, with a time orientation τ of M: `TimeOrientation.lt_of_sub_mem_conePlus` (5/6, inner) and `eq_or_sub_mem_conePlus_of_le` (5/8, outer, also for `≤`). The outer cone alone gives strong causality and compact closures; no push-up.
- With no time orientation of M: work on the manifold U with `g.restrict U` and `IsChartOrientation`; `exists_isChartOrientation` gives one, `chartOn φ p` is the chart on U. All at once along a curve: `Metric.exists_chart_steps_1_1_1_2`.
- `TimeOrientation.causality_locallyStronglyCausal` needs only a continuous metric in finite dimension.
- A curve C^n up to the end of its interval extends past it, n ≤ ∞: `exists_contDiffOn_extension` (Borel's lemma on the line: `exists_contDiff_iteratedDeriv_eq`, absent from the pinned mathlib).
- A curve with derivatives in the cone a|X| < X₀ has its chord in it: apply the linear form z ↦ z₀ − a⟨w, z⟩, w the unit chord, and its strict monotonicity. No integral, no arc length.
- Read the macros of a TeX source before a finding on it: Sbierski's `\ed` is the box, not ℝ^{d+1}.
