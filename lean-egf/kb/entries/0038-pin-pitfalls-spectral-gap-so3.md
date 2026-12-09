---
id: 0038
title: Pitfalls at this pin from the SO(3) spectral-gap target
kind: pitfall
created: 2026-12-09
---
Found by T-egf-spectral-gap-so3.
- `integral_finset_sum` is deprecated for `integral_finsetSum`; its integrability argument must be a
  `have` stating the exact summand (`(hf.add hg)` has type `Integrable (f + g)`, which does not
  unify with `fun U => f U + g U`).
- `Finset.aestronglyMeasurable_fun_sum` is the lambda form, `Finset.aestronglyMeasurable_sum` the
  sum-of-functions form.
- `Measure.isProbabilityMeasure_map` is namespaced.
- `Measure.isHaarMeasure_map_of_isFiniteMeasure` takes μ explicitly and avoids the cocompact
  condition of `isHaarMeasure_map`.
- `continuous_mul_right` is deprecated for `continuous_mul_const`.
