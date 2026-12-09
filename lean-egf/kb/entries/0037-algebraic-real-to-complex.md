---
id: 0037
title: Algebraic numbers: from a real `IsAlgebraic ℤ` to a complex `IsAlgebraic ℚ`
kind: pitfall
created: 2026-12-09
---
Found by T-egf-spectral-gap-so3 (`EGF.isAlgebraic_complex_of_re_im`).
- A real `IsAlgebraic ℤ x` goes to `IsAlgebraic ℚ (x : ℂ)` by `IsAlgebraic.algebraMap (A := ℂ)`,
  then `.extendScalars (algebraMap ℤ ℚ).injective_int`.
- `convert … using 1` against an `IsAlgebraic` of a sum or product leaves a goal
  `Real.instRing = CommRing.toRing`: rewrite the target with an explicit `have hq : x = …` and
  `exact` instead.
