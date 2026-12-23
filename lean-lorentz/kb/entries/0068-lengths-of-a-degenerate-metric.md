---
id: 0068
title: "Lengths and diameters for a degenerate metric, Cauchy hypersurfaces of a continuous metric, orbits on a manifold"
kind: pattern
created: 2026-12-23
---
- `pathEDist ℓ S p q`, `pathDiam ℓ S` for any speed ℓ, in [0, ∞], by the piecewise smooth curves in S. From above by `pathDiam_image_le` (a bound of the differential, K ≠ 0), from below by `enorm_sub_le_arcLength`. For the norm (`normSpeed`), `pathDiam` of a convex set is `Metric.ediam`; of a bounded set it can be ∞ (`spiralStrip`).
- Cauchy hypersurfaces of Def 2.12, continuous metric: achronal (`IsMetOnce.not_lt`), no timelike tangent vector (`val_mfderiv_nonneg`), locally a graph over a chart with ∂₀ timelike (`exists_section`), connected if the spacetime is (`preconnectedSpace`). ETT's smooth embedded Cauchy surfaces are among them (`isCauchyHypersurface_of_isCauchySurface`).
- Orbits on a manifold without a flow map: `exists_isMaximalFlowLine`, `IsMaximalFlowLine.not_isEnd`. With `exists_contMDiff_isFutureTimelike` they give inextendible timelike curves for a continuous metric; the geodesic lemmas ask for C².
- An inverse function theorem with a smooth inverse, from a manifold to a vector space: `exists_local_section`.
- Test spacetimes with a given Cauchy hypersurface {0} × P: `exists_dev`, P ⊆ ℝ^d open and connected, one global chart.
- Before a finding on a word of a paper, read what its proof does with it: « diameter of B » in Def 5.2 is by curves in B because the proof takes one.
