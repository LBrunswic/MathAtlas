---
id: 0019
title: "Cauchy surfaces by timelike curves, and maps isometric on an open set"
kind: pattern
created: 2026-12-23
---
- Cauchy surfaces as the papers use them: TimeOrientation.IsTimelikeCauchyOn n W S, for inextendible timelike curves piecewise C^n. ETT's imply it; causal convexity of a common development follows from it (IsTimelikeCauchyOn.causallyConvexIn), without curves_extend or second countability.
- The maximal geodesic: Metric.geodesicTimes g x v and t -> exp (t v) on it; no end point for v ≠ 0, in finite dimension. A piecewise C^m inextendible timelike curve through x << y << z: exists_isInextendibleTimelike_of_lt_of_lt.
- A map isometric on an open set only: IsIsometricOn.isGeodesicOn_comp, exp_mfderiv; a geodesic of N in W is one of the manifold W: IsGeodesicOn.restrict.
- The pull-back of a metric by a map in a chart: Metric.pullCoordIn; equality of all derivatives on the closure of an open set: iteratedFDeriv_eq_of_mem_closure.
