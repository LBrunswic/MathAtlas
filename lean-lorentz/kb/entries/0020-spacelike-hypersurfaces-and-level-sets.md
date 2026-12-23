---
id: 0020
title: "Spacelike hypersurfaces, level sets and their normals"
kind: pattern
created: 2026-12-23
---
- A spacelike hypersurface: Metric.IsSpacelikeHypersurface g F ι; higher regularity of ι is a separate hypothesis; the induced metric is mathlib's ContMDiffRiemannianMetric, activated by letI : RiemannianBundle.
- A level set as a manifold: RegularLevel (mathlib has no regular value theorem at the pin). With signature (-,+,...,+) a function increasing to the future has a past-directed gradient: apply unitNormal_eq to -f. For τ_q, which decreases to the future, apply it to τ_q itself (TimeLevel).
- dι and g ∘ ι in coordinates at x₀ (diffCoord, formCoord, fromCoord, toCoord): reduce the regularity of a field along ι to a function between normed spaces, and identify it by a uniqueness property.
- A Cauchy surface needs no smoothness for first-order statements: Metric.HasNoTimelikeTangent g S p, for ETT's Cauchy surfaces (continuous metric) and for those of the timelike curves (IsTimelikeCauchyOn). A segment of timelike curve is prolonged by IsPiecewiseTimelike.exists_prolongation.
