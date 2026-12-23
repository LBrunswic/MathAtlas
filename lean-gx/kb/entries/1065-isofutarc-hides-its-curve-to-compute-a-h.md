---
id: 1065
title: IsoFutArc hides its curve: to compute a half-leaf, keep the chart reading of the ray
kind: pattern
created: 2026-12-23
---
Found by T-bbs-leaf-sink-btz. IsGaugeBand.exists_leafRay gives an IsoFutArc between nearby points of the ray c, but not that the points of that arc are on c, so it does not show that the half-leaf is the ray. GX.LeafSink.exists_isLeafRay_susp repeats the construction (exists_cone_lift, exists_chart_ray) and keeps e (c t) ∈ isoLeaf ε (e (c s)); use it, or exists_isLeafRay_near for a point of M linked to the circle.
