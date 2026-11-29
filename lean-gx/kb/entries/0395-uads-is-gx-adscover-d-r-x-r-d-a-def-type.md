---
id: 0395
title: uAdS is GX.AdSCover d = R x R^d (a def type synonym
kind: pattern
created: 2026-11-29
---
Found by T-bbs-ads-global. uAdS is GX.AdSCover d = R x R^d (a def type synonym: ChartedSpace's model is an outParam, so a ChartedSpace (kModel (-1) d) instance on the bare product would clash with mathlib's), covering kModel (-1) d by GX.adsCover; its (G,X)-structure is the instance adsCoverChartedSpace = pullbackChartedSpace, and any lift phi of g in G (adsCover o phi = g . adsCover) is a (G,X)-morphism by GX.isGXMorphism_of_comp_eq_smul_pullback.
