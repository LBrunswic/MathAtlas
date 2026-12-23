---
id: 1102
title: From limits along paths to a limit within an open set, and at the points of a horocycle: HypComplete.exists_limit_within, exists_limit_horoball
kind: pattern
created: 2026-12-23
---
Found by T-bbs-hyp-complete. If a map has a limit along every path that ends at X, and X has arbitrarily small open neighbourhoods W with W ∩ S connected, it has a limit at X within S: join the points of a sequence by paths in the W n ∩ S, put them on one path (exists_concat, parameter t/(1 − t)), and interleave two sequences to compare their limits. For S the rays over a convex cone, exists_nhds_cone gives the W; it contains HypExpDisc.exists_nhds_isPreconnected as the case S = ℍ²_b. horoball b p C is {σ ∈ ℍ²_b : B(p, σ)²/(−Q(σ)) < C}, so C is the square of the gauge; convex_cone_horoball, mem_closure_horoball.
