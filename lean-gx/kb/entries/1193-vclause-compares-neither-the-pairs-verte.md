---
id: 1193
title: VClause compares neither the pairs (vertex, ray point) nor the pairs on the two sides of the vertex; what is still true of an own curve of e(Σ)
kind: pattern
created: 2026-12-23
---
Found by T-bbs-vertex-own-futures. GX/BBS/VertexOwnFutures.lean. A curve that leaves the vertex inside a ray over 𝒮 is read by its radius: right after the vertex it is in one ray (𝒮 discrete), and outside the closed cone the radius does not increase, which contradicts its limit 0 at the vertex (IsReadCurve.exists_ray). So only a ray of the cone is possible, never a space-like one (notMem_ownCausal_of_dsPart), and the pairs (vertex, ray point) are related a posteriori, κ = −1 (IsOwnCurve.kle_kBase). Two own curves concatenate at the vertex with no condition on their directions, for every κ, every R and every lifted structure: compiled in lean-gx/campaign/T-bbs-vertex-own-futures/AUDIT-1.json (probe_concat), not in the library. The theorems need IsLiftedSingularHSSurface S B, not only B.toSingular = A.
