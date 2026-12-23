---
id: 1064
title: A leaf ray with an arbitrary parameter is the half-leaf of its origin: LeafSink.IsLeafRay.futureEnd
kind: pattern
created: 2026-12-23
---
Found by T-bbs-leaf-sink-btz; shared with T-bbs-leaf-sink-extreme. GX.LeafEndsRegular.IsRay asks for the affine parameter of a leaf arc, so a leaf reparametrised from [0, v*[ to [0, ∞[ (spiralParam) is not one. GX.LeafSink.IsLeafRay A κ ε c asks only that c is continuous and injective on [0, ∞[ and that near each s one chart reads it on one ε-leaf, in the order DSLe: increasing for κ = −1, decreasing for κ = 1. To get it with κ = −1 from a path read as g · isoCurve ε σ (v t), v strictly increasing, use GX.LeafSinkExtreme.isLeafRay_of_read; a gauge strictly monotone along the leaf gives the injectivity. If such a future ray converges outside A.regDeSitter and M is Hausdorff, it is the whole future half-leaf of c 0: IsLeafRay.futureEnd gives FutureEnd, and IsLeafRay.mem_image_of_rel that the half-leaf is contained in the ray. For a past ray (κ = 1) use IsLeafRay.antipodal. IsLeafRay.map carries a ray contained in the source of an HS-isomorphism, where IsIso.isoFutLeafRel_map asks for source = univ.
