---
id: 1375
title: The boundary values of an equivariant map between two convex sets of ℍ, at attracting points: compactness along the ray, no quasi-geodesic
kind: pattern
created: 2026-12-28
---
Found by T-bbs-s7-pp-cyclic. GX/BBS/SurfaceCyclic.lean. a, b : E → ℍ, a a closed embedding with convex image, k and k' the values on the two sides of one transformation of E, k hyperbolic. GX.HypSeg.exists_frame: a rotation R about i, which is the product by circlePt ξ in the disc, sends ∞ to the attracting point ξ, and in this frame k is a homothety with its centre on ℝ; so one matrix gives the radius, the action and the limit, and the second fixed point is not used. ray_mem: the ray from i to ξ is in the image, limit of the segments [i, kⁿ i]. tendsto_along: k⁻ⁿ brings the ray back in one compact set, so b along it is k'ⁿ of a compact set and tends to the attracting point of k'. The converse (equal limits come from equal ends) is the same theorem with a and b exchanged. Only the closed embedding and the convexity are used, not that the quotient is compact.
