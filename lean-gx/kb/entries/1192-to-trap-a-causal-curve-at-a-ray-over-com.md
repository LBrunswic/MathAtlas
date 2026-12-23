---
id: 1192
title: To trap a causal curve at a ray over 𝒮, compare the ray parameter with its neighbours only: ReadAt and IsReadCurve (VertexOwnFutures)
kind: pattern
created: 2026-12-23
---
Found by T-bbs-vertex-own-futures. GX/BBS/VertexOwnFutures.lean. One predicate, GX.LiftedSingularHSStructure.IsRad, gives the developed radial values of regular points and of ray points: g (r • w), g ∈ SO₀(1,2), w the value of a lifted chart or the direction ω σ of the ray. At a ray parameter s the value r • ω σ is fixed by Γ_p, and GX.CauchyPrinted.eventually_devVal_near_gammaP brings one value of each neighbour close to it (readAt_of_ray); at a regular parameter one chart does it (readAt_of_reg). The clause of record relates the pairs with one end at s, and Icc_subset_of_step needs no more: a parameter that is a limit of parameters on and off the ray is not a special case. For a monotone quantity use le_of_pointwise (pairs with one end at s) and not antitoneOn_of_local (all the pairs of a window). The cone enters through the structure IsTrap; isTrap_future and isTrap_past are its two instances.
