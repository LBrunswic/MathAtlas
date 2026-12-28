---
id: 1376
title: A germ read through an embedding: a derivative at f x from map f (𝓝 x) = 𝓝 (f x); smooth maps with positive Jacobian, GX.PosDeriv
kind: pattern
created: 2026-12-28
---
Found by T-bbs-s7-pp-cyclic. GX/BBS/SurfaceCyclic.lean. To differentiate φ, known by φ ∘ f = g only, prove map f (𝓝 x) = 𝓝 (f x), then HasFDerivAt.congr_of_eventuallyEq with eventually_map: what φ is off the image of f plays no part, Function.invFun is enough to define it. GX.PosDeriv F z, a real derivative of positive determinant, has a rule of the chain (PosDeriv.comp) and holds for a complex derivative that is not 0, for the map of Cayley and for PSL(2, ℝ) (exists_posDeriv_psl). For a surface with boundary take x off the boundary: GX.GeodesicBoundaryStructure.exists_notMem_bdry.
