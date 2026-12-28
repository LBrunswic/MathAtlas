---
id: 1353
title: Time orientation of AdS in 2 × 2 matrices: v at p is future iff det(p z, v z) ≥ 0 for every z
kind: pattern
created: 2026-12-28
---
Found by T-bbs-s7-pp-holonomy. GX/BBS/HolonomyPairMatrix.lean, GX.kTime_nonneg_iff, for p in X₋₁ = {det = 1} and a causal tangent vector v. The condition is invariant under x ↦ A x B⁻¹, so SL(2, ℝ) × SL(2, ℝ) acts in kGroup (−1) 2 (GX.adsLR_mem_kGroup, GX.adsLRHom) without a path to the identity and without generators. The null vector over a pair of points of ℝP¹ is GX.kNull ξ η, with GX.kPolar_kNull and GX.adsLR_kNull.
