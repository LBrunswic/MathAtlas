---
id: 1261
title: C^∞ slices about the vertex of e(Σ), and radial graphs without a Causality: ConeSliceSmooth
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s7-cone-slice-smooth. GX/BBS/ConeSliceSmooth.lean. IsSmoothConeSlice is GX.ConeSlice.IsConeSlice with slices C^∞ off the lines; h.toIsConeSlice gives back every field. e(Σ) has no Causality of record at its vertex, and none is needed for the C^∞ clause, which is local and on charts: exists_isSpacelikeSmooth_radial takes any isomorphism of record into 𝒫_α, a graph t = G(σ), G C^∞, |G′| < 1, and a regular point, and gives the hypothesis of GX.SmoothGraph.IsSpacelikeSmooth.of_local. The other clauses come from the C¹ theorem by isSmoothSpacelikeSurface_iff. A C^∞ cap profile: exists_isCut_smooth, eventually_exists_isCapProfile_smooth. Trap: open scoped ContDiff makes ω a token; in a file with a variable ω, use a local notation for ((⊤ : ℕ∞) : WithTop ℕ∞).
