---
id: 1249
title: Conical embeddings of e(V) in 𝒫_α that keep the Lorentzian distance to the vertex: ConeValue.IsConeMap
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s7-cone-value. GX/BBS/ConeValue.lean. coneDist Q = 2 arctan(√(−Q)/2), Q = valQ ω, has, for Q ≤ 0, cos = kStrX(−Q) = cos (t − t₀) / cos σ. IsKeyCollar does not state it, nor the motion along a ray (by hand both follow, one element of the group along each ray fixing the vertex by continuity; not in Lean): take the map from surgery_key_collar_value, or from exists_cone_chart about a ray over ℍ²±(Σ), whose IsConeMap has both. To show that a map between suspensions keeps Q at the singular rays, prove it at the regular points and conclude by density (dense_compl_sing) and LiftedSingularHSStructure.continuousAt_valQ: the choices ω of the two sides need not be compared. A regular point goes to 𝔢(L), L of cone angle 2π, only off the poles, which are singular of record. Along a ray sin σ / sin (t − t₀) is constant, and on a time-like ray off the axis σ increases only up to |t − t₀| = π/2. Name trap: with « open GX.AnnulusCollar » a scaffold file resolves rayNormalize_mem_hypPiece_iff to the one of GX.AnnulusCollar, its graduated copy, in namespace GX, to the one of HSFutPast: write the full name.
