---
id: 1255
title: To flatten a strict graph at a point, and get cylinders in the chart into 𝒫_θ: SliceFlat
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s7-slice-flat. GX/Lorentz/SliceFlat.lean. One use of exists_graph_replace with g = cmin τ (cmax τ f L) U, U = b + k softPos τ (σ − 2τ), L = b + 2τ − k softPos τ (σ − 2τ): exactly b for σ ≤ τ, exactly f where σ − |f − b| ≥ μ, with τ = μ/10 and 1 − k = μ/(2R). Clauses of record: HasSlopeLT.cmax and cmin off the axis, clausesAt_of_strict on it. exists_flat_cylinders: one r₀ for all 0 < δ < r ≤ r₀, and IsFlatCylinder has IsCylindrical with S± named and the futures of p in all of M on the tube. exists_homeo_of_embedding_of_isIso and isEmbeddingOn_inverse turn an embedding of record with the right range into a bijection that is one both ways. Trap: « S′ = {t = t(p)} over a ball of the base » is false in general for a chart whose vertical lines are cut; say « on a ball of ℝ × base ».
