---
id: 1453
title: The polar chart at a light-like vertex of a doubled triangle, and what the hole theorem does not cover: GX.PhotonPair
kind: pattern
created: 2026-12-29
---
Found by T-bbs-photon-pair-sphere. GX/BBS/PhotonPair.lean. (1) For the link of a vertex of a GX.HSTri.SideTriangle, take the equivariant lift of the developing map whose fold is on the opposite segment (Corner.exists_sweep): the polar map is then affine in the barycentric coordinates and needs no small radius. Only the choice of the arc uses the type of the vertex. (2) exists_ext extends a map on a period with v(s+1) = G v(s); exists_descend passes a periodic map on ℝ × [0, π] to 𝔢(L). They replace Int.fract and continuity at the seam. (3) exists_link_lightlike holds for any SideTriangle and either time sign: the ends of the two sides must be on the two sides of v^⊥. If both are on the time-like side the vertex is cuspidal (by hand), not extreme BTZ-like: at p ∈ ∂ℍ²₋, .cuspidal false is i⁻, the directions that enter ℍ²₋, and .extremeBTZ false those that enter dS². (4) TRAP: light-like singular points on a circle of photons make its two sides develop differently. On this sphere the past region is a whole ℍ², so GX.BlackHole.black_hole (D not onto, from the side of H) does not apply, although the sphere has a black hole; use GX.Thierry.thierry.
