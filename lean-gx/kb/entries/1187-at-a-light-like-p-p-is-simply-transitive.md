---
id: 1187
title: At a light-like p, Γ_p is simply transitive on each side of the tangent directions: GammaP.existsUnique_smul_eq_of_null; for a wedge, photon_wedge_moved_iff
kind: pattern
created: 2026-12-23
---
Found by T-bbs-photon-turns. GX/BBS/PhotonTurns.lean. If nullPairing p σ and nullPairing p τ are not zero and have the same sign, exactly one A ∈ Γ_p has A • σ = τ (GX.GammaP.existsUnique_smul_eq_of_null; the element is a GammaP.nullBoost). For an arc [a, b] with no direction in tangentDirs p this gives the one gluing element h, h • linkCover p θ b = linkCover p θ a (GX.existsUnique_photon_wedge_isometry), and for a < b the hypothesis hnf of the wedge theorems of GX/BBS/HSCheminsing.lean and GX/BBS/PositiveDeflection.lean, « h fixes no direction of [a, b] », is equivalent to « no direction of [a, b] is in tangentDirs p » (GX.photon_wedge_moved_iff), which does not mention h. An arc inside i⁺ (p ∈ ∂ℍ²₊) or i⁻ (p ∈ ∂ℍ²₋) is given by GX.exists_photon_wedge.
