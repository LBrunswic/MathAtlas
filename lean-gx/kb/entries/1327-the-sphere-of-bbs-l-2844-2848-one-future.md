---
id: 1327
title: The sphere Σ of BBS l.2844–2848, one future and two past particles, is GX.HSTri.HSTriangle
kind: pattern
created: 2026-12-28
---
Found by T-bbs-s7-hs-triangle-double. GX/Lorentz/HSTriangle.lean. For an interaction with three genuine particles take HSTriangle.isKeySphere and HSTriangle.interaction, not a regular point declared singular (that one is needed only for θ ≥ 2π, since here θ = 2γ < 2π). The angles that occur are exactly 0 < γ, β₁, β₂ < π, γ + π < β₁ + β₂ (exists_angles_iff). To carry a function from the cone sphere Σ_θ to Σ use exists_iso_fold: ψ covers the folds, foldC (ψ y) = g • fold y, so a function that depends on the folded point only extends continuously across the side [v₁, v₂], where ψ is not defined. The link of a point of the line of 𝒫_θ is isSingLinePointVia_particle.
