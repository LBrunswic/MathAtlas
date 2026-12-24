---
id: 1250
title: A chart of M into 𝒫_θ at a point of a particle: prove IsIso only
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s7-particle-chart. GX/Lorentz/ParticleChart.lean. exists_isIso_particle gives g, IsIso into particleStructure θ, g x = (t₀, apex), source in a given neighbourhood, for a singular point of cone angle θ of any singular structure at κ = −1. From IsIso alone: isStaticChart_of_isIso, exists_isGraphAt_of_isIso, isCurve_symm_graph_of_isIso; exists_isPushBox_of_isIso (M Hausdorff, a particle structure). No case on ℍ²₊ / ℍ²₋. The one Causality of record of 𝒫_θ is staticCausality (eq_staticCausality_iff), its futures are future_particle. Trap: in M, I⁺(p) ∩ (chart) is not {t − t₀ > σ}: false in a quotient of 𝒫_θ by a time translation. True for C.lt V, V the preimage of a static diamond (exists_future_iff_of_isIso), and for I⁺(p) in M on a tube under a sided S₊ (CylindricalCaps.mem_chart_of_le). To prove IsCurve locally in the parameter: isCurve_of_local.
