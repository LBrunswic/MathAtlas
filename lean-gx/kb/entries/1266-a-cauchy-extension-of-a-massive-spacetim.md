---
id: 1266
title: A Cauchy extension of a massive spacetime is massive: IsMassiveParticleStructure.of_isCauchyEmbeddingFor
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s6-cauchy-reach. GX/Lorentz/CauchyGloballyHyperbolic.lean. Each particle of the extension meets i(S) (IsParticleStructure.existsUnique_mem_component_inter), and the cone angle is constant along a particle (IsSingLinePointVia.coneAngle_eq_of_timelike with IsPreconnected.induction₂). So « maximal » is the same against all particles and against cone angles < 2π (isMaximalCauchy_iff_isMaximalFor_massive).
