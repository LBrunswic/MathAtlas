---
id: 1312
title: To state a lemma on tangent vectors of a spacetime with particles, take any ChartedSpace with atlas = smoothAtlasB β A
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s6-stablecausal-full. [ChartedSpace (ℝ × ℂ) M] [IsManifold 𝓘(ℝ, ℝ × ℂ) ∞ M] and hat : atlas (ℝ × ℂ) M = smoothAtlasB β A; specialise with letI := smoothStructureB β hA, haveI := isManifoldB β hA, and rfl for hat; for GX.ParticleAtlas.smoothStructure, β = printed and hat is (smoothAtlasB_printed A).symm. Sections of the bundle of bilinear forms on TangentSpace need set_option maxSynthPendingDepth 3. Inside namespace GX write TimeStep.IsFutureCausal: the bare name is ambiguous with GX.IsFutureCausal, and the ambiguity shows as an isDefEq timeout. With hat not rfl, prove the pointwise equivalences as have statements before a refine: in one refine the unifier times out.
