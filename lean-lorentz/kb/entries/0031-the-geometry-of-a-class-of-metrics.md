---
id: 0031
title: "The geometry of a class of metrics, and maximal developments"
kind: pattern
created: 2026-12-23
---
- The Causal.CBG.KGeometry of a class P of smooth metrics is classGeometry hloc hopen huniq hK. State theorems over classPreGeometry P, which asks nothing of P; give (𝔊 := classGeometry hloc hopen huniq hK) to the abstract theorem in the proof.
- A new class owes three facts: IsLocalClass, PassesToOpens, LocalUniqueness. For the metrics locally isometric to a given one the first two are isLocalClass_isLocallyIsometricTo and passesToOpens_isLocallyIsometricTo; for the flat ones the third is localUniqueness_flat.
- Maximal over a spacetime is Dev.IsUniversal. By classDev_isUniversal_iff it is enough to give one morphism from each development; two morphisms are equal by classDev_isMorphism_eq.
- To identify a maximal development in an example: classDev_isUniversal_of_isGeodesicallyComplete. Model: minkowskiHalfSpace_isUniversal.
- Structures bundled in a Dev: letI for str.1.cs, haveI for str.1.man1 and str.1.man, of each development, then give the unbundled lemma its time orientations by name (τN := N.str.1.τ).
- From morphisms near each point of a Cauchy surface to one near the surface: Causal.Causality.slabsIn (Lorentz/VacuumGeometry/SlabsIn.lean).
- Do not import Causal.CBG.ETTSection4 for the injectivity of morphisms: it brings Causal.Flat. Use Causal.CBG.injective_of_injOn_cauchy.
- Over a hypersurface Sig: jetClass N₀ is the class of the developments with the first jet of N₀; it does not depend on the member (jetClass_eq_jetClass_of_mem), and maximal is universal there (jetClass_isUniversalIn_iff). SurfaceRigid is classDataDev_surfaceRigid, for any class of smooth metrics.
- With the Cauchy surfaces of the paper's proofs, by timelike curves: IsPaperDev, SameJet, paperDev_exists_common_extension, paperDev_exists_maximal (Lorentz/VacuumGeometry/TimelikeData.lean).
