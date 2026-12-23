---
id: 0035
title: "Initial data and their developments"
kind: pattern
created: 2026-12-23
---
- Initial data (ḡ, k̄) on Sig, with no spacetime: InitialData K Sig. Those of a hypersurface: Metric.IsSpacelikeHypersurface.initialData. A development: IsGHD D s ι; an extension: IsExtensionOf (the larger one first); the maximal one: IsMaximalGHD.
- The uniqueness hypothesis of a vacuum theorem on data is VacuumCommonDevelopment E K, Theorem 2.6 of Sbierski, second half, as printed; it is a theorem, vacuumCommonDevelopment hK. It is equivalent to VacuumLocalUniqueness (vacuumCommonDevelopment_iff), the form for proofs near a point.
- From one development on, dataClass P D is the jetClass of that development (dataClass_eq_jetClass): prove a statement for a first jet, then carry it with IsGHD.sameJet and IsGHD.of_sameJet.
- An open set of M that is a development, read as a manifold: isGHD_restrict. That it is connected: IsTimelikeCauchyOn.connectedSpace.
- dim K + 1 = dim E is part of IsGHD: take it from isSpacelikeHypersurface.finrank_add_one, and the finite dimension of K from finiteDimensional_model; do not ask them.
- « Given initial data there exists a GHD » is VacuumDevelopmentExists E K, for data with InitialData.SatisfiesVacuumConstraints (entry 0036). A theorem on given data that needs only their development takes that development as hypothesis and says so.
