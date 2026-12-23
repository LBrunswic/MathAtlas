---
id: 0035
title: "Initial data and their developments"
kind: pattern
created: 2026-12-23
---
- Initial data (ḡ, k̄) on Sig, with no spacetime: InitialData K Sig. Those of a hypersurface: Metric.IsSpacelikeHypersurface.initialData. A development: IsGHD D s ι; an extension: IsExtensionOf (the larger one first); the maximal one: IsMaximalGHD.
- The cited hypothesis of a vacuum theorem on data is VacuumCommonDevelopment E K, Theorem 2.6 of Sbierski, second half, as printed. It is equivalent to VacuumLocalUniqueness (vacuumCommonDevelopment_iff), the form for proofs near a point.
- From one development on, dataClass P D is the jetClass of that development (dataClass_eq_jetClass): prove a statement for a first jet, then carry it with IsGHD.sameJet and IsGHD.of_sameJet.
- An open set of M that is a development, read as a manifold: isGHD_restrict. That it is connected: IsTimelikeCauchyOn.connectedSpace.
- dim K + 1 = dim E is part of IsGHD: take it from isSpacelikeHypersurface.finrank_add_one, and the finite dimension of K from finiteDimensional_model; do not ask them.
- The constraint equations are not defined. « Given initial data there exists a GHD » is not a statement of the package: a theorem that needs a development takes one as hypothesis and says so.
