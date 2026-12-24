---
id: 1265
title: To work with singular AdS spacetimes as printed, drop « second countable » and « causal »: they follow from a second countable Cauchy surface
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s6-cauchy-reach. GX/Lorentz/CauchyGloballyHyperbolic.lean. IsParticleStructure.isSingularAdSSpacetime: a Hausdorff particle structure at κ = −1 is a singular AdS spacetime. causalExtensionTargets_of_isCauchySurfaceFor: with a second countable Cauchy surface it is in causalExtensionTargets, so IsMaximalCauchy and IsMaximalFor causalExtensionTargets agree (isMaximalCauchy_iff_isMaximalFor_causal). For S compact the countability is secondCountableTopology_of_isCompact. State a theorem of § 6.5 in the printed class and prove it in the other. The same for « smooth » read C^∞ (isMaximalSmoothCauchy_iff, from IsIsometricEmbedding.isSmoothCauchySurfaceFor_image) and for « spacetime » read connected (isMaximalCauchy_iff_isMaximalFor_connected). « Maximal » in a hypothesis: a smaller class of targets is a weaker hypothesis, so a narrower reading needs a theorem, a wider one only IsMaximalFor.mono.
