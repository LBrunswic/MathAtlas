---
id: 1329
title: To get ThierryRegular for a causal positive sphere with hyperbolic regions of both signs, use GX.Thierry.thierry
kind: pattern
created: 2026-12-28
---
Found by T-bbs-s7-hs-triangle-double. Cases (2), (3) and (4) of the classification have no future or no past hyperbolic region. So one point in ℍ²₊(Σ) and one in ℍ²₋(Σ), with IsCausal, IsPositiveGlue and sTwo = ∅ (no singular point of degree 2 over dS²), leave case (1). Pattern: GX.HSTri.HSTriangle.isRegularSphere, GX/Lorentz/HSTriangle.lean. That there is no closed causal curve comes by HSTri.isFutureCausalCurve_comp from an isomorphism whose source contains the de Sitter part.
