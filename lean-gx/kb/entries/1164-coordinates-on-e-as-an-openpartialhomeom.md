---
id: 1164
title: Coordinates on E/⟨γ₀⟩ as an OpenPartialHomeomorph: adsBTZOrbitsHomeo with AddCircle.homeomorphAddCircle
kind: pattern
created: 2026-12-23
---
Found by T-bbs-ads-btz-metric. GX.adsBTZOrbitsHomeo ζ is E/⟨γ₀⟩ ≃ₜ adsBTZStrip × ℝ/ζℤ. An OpenPartialHomeomorph into the strip, .prod (AddCircle.homeomorphAddCircle (2 * π) ζ _ _).toOpenPartialHomeomorph, .trans (adsBTZOrbitsHomeo ζ).symm.toOpenPartialHomeomorph gives injectivity, continuity and open image at once, with no separate argument on the angle (AdSBTZRegion.chart, GX/BBS/AdSBTZMetric.lean). The density of a set defined by (x₀, y₁) is Dense.preimage along the open map isOpenMap_adsBTZOrbits_fst.
