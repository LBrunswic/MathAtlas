---
id: 1163
title: The metric of a quotient κ-structure: state it in every chart, prove it through GX.exists_chart_orbitMk_eq
kind: pattern
created: 2026-12-23
---
Found by T-bbs-ads-btz-metric. The library has no metric tensor on a quotient. To say that E/⟨γ₀⟩ carries a given metric in coordinates Θ, state that for every chart e of the structure q ↦ (e (Θ q) : KAmb 2) is differentiable and that kMetric (-1) of its fderiv is the formula (field metric of GX.IsStaticBTZ, GX/BBS/AdSBTZMetric.lean). Proof: for an isomorphism F out of adsBTZ hζ, ζ ≠ 0, given by a homeomorphism, e ∘ F ∘ orbitMk is y ↦ g • adsCover y.pt near each point, g ∈ G₋₁ depending on the chart and the point (exists_chart_orbitMk_eq); compose with a continuous lift of the coordinates to E (AdSBTZRegion.liftChart), and use hev.fderiv_eq. An element of G₋₁ keeps kMetric on tangent vectors only, so prove kPolar (-1) p v = 0 first (second clause of mem_kGroup_iff).
