---
id: 0050
title: "Past sets of Minkowski space, and two developments of the same data for the Born–Infeld equation"
kind: pattern
created: 2026-12-23
---
- An open past set `V` of Minkowski space is globally hyperbolic (`minkowskiTime_globallyHyperbolicOn_of_past`). A Cauchy surface of the whole space contained in `V` is one of `V`, for both notions: `minkowskiTime_isCauchySurfaceOn_of_past` (inextensible causal curves), `minkowskiTime_isTimelikeCauchyOn_of_past` (inextendible timelike curves).
- Do not extend an inextendible timelike curve of `V` beyond its end point on the frontier of `V`: the velocity may have no limit there, and the curve with its end point need not be piecewise C^n. Use the compact slabs `J⁺(p) ∩ J⁻(S)` instead.
- For `c > 0` the past of a point of the plane `(ρ, σ)` is towards larger `ρ` and smaller `σ`. `IsGHDRegion Φ₁ Φ₂ t V`: a past set that contains the curve `x⁰ ∘ Ψ = t`, on which `Ψ` is injective with Jacobian `≠ 0`. Two of them give two globally hyperbolic developments of the same data on `{x⁰ = t}` (`IsGHDRegion.exists_two_developments`); `IsGHDRegion.shift` moves `t` to `0`.
- Two such solutions differ at every point with distinct preimages in the two regions, when both profiles are strictly increasing (`hodographSolution_ne`). No gradient is needed.
- Another profile `φ` for Theorem 3.45: prove `IsBump φ r`; then `IsBump.isGHDRegion_regionA`, `isGHDRegion_regionB`, `exists_crossing`. `φ` increasing is used by `hodographSolution_ne` only.
- For any GHD with `c > 0` and `S` connected, `isGHD_facts` has the ladder's `curve_nested`, both notions of Cauchy surface and the connected domain. Two GHDs of a smooth subluminal equation that differ feed `Causal.ers_theorem_3_45_etale` through `WaveData.ers_theorem_3_45_etale`.
