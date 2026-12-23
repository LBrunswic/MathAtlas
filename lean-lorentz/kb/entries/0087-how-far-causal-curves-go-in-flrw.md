---
id: 0087
title: "How far causal curves of a warped product over the line go, and FLRW spacetimes without particle horizons"
kind: pattern
created: 2026-12-23
---
- An upper bound for how far a causal curve of -dt² + a(t)² h goes: map (t, q) to (K∫dt/a, j(q)) in Minkowski space, j a map of the fibre to a Euclidean space with |dj| ≤ K. Future causal vectors go to future causal ones, so `le_map_of_cones` and `minkowskiTime_norm_le_of_le` give |j(q) - j(p)| ≤ K∫dt/a (`WarpedProduct.flrwTime_norm_sub_le`). No integral of speeds is written.
- A lower bound: if two points of the fibre are joined at speed L (`JoinedWithSpeed`; for Sⁿ, n ≥ 1, L = π) and L < ∫_s^t dt/a, then (s, p) ≪ (t, q) (`flrwTime_lt_of_flrwConformalTime`): run the curve at the conformal time.
- The slices are Cauchy surfaces for every positive C² scale factor, by `HasBoundedFibres` over the line (`flrwTime_isCauchySurface`). C² is for the closedness of ≤ in small open sets.
- Do not take limits of t along a past-inextensible curve: use that the curve meets every earlier slice (`flrwTime_exists_mem_slice`).
- « ∫_0^1 dt/a = ∞ » is a lower Lebesgue integral with values in [0, ∞] (`NoParticleHorizons`); `hasNoHorizon_iff` gives the form with ordinary integrals.
- Future one-connectedness for a confinement: the abstract argument deforms one curve only, the vertical line of a chart, which is smooth. So Sbierski's notion, with piecewise smooth curves, is enough, and ETT's chronal curves need not be deformed.
