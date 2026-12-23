---
id: 0067
title: "Timelike homotopies in warped products: clocks, great circles, and the line in place of the sphere"
kind: pattern
created: 2026-12-23
---
- For homotopies of timelike curves in `g_B + r² h`, keep the curve `β` of `B` and bound the fibre part by a clock `S`: `|W(t) - W(s)| ≤ S(t) - S(s)` (`IsClocked`). `WarpedProduct.exists_clock` gives `S`; in its proof `S` is a polynomial on each piece, with `S'` between the speed of the curve and the greatest speed allowed over `β`. No derivative is in the condition: corners at moving times and concatenations need no work, and joint continuity follows from continuity in the parameter (`SphereHomotopic.exists_continuousOn`).
- `B × S^n`, `n ≥ 2`: `WarpedProduct.isFutureOneConnected_of_line` replaces the sphere by the line; `timelikeHomotopic_of_line` for given ends asks it only for curves whose component `θ` in ℝ has `θ(t) - θ(s) ≥ κ φ (t - s)`, so that `θ` can be the parameter when `φ > 0`, and is `0` when `φ = 0`.
- `t' > √(ρ'² + f(ρ)²)` is convex in `(t', ρ', ρ)` for `f ≥ 0` convex. So timelike curves of `-dt² + dρ² + f(ρ)² dφ²` parametrised by `φ` are joined by convex combinations; no geodesics.
- `TimeOrientation.TimelikeHomotopic.symm`, `.trans`.
- `∫ |c'|` need not be a piecewise smooth parameter for a smooth curve (`exists_printed_slice_not_piecewise`). Use a clock, or `√(|c'|² + η²)`.
- A property of `[a, b]` from its small one-sided intervals: `interval_induction`, instead of a finite subdivision.
- To avoid a point by a small change: `exists_avoid`, by `dimH` of C¹ images (`dense_compl_of_dimH_lt_finrank`); no measure on the sphere.
- `slerp p q s` is `exp_p(s exp_p⁻¹ q)` on the unit sphere, written with `sinc`, continuous at `q = p`.
