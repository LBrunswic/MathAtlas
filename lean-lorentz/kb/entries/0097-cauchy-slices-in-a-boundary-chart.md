---
id: 0097
title: "Cauchy slices near a past boundary: read the time function in the chart"
kind: pattern
created: 2026-12-24
---
- Take the time function `F = T ∘ ι⁻¹ ∘ ψ⁻¹` over the graph of `f`, not the slices (`IsPastBoundaryChart.exists_time`, `Lorentz/ChartTwoEnds/Slices.lean`). `dF(e₀) > 0`, so `x ↦ (F(x), x')` has a smooth inverse (`contMDiffAt_of_leftInvOn`) and the slice is the graph of a smooth `u t`.
- A vector of the kernel of `dF` is not causal, so `|x₀| < √2 |x'|`: the cones of `coneDelta` are enough (`39 |x'|² ≤ 25 x₀²` is time-like).
- A vertical line, read in `N`, has no past end point, so it takes every value of `T` below `T(ε₀/20, 0)`: one threshold for all lines.
- `u t → f` needs `T > 0` and monotonicity only. On compact sets: `IsCompact.induction_on`.
- Lengths: bound `g(ċ, ċ)` pointwise, then `intervalIntegral.norm_integral_le_of_norm_le_const`, which asks no integrability. Show also that `ċ` is space-like: the square root of a negative number is `0`.
- Two boundary points of one chart have two `PastBoundaryChartData` in it (`exists_dataAt`). To compare the futures in `N` of two curves that end there, compare the chronological diamonds in the chart and use `PastBoundaryChartData.Iplus_inter_Iminus_subset_of_agreesOn` with the causality of `N` carried by `pushLocal` (`TwoEnds.iUnion_Iplus_not_subset`).
- `simp` rewrites `flowPoint s (0 : EuclideanSpace _ _)` to `flowPoint s 0`, and `spacePart_flowPoint` does not apply any more: use `rw`, or a local `simp` lemma for `spacePart d (flowPoint s y)` with `y` a function.
