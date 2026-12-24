---
id: 1270
title: A countable sum of functions C^∞ off the lines, with no local finiteness: SmoothTimeFunction.exists_smooth_sum
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s6-ghtime-smooth. GX/Lorentz/SmoothTimeFunction.lean. For f_k : M → ℝ, k ∈ ℕ, C^∞ off the lines, there are c_k > 0, c_k ≤ 2^(−k), for which Σ c_k f_k is C^∞ off the lines and increases strictly at each regular point x (IsIncAt) where every f_k is non-decreasing (IsNondecAt) and one increases strictly (IsIncAt). One sequence c_k serves countably many charts with cut-offs: the chart j is bounded from k = j on (exists_constants), and contDiff_tsum_of_eventually needs no more. Use it in the place of a locally finite sum when a lower bound along every inextensible causal curve is wanted.
