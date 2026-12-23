---
id: 0080
title: "Maximal flows on a manifold, and how long a flow line stays in a globally hyperbolic open set"
kind: pattern
created: 2026-12-23
---
- `IsMaximalFlow T I Φ`: the maximal flow of a smooth field on a Hausdorff manifold with its domain, I p the interval of p (`exists_isMaximalFlow`). Group law with domains: `add`, `mem_of_mem`, `neg_apply`; the field -T: `neg`.
- Joint smoothness, for a field without zeros: `IsMaximalFlow.contMDiffAt`, for x ↦ Φ_{t(x)}(q(x)) with t and q smooth, so no product manifold is needed. Proof: for a fixed start the times at which it holds are open and closed in I p, by flow charts.
- To bound exit times from an open set over a compact set of starting points, an upper bound near each point is enough; the exit time need not be continuous.
- Such a bound (`IsMaximalFlow.eventually_not_lt`): if a ∉ N and the flow leaves the closure of the Cauchy hypersurface S of N at once from a, then Φ_δ(q) ∉ I⁺(S, N) for q near a. Otherwise go from a along the flow, then by openness of ≪ in the complement of the closure of S to Φ_δ(q): the last part of that curve in N is past inextendible and misses S (`TimeOrientation.IsTimelikeCauchyOn.exists_mem_of_exit`).
- `exists_local_inverse`: inverse function theorem for ℝ^{d+1} → M. `Metric.continuousOn_val_mfderiv`: y ↦ g(df_y v, df_y v) is continuous; for two vectors use polarisation.
