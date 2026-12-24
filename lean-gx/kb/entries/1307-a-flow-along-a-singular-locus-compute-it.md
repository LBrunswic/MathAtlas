---
id: 1307
title: A flow along a singular locus: compute it in the chart, and propagate C^∞ from the diagonal
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s6-splitting-smooth. To show that the flow W(x, s) of a field, parametrised by a function T, is C^∞ on M, it is enough to have it at the points (x, T x): GX.SplittingSmooth.contMDiff_of_diagonal, from W(W(x, s), t) = W(x, t). Work at each finite n: ContMDiffAt n is an open condition, ContMDiffAt ∞ is not. At a point of a singular line no theorem on flows is needed: the curve is explicit in the static chart, and the uniqueness of the curves of the field identifies it (exists_vertical_eq). For the target: the regular level T⁻¹(c) of a C^∞ function on a manifold modelled on ℝ × ℂ is a ChartedSpace ℂ, embedded (levelStructure, isSmoothEmbedding_level); mathlib at this pin has no regular value theorem. A map into an embedded surface is C^∞ as soon as it is so into M (contMDiffAt_iff_of_isSmoothEmbedding), so the projection on the level needs no chart. A splitting that is only a homeomorphism at the lines need not be smooth there: keep the field in the statement.
