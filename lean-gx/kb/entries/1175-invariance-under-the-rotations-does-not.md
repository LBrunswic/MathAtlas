---
id: 1175
title: Invariance under the rotations does not say that a surface is orthogonal to a singular line: ask also derivative 0 at the line, UnorientedHypConeStructure.IsLevelOrthogonalAt
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s7-particle-printed. In the static chart (τ, q) of a time-like line, a graph τ = f(rad q) is invariant under the rotations for every f, a conical one included; it is tangent to the slice {τ = const} at the line only if f has derivative 0 at 0. `GX.UnorientedHypConeStructure.IsLevelOrthogonalAt` asks both, and that the level is exactly the graph in the source of the chart (`GX.hasDerivAt_fuchsLevelTime_zero` for the levels of M(S)). When a predicate reads a chart outside whose source the value is a default, here (0, apex), check that the default cannot satisfy the clauses: here a regular point sent outside the source would be read at the apex, against « q = apex if and only if the point is singular ». To test such a statement without completeness, restrict a structure to an open set: `GX.HypConeStructure.restrictOpens`, `GX.HypConeStructure.isConeMetric_restrictOpens`, and `GX.HypPlaneCone.punctured`, the cone minus a regular point.
