---
id: 0090
title: "A past set for a cone from its vertical lines, and boundary statements for the two directions of time"
kind: pattern
created: 2026-12-23
---
- To show that a set of a chart is a past set for a cone when only its vertical lines are known: sweep a triangle by segments that start on the known vertical line, and at the first bad segment join the bad point to the vertex by a straight segment (`IsSweep.sub_mem`, `Lorentz/BoundaryGraph/Sweep.lean`). Work in `ℝ × F` with two hypotheses on the spacetime: a forward segment in `ι(M)` that starts in `ι(I⁺(Σ))` stays there, and a segment in `ι(I⁺(Σ))` but for its lowest point has that point in `ι(M)`. A long segment is cut into short steps, so that the triangle stays in the box.
- From the past set everything follows without another curve: `f(y) ≤ |y|/c`, `f` Lipschitz with the constant `1/c`, the graph outside `ι(M)`.
- Prove a boundary statement for the future, as printed, and get the past one by `TimeOrientation.reverse` and `flipChart` (`x₀ ↦ -x₀`); `IsMetOnce` does not see the orientation (`IsMetOnce.reverse`).
- The cube `]-ε₁, ε₁[^d` is in the ball of radius `r` when `√d ε₁ ≤ r`, not when `ε₁ ≤ r`: use `exists_spaceCube_norm_lt` to have the segments from `(s, x)` to `0` timelike.
- An inextendibility defined by « no extension has … » is true for no reason when the hypotheses on `N` inside the notion of extension fail. State them beside the conclusion (`IsPastCkInextendible`, `sbierski_theorem_4_9`).
