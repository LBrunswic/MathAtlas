---
id: 1284
title: To round a corner of a C¹ curve in a normed space without extending the two arcs
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s6-timelike-corners. A on [−η, 0], B on [0, η], A(0) = B(0) = e₀, ψ = GX.SmoothGraph.smoothPos ε t the C^∞ positive part: take e(t) = A(t − ψ) + B(ψ) − e₀. It is A before −ε and B after ε, and e′ = (1 − ψ′)A′ + ψ′B′, so the velocity stays near the segment between the two velocities at the corner: any open convex condition on it is kept. GX.TimelikeCorners.exists_rounding; in a manifold, exists_corner.
