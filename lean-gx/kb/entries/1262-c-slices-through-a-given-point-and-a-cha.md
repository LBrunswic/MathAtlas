---
id: 1262
title: C^∞ slices through a given point, and a change in a compact ball keeps a Cauchy surface: SmoothSlices
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s7-smooth-slices. GX/Lorentz/SmoothSlices.lean. exists_smoothing moves every point of S to its future, so its surface misses p. To keep p: put the graph of f + ε over a compact ball among what stays in the future side; the smoothed surface is there the graph of F, f < F < f + ε; replace F by flatS, equal to the constant f(a), not F(a), near the centre and to F near the edge (exists_params with room ε, exists_flat_of_graph). The new surface crosses the smoothed one or not: isCauchySurface_of_change needs no closeness and no one-sidedness, only sides that fill M and are included in the old ones off a compact ball of a static chart. To raise a clause C¹ to C^∞: hasSmoothSlope_of_hasSlopeLT, one C^∞ formula in one sector is enough. For push-offs: IsPushBox.bump_eq gives the formula for |r| ≤ δ₀ only, so take the amplitudes min(δ k, (b k).δ₀) (exists_isPushOffSeq_smooth).
