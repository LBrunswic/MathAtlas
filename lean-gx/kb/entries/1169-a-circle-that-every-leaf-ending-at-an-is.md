---
id: 1169
title: A circle that every leaf ending at an isolated end crosses once, close to the end, and the continuity of the crossing point: RegionShapesTachyon.exists_trap, Trap.eventually_cross
kind: pattern
created: 2026-12-23
---
Found by T-bbs-ds-shapes-tachyon. GX/BBS/HSRegionShapesTachyon.lean, M Hausdorff. At a BTZ-like or extreme point z of sign +, in every neighbourhood of z, Trap A ε z D K: D open, D ∪ {z} a neighbourhood of z, K a circle, closure D ⊆ D ∪ K ∪ {z}, D ∪ K of regular de Sitter points, and a future half-leaf from D ∪ K is in D, its origin excepted. For the sign − the trap is for the antipodal structure and −ε. K is a level of the gauge g = B(ŷ, p); one formula serves the two types: g² = Q(p) + sin² t · (B(p,w)² − Q(p)Q(w)) / Q(cos t p + sin t w), so g increases with t as soon as g > √Q(p) (gauge_lt). The gauge is never continued through a tachyon, S₂ being finite. Continuity of the crossing point k without chart or transversality: take v, w on the leaf of k, near k, v outside closure D and w in D (exists_before_after); the leaves of nearby points pass near v and near w (Comp.eventually); their segment between the two is near k by ExtLeafProduct.Ordered.noReturn and meets K since it is connected (Ordered.seg_closed).
