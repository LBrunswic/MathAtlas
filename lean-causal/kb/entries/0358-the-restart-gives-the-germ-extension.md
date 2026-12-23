---
id: 0358
title: "CBG asks the restart; the germ extension A3 is a theorem, not usable to prove a model's restart"
kind: fact
created: 2026-12-23
---
`Causal.CBG.Geometry` asks `restart_future`, `restart_past` (Sbierski 1309.7591 Thm 3.6 at one corresponding boundary
point with (3.10)), not a germ at every corresponding point (A3) nor a slice (A4).

- A3 follows: `CGHDData.exists_extension_correspondingSet_eq_empty` (Zorn) extends `(U, ψ)` to a pair with no
  corresponding boundary point, so every corresponding `p ∈ ∂U` is inside (`CGHDData.exists_germ`).
- A model proves the restart, and may cite neither A3 nor what derives from it: that would be circular.
- For smooth metrics with no field equation A3 fails, hence so does the restart (argued, not in Lean).
- A model that has A3 and A4 builds a `GermGeometry`; the restart is then a default value.
