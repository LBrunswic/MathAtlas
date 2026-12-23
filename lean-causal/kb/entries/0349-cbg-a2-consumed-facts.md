---
id: 0349
title: "CBG's A2 fields are the consumed facts; removing a structure field breaks obtain patterns"
kind: fact
created: 2026-12-23
---
Since T-abs-hoist-cbg-geometry (DEC-311) `Causal.CBG.Geometry` asks eight facts, not
`SingularFlatAxioms`: `causallyArcConnected`, `tarentin`, `pushUp`, and five at the singular set named
in `Causal.CBG.SingularPast`. A model gets all eight from the bundle as in
`Geometry.ofLocalModelOfGermSlice`. Level B is its own model-layer module, `Causal.CBG.LocalModel`.

- The monotony of `K⁻` needs no `Iplus_of_lt`: with `K⁻` dense at singular points, a point of `K⁻(q)`
  has `J⁺` a neighbourhood of `q`, which meets `I⁻(p)` (`KPastDenseOn.Kminus_subset_of_le`).
- Removing a structure field also breaks anonymous-constructor patterns (`obtain ⟨…⟩ := 𝔐` in
  `Flat/CBGGerm`), which a grep for the projection does not find.
