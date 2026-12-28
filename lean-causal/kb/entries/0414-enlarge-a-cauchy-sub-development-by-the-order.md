---
id: 0414
title: "Enlarge a Cauchy sub-development by a condition on `J⁻(x)`, not by `I⁻(q) ∩ I⁺(S)`: BTZ points are allowed"
kind: pattern
created: 2026-12-28
---
`Causal.CauchySliceOrder` (layer 1), `Causal.CBG.SliceOrder`, `Causal.CBG.LocalModelSlice`, `Causal.Remarks.SingularSlice`; T-abs-cauchy-slice-order.

**The open set.** `S ⊆ U` a Cauchy surface of `M` and of `U`, `O` a neighbourhood of `p`. Add to `U` the set `W` of the `x ∈ J⁺(S) ∖ S` with `J⁻(x) ∩ J⁺(S) ⊆ U ∪ O` (`sliceBelow`). `W` is open when `≤` and `J⁻(S)` are closed and
the slabs `J⁻(x) ∩ J⁺(S)` compact; `U ∪ W` is causally convex, so it is globally hyperbolic and keeps `S` (`IsCauchySurfaceOn.of_causallyConvexIn`). No `I^±`, no push-up.

**A spacelike boundary point is in it.** A causal curve from `S` to a point `y ≤ p` off `U` leaves `U` at some `z ∈ ∂U`, `z ≤ y ≤ p`; so `z = p`, and `y = p` (`Jminus_inter_Jplus_subset_of_frontier`). No density of `K⁻(p)`. The condition
`J⁻(p) ∩ J⁺(S) ⊆ U ∪ O` is exact (`exists_cauchy_slice_future_iff`).

**In CBG.** A4 is free: in every `Geometry` (`Geometry.slice_future`, `germGeometry`), in every local model (`LocalModel.sliceFuture`), and in a `PreGeometry` with four A2 facts (`PreGeometry.slice_future_of_facts`). A model fills
`restart_future` from one germ `φ` near `p` equal to `ψ` on `O ∩ U` above `S` only (`PreGeometry.exists_restart_future_of_germ`): take `O` off the closed `J⁻(S)`.

**Rule.** Where singular points may lie on the boundary, define an enlargement by a condition on `J⁻(x)`. The one with `I⁻(q) ∩ I⁺(S)` (`Causal.CauchySliceCausal`) misses a point with `I⁻(p) = ∅`.
