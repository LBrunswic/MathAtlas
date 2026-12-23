---
id: 0388
title: "CGHD data give CorrespondingCompact exactly when the corresponding set is closed; not in general"
kind: fact
created: 2026-12-23
---
`Causal.CBG.CorrespondingCompact`, `Causal.Flat.CBGCorrespondingCompact`. For `h : CGHDData 𝔊 s t U ψ S`,
`Gluing.CorrespondingCompact (Subtype.val : U → M) (ψ ∘ Subtype.val)` holds iff `C = correspondingSet U ψ` is closed in `M`
(`CGHDData.correspondingCompact_iff`). It is not a theorem: over `flatGeometry d`, `d ≥ 1`, take `M = 𝐌`,
`N = 𝐌 ∖ J⁺((1, 0))`, `U = {t < 1}`, `ψ = id`. The points `(1, v)`, `v → 0`, converge in `∂U` and leave every compact set of `N`
(`not_correspondingCompact_offCone`).

- At a point of `C` it always holds (germ extension, and `N` weakly locally compact); it fails exactly at the points of
  `closure C ∖ C`.
- Data without corresponding boundary points have it vacuously, and every `CGHDData` extends to such data.
- To build CGHD data: causally convex open sets `S ⊆ U ⊆ W` of one globally hyperbolic `M`, `W` connected
  (`cghdData_restrict`). `S` is a Cauchy surface of each by `Causality.IsCauchySurfaceOn.of_causallyConvexIn`
  (`Causal.CauchySliceCausal`), which needs no time function.
- From `CBG.Corresponds` to `Gluing.IsCorrespondingBoundaryPair`: `IsCorrPair.isCorrespondingBoundaryPair_iff` (add `p ∈ ∂U`).
