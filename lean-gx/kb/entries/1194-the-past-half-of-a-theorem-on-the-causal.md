---
id: 1194
title: The past half of a theorem on the causal curves of e(Σ): reverse the read curve, not the own curve
kind: pattern
created: 2026-12-23
---
Found by T-bbs-vertex-own-futures. GX/BBS/VertexOwnFutures.lean. GX.IsKInvariant asks that the first point be in the model, so fun x y => KLe κ y x is not formally invariant, and an own curve cannot be reversed as it is. GX.LiftedSingularHSStructure.IsReadCurve.rev reverses after the readings are extracted (IsOwnCurve.isReadCurve), and isTrap_past gives the cone. A closed curve needs both directions when it meets the vertex (IsReadCurve.eq_of_closed).
