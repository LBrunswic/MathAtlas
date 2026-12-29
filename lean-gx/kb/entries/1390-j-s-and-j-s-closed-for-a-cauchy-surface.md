---
id: 1390
title: J⁺(S) and J⁻(S) closed for a Cauchy surface S of a spacetime with interactions, with no static chart at the interaction; « not before S » as the open substitute of U ∪ I⁺(S)
kind: pattern
created: 2026-12-29
---
Found by T-bbs-s6-clause-cauchy. GX/BBS/InteractionExtension.lean, isClosed_reached (hypotheses HasClause, free by GX.InteractionClauseCauchy.hasClause_of_near; isolated interactions between particles, Hausdorff, second countable 3-manifold). A causal curve that misses S stays on one side of it (before_iff_of_le), near a point of a particle all points are before a common one, and at an interaction a small ball without its centre is connected (isPreconnected_punctured, side_near). leCausality A is the Causality to use: it has the causal relation of A and no chronology, and with HasClause a Cauchy surface IsCauchySurfaceV is one of it (isCauchySurface_leCausality). There is no I⁺ with interactions: the complement of reached false A S is the open future set to take, and isCauchySurfaceV_part gives S as a Cauchy surface of an open future, or past, set that contains it. A Cauchy surface of M is one of a causally convex open part, for every Causality: isCauchySurfaceOn_of_convex; lean-causal has it too, IsCauchySurfaceOn.of_causallyConvexIn (Causal/CauchySliceCausal.lean, since the pin 337f2ca4).
