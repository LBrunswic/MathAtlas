---
id: 1401
title: To put an interaction at a point p of a globally hyperbolic M₁, keep all of M₁ ∖ J⁻(p) and not only I⁺(S₋): GX.InteractionMaximalInstance.exists_two_extensions_before
kind: pattern
created: 2026-12-29
---
Found by T-bbs-s6-max-instance. GX/BBS/InteractionMaximalInstance.lean. The common part is then a future set that contains every level of time off J⁻(p), so the result has a Cauchy surface before the interaction and one after it, compact if M₁ has a compact one, and every hypothesis of GX.InteractionClauseCauchy.exists_unique_maximal_of_cauchy (hypotheses). GX.CollisionGlue.exists_collision accepts any open M′ in which the past cone of the tube is closed. What is lost is the part of J⁻(p) below the tube; the maximal extension with no new interaction has again a past there. exists_two_maximal_no_common: two extensions of (N₀, S), each maximal for its own interactions, that no Hausdorff spacetime contains together. This does not say that they are maximal when other interactions are allowed; two extensions that are: GX.InteractionExists.exists_two_maximal_extensions.
