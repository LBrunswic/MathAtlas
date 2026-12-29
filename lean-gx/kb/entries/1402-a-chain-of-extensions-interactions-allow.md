---
id: 1402
title: A chain of extensions, interactions allowed, is covered by countably many of them, and every (M, S) has a maximal extension when new interactions are allowed: GX.InteractionExists.IsSystem.exists_countable, exists_maximal_extension
kind: pattern
created: 2026-12-29
---
Found by T-bbs-s6-max-exists. GX/BBS/InteractionExists.lean. No Causality, no class parameter and no second countability assumed for the union. (1) The regular part of the union is Lindelöf, by the developing map, because S meets every component (isLindelof_reg). (2) So countably many members contain every regular point. If they are not cofinal, one member Y contains them all, and by causal convexity a new point that is not an interaction would be between S and a regular point, so in Y (IsCauchyExtension.isInteraction_of_reg). (3) What is left is made of isolated points of a 3-manifold, countably many (countable_isolated: compact exhaustion and components). S is a Cauchy surface of the union because a causal curve on a segment is in one member. Two embeddings that agree on M are equal, interactions or not: IsCauchyExtension.embedding_unique, from exists_connected_reg, the regular part being connected near an interaction too. To compare spacetimes of two universes: exists_lift_universe.
