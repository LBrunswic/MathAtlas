---
id: 1468
title: An isomorphism of singular structures from an open set, given by a formula: GX.CutGlueAdS.exists_isIso_of_local, no subtype needed
kind: pattern
created: 2026-12-29
---
Found by T-bbs-ads-tachyon-cut. GX/BBS/AdSCutGlue.lean § 1. To embed an open part U of a space M in N, define a total function f : M → N, prove InjOn f U and, near every point of U, that f is eventually equal to an open partial homeomorphism that is IsIso. exists_isIso_of_local returns F : OpenPartialHomeomorph M N with F.source = U, (F : M → N) = f and IsIso. Good for maps defined by cases, such as « w on one side, γ w on the other » (IsCutLine.exists_rule). Passage to and from embeddings of restrictOpens U: isIsoEmbedding_of_isIso, exists_isIso_of_isIsoEmbedding.
