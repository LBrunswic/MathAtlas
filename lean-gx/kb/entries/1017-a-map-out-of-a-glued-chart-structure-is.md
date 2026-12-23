---
id: 1017
title: A map out of a glued chart structure is an IsIso by isIso_of_eventually_eq
kind: pattern
created: 2026-12-23
---
Found by T-bbs-ads-btz-regular-part. SingularChartStructure.isIso_of_eventually_eq reduces to a local isomorphism near each point, and IsIsoEmbedding.exists_isIso_eventually_eq supplies it from one on each piece through ι₁ and ι₂. The library already had GX.SingularChartStructure.isIso_of_locally_eqOn (GX.BBS.CommonSubExtension), for κ-structures only, which asks for agreement on the whole source of the local isomorphism.
