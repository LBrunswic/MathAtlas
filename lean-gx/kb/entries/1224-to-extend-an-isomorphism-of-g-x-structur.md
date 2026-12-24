---
id: 1224
title: To extend an isomorphism of (G, X)-structures from a closed set to a neighbourhood: AnnulusCollar.exists_extension
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s7-annulus-collar. GX/BBS/AnnulusCollar.lean. K without singular point, K ⊆ closure (interior K), closed in an open set which is a paracompact Hausdorff space, the same for the image without the condition on the interior; φ : K ≃ₜ K′ one element of G in the charts near each point. Then φ is the restriction of an isomorphism of record between open neighbourhoods. The local extensions need only have the same germ at the points of K (exists_homeo_of_germs, no group there); connected overlaps, or discs that meet the interior, are not needed. The action must be IsAnalyticAction; for kGroup κ 2 on kModel κ 2 the instance is in GX/BBS/GerochRegular.lean.
