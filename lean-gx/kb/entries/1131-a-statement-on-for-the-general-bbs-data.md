---
id: 1131
title: A statement on ℬ for the general BBS data: take N : D.Normal and N.isIso_spaceHomeo_record, then the IsIso.*_homeo lemmas
kind: pattern
created: 2026-12-23
---
Found by T-bbs-ads-general-btz. N.isIso_spaceHomeo_record : (adsBTZSpaceStructure φ₁ N.ζ_pos).IsIso D.spaceStructure N.spaceHomeo. Rewrite the lines with N.spaceHomeo_image_pastLine and _futureLine, then use SingularChartStructure.IsIso.hasLineClass_homeo, isSingularLine_homeo, isInteraction_homeo, image_futures, image_precausality, isSingularKSpacetimeCentred_homeo (GX/BBS/AdSGeneralBTZ.lean). On E use N.classMap_domainHomeo, which reads D.classMap as adsBTZClass. The lemmas are for any homeomorphism which is an isomorphism, not only for ℬ.
