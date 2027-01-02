---
id: 1459
title: To prove that a declared singular point is singular in fact: a link of holonomy ≠ 1, GX.SingularChartStructure.IsSingLinePointVia.no_regular_extension
kind: pattern
created: 2026-12-29
---
Found by T-bbs-ads-photon-space. GX/BBS/AdSPhotonSingular.lean, for every κ and every singular κ-structure A. IsRegularInFact A x: near x there is a map to X_κ, not asked to be continuous, that reads as an element of G_κ in the charts of A off its singular set; a chart at x compatible with A gives one. If x has a link with Δ.hol ≠ 1, there is none: on ℝ × ]0, π[ × ]0, δ[ the map would be one g followed by the development, and one turn gives g · hol = g. Use: a singular set put in a definition becomes a theorem. AdSPhotonSpace.IsSlopeGlue.spaceStructure_unique: if no point of the fixed set is regular in fact, every structure for which the two pieces of the gluing embed has the fixed set as singular set. For a glued line the hypothesis is IsGlueLine.hol_ne_one. Holonomy 1: the point is regular in fact (IsSingLinePointVia.isRegularInFact_iff), and it is still singular for the maximal atlas unless the link is that of a regular point (isRemovable_iff, both in GX/BBS/SingularCompare.lean; example: the angle 4π).
