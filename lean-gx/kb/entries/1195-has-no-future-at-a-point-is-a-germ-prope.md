---
id: 1195
title: « Has no future » at a point is a germ property, and the same as I⁺(x) = ∅: SingularChartStructure.HasNoFuture, hasNoFuture_iff_chronFuture; on a singular line read it on the type, HasLineType.hasNoFuture_iff
kind: pattern
created: 2026-12-23
---
Found by T-bbs-classising-printed. GX/BBS/ClassisingPrinted.lean. FutIn and PastIn grow with U (futIn_mono), and a sub-arc of a curve is a curve (IsCurve.comp_affine), so emptiness in one neighbourhood, in all smaller ones and in M are the same; at a point that is not an interaction it is also the same for IsCurveV. A non-connected local future stays non-connected in every smaller neighbourhood (IsSingLinePointVia.exists_nhds_notPreconnected, by the projection to 𝔢(L) along the rays). Connectedness does not pass to smaller neighbourhoods: state it, and the number of components, in the U_ε of a local model (chron_count_ball).
