---
id: 1339
title: To show that a singular point has the link of GX.CutDatum, build the isomorphism with CutDatum.Glued
kind: pattern
created: 2026-12-28
---
Found by T-bbs-lclosed-tachyon-cycle. Map a neighbourhood in the cover to the glued disc and give the inverse by Quotient.lift, then show that the charts of the surface pull back into CutDatum.hsAtlas: its definition asks for one element on each side, so no compatibility along the seam is to be proved (CutDatum.hsAtlas_eventually does it). GX.LclosedCycle.exists_isIso; the link, the degree and the two signs then come from CutDatum.apex_link and CutDatum.positive_iff through ConeRecut.isApexLink_iff_of_isIso.
