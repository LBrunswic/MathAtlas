---
id: 1090
title: Continue a function that is locally B(σ̂, v) along the leaves: RegionShapes.exists_gauge, with uniqueness gauge_congr
kind: pattern
created: 2026-12-23
---
Found by T-bbs-ds-region-shapes. GX/BBS/HSRegionShapes.lean. GaugeAt A f y: near y, in a chart e, f = B(dsHat (e ·), v) for some vector v. Two functions that are such at every point of a connected set and agree near one of its points agree near all (gauge_congr), because two vectors whose gauges agree near one point of dS² are equal (eq_of_eventually). To continue the gauge of a sink z to all the leaves that end at z, take the largest open set stable under the future leaves that carries a continuation (Cont, exists_max_cont) and extend it by one arc (Cont.extend); no flow box is needed. « Positive and decreasing to the future » goes back along the arcs (Down.back).
