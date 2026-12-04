---
id: 0664
title: A continuous surjection onto a Hausdorff space is a quotient map as soon as its restrictio
kind: pattern
created: 2026-12-04
---
Found by T-bbs-s6-line-cylinder-chart. A continuous surjection onto a Hausdorff space is a quotient map as soon as its restriction to a compact subset is already onto: use IsClosedMap.restrictPreimage, then IsClosedMap.isQuotientMap, then IsQuotientMap.of_comp. Topology.IsQuotientMap.homeomorph expects the map bundled as a ContinuousMap; pass (f := ⟨g, hg⟩).
