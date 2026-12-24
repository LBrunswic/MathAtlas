---
id: 1292
title: To show that a glued quotient is an open subset of a known space, parametrize both by one compact strip
kind: pattern
created: 2026-12-23
---
Found by T-bbs-cuttachyon2-disk. GX.LinkStrip (GX/BBS/CutTachyonDisk.lean): the cut disc and 𝔢(L) are both read on one period of the covering of L times [0, π]. A property that holds near every parameter over a point holds near the point (IsClosedMap.eventually_nhds_fiber), so neither an inverse of the covering nor an angle function is needed. The charts of the glued surface are those that read, on each side of the cut separately, as an element of SO₀(1,2), with no condition along the seam: two readings agree there because an element that fixes two points of a light-like line of dS² is 1 (GX.CutGlue.eq_one_of_fix_two).
