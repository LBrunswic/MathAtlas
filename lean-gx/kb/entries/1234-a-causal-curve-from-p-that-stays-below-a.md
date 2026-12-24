---
id: 1234
title: A causal curve from p that stays below a push-off of a slice does not leave the chart: CylindricalCaps.mem_chart_of_le
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s7-cylindrical-caps. GX/Lorentz/CylindricalCaps.lean. p on S, z after p in the whole of M and on or below S₊: then z is in the chart, between the two graphs, and related to p inside the chart. It needs the sides of S and S₊ (SlicePushOff.IsSided), their graphs f and f + ε near p, and ε < d(a, y) − |f y − f a| on the wall d(a, y) = r (IsTubeSize; exists_isTubeSize gives small ones, by strictness and compactness). Neither strong causality nor a bound < 1 on the slope of f.
