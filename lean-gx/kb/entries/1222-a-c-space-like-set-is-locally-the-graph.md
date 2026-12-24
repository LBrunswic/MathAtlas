---
id: 1222
title: A C¹ space-like set is locally the graph of a C¹ function of slope < 1, and conversely: SlicePush.exists_graph_of_isSpacelikeC1, isSpacelikeC1_graph
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s7-slice-push. GX/Lorentz/SlicePush.lean, in ũAdS₃, over the gnomonic coordinate y: SlopeLT y ℓ is |ℓ| < 1 for the static metric; it is open in (y, ℓ) (isOpen_slopeLT) and gives |u(y) − u(y′)| < d(y, y′) near the point (eventually_abs_sub_lt). In a particle structure the same is read in a static chart through its sector charts (IsStaticChart, IsSector, over whole vertical columns): exists_sector_graph and isSpacelikeC1_of_sector_graph. exists_isStaticChart_singular and exists_isStaticChart_regular give the charts.
