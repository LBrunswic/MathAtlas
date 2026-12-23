---
id: 1180
title: Connectedness of a region that contains pieces of null surfaces: add to each open piece its adherent points (IsPreconnected.subset_closure), then IsPreconnected.union
kind: pattern
created: 2026-12-23
---
Found by T-bbs-ads-photon-data. GX/BBS/AdSPhotonData.lean, GX.isConnected_adsLineRest_photon. The region is I⁻(c̃) ∪ I⁺(c̃₊) ∪ {a < a₁} ∪ {a > a₂} plus the points y₂ ≠ 0 of two null surfaces. Each open piece is connected (GX.isPreconnected_graph_sides for the sides of a graph, GX.isPreconnected_adsPhotonSlope for the parts of E). Add to it the points of the null surfaces adherent to it, by a vertical path (GX.mem_closure_vertical, GX.mem_closure_side); the four enlarged pieces then have common points in a chain, and no explicit path is needed. GX.components_of_union turns « open, connected, disjoint » into « the components of the union are W and D ».
