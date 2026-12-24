---
id: 1283
title: A family that glues by « h or h⁻¹ » hides a possible jump: decide the orientation of the wedge
kind: pattern
created: 2026-12-23
---
Found by T-bbs-oq179-bridges. In GX.bbsrem_cheminsing the gluing map of the member at x is γ_x or its inverse, according to which end of the arc comes first on the link. A continuity of x ↦ γ_x then says nothing of the gluing map. GX.wedge_of_arc (GX/BBS/PositiveBridges.lean) proves that the end p₁ always comes first, from the sign of vol3 on three null directions, read on lifts by GX.vol3_of_linkCover. Two more points of use. A statement on a geodesic of the quadric is a statement at each of its points, because one passes through every point (forall_isTimelikeGeod_iff, forall_isLightRay_iff). dirOf p has a junk value on the line of p: ask for membership in GX.adsHalfPlane, which contains tpMk p y.2 ≠ 0, and not for dirOf p y.2 = σ alone.
