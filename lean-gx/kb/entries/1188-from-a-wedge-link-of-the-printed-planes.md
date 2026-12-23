---
id: 1188
title: From a wedge link of the printed planes to the wedge turning k times: IsPhotonLineLink.exists_wedge, then exists_isWedgeLinkTurns
kind: pattern
created: 2026-12-23
---
Found by T-bbs-photon-turns. For the wedge between two distinct time-like planes through a light-like geodesic of ũAdS₃, GX.adsPhoton_lines_signs gives a link C with GX.GammaLinkCircle.IsPhotonLineLink, and its exists_wedge gives θ, a < b, h with C.IsWedgeLink θ a b h and no direction of [a, b] fixed by h (GX/BBS/AdSPhotonLine.lean). From IsWedgeLink, h • linkCover b = linkCover a (linkCover_add_two_mul), so GX.exists_isWedgeLinkTurns and GX.photon_wedge_turns apply to this arc for every k ≥ 1. The step is compiled in lean-gx/campaign/T-bbs-photon-turns/AUDIT-1.json (probe_planes) and is not in the library. In the same place, probe_arc: in a k-turn wedge link, D maps some [s, s + 1] onto [b, a + 2k], and E maps [s, s + 1[ bijectively onto L with E s = E (s + 1), so L is the kept arc with its two ends glued.
