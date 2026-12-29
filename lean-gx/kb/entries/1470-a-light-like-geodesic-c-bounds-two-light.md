---
id: 1470
title: A light-like geodesic c bounds two light-like half-planes, space-like to c; the cut along either: GX.PhotonCut.light_halfPlanes, cut_every
kind: pattern
created: 2026-12-29
---
Found by T-bbs-ads-photon-cut. GX/BBS/AdSPhotonCut.lean. The light-like plane through c is the common frontier of I⁺(c) and I⁻(c); at c̃ = adsPhotonGeod it is t = y₁, |θ| < π/2 (lightHeight = 0), and off c each of its points is space-like to all of c: kPolar = √(1 + y₂²) > 1 (lightPlane_spacelike). So no light-like half-plane bounded by c is in J⁺(c); for a space-like c one half of each light-like plane is (GX.CutGlueAdS.nullPlane_causal). U_s sends one half to its causal future and the other to its causal past (push_iff): state a criterion on the half, not on the sign of s. Intrinsic form: IsLightHalfPlane c H, brought to c̃ by isLightHalfPlane_iff; cut_every is the pattern for carrying a glued space to every c by existence. The positive sense at c̃ crosses the half y₂ > 0 from past to future and the half y₂ < 0 from future to past. So prove the map across once, in the positive sense (exists_cross: [w] before, [U_{ε s} w] after); the printed rule, [w] on the past side and [γ w] on the future side, is this map for ε = 1 and this map after γ for ε = −1 (exists_rule). The lifted holonomy is that of U_{−ε s}, and the sign is that of ε s.
