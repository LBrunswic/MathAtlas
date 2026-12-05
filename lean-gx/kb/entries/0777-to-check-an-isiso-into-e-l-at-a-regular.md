---
id: 0777
title: To check an IsIso into e(𝔢(L)) at a regular point, compose with regChart about the point's
kind: pattern
created: 2026-12-04
---
Found by T-bbs-s7-fuchsian-particle. To check an IsIso into e(𝔢(L)) at a regular point, compose with regChart about the point's direction, use isIso_regChart's second clause against chartAt (kModel (-1) 2) of the image (in the maximal atlas, hence in gxPullbackAtlas adsCover by maximalAtlas_adsCover), and compute adsCover ∘ regChart explicitly: regChart z is adsStaticHomeo.symm (t, sphHemiConeTwoPiIso (sectorMap …)) by rfl.
