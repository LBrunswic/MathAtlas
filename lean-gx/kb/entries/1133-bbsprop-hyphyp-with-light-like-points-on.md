---
id: 1133
title: bbsprop:hyphyp with light-like points on C, for IsPositiveGlue and a T with BTZ-like points only: HyphypNoTachyon.disc_or_concl; for the surface, hyphypHolds_of_isPositiveGlue and thierry_of_circles
kind: pattern
created: 2026-12-23
---
Found by T-bbs-hyphyp-no-tachyon. GX/BBS/HSHyphypNoTachyon.lean. One pair, T adjacent to H along C: M compact, no photon of degree ≥ 4, no closed causal curve in T, the points of T ∩ A.sing BTZ-like, AnglesLe A H, IsPositiveGlueAt at the singular points of C; then H is an open disc, frontier H = C and hypCompletion A H = H, or HyphypConcl A T C. A C without singular point is the case where the sign condition is empty: fun z hz h => absurd h (hns z hz). On the surface use NoTachyonHyps A; if the sign is known only on the circles, the forms _of_sign, with the cone angles ≤ 2π as a separate hypothesis. The conclusion of bbsthm:thierry asks moreover for M connected and the circles, or the cited input. Not covered: a T with a singular point that is not BTZ-like, first a space-like one of degree 2; the sign IsPositive (OQ-179, answered since, DEC-388).
