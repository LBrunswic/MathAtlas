---
id: 1243
title: To compose replacements of graphs upwards, finitely or infinitely many: GraphReplace.IsRaising, isPushChain, isPushRoom
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s7-graph-replace. GX/Lorentz/GraphReplace.lean. Each replacement is a push step of amplitude 1 (isPushStep; isPushStep_dual downwards, for C.dual, the step only). Order of the choices: charts, balls, N, [a, b]; then the exhaustion function; then the bound of exists_room on the whole of |g − f|; then g. Two traps when the surfaces are rough: SlicePushOffSeq.isSpacelikeSurface_of_local asks every intermediate surface to be space-like, so compare the clauses at one point with clausesAt_congr; and SlicePush.IsGraphAt gives a ball that depends on the surface, while isPushRoom asks for one fixed beforehand.
