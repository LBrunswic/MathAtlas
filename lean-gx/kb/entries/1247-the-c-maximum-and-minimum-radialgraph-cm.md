---
id: 1247
title: The C¹ maximum and minimum: RadialGraph.cmax, cmin; a flat-topped cap is h − c · softPos η (σ − R)
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s7-radial-graph. GX/Lorentz/RadialGraph.lean. Explicit, through max(0, x)². cmax = max where the arguments differ by η or more; max ≤ cmax ≤ max + η, min − η ≤ cmin ≤ min. They keep strictness (abs_cmax_sub_lt) and HasSlopeLT (HasSlopeLT.cmax). With one function rough: slope where the other is larger by more than η (HasSlopeLT.cmax_of_lt), and cmax ≤ s + η where t ≤ s + η (cmax_le_add; cmax_mem would give 2η). softPos η is 0 before −η and the identity after η, with derivative softWeight η in [0, 1].
