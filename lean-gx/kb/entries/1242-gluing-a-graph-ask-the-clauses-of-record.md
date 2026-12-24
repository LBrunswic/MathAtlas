---
id: 1242
title: Gluing a graph: ask the clauses of record over the closure of the changed set, not over the set
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s7-graph-replace. GX/Lorentz/GraphReplace.lean, exists_corner_replacement: a corner along the edge of {g ≠ f} is invisible where g ≠ f. IsReplacement.moved is the closure. On a strict graph only the C¹ clause at the regular points is left (clausesAt_of_strict); a slope < 1 gives all the clauses (clausesAt_of_hasSlopeLT).
