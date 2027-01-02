---
id: 1507
title: A curve through an interaction of any M: pass to e(Σ) with GX.mem_futInSurf_iff
kind: pattern
created: 2027-01-02
---
Found by T-bbs-interaction-futures. GX/BBS/InteractionFutures.lean, every κ. IsCurveVSurf is the curve of record whose clause at an interaction is read in the suspension of a singular HS-surface; IsIso.isCurveVSurf carries it, and in e(Σ), Σ compact, it is the own curve (isCurveVSurf_iff_isOwnCurve), for which the futures are known (ownChronFuture_vertex). Off the vertex the clauses are already the same, so the singular rays need nothing. Two local models at x read the same clause at x: LiftedSingularHSStructure.ClauseIn.transfer. An interaction is at the vertex of every model: IsInteraction.map_mem_O.
