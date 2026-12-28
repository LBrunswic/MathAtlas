---
id: 1371
title: Three disjoint arcs of the disc from one point: the cyclic order of their ends, and the turn of a path without subtypes
kind: pattern
created: 2026-12-28
---
Found by T-bbs-planar-three-arcs. GX/Topology/ThreeArcs.lean, on mathlib only. GX.ThreeArcs.IsCCW a b c, two of det(a, b), det(b, c), det(c, a) positive, is the cyclic order of three directions of ℂ: no normalisation, kept by maps of positive determinant (isCCW_map_iff), equal to sbtw of the arguments in Real.Angle (isCCW_iff_sbtw). To points of ℝP¹ with GX.cyclicDet go through circlePt, the values of GX.cay on the boundary (cyclicDet_pos_iff). For a map known on a part of the disc only use isCCW_iff_of_radii: its hypotheses are on a set that contains the radii. Technique: lift with Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts on ℝ or ℝ × ℝ after composing with max 0 (min 1 t), so there is no subtype; in a half-plane the turn is a difference of two Complex.arg (turn_eq); a continuous function with values in 2πℤ is constant (const_of_int). An arc with right derivative d at 0: Function.update (slope c 0) 0 d is continuous on [0, 1], by hasDerivWithinAt_iff_tendsto_slope and continuousWithinAt_update_same.
