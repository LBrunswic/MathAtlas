---
id: 1369
title: Two flat particles of cone angle π: take the quotient of ℝ^{1,2} by two half-turns, do not glue
kind: pattern
created: 2026-12-28
---
Found by T-bbs-flat-half-cone. GX/BBS/FlatHalfCone.lean, GX/BBS/GottPair.lean. The flat particle of cone angle π is ℝ^{1,2} modulo the half-turn about a time-like line: GX.FlatHalfCone.fold is continuous, open, two to one, and a local isometry off the axis. The group of the two half-turns about the lines {x = y = 0} and {y = a, x = t tanh η} moves y by multiples of 2a, so it acts properly discontinuously on all of ℝ^{1,2}, whatever η is; the quotient has two singular lines and, for η ≠ 0, a closed time-like curve (GX.GottPair.gott_pair). To identify a quotient with a local model near a fixed line, take two continuous open maps out of the cover with the same fibres on an open set: GX.GottPair.exists_descend. This is for the angle π only: for another angle the group of the two rotations is not of this kind.
