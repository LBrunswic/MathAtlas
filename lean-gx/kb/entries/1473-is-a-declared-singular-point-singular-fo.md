---
id: 1473
title: Is a declared singular point singular for the maximal atlas? IsRemovable, not IsRegularInFact; on a line read the link
kind: pattern
created: 2027-01-02
---
Found by T-gx-singular-compare. GX/BBS/SingularCompare.lean, every κ. IsRemovable: a chart at the point is compatible. IsRegularInFact: a map that reads in G_κ off the marks, perhaps not injective; it is weaker. At a point with a link L: IsSingLinePointVia.isRemovable_iff, removable iff L is the link of a regular point (time-like: the angle is 2π, mem_sing_iff_coneAngle); isRegularInFact_iff, iff the holonomy is 1. On the line of angle 4π every point is regular in fact and singular. To prove a point singular, ¬ IsRegularInFact is enough (subset_sing); to prove it regular, IsRegularInFact is not.
