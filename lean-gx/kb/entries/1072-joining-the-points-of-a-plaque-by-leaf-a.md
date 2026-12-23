---
id: 1072
title: Joining the points of a plaque by leaf arcs needs only that arcs keep one coordinate and move the other: IsFlowBox.exists_local
kind: pattern
created: 2026-12-23
---
Found by T-bbs-apex-flow-box. If a chart H of the surface has its second coordinate constant and its first monotone along the future arcs inside its source, then near a regular point y the leaf arc of y fills the plaque of y: the first coordinate along the arc is continuous and injective, so the intermediate value theorem gives every nearby value, and H is injective. With rel_of_local_Icc (GX/BBS/HSIsotropicOrient.lean) the plaque is then a chain of arcs. No reading of the labels in the charts and no case analysis at the seam is needed.
