---
id: 1146
title: The side of an ε-leaf is the sign of B(e q, isoField ε (e y)): 1 in the past, −1 in the future along the (−ε)-arcs; eventually_side_iff translates it into arcs
kind: pattern
created: 2026-12-23
---
Found by T-bbs-tachyon-passage. GX/BBS/HSTachyonPassage.lean. For ε = ±1, y a regular de Sitter point, e a chart at y and U a neighbourhood of y inside e.source: for q near y, TachyonPassage.side ε e y q is 1 iff PastSide A ε U y q (a future (−ε)-arc inside U goes from q to a point w ≠ q joined to y by an ε-arc inside U), −1 iff FutureSide A ε U y q, 0 iff an ε-arc inside U joins y and q. From arcs to sign no nearness is needed (side_of_arcs). Near y the sign is kept when the two points move along their ε-leaves by the same parameter (eventually_sign_arc), and does not depend on the chart (exists_chart_change); on the (−ε)-line through σ ∈ dS² it is minus the sign of the parameter of isoCurve (−ε) σ (sign_cross). For the foliation −ε the sides are along the arcs of − −ε: rewrite with neg_neg.
