---
id: 1147
title: An arc IsoFutArcIn ε U with U ⊆ e.source can be read in the chart e, whatever chart it was given with: TachyonPassage.read_in_chart
kind: pattern
created: 2026-12-23
---
Found by T-bbs-tachyon-passage. GX/BBS/HSTachyonPassage.lean. IsoFutArcIn carries its own chart. For ε = ±1, e ∈ A.atlas and U ⊆ e.source, an arc A.IsoFutArcIn ε U y w gives e y ∈ dS², e w ∈ isoLeaf ε (e y) and DSLe (e y) (e w). Proof: rel_of_local_Icc and the chart changes along the arc. In the other direction, isoFutArcIn_isoCurve makes an arc from a piece of isoCurve inside e.target.
