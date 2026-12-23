---
id: 1200
title: A Lorentzian length for continuous causal curves of e(Σ), κ = −1: IsChord, IsPolygon, ownLength (CTCOwn)
kind: pattern
created: 2026-12-23
---
Found by T-bbs-ctc-own. GX/BBS/CTCOwn.lean (DEC-333). AdS₃ has closed time-like curves, so the length arccos ⟨q s, q t⟩ of a chord bounds the length of the arc only if the arc does not turn: IsChord asks that the whole arc be read in one reading and that its points be KLe-related, all pairs in a chart, or to the end which is on the singular line in a local model. ownLength is an infimum, with the value 0 when there is no inscribed polygon: state IsPolygon with ℓ < ε beside it. A broken light-like curve has length 0, so give the short curve with a property that a zigzag does not have (exists_near_vertex: the directions of a given curve). To bound a length by a sum over a partition that depends on the parameter, use Icc_subset_of_step on « for every ε there is c₀ »; no finite subcover is needed (exists_dil_polygon).
