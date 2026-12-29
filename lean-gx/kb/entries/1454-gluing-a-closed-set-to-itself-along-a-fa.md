---
id: 1454
title: Gluing a closed set to itself along a face: GX.AdSPhotonSpace.IsLeafGlue, IsSlopeGlue, coverStructure
kind: pattern
created: 2026-12-29
---
Found by T-bbs-ads-photon-glue. GX/BBS/AdSPhotonSpace.lean. (1) IsLeafGlue F P σ: F closed, P and σP in F, σP ∩ P = ∅, σ the identity on closure P ∖ P. It gives the classes, the class map closed and proper, Hausdorff, locally compact, and that a closed embedded line off the faces stays one. Nothing is asked near the axis but that σ fixes it: do not look for a limit of the slope there. It holds for the closure of D and for the closure of W. (2) IsSlopeGlue: the face is a level of f with f ∘ σ = f + s on an open set E. The second piece of the gluing is the whole of E (inE), and no strip width δ is needed; it asks that D ∩ E be outside the two faces, so it is for D and not for W. The space-like data satisfy it (isSlopeGlue_tachyon). (3) coverStructure: the structure of a space covered by two open embeddings; isIso_refl_of_cover: it is the only one, up to the identity. (4) For any light-like geodesic the slope is AdSPhotonSpace.slope c Q, with mem_leaf_iff and mem_wedge_iff: no transport from the geodesic of record. It is Classical.epsilon, so it has no known value off E.
