---
id: 1485
title: A chart of a quotient by SO₀(1,2): give the normal form by a formula in the invariants, not by the element of the group
kind: pattern
created: 2027-01-02
---
Found by T-gx-scatter-submersion. GX/BBS/ScatterQuotient.lean, GX.Scatter.nf. For p_i ≠ p_j in ℍ², the image of p in the slice (p_i at the base point, p_j on a half-line) has the coordinates −⟨p_i|p_k⟩, (⟨p_j|p_k⟩ + ⟨p_i|p_j⟩⟨p_i|p_k⟩)/s, det(p_i,p_j,p_k)/s, with s² = ⟨p_i|p_j⟩² − 1. So it is continuous and invariant at once (minkB_lorentz, vol3_lorentz), and no continuity of g(p) is needed. Hausdorff: t2Space_iff_of_isOpenQuotientMap, then sequences, norm_le_of_move and isClosed_lorSet.
