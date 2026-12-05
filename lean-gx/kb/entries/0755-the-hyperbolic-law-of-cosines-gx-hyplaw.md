---
id: 0755
title: The hyperbolic law of cosines GX.hypLaw r s a = arcosh(cosh r cosh s − sinh r sinh s cos a
kind: pattern
created: 2026-12-04
---
Found by T-bbs-s7-hyp-cone. The hyperbolic law of cosines GX.hypLaw r s a = arcosh(cosh r cosh s − sinh r sinh s cos a) gets its triangle inequality for free from mathlib's metric on ℍ: the disc points tanh(r/2)·u (GX.hypDiscPt) satisfy cosh hypDist = the law (GX.cosh_hypDist_hypDiscPt), and GX.hypLaw_eq_of_cosh turns any cosh identity with a non-negative side into an equality of distances.
