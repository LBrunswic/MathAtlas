---
id: 0599
title: To move a CurveOn from [0, 1] to [a, b], use Causal.CurveOn.comp_affine with k = 1/(b - a)
kind: pattern
created: 2026-12-04
---
Found by T-bbs-s6-line-chronal. To move a CurveOn from [0, 1] to [a, b], use Causal.CurveOn.comp_affine with k = 1/(b - a) and m = -a/(b - a). Rewriting the endpoints k*a + m = 0 fails with a motive error, so go through a helper of the form forall x y, x = 0 -> y = 1 -> CurveOn ... x y, proved by rintro x y rfl rfl.
