---
id: 1205
title: To pass a relation along a curve when only the pairs with the parameter t are known near t, use GX.InextensibleCurves.propagate
kind: pattern
created: 2026-12-23
---
Found by T-bbs-inextensible-curves. lean-causal's CurveOn.rel_of_lt needs all the ordered pairs near t. The line clause of IsCurve gives only the pairs with a point on the singular line. propagate asks that P hold at 0, pass from s to t for s < t near t, and from t to s for t < s near t; it gives P 1. For the last end, apply the same step to the reversed relation and to γ(1 − s).
