---
id: 1486
title: Near 1, the equation X = 1 in SO(1,2) is « the antisymmetric part of X is 0 »: GX.Scatter.eq_one_of_axisOf
kind: pattern
created: 2027-01-02
---
Found by T-gx-scatter-submersion. GX/BBS/ScatterSubmersion.lean. It turns a fibre over 1 into the zeros of three functions, and the implicit function theorem applies with no manifold structure on the group: HasStrictFDerivAt.implicitToOpenPartialHomeomorph, used in exists_chart. Proof: X isometric and symmetric gives X² = 1; then (X − 1)² = −2(X − 1), and ‖X − 1‖ < 1 gives X = 1.
