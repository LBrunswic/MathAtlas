---
id: 1483
title: The matrix in SL(2,ℝ) of an element of G̃, with its sign: GX.Scatter.IsMat; the real angle is read on the trace
kind: pattern
created: 2027-01-02
---
Found by T-gx-scatter-submersion. GX/BBS/ScatterPairAngle.lean. IsMat A f: A e^{iπt} is a positive multiple of e^{iπ f(t)} for every t. It exists, is unique and multiplicative; δ has the matrix −1, R̃(φ) the matrix slRot (φ/2). IsMat.trace_eq: an elliptic f has trace 2cos(Θ/2), Θ its real angle. So a real angle known to be in ]−2π, 2π[ is known up to sign from a trace, with no argument of continuity; the sign is that of det(v, Av) at one v (IsMat.lt_iff). To show that f < δ x and 0 < angle f give « elliptic, of angle in ]0, 2π[ »: GX.Scatter.isSlow_iff_angle_pos.
