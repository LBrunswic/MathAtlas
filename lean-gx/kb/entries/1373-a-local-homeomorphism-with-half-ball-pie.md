---
id: 1373
title: A local homeomorphism with half-ball pieces: prove that « the segment from D x to D y lifts from x to y » is open and closed in the pair (x, y)
kind: pattern
created: 2026-12-28
---
Found by T-bbs-s7-pp-cyclic. GX/BBS/SurfaceConvex.lean, GX.HypSeg.lifts. With pieces of one radius ε, use induction on the length by steps ε/2, for both ends at once: the first point of division m is in the ball of a piece. At a boundary point m no case distinction on touching points is needed: the segment from m to a near end lifts by the induction, starts in the half-plane of m, so its end is in this half-plane (Lifts.re_nonneg), and the half-plane is convex. Injective, closed embedding, convex image and « one side » follow. Hausdorff is needed: two points that are not separated have one image.
