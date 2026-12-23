---
id: 0086
title: Gaps on T^d from planar blocks covering the coordinates: 1 - (1 - c)/ceil(d/2), no property (T)
kind: pattern
created: 2026-12-23
---
Found by T-egf-sg-torus-dim (EGF/SpectralGap/TorusDim.lean) and its audits (AUDIT-3 clean).
- Block moves on T^d: embedBlock e A for e : Fin m into Fin d (A on the block, identity elsewhere), blockSplit fibres Z^d over the other coordinates; normGap_of_blocks turns a norm gap on T^m at b = 0 into 1 - (1 - c) q on T^d for every b, q the least coverage, with no symmetry.
- To bound an operator norm without self-adjointness, prove Re<Tf, g> <= (K/2)(|f|^2 + |g|^2) for all f, g (norm_le_of_forall_re_inner_le, from mathlib's ContinuousLinearMap.opNorm_le_of_re_inner_le); it splits over fibres.
- A frequency fixed by moves of total weight w gives ||P_0|| >= w (sum_fixing_le_norm): the quickest upper bound on a gap at b = 0.
- clear_value after set on Fourier coefficients of an L2Zero vector stops isDefEq timeouts in HasSum rewriting.
