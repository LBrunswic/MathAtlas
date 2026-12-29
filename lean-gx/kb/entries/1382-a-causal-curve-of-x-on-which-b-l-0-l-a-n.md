---
id: 1382
title: A causal curve of X₋₁ on which B₋₁(·, l) > 0, l a null vector, has B₋₁ ≤ 1 between its ends: the explicit section GX.DualCausal.nullLift to ũAdS₃, no path lifting
kind: pattern
created: 2026-12-29
---
Found by T-bbs-s7-pp-strongly-causal. GX/BBS/DualDomainCausal.lean, GX.DualCausal. nullLift l q is the lift of q ∈ X₋₁ with its time in ]θ_l − π, θ_l + π[; it is a section of adsCover (adsCover_nullLift) and is continuous where B₋₁(q, l) > 0 (continuousAt_nullLift), which is |θ_q − θ_l| < nullAngle l q (abs_angle_lt_nullAngle). Below l p q, « d ≤ Δθ for the lifts », is transitive, closed (below_of_frequently), holds between the ends of a causal curve of the half-space (below_of_isCurve), gives B₋₁(p, q) ≤ 1 (Below.kPolar_le_one, by the perimeter of a triangle of the sphere, angle_perimeter_le) and is strongly causal (exists_nhds_between). B₋₁ ≤ 1 alone is not transitive: iterate with Below, and pass to B₋₁ at the end.
