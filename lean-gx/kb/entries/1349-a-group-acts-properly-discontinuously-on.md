---
id: 1349
title: A group acts properly discontinuously on {x : B(x, λ) > 0 on Λ}: finitely many returns first, compact sets next
kind: pattern
created: 2026-12-28
---
Found by T-bbs-s7-pp-domain. GX/BBS/DualDomain.lean. For Λ compact and y positive on Λ, δ‖v‖ ≤ B(z, v) for z near y and v in PointedCone.hull ℝ Λ (GX.exists_mul_norm_le_kPolar, by Submodule.span_induction): state it on the cone, which the group preserves, not on Λ. With B(g x, g λ) = B(x, λ) this bounds g λ, so finitely many g return (dualDomain_finite_returns). Then ProperlyDiscontinuousSMul by IsCompact.induction_on on K ×ˢ L, GX.IsProperlyDiscontinuous.of_properlyDiscontinuousSMul, and freeness for a group without torsion. GX.DualDomainData.printed is the quotient, a Hausdorff singular AdS spacetime without singular point.
