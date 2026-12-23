---
id: 0079
title: Norms on the torus from the regular representation, under named cited Props; a published theorem refuted by a finite certificate
kind: pattern
created: 2026-12-23
---
Found by T-egf-sg-cited-kesten (EGF/SpectralGap/CitedKesten.lean) and its audits (AUDIT-1 major, fixed; AUDIT-2: the file clean).
- Domination by a quotient walk needs no even/odd split: F(q) = ‖f restricted to p⁻¹(q)‖ in ℓ²(Q) and the triangle inequality in ℓ²(G) fibre by fibre (EGF.norm_regularOp_le_map; HasSum.tsum_fiberwise).
- Sanov freeness: ping-pong on ℍ with Re z and Re(1/z) avoids the ties of the ℤ² action (EGF.sanov_injective, FreeGroup.injective_lift_of_ping_pong).
- State a cited spectral radius by the source's own formula (EGF.walkRho) and prove that it is the norm.
- Compute the finite sections of a cited walk before assuming its spectral radius: a finitely supported vector refutes a false upper bound, and a list of (integer quadruple, weight) with decide +kernel certifies it on PSL₂(ℤ) in seconds (EGF.tuWitness_check, EGF.inner_rightReg_listVec).
- Test a cited numerical theorem by computation before assuming it: an upper bound on a walk's norm is refuted by one finitely supported vector. pardo2018cone Theorem B.3 is false as printed (not_pardoTheoremB3Printed, 88 group elements, decide +kernel); re-checking a printed certificate's arithmetic does not test its type function.
