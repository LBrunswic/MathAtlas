---
id: 0073
title: The spectral-gap estimator on the sphere: density from traces, radius bounds from a two-term recurrence, kernel costs
kind: pattern
created: 2026-12-23
---
Found by T-egf-sg-estimator-sphere (EGF/SpectralGap/EstimatorSphere.lean) and its audit (AUDIT-1 minor).
- Density in SO(3) is decidable from traces: with t = k R_z(theta) k^-1, tr(gt) + tr(g t^T) - (tr t - 1) tr g = (3 - tr t)<u, g u>, so no axis is needed (EGF.dense_of_trace_cert); in Q(sqrt2), 2a or a^2 - 2b^2 not an integer shows a + b sqrt2 is not an algebraic integer.
- A non-self-adjoint operator with T^2 x = a T x - b x (x, Tx independent) has Gelfand radius >= sqrt|b|: the Casoratian grows like b^m (EGF.not_spectralRadiusLt_of_twoTerm).
- Kernel cost of sphere test polynomials: degree 5 with 6 terms and 4-6 rotations takes 10-15 s, degree 7-8 with 8-15 terms exceeds a minute; compiled #eval hides this.
- A conjunct `forall (k : Type*)` inside a theorem's conjunction leaves universe metavariables when only another conjunct is used by rw: split it into its own theorem.
