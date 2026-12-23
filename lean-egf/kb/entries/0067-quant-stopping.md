---
id: 0067
title: The sampler's length exactly: E tau + D(S) = F_out(S)/F_init(S) + 1, equality under ergodicity, truncation at t
kind: pattern
created: 2026-12-22
---
Found by T-egf-quant-stopping (EGF/Quant/Stopping.lean) and its audit (AUDIT-1 minor). Equality, D = 0, needs λ̂ finite, invariant and ergodic with F_term ≪ λ̂ and F_out ≪ λ̂; ergodicity and the two ≪ are each needed (StoppingBool).
- To get E(tau) of an explicit sampler without computing cont pointwise, use the defect identity expectedTau + D(S) = F_out(S)/F_init(S) + 1 with a lower bound on D (a set the occupation never reaches) and E(tau) >= tailProb 0 = 1 (StoppingBool.expectedTau_eq_one).
- MeasureTheory.ae_smul_measure_iff needs an IsDomain scalar ring, so not ENNReal: use (Measure.absolutelyContinuous_smul hc).ae_le instead.
- EGF.Quant.Universality (graduated 6de0448e) provides isMarkovKernel_torusUniformKernel and bind_torusUniformKernel for the torus kernels: import it rather than re-proving them.
