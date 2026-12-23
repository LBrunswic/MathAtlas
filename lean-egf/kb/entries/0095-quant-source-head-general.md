---
id: 0095
title: One scalar function from a general source: epsilon-universal, the factor M_0 by time reversal
kind: pattern
created: 2026-12-23
---
Found by T-egf-quant-source-head-general (EGF/Quant/SourceHeadGeneral.lean).
- Time reversal turns lower bounds on E tau into lower bounds on outflow mass (EGF/Quant/SourceHeadGeneral.lean): if a generative flow (pi, F_out) has total defect <= eps from F_init to F_term (probabilities) and B is a Markov backward policy of it, then (B, F_in), F_in = F_out pi, has the same total defect from F_term to F_init and the same mass, so the least E tau of B from F_term to within eps of F_init is <= F_out(X) + 1 + eps/2 (EGF.GenerativeFlow.leastTime_backward_le). It bounds F_out(X), not E tau of the flow itself, which may carry circulation the sampler does not follow.
- A constant backward policy from a general source: for lambda-preserving bijections Phi_i, constants w_i >= 0 of sum 1, P u = sum_i w_i u o Phi_i, densities 0 <= f0 <= M0 and 0 <= f1 <= M1 of integral 1, a >= 0, psi = f1 - f0 >= -M0, the function V = a + T M0 + sum_{t<T} P^t psi is >= a and f0 + V - PV - f1 = -P^T psi, so the flow of inflow density V has mass a + T M0 (EGF.isQuantSampler_sourceFlow_pair). On T^d a mass of order M0 is needed from some sources (EGF.torus_outflow_ge_of_backward): a lambda-preserving backward policy leaving a concentrated source is, reversed, a lambda-preserving forward policy reaching a concentrated target.
- Exact universality can be refuted by reversal: with constant backward weights 1/4 on the minimal four moves of T^2 (x -> Sx + b0, S^-1 x + b1, Tx + b2, T^-1 x + b3), the backward policy is again the uniform kernel of the same four matrices at other translations (EGF.constBackward_minimalMoves), so the graduated sources without exact outflow for uniform forward weights become targets that no flow with this backward policy reaches exactly from lambda.
