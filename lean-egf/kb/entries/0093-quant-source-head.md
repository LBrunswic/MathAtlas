---
id: 0093
title: A constant backward policy: one scalar function V, defect linear in V, log M instead of M
kind: pattern
created: 2026-12-23
---
Found by T-egf-quant-source-head (EGF/Quant/SourceHead.lean).
- Constant backward policy (EGF/Quant/SourceHead.lean): for lambda-preserving bijections Phi_i, constants w_i >= 0 of sum 1 and a measurable lambda-integrable V >= 0, the edge flow J_i(x) = w_i V(Phi_i x) has star inflow density V and backward weights w_i where V > 0, with no closure of the moves under inversion (EGF.sourceFlow, EGF.isBackwardPolicy_sourceFlow). Its flow-matching defect is linear in V: f_init + V - PV - f_term, PV = sum_i w_i V o Phi_i.
- Why log M and not M: let P u = sum_i w_i u o Phi_i average over lambda-preserving moves, f a probability density <= M, F_init = lambda. A uniform FORWARD policy needs f_out - P*f_out = 1 - f (P* the adjoint of P), and 1 - f is only bounded below by 1 - M; a constant BACKWARD policy needs V - PV = f - 1, bounded below by -1, so V = a + sum_{t<T} P^t f, for which V - PV = f - P^T f, is non-negative with mass a + T (EGF.isQuantSampler_sourceFlow).
- Averages as functions: iterate u -> sum_i w_i u(Phi_i x) on everywhere-defined functions (EGF.headIter), where bounds and continuity are pointwise, and pass to L2_0 only for the decay, by an induction identifying P^t(f - 1) with the operator power a.e. (EGF.lintegral_abs_headIter_sub_one_le). Replace the density of nu <= M lambda first by one with values in [0, M] everywhere (EGF.exists_bounded_density).
