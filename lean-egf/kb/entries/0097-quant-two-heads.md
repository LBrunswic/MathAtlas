---
id: 0097
title: Two scalar functions give exact flows without inverse moves: iterate on the residual
kind: pattern
created: 2026-12-23
---
Found by T-egf-quant-two-heads (EGF/Quant/TwoHeads.lean).
- Exact flows without inverse moves (EGF/Quant/TwoHeads.lean): for lambda-preserving bijections Phi_i, constants w_i >= 0 of sum 1, P u = sum_i w_i u o Phi_i and its adjoint P*, the edge flow J_i(x) = w_i (U(x) + V(Phi_i x)), U, V >= 0, has divergence (U - P*U) - (V - PV) (EGF.edgeDiv_twoHeadEdge). To solve it for a mean-zero phi, put phi^+ in U and phi^- in V: with U = sum_{t<T} P*^t phi^+, V = sum_{t<T} P^t phi^- the residual is P*^T phi^+ - P^T phi^-, where the equal means of phi^+ and phi^- cancel, so its L2 norm is <= sqrt(2) |P^T| |phi|, the norm of P^T taken on mean-zero functions; iterate, with T such that sqrt(2) |P^T| < 1 (EGF.exact_twoHead); such a T exists as soon as some power of P is a strict contraction there (EGF.exists_powContraction_sqrt_two), and |P| < 1 is not needed.
- Positivity through an infinite iteration: run it in Lp R 2 lam, whose order makes tsum_nonneg and Lp.posPart / Lp.negPart available; identify the limit equation by HasSum.mapL and a telescoping sum, bound the total mass with the mean as a continuous linear form (EGF.meanL), and only at the end choose representatives non-negative everywhere (EGF.exists_nonneg_rep).
- Numbers from a bound c^n with n in the hundreds: put the arithmetic in a lemma on reals (EGF.twoHead_counts, EGF.twoMoves_counts), bound each power by a decimal with norm_num, under set_option exponentiation.threshold when n > 256, and let the statement on UnitAddTorus only apply it; the same steps inline time out at whnf.
