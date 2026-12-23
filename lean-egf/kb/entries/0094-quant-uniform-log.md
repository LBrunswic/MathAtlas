---
id: 0094
title: Lower bounds on E tau by a clipped dual function: uniform weights need M log(1/epsilon) for a centred square
kind: pattern
created: 2026-12-23
---
Found by T-egf-quant-uniform-log (EGF/Quant/UniformLog.lean).
- Lower bounds on E tau by duality: for a Markov kernel pi with lam pi = lam and f >= 0 with integral 1 for lam, clip w = sum_t b^t pi^t f at a level W: pi(min(w,W)) <= min(w,W) + (1-b)W everywhere, so, for F_init = lam, b < 1 and a sample within eps of nu in total variation, Dynkin's inequality gives (1-b)W(E tau - 1) >= int min(w,W) dnu - 1/(1-b) - W eps (EGF.GenerativeFlow.dual_bound, EGF.GenerativeFlow.dual_bound_of_gap in EGF/Quant/UniformLog.lean).
- On the circle one of |x+y|, |x-y| is at most max(|x|,|y|) (EGF.norm_add_or_sub_le), so for every point of a centred square of T^2 one of the shears (x+y, y), (x-y, y) keeps it in the square; the uniform walk on S^{+-1}, T^{+-1} therefore needs at least 4 steps on average to leave a scale (halving of the square); about 16 in simulation.
- ENNReal and Lean time: keep operator statements on L2Zero in lemmas over a general measure space, and pure real arithmetic in a lemma without measures; the same proofs inline on UnitAddTorus time out at whnf (EGF.norm_markovOp₀_shearWeights_le, EGF.shear_arith in EGF/Quant/UniformLog.lean).
