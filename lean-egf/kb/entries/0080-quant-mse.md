---
id: 0080
title: Path averages along one chain: exact variance through the transfer, burn-in error, pseudo-spectral gap, Hoeffding under a cited Prop
kind: pattern
created: 2026-12-23
---
Found by T-egf-quant-mse (EGF/Quant/PathAverage.lean) and its audits (AUDIT-1 minor, fixed; AUDIT-2 clean).
- The homogeneous chain is EGF.chainPathLaw pi nu; integral_chain_past_mul_next is the Markov property for Bochner integrals against the whole past, and integral_chain_mul_eq_iterate gives two-point functions by induction on the lag, with no kernel powers.
- integral_transfer_mul_eq_iterate: the duality int (phi pi^k) h dlam = int phi (pi^k h) dlam for phi in L1 and h essentially bounded; the L2 form is inner_transferOp₀_pow_left.
- In a burn-in bound fix the time convention first: X_0 ~ nu and j < n gives beta^{n0}; X_1 ~ nu in Rudolf's monograph, whose Lemma 3.25 and Prop. 3.29 are off by one.
- norm_num does not evaluate (2617/2640)^476 (exponent above the threshold 256): split as ((c^119)^4) with a rational bound in between.
- Write (n : ℝ) in `≤ 229.6 / (n : ℝ)` after an integral: the elaborator may read the right-hand side in ℕ.
- A cited sub-Gaussian bound is stated as the source's exponential-moment inequality; integrability, hence HasSubgaussianMGF, is proved from boundedness (integrable_exp_chain_sum).
- A curation note on a variance bound must state mean zero, the stationary start and the contraction: without mean zero the bound is false.
