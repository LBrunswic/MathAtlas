---
id: 0007
title: Mathlib's posterior is the backward policy
kind: pattern
created: 2026-11-20
---
Found by T-egf-backward-policy. The posterior κ†μ (`Mathlib.Probability.Kernel.Posterior`) is the backward policy of brunswic2024theory: `compProd_posterior_eq_map_swap` gives existence and `ae_eq_posterior_of_compProd_eq` uniqueness (F_in-a.e., among finite kernels), for a Markov π and a finite F_out on a non-empty standard Borel space (`EGF.isBackwardPolicy_posterior`; `EGF.BackwardPolicy`).
