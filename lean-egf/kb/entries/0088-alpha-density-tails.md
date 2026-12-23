---
id: 0088
title: Moments of the invariant density for state-dependent weights: odds contraction and reverse Hoelder, informative near uniform
kind: pattern
created: 2026-12-23
---
Found by T-egf-alpha-density-tails (EGF/Alpha/DensityTails.lean) and its audits (AUDIT-2 clean).
- Tails of the invariant density: a norm gap contracts odds, odds(A) <= rho^2 odds(B), when every move maps A into B (Cantelli on the average of 1_B); h^(-q/2) is a subsolution (Jensen), so the gap gives a reverse Holder inequality and 1/h in L^q for rho^2 < m^q, alpha_i >= m w_i; truncate with h + eps, not min(1/h, K).
- Compare any high tail of an integrable density with Markov: on a diffuse space rho^2 >= 1/p >= a, so rho^2 < a^q never reaches q = 1.
