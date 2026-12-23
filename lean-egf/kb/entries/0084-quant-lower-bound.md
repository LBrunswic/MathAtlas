---
id: 0084
title: Lower bounds on the expected sampling time: the factor M is needed, log M for arbitrary weights
kind: pattern
created: 2026-12-23
---
Found by T-egf-quant-lower-bound (EGF/Quant/LowerBound.lean) and its audits (AUDIT-1, AUDIT-2 minor, fixed; AUDIT-3 clean). The factor M is for lambda-preserving weights and, up to a/A, for conductances in [a, A]; some other weights attain the order log M on the minimal four moves of T^2 at paired translations (EGF.minimalMoves_three_lengths, EGF/Quant/ExactSteering.lean).
- Lower bounds on E tau: a uniform bound kappa on the visits (mu0 pi^n)(B) gives q^2/(2 kappa) + q/2 for any random time (EGF.sq_div_le_lintegral); torusTarget d M is the hard target; ZMod 3 with moves x +- 1 and weights up t is a one-parameter family of exact flows
