---
id: 0083
title: Universality is a Liouville property: bounded superharmonic functions constant, no invariant measure needed
kind: pattern
created: 2026-12-23
---
Found by T-egf-alpha-universal-criterion (EGF/Alpha/Liouville.lean) and its audits (AUDIT-1, AUDIT-2 minor, fixed; AUDIT-3 clean).
- Universality is a Liouville property: prove IsUniversalPolicy by showing bounded superharmonic functions are a.e. constant (EGF.isUniversalPolicy_of_isLiouvillePolicy); refute it with one absorbing set (EGF.IsLiouvillePolicy.absorbing).
- The dual of L1 of a finite measure: EGF.exists_bounded_of_dual_L1 (holderL against the constant 1 gives L2 -> L1, then Riesz, then Lp.induction).
- Separate in L1(lam + lam pi), not L1(lam): this removes lam pi << lam.
- Finite measures equivalent to a sigma-finite one: Measure.toFinite.
