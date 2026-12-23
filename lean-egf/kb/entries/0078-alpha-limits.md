---
id: 0078
title: What positive weights do not give: an ergodic EGF on the circle with no finite equivalent invariant measure, no contraction on average, no irreducibility
kind: pattern
created: 2026-12-23
---
Found by T-egf-alpha-limits (EGF/Alpha/Limits.lean) and its audits (AUDIT-1 minor, fixed; AUDIT-2 clean).
- A +-c valued f is never a measurable coboundary of an irrational rotation: G = exp(i pi psi/c) satisfies G o R = -G, so G is R^2-invariant, constant, zero (conzeGuivarchHalfCircleCocycle); no ergodic cocycle theory needed.
- Centred two-move walks: the current p phi - (q phi) o T is T-invariant, hence constant, and ae_eq_of_comp_sub_le (a sub-coboundary of zero mean is a coboundary, by truncation and Fatou, F not integrable) makes it zero: detailed balance.
- No contraction on average: evaluate D(x) = int d(x, y) dlambda(y) at its minimum; no iteration and no continuity of r.
- Pitfalls: integral_sub under a set-bound truncation needs the pointwise Integrable stated explicitly; MeasurableEquiv.addRight coerces by rfl (use change); BoundedVariationOn has no sub or add at the pin; EGF.twoMoves exists already, the two-move walk here is stepMoves/stepWeights/stepKernel.
- Say « no finite (nor sigma-finite) invariant measure equivalent to lambda »: the infinite multiple of lambda is always invariant and equivalent.
