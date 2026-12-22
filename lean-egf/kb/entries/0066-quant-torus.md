---
id: 0066
title: Quantitative universality from an explicit gap: truncated outflows, TV from an L² density, the T² constants, the Green operator
kind: pattern
created: 2026-12-22
---
Found by T-egf-quant-torus (EGF/Quant/Universality.lean) and its audit (AUDIT-1 minor).
- On CLMs of a submodule such as L2Zero, `norm_nonneg _` and `norm_sum_le` unify SeminormedAddGroup.toNorm against ContinuousLinearMap.hasOpNorm slowly or not at all (type mismatch, whnf timeouts): use `by positivity`, a `show ‖T ^ n‖ ≤ c from hc` ascription, and bound sums vector-wise through opNorm_le_bound.
- At mathlib fabf563a ContinuousLinearMap.{smul,sub,sum}_apply are deprecated to the root smul_apply/sub_apply/sum_apply and one_apply to one_apply_eq_self; warningAsError turns them into errors.
