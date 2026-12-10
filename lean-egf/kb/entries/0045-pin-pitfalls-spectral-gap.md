---
id: 0045
title: Pitfalls at this pin from the first spectral-gap wave
kind: pitfall
created: 2026-12-10
---
Found by T-egf-sg-operators and T-egf-sg-burger-cones.
- Pitfalls at this pin (continuous linear maps): ContinuousLinearMap.mul_apply, sum_apply, smul_apply, add_apply, zero_apply, neg_apply, one_apply and coe_sum', coe_smul' are deprecated; use mul_apply_eq_comp, _root_.sum_apply, _root_.smul_apply, _root_.add_apply, _root_.zero_apply, _root_.neg_apply, one_apply_eq_self. ofReal_norm_eq_enorm is deprecated for ofReal_norm. unitary membership is Unitary.mem_iff. zero_le takes no explicit argument (use ENNReal.not_lt_zero for h : x < 0). In a calc with gcongr on rho^a * rho^b, gcongr may pick the wrong factor: give mul_le_mul_of_nonneg_left explicitly.
- Pitfalls at this pin: with targeted imports linear_combination needs `import Mathlib.Tactic.LinearCombination` (else 'unknown tactic'); Set.union_diff_cancel is deprecated (Set.union_sdiff_cancel); push_neg is deprecated (a warning, so an error in the strict library): use simp only [not_exists, not_and, not_le] or not_le.mp; the section-variable linter wants `omit [IsStrictOrderedRing R] in` (or `omit [LinearOrder R] [IsStrictOrderedRing R] in`) on lemmas that do not use the order.
