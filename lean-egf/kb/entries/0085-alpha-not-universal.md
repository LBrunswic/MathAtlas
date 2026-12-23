---
id: 0085
title: Ergodic, positive continuous weights, lambda-preserving moves, and not universal: a drifting tower
kind: pattern
created: 2026-12-23
---
Found by T-egf-alpha-not-universal (EGF/Alpha/NotUniversal.lean) and its audits (AUDIT-3 clean).
- Non-universality of a policy with positive weights: a birth-death tower over a fibre X = Fin 2 x X (Z_2, k + 2y), levels N-infinity; compactness and continuity are free, and the generic layer EGF.Tower takes any ergodic fibre map and any measure-doubling equivalence.
- rw [ENNReal.summable.tsum_eq_zero_add] times out: use tsum_eq_zero_add' (f := ...) ENNReal.summable in a have.
