---
id: 0087
title: One source without exact outflow for countably many translations: Baire on the sources, a dense G_delta that may be null
kind: pattern
created: 2026-12-23
---
Found by T-egf-quant-exact-generic (EGF/Quant/ExactGeneric.lean) and its audits (AUDIT-2 clean).
- Baire on sources: work in the subtype {f in Lp top | f >= 0, |f - 1| <= delta, int f = 1} (closed, complete), perturb at an interior point obtained by moving towards 1; the bad event is a superlevel set of the Green solution, closed in L2.
- Strong continuity of Koopman operators in the map: Continuous.compMeasurePreservingLp (import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving) with the maps bundled in C(X, Y) by ContinuousMap.continuous_of_continuous_uncurry.
- IsDefEq between a set of torusUniformKernel and its preimage form times out in whnf: rewrite with torusWeightKernel_uniformWeights under ext instead of rfl.
