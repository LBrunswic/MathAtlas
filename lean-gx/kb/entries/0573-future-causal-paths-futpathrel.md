---
id: 0573
title: Future causal paths (FutPathRel
kind: pattern
created: 2026-12-04
---
Found by T-bbs-ds-isotropic-orient. Future causal paths (FutPathRel: a future causal curve constant before 0 and after T) compose by pathConcat with no chart bookkeeping: the junction is handled by IsFutureCausalCurve.forall_chart, and a loop becomes a CCC through t -> eta (T * fract t), which agrees near each integer with the concatenation of eta with itself (isFutureCausalCurve_of_locally).
