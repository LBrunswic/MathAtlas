---
id: 1240
title: A Causality with a Cauchy surface through which no causal loop passes is causal: CylindricalRetract.isCausal_of_isCauchySurface
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s7-cylindrical-general. GX/Lorentz/CylindricalRetract.lean. The loop repeated for ever is inextensible (causalCurveIn_fract), so it meets the surface. Consequence: no interaction in a spacetime with a Cauchy surface of record whose points are regular or on particles, unless it is an isolated point (isInteraction_false). lean-causal has the loop in any open set: Causal.Causality.exists_inextensible_loop (Causal/CauchyCausal.lean, since the pin 337f2ca4).
