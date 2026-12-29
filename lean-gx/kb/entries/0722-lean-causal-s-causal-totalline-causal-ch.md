---
id: 0722
title: lean-causal's Causal.twoWayLine (Causal/DiamondConfinement.lean), a Causality on ℝ that is not strongly causal
kind: pattern
created: 2026-12-04
---
Found by T-bbs-sc-cauchy-step. lean-causal's Causal.twoWayLine (Causal/DiamondConfinement.lean: x ≤_U y when the segment between them is in U, ≪ empty) is a ready non-strongly-causal witness: Tarentin with J^± of open sets open (GX.CauchyStrongStep.twoWayLine_escape_instance proves both, and its failure of strong causality). Causal.totalLine (any two points of U related in U), used before the pin 337f2ca4, does not glue and is only a Precausality; grep lean-causal's Chains.lean and GluingModels before defining a toy causality on ℝ.
