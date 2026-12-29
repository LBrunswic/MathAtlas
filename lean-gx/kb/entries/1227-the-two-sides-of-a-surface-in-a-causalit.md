---
id: 1227
title: The two sides of a surface in a Causality: SlicePushOff.IsSided C S P F, stated by the causal relation, not by charts
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s7-slice-pushoff. GX/Lorentz/SlicePushOff.lean. a ≤ b with a on or above S gives b = a or b ∈ F, and dually. To prove it look near each point only: the relation is glued from small open sets, CausallyArcConnectedOn.absolutelyMinimalOn (causallyArcConnected hC) (since the pin 337f2ca4 this is the field glues of every Causality, C.absolutelyMinimalOn W). IsSided.graph_iff then reads the sides in every static chart. isSided_of_isAcausal gives it, with I^∓(S), for an acausal and achronal space-like surface of record of a particle structure at κ = −1; neither Cauchy nor second countable is used.
