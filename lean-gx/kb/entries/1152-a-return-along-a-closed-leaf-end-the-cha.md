---
id: 1152
title: A return along a closed leaf: end the chain a little before its origin, then slide the returned point forward to the transversal; it is not strictly earlier there, and this is enough
kind: pattern
created: 2026-12-23
---
Found by T-bbs-cycle-return. For z ⇝ x ⇝ z, x ∈ S₂, M Hausdorff, take y a little after z on its ε-leaf, in one chart, and a chain from y to z: Chain.mem_or_after gives y ⇝ x, then CycleReturn.exists_chain_through and exists_transport (GX/BBS/HSCycleReturn.lean). A leaf that starts on the (−ε)-arc through y comes back near z, so before the arc, and is followed forward to it (LeafExtended.exists_meet′ in the chart). With a chain from y to y, the returned point may be after the arc, and to go back along the leaf is not a future path. The statements PassBy do not say that the leaf goes round, so for a chain from y to y, without a factor ≠ 1, the point found may be the starting one, which gives no closed causal curve. With the chain ended at z ≠ y it is near z and is not the starting one: then a return to the same point of the arc does give a closed causal curve, and the return is strictly later (compiled in lean-gx/campaign/T-bbs-tachyon-cycle-positive/AUDIT-1.json, probe_strict). « Not strictly earlier » is enough for the multipliers. Done in GX/BBS/HSTachyonCycle.lean (TachyonCycle.trivialHolonomy_of_cycle).
