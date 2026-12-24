---
id: 1221
title: To push a space-like surface of record vertically at a point: SlicePush.exists_isSlicePush, fields IsSlicePush
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s7-slice-push. GX/Lorentz/SlicePush.lean. A a particle structure at κ = −1 on a Hausdorff M, S a space-like surface of record, x ∈ S, O a neighbourhood of x: homeomorphisms h r of M, jointly continuous, the identity off a compact K ⊆ O, h r (S) a space-like surface of record for |r| ≤ r₀, the graph of f + rβ where S is that of f, in one static chart; r < 0 is the push to the past. IsSlicePush.lt_of_mem gives h r₁ z ≪ h r₂ z on V, IsSlicePush.eventually_graph the graphs f and f + r near e x. Near a singular line the push is a translation, so the slope of f may tend to 1 there. The chart, K, V, h and r₀ are chosen after S: to compose pushes use SlicePush.exists_isPushBox (GX/Lorentz/PushBox.lean), where the push is fixed first and has an amplitude for each surface.
