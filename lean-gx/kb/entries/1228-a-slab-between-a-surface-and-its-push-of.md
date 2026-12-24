---
id: 1228
title: A slab between a surface and its push-off, by accumulated displacement: SlicePushOff.IsPushChain.exists_tracks, exists_slabMap, slab_homeomorph
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s7-slice-pushoff. GX/Lorentz/SlicePushOff.lean. For any Causality on a Hausdorff space and a finite chain of push steps (IsPushStep: a support, the sides, a speed, no chart), the closed region between S and the last surface is {(z, s) | z ∈ S, 0 ≤ s ≤ L z}. The past side is the same theorem for C.dual. S compact is used in slab_homeomorph only, for the inverse to be continuous and the closure to be the closed region. For S not compact use SlicePushOffSeq.slab_homeomorph (GX/Lorentz/SlicePushOffNoncompact.lean): in the place of the compactness it takes a continuous function with compact sublevel sets, changed by at most 1 along each track. Multiplying all the amplitudes by one parameter is not a substitute: the pushes do not preserve the order.
