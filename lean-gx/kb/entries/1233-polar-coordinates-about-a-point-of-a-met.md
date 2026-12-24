---
id: 1233
title: Polar coordinates about a point of a metric space: CylindricalCaps.IsPolarAt, and a push box whose chart has them, exists_pushBox_isPolarAt
kind: pattern
created: 2026-12-23
---
Found by T-bbs-s7-cylindrical-caps. GX/Lorentz/CylindricalCaps.lean. IsPolarAt a is a homeomorphism onto ℂ that sends a to 0, the distance being additive along the rays from a. It holds at the apex of SphHemiCone and of HypPlaneCone and at every point of AdSHemi 2, and it makes star-shaped sets {d(y, a) < f(y) − f(a) + ε} discs, axis included, for f strictly 1-Lipschitz (nonempty_baseCap_homeomorph). SlicePush.exists_isPushBox and exists_slicePushOff hide the base of their chart, so they do not give it: use exists_pushBox_isPolarAt, then a theorem on push-offs that takes the box as a datum (SlicePushOff.exists_isPushOff, SlicePushOffSeq.exists_isPushOffSeq).
