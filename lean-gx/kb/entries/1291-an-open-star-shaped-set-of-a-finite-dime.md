---
id: 1291
title: An open star-shaped set of a finite-dimensional normed space is homeomorphic to the space, by z ↦ z / δ(z)
kind: pattern
created: 2026-12-23
---
Found by T-bbs-cuttachyon2-disk. GX.StarOpen.nonempty_homeomorph (GX/BBS/CutTachyonDisk.lean): V open, star-shaped about 0, δ(z) the distance from the segment [0, z] to the complement of V. δ is continuous, being an infimum over the compact [0, 1] (IsCompact.continuous_sInf), and does not increase along a ray; so z ↦ z / δ(z) is continuous, injective, onto by the intermediate value theorem, and proper. No boundedness and no integral are needed, and the radius of V need not be continuous in the direction. For an open set of the suspension of a circle, star-shaped about an apex: GX.SuspDisc.nonempty_homeomorph_of_starShaped.
