---
id: 1144
title: Openness along the extended leaves: LeafEndsGeneral.eventually_extRelOn, from the closure of a stable set
kind: pattern
created: 2026-12-23
---
Found by T-bbs-leaf-ends-general. GX/BBS/HSLeafEndsGeneral.lean. M Hausdorff, S a set of points with a flow box (S₂ is one: sTwo_box). If p ⇝ q with q regular and V ∈ 𝓝 q, every p′ near p has a regular v ∈ V with p′ ⇝ v, also for p ∈ S. No induction on the chain: the points whose extended half-leaf misses V form a set stable under ⇝, its closure is stable (LeafExtended.mem_closure_of_extRelOn), and q is not in it. ExtFutureEndOn.eventually_near is the case of the end z. To conclude that p′ ends near z, add a sink property at z (RegionAnnulus.Sink). For the past use the antipodal structure (extPastEndOn_eq, box_antipodal).
