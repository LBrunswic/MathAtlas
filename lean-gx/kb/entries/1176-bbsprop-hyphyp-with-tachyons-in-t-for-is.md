---
id: 1176
title: bbsprop:hyphyp with tachyons in T, for IsPositiveGlue: HyphypTachyon.hyphypConcl_of_hyps; all the pairs with the disc H itself, forall_disc_or_concl; (I2), hyphypHolds
kind: pattern
created: 2026-12-23
---
Found by T-bbs-hyphyp-tachyon. GX/BBS/HSHyphypTachyon.lean. For a closed connected causal surface use forall_disc_or_concl hS hp hh, hS : IsClosedCausalHSSurface A, hp : A.IsPositiveGlue, hh : ∀ x ∈ sTwo A, CycleReturn.HasHolonomyAt A x: for every pair (T, H) adjacent along C, H is an open disc with frontier H = C and hypCompletion A H = H, or HyphypConcl A T C. For one pair, each hypothesis asked only where it is used: disc_or_concl. hh serves only to exclude the closed continued leaves (TachyonCycle.noClosedExtLeafIn_surface); if points of S₂ have trivial holonomy use the forms _of_noClosedExtLeaf. holonomy_iff turns « no point over dS² of type .trivialHolonomy 2 » into hh. In the literal reading, IsPositive, the conclusion fails on S̄₂ (isPositive_not_enough); that S̄₂ is orientable is argued, not formalized. No cited input. To go to bbsthm:thierry: DSShapes from RegionShapesTachyon.dsShapes_of_circles, DSEnds from MisnerNear.hyps_of_isCausal and LeafEndsGeneral.Hyps.conclusion.
