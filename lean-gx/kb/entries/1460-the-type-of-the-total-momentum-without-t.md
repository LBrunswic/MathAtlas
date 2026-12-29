---
id: 1460
title: The type of the total momentum without the relation (N): close the cone points of a pair that is onto (GX.lt_delta_aux, GX.types_of_pair)
kind: pattern
created: 2026-12-29
---
Found by T-3p1-theorem-g-outcome. Scaffold, GXScaffold/Interaction/TheoremGOutcome.lean. H a hyperbolic region with compact closure and cone angles ≤ 2π, (E, D) a pair of its circle C with D increasing, f ∈ G̃ its lifted holonomy. If D is not onto, f is hyperbolic or parabolic with a fixed point (GX.BlackHole.hyperbolic_or_parabolic_iff). If D is onto, re-cut the first cone point (GX.ConeRecutCircle.IsCircleRecut, HypDegreeHyperbolic.recut_keeps): the new pair is onto, H has fewer singular points, and f becomes κ R̃(2π − θ) κ⁻¹ f, larger. By induction f ≤ δ, strictly if a cone angle is < 2π. So f is elliptic of angle in ]0, 2π[, or δ. No relation between f and the local holonomies is needed, no disc, and singular points on C are allowed. Tools: exists_pair_of_lifted and lifted_of_pair pass between GX.HasLiftedHolonomy (the charts) and IsHypSidePair (f or f⁻¹ according to the sense of D); TheoremGData.ofRegion fills the hypotheses of Theorem G of the 3+1 notes from a region and a circle; relationN_of_half gives (N) for two half-turns when f has a fixed point. A caution: with light-like points on C, f does not see them (two photons: f = δ, and a black hole).
