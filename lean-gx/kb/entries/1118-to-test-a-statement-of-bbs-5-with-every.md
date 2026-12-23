---
id: 1118
title: To test a statement of BBS § 5 with every printed hypothesis, use the suspension of a BTZ-like circle: HyphypNonPositive.btz_hyphyp; the regular HS-torus is not causal
kind: pattern
created: 2026-12-23
---
Found by T-bbs-hypdegree0. btz_hyphyp Δ hC gives a closed connected causal surface, positive in both conventions, with T, H, Z adjacent and H̄ not a disc (H an open annulus), orientation (l.949) being argued and not formalized; the poles are not photons, since B(p, p) > 0 at p̄ (HypDegreeZero.instance_btz). hsTorusQuotient has no singular point, so it is positive for free, but its two regions of dS² contain closed causal curves (hsTorusQuotient_spec; for one of them AnnulusFullTurn.no_ccc_needed_torus). To have H ∩ A.sing ≠ ∅ at little cost, LeafExtended.declareAt A x declares a regular point singular (HypothesesTwo.declareAt): the link is regular, of cone angle 2π, so this is not a cone point of angle < 2π, and has to be said.
