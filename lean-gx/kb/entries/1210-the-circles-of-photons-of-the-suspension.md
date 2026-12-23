---
id: 1210
title: The circles of photons of the suspension of a circle of cone angle θ over a time-like point have the holonomy x ↦ x + θ/2π: AnnulusIso.hasSideHolonomy_susp
kind: pattern
created: 2026-12-23
---
Found by T-bbs-ds-annulus-iso. GX/BBS/HSAnnulusIso.lean, every θ > 0 and both signs, for a circle of photons Z with DeSitterSide.Hyps. The real angle (GTilde.angle, δ = 2π) of the circle of photons is the cone angle; the link of the cone point has twice the cone angle (GammaLinkCircle.coneAngle_eq_half), so do not carry its factor 2 to the circle of photons. Proof: DevData.exists_angle gives the angle Φ of the lift w(s), Φ(s + 1) = Φ(s) + c, |c| = coneAngle; the photon of sign ± on the half-line s has the frame coordinates (±1, e^{iΦ(s)}), so its label is Φ/2π, plus 1/2 on the past side (rayNormalize_photon, arcPt_mem_bdPiece_iff). If c < 0 the pair is run backwards (isSidePair_reverse). iso_suspension compares the sphere of bbslem:surgery_key with these suspensions.
