---
id: 1209
title: Two de Sitter annuli with conjugate holonomies are isomorphic up to the circles: AnnulusIso.exists_iso, exists_iso_of_conj, exists_iso_of_angle
kind: pattern
created: 2026-12-23
---
Found by T-bbs-ds-annulus-iso. GX/BBS/HSAnnulusIso.lean. Hypotheses: DeSitterSide.Hyps for the two circles of T (signs b, !b) and of T′ (the same b), and f′ = g f g⁻¹, g ∈ G̃, for the holonomies of two pairs (exists_iso) or of the two circles (HasSideHolonomy, exists_iso_of_conj). Conclusion: φ : closure T ≃ₜ closure T′, regions to regions, circles to circles, one element of SO₀(1,2) near each point in every pair of charts (IsAnnulusIso); exists_iso gives also SendsLabels, φ is g on the labels. Light-like points on the circles are allowed; there φ is only continuous. IsAnnulusIso.exists_isIso gives an open partial homeomorphism of record on T (T, T′ open, without singular point, T not empty); IsAnnulusIso.exists_radius the continuous factor between two positive constants on the lifts, which a κ-suspension needs (T open, closure T compact, no singular point in the two closures). HasSideHolonomy A T Z b f holds for one conjugacy class, the same for the two circles (HasSideHolonomy.other). The real angle fixes the class only among elliptic or central f: δᵏ g, g parabolic or hyperbolic with a fixed point, has the angle 2πk too.
