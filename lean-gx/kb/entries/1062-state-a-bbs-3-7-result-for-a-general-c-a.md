---
id: 1062
title: State a BBS § 3.7 result for a general c and γ₀: AdSBTZData, exists_normal, then rewrite with the image lemmas
kind: pattern
created: 2026-12-23
---
Found by T-bbs-ads-general-geodesic. To state a BBS § 3.7 result for a general space-like geodesic c and a general γ₀, take D : GX.AdSBTZData, then obtain ⟨ζ, hζ, hN⟩ := D.exists_normal and ⟨N⟩ := hN φ₁, and rewrite D.c, D.W, … with ← N.image_c, ← N.image_W, …; on ℬ use N.spaceHomeo (a homeomorphism only: the singular structure is not transported there). To compute ζ for a concrete γ use GX.AdSBTZData.Normal.cosh_zeta.
