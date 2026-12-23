---
id: 1051
title: Build an isomorphism between two PosposGlue.Space from homeomorphisms of the two pieces
kind: pattern
created: 2026-12-23
---
Found by T-bbs-pospos-normalisation. Give homeomorphisms f of the M₁ and h of the strips V such that ι₁ ∘ f and ι₂ ∘ h agree on the overlap W (the hypothesis of Causal.Gluing.desc), and the inverse in the same way; then check IsIso locally with GX.PosposIso.isIso_of_eventuallyEq, on ι₁Hom.symm ≫ f ≫ ι₁Hom and ι₂Hom.symm ≫ h ≫ ι₂Hom. Model: GX.PosposNormalisation.isIso_theta.
