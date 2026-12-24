---
id: 1217
title: A smooth Lorentzian metric in lean-gx: MetricDomination.LorentzMetric; build one as a pull-back with contMDiff_pullback
kind: pattern
created: 2026-12-23
---
Found by T-bbs-metric-domination. GX/Lorentz/MetricDomination.lean. LorentzMetric I X takes any model with corners, so Circle × ℝ with its mathlib structure (𝓡 1).prod 𝓘(ℝ, ℝ) is allowed. The smooth clause of a metric induced by a smooth map φ : X → F from a constant form B on a vector space F is contMDiff_pullback B hφ, with val := pullbackForm B φ and pullbackForm_apply (by rfl); on F itself it is contMDiff_const_form B. The signature clause is, in finite dimension, one minus sign and no zero sign (signature_iff). For a product target ℂ × ℝ, HasMFDerivAt.prodMk needs rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] first.
