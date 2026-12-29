---
id: 1427
title: Cauchy-compact and Cauchy-maximal E_{≥0}-manifolds: every embedding is onto the components that it meets (GX.EGeZeroAbsMax), and a compact instance with massive lines
kind: pattern
created: 2026-12-29
---
Found by T-btz-egezero-cauchy-abs-max. GX/BTZ/EGeZeroAbsMax.lean, namespace GX.EGeZeroAbsMax. (1) isCauchySurface_image: M, N connected and globally hyperbolic, φ an injective a.e. morphism; the image of a compact Cauchy surface of M is one of N. (2) M Cauchy-compact and Cauchy-maximal, connected or not: use isEAMaximalOver_of_isCauchyMaximal (each component of N meets the image) or, for a BTZ-embedding, isBTZMaximal_of_isCauchyMaximal, which has no condition on N. IsEAMaximal (N connected) is for M connected: for M not connected it can be empty. Never state l.1044 without a condition on the components of N: false_of_isEAMaximalLetter. (3) surjective_of_comp: the components of a Cauchy-maximal spacetime are Cauchy-maximal, for extensions in any universe. (4) Pillow.exists_pillow: ℝ × (ℂ/ℤ[i])/±1, a connected globally hyperbolic E_π-manifold with four massive lines, a time function and compact Cauchy levels; exists_instance_true is Cauchy-maximal. Use them when a statement on Cauchy-compact manifolds needs an instance with singular lines; with six BTZ lines and no massive one: GX.LevelFour.exists_level_four_maximal.
