---
id: 1123
title: « Onto » passes from the de Sitter side to the hyperbolic side of a circle for IsPositiveGlue, the other way for IsPositive: LightlikeSides.lightlike_two_sides, TwoSides.surjective_of_positive
kind: pattern
created: 2026-12-23
---
Found by T-bbs-lightlike-two-sides. GX/BBS/HSLightlikeSides.lean. At one photon D_S = Λ₋ ∘ D where D ≤ D a and D_S = Λ₊ ∘ D where D ≥ D a, Λ₊ ≤ Λ₋ for IsPositiveGlue, reversed for IsPositive (TwoSides.pointCompare; stated with D, so no orientation of Z is chosen). On the circle, for D increasing, f_S ≤ Γ f Γ⁻¹ or the reverse (holonomy_le, holonomy_ge): the element on the left of s is locally monotone in s, so monotone (Steps.exists_germs). To recall the direction: g y ≤ y on the directions at p moves the photons of one arc towards p, so the de Sitter side makes the smaller turn. With IsPositive, D_S onto does not give D onto: S̄₂ is an example (compiled in lean-gx/campaign/T-bbs-lightlike-two-sides/AUDIT-1.json, not in the library). The two signs are one proof through Le b x y, x ≤ y or y ≤ x according to b.
