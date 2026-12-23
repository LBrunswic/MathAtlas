---
id: 0025
title: "Timelike Cauchy surfaces: slabs, past forms, a test surface"
kind: pattern
created: 2026-12-23
---
- Slabs under a timelike Cauchy surface: IsTimelikeCauchyOn.compactSlabs (and compactSlabs_opens on W); KSide by IsTimelikeCauchyOn.kSide, kSide_dual. To refute a property of such a surface, build a sequence y (i+1) << y i above S that leaves every compact set and apply IsTimelikeCauchyOn.false_of_chain.
- Past forms for the timelike curves: apply the theorem to τ.reverse with IsTimelikeCauchyOn.reverse, IsCommonDevelopment.reverse, and rewrite with reverse_causality.
- A test surface for IsTimelikeCauchyOn that is not a Cauchy surface of ETT: Lorentz.nullStep (a null step in the Minkowski plane). Use it to check that a statement does not use acausality.
- Piecewise C¹ and piecewise smooth curves give the same ≤ and ≪ for a smooth metric: causality_le_iff_leOfClass, causality_lt_iff_ofClass.
