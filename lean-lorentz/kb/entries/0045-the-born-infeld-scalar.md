---
id: 0045
title: "The Born–Infeld scalar in 1+1 dimensions: the hodograph map and its solutions"
kind: pattern
created: 2026-12-23
---
- The equation (3.7) of ERS is `IsSolution (BornInfeld.biForm c) (fun _ _ ↦ 0) U Φ`, for `c = 1`, `c = -1` and any `c ≠ 0`, in the coordinates `(x⁰, x¹)`; written out: `isSolution_biForm_iff_expanded`. The functions Φ do not depend on `c`. `biForm_isSubluminal` for `c > 0`; for `c < 0` the time of the Minkowski metric (3.16) is `x¹`, so the package's `IsSubluminal` and `minkowskiForm` do not apply as they are (`minkC_neg_one_swap`).
- A solution: `IsProfile Φ₁ Φ₂`, `IsDiffeoOn (hodograph Φ₁ Φ₂) V U`, then `IsProfile.ers_theorem_3_22`. Its domain is `inMink U`: `U` is in the coordinates `(ξ, η)`, `nullCoord` goes from `(x⁰, x¹)` to them. The metric read on `V` is `IsProfile.ers_lemma_3_27`, a positive multiple of the flat `mhat c`.
- To get `IsDiffeoOn` on a chosen `V`: `Ψ` injective on `V` and `Φ₁'² Φ₂'² ≠ 1` there (`IsProfile.isDiffeoOn_of_injOn`). On the whole plane: `IsProfile.isDiffeoOn_top`, from `Φ₁'² Φ₂'² < 1` and no decay.
- Test profiles with explicit integrals: `gdProfile k = k arctan (sinh x)`, derivative `k / cosh x`, integral of its square `k² tanh`.
- A symmetric form on `ℝ × ℝ` is Lorentzian iff its determinant is negative: `isLorentzForm_iff_det_neg`. A trace vanishes in a null basis on which `T` has no mixed components: `formTrace_eq_zero_of_null`.
