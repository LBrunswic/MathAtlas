---
id: 0413
title: "A smooth splitting along a time function: normalise the field, and write the inverse down"
kind: pattern
created: 2026-12-28
---
`Causal.SmoothSplit.Flow`, `Causal.SmoothSplit.Level`, `Causal.Remarks.SingularSplit`, `Causal.OdeDependence.*`.

**Normalise the field.** `Y = X / dT(X)`: then `T(Φ_t x) = T(x) + t`, and the inverse of `ψ(x, t) = Φ_t x` on `Σ = T⁻¹(s)` is `y ↦ (Φ_{s - T y} y, T y - s)`. No implicit function theorem, no « local diffeomorphism and bijective »
(`exists_diffeomorph`).

**Completeness without a metric.** Take any multiple `f • X`, `f > 0`, with a complete flow whose orbits are inextensible causal curves. `T` is Cauchy, so it is a homeomorphism from each orbit to `ℝ`; change the time by its inverse
(`exists_isMIntegralCurve_reparam`).

**Smoothness of the flow.** Global integral curves given one by one are enough (`contMDiff_uncurry_of_isMIntegralCurve`): by uniqueness they are, near time 0, the smooth local flow of a chart (`Causal.ContDiffOn.exists_localFlow`), and the
good times are open and closed. The pinned mathlib has a flow Lipschitz in the initial point, no more.

**The level as a manifold.** Charts: the second coordinates of the charts `(T - s, z)`. Prove that the inclusion is smooth (`contMDiff_val`) and that a map to the level is smooth if it is so in `M` (`contMDiffAt_of_val`), and open no chart again.

**`ψ` for another surface.** `X` causal and not zero is not enough for « local diffeomorphism », even for a smooth Cauchy surface: in the plane with `-dt² + dx²`, take `Σ` the graph `t = f(x)` of a smooth bounded `f` with `|f'| < 1` but at 0, `f'(0) = 1`, and
`X = ∂_t + ∂_x` near `(f(0), 0)`. There `ψ` is a homeomorphism whose inverse is not smooth. `dT(X) > 0`, `Σ` a level of `T`, excludes it.

**Pitfall.** `mfderiv … v` for a real function has type `TangentSpace 𝓘(ℝ, ℝ) _`, where no order nor product is found: use `dAt T ⟨x, v⟩ : ℝ`.
