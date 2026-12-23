---
id: 0046
title: "No UGHD: explicit developments from a conformal map, and what an example proves"
kind: pattern
created: 2026-12-23
---
- `WaveData.IsUniqueGHD` is the UGHD of ERS 1802.03020, `:1053`, for any equation; `IsUGHD` is its case on `ℝ × X`. To refute every UGHD use of it only `S ⊆ U`, `u = f₀` on `S` and continuity at one point of `S`, then a family of GHDs that come back arbitrarily near that point with another value: `lineData_exists_ne`, `spiralData_exists_ne`.
- Explicit GHDs of a planar equation: `z = f(ζ)` holomorphic, `ζ = s + iθ`, `u = arg f'(ζ)`, `g(u)(v, w) = Re (e^{-2iu} v w)`, whose pull-back is `|f'|² (ds² - dθ²)`. Compute the right side `F`; it is a function of `(u, du)` for `f = exp` (`F = 0`, the spiral) and `f = sinh` (`lineF`). No local existence theorem and no uniqueness theorem is needed.
- A region `{-k < θ < h(s)}` with `h` 1-Lipschitz and positive is causally convex in the Minkowski plane, and `{θ = 0}` is a Cauchy surface of it: `lineBand_causallyConvexIn`, `linePullTime_isCauchySurface`. `h(s) + h(-s) = π` makes `sinh` injective on it.
- In dimension `d + 1`: `depSlab O a b` with a metric conformal to Minkowski's, `confTime_depSlab`. Choose `g(u, du)` so that the solution metric is conformally flat; this fails for `sinh`, where `(u, du)` does not determine `|cosh ζ|`. There take the product with a Euclidean space, which needs no conformal flatness (0051, `Lorentz.NoUGHDFlat`).
- Pitfall, the hypersurface. Before saying that a conjecture is settled ask whether the failure comes from the equation or from `S`. `WaveData` allows an `S` that winds round, and there uniqueness fails even for the linear wave equation, as the authors say (`:930`): `ers_conjecture_4_81_winding` is of that kind, `ers_conjecture_4_81_line` is not. Read the whole paper for « hypersurface », and look at the figure.
- Pitfall, elaboration: `contDiff_spiralG.comp` with a constant second argument times out; prove smoothness in the first variable alone (`contDiff_spiralG_zero`). In a field of `WaveData` a tangent vector cannot be coerced to `ℂ`: rewrite with `mfderiv_eq_fderiv` and state the goal with `Complex.ofRealCLM X`.
