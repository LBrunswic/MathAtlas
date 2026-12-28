---
id: 0409
title: "A smooth Cauchy time function of a cone field: steep for a proper function, and what it gives"
kind: pattern
created: 2026-12-28
---
`Causal.Cone.Time.*`, `Causal.Cone.Viability` (Bernard–Suhr, arXiv 1512.08410, Theorem 3). `IsSteep C ρ T`: `dT(v) > 0` and `|dρ(v)| ≤ dT(v)` on the cones of `C`. With `ρ` proper it is the paper's « steep with respect to a complete
Riemannian metric », by hand: `ρ` a smoothed distance one way, `g = g₀ + dρ² / 2` the other way. So no Riemannian metric is needed.

**Get one**: `exists_isSteep`, for an open enlargement with a hyperbolic hull and any `C¹` function `ρ`; `exists_contMDiff_isProperMap` gives `ρ`. The pieces are monotone on all of `M`, so the coefficients are chosen
independently, with no induction.

**Use one**: along `≤`, `|ρ y - ρ x| ≤ T y - T x` (`IsSteep.abs_sub_le`), so a causal curve whose `T` is bounded stays in a compact set. Then `C` is hyperbolic (`IsSteep.isHyperbolic`). For closed cones nowhere empty, `T` is a Cauchy
time function and its levels are Cauchy surfaces, for every pair with these closed cones, open cones empty or not.

**Limits without a metric, over a long time.** `exists_coneLe_of_sub_lt`: a bump function `b` at `x₀` has `|db| ≤ a dT` on the cones, so a curve from near `x₀` along which `T` increases by less than `1/a` stays near `x₀`. Cut a curve in
steps where `T` increases by `ε/2`, use local closedness on each, and take the cut points to the limit with an ultrafilter.

**No end points.** The lemmas on inextensible curves ask `J^±(p) ≠ {p}`. For closed cones nowhere empty and nowhere full it is a theorem (`ClosedConeField.exists_ne_coneLe`, Peano for a field of cones), no open cone being needed.
At a point near which the cones are empty it fails, and the constant curve there is inextensible.

**Strong causality is free**: `Causality.stronglyCausal_of_isClosed_le`. **`C^n` functions with given zero and one sets**: `IsFutureSet.exists_step` with the empty cone fields.

**Pitfall.** `T` steep for a `ρ` which is not proper proves nothing: on the plane less a point, `T = t` is steep for Minkowski's cones and `ρ` the restriction of a suitable proper function of the plane, and the field is not hyperbolic.
