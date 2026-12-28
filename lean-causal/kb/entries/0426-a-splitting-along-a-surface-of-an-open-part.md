---
id: 0426
title: "Smoothness of a splitting along a surface that lives in an open part; and which singular morphisms are smooth"
kind: technique
created: 2026-12-28
---
`Causal.SmoothSplit.Transverse`, `Causal.Remarks.SingularSmooth.Morphism`, `Causal.Remarks.SingularCBGSmooth` (`theo:CBG`, unmarked).

**Setting.** `N` is an open part of `M`, `Σ` a smooth level of a function `T` on `N`, `φ` a complete smooth flow of `M` transverse to `Σ`, and
`(x, t) ↦ φ_t x` is already a homeomorphism `Σ × ℝ → M`, by the Cauchy property.

**Do not differentiate the homeomorphism.** The hitting time `θ` is continuous and solves `G(y, θ y) = s`, with `G(y, t) = T(σ(φ_{-t} y))`. One
derivative, in `t`, not zero by transversality; `ContDiffAt.eventually_apply_eq_iff_implicitFunction` identifies `θ` with the implicit
function. The foot is `σ(φ_{-θ y} y)`.

**Transversality** comes from carrying cone vectors by the morphism (`isFutureParallel_mfderiv`). State it for charts: the chart pulled back is
a chart.

**Is a morphism smooth at a singular line?** Yes for a local homeomorphism: it is a screw motion. No for a branched one: a map even in
`z` with `|f z| = |z|` is not differentiable at `0`, and this survives every change of coordinates that commutes with the rotations.
The choice of the coordinates at the line has to be the same on both sides.

**`M₀` and its maximal extension are diffeomorphic.** This is no contradiction with a strict extension: both are `Σ × ℝ`. The diffeomorphism
is not a morphism.

**Pitfalls.** `?_` inside the arguments of an `obtain` gives the goals in an order one does not expect: prove the hypothesis first.
Give `g` and `f` to `mfderiv_comp` by name when the composite is a `.trans`.
