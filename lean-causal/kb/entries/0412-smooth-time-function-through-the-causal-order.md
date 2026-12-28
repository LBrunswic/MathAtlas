---
id: 0412
title: "A smooth Cauchy time function where no open cone gives `≪`: transfer it through `≤`, and make it a coordinate"
kind: pattern
created: 2026-12-28
---
`Causal.Cone.Time.Transfer`, `Causal.Cone.Time.Slice`, `Causal.Remarks.SingularSmoothTime`.

**Work with `ConePair.ofClosed C`**, whose `≪` is empty: the theorem on cone pairs asks nothing of the open cones. On a BTZ line no open cone fits, and ETT's `≪` is given by none.

**Then change the causality.** Causal curves, inextensible curves and Cauchy surfaces read `≤_U` only, for every open `U` (`Causality.inextensible_congr_causality`, `Causality.isCauchySurface_iff_of_le_eq`); `HasOrder`, on `M` only, is not
enough. A time function also reads `≪`: use `≪_U` inside `≤_U`, `T` strictly increasing along `≤`, and « `x ≪ x` is false », which follows from `J⁻(x) ≠ {x}`, so from the closed cones being nowhere empty (`IsHyperbolic.not_lt_self`).

**Smooth levels without submanifolds.** Make `T` the first coordinate of a chart (`exists_chart_fst_eq`, inverse function theorem on `(t, z) ↦ (T, z)`): only `∂T/∂t ≠ 0` is needed. The second coordinate is kept, so what the old chart read as
`{z = 0}`, here the singular line, is still read so: transversality in one chart. `(1, 0)` is causal in the cylindrical charts of every model, `E₀` included (null there off the line), and `dT > 0` on the closed hull does the rest.

**« Smooth at the line » depends on the structure chosen.** The `T` obtained is smooth in `(t, z)`, and not differentiable on the line in `(t + |z|, z)`, because `∂T/∂t > 0`. Say which structure.

**Pitfalls.** `HasFDerivAt.comp_hasDerivAt` picks the wrong function when the composition is `T (a.symm (t, 0))`: give `l` and `f`. A `▸` in a `HasFDerivAt` rewrites the derivative too.
