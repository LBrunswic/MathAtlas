---
id: 0407
title: "Local closedness passes global hyperbolicity and Cauchy surfaces to a narrower causality"
kind: pattern
created: 2026-12-28
---
`Causal.NestedClosed`, `Causal.Cone.Nested`. `C'` is wider than `C`, and `C` is locally closed.

**Global hyperbolicity** (`GloballyHyperbolic.of_nested_of_localLimits`; `C'` globally hyperbolic and tarentin, `M` Hausdorff). To show
that a limit of pairs `x_n ≤ y_n` in a compact `K` is a pair, without a limit curve theorem and without curves: cover `K` by finitely many
compact `V` causally convex for the **wider** causality, each in an open `U` where limits are related. Cut each relation into small steps by
gluing. By convexity the chain leaves `V` once, at `w ∈ V` with `x ≤_U w`; take the limit of the `w` and go on with one set fewer
(`NestedClosed.le_of_mem_closure`). Choose `Q ⊆ int V` and the steps small beside both: then the exit point is off `Q`, and its limit is in
another set of the cover.

**Curves** (`inextensibleNestedOn_of_causallyArcConnected`, every open `W`). The extension by the wider causality gives only a limit point;
local closedness puts it on the curve, and the curve goes on if the point is no causal end. Here the conclusion must be local too
(`NestedClosed.LocalLimitsAt`: limits of pairs of `U` are related **in any given `N`**), because a curve is tested in small open sets. A
limit related in `M` only is not enough unless `C` is strongly causal.

To append a curve at the last point of another: `futureExtensible_of_final_on` with `J` the last parameter
(`NestedClosed.futureExtensible_of_isGreatest`).

For cones: `ConePair.globallyHyperbolic_isCauchySurface_of_subset`; the narrower pair must have no singular point.
