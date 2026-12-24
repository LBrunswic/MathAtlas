---
id: 0392
title: "Limits of causal curves without a limit curve theorem: a diamond of an open V whose closure stays in V is compact"
kind: pattern
created: 2026-12-24
---
`Causal.Causality.GloballyHyperbolicOn.isCompact_diamond_of_closure_subset` (`Causal.ChartReentry`). `W` globally hyperbolic,
tarentin, causally arc-connected, `V ≤ W` any open set, neither causally convex nor globally hyperbolic: if
`closure (C.diamond V s z) ⊆ V`, the diamond is compact. So `J⁺_V(s)` is closed where it is needed, inside a chart, with no
sequence of curves.

**Proof to reuse.** Cover the closure by finitely many diamonds `D i ⊆ V` of `W` (`GloballyHyperbolicOn.exists_diamond_subset`).
Cut a curve of `V` at its last time in one `D i`, then in another: a chain of at most `#i` relations of `W`, each inside one
`D i`, hence a relation of `V` by `Precausality.le_of_diamond_subset`. The points reached in `k` such steps form a compact set
(`GloballyHyperbolicOn.isCompact_Jplus_inter_Jminus`).

**Following a curve back in a chart**: `Causality.le_of_le_of_forall_lt` (closed at the infimum, open since `I⁺_V(s)` is).

**No null geodesic from `s` meets one from `r`** is read as `Disjoint (J⁺_V(s) ∖ I⁺_V(s)) (J⁺(r) ∖ I⁺(r))`. This asks less, and
a first-entry argument (`Causality.lt_of_forall_null`) uses it with no geodesic.

**A chart hypothesis** is best stated on `N`, with `ι` an open embedding and `preimageOpens`: the extension then needs no
causality related to that of `N`. In `image_Jminus_inter_subset_of_pastBoundaryChartData` the causality `C'` of the compactness
may be the one `C₀` of the chart, when `≤` of `N` and of `C₀` agree in the inside: a second, wider cone is not needed.
