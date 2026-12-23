---
id: 0380
title: "Local causal closedness of E≥0-manifolds comes from the models, through charts, with no global hypothesis"
kind: fact
created: 2026-12-23
---
« Every point has an open `U` with `≤_U` closed in `U × U` » (the hypothesis of the Geroch engine, DEC-149) is
`Causal.SingularLocallyClosed.exists_opens_closure_le`, at every point of every `E_{≥0}`-manifold, BTZ points included.
It asks one isomorphic chart at each point (`IsoChartsCoverDEC25`): not Hausdorff, not strongly causal.

For another family of models, `exists_opens_closure_le_of_isoChartsCover` asks of each model three facts: `≤` closed on
the whole model, `StronglyCausalOpen`, `CausallyArcConnected`. On a causally convex open `V` of the model, `≤_V` is then
the model's `≤`. The property passes through a `ChartIso` both ways (`closure_le_inter_subset_iff`); the `U` obtained is
convex in the model, not in `M` (0165).

Do not take `U = M`: on `E₀` minus a point of its axis (`CupCapBTZCounterexample.puncture`, strongly causal) the global
`≤` is not closed (`puncture_locally_not_globally_closed`). Try a statement about closed `≤` on this instance first.
