---
id: 0429
title: "Prolonging a curve at one end: cut the two-sided chain bound; and a CBG geometry from the short list"
kind: pattern
created: 2026-12-30
---
`Causal.CurvesExtendOneEnd`, `Causal.CBG.ShortGeometry`, `Causal.Model.ShortGeometry`.

**One end only.** `exists_futureInextensible_of_t1_secondCountable`. The chain inheritance at one end needs no second argument on `ω₁`: take the bound of `tailFreeMor_chainsInherit`
and cut it to the union of the images of the chain. A maximal two-sided curve, cut at a parameter, is not enough: with time loops its last part need not be
future-inextensible (the timelike circle).

**A geometry for `cbg`.** Do not fill `Causal.CBG.Geometry` by hand: `ShortGeometry` has no field `sing`, `isMor_sing`, `kPastDense`, `timeFunction`, `absolutelyMinimalOn`, `isMor_corestrict_iff`, and its gluing is along
open subsets; `ShortGeometry.toGeometry` gives the rest. The `sing` it gives is read on the causality (`I⁻` empty). A statement on the types of the singular points
needs the `Geometry` of the model.
