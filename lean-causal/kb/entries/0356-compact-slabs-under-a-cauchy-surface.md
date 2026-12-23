---
id: 0356
title: "Compact slabs under a Cauchy surface, and passing from an open set to its space"
kind: pattern
created: 2026-12-23
---
- compact slabs under a Cauchy surface: compactSlabs_of_isCauchySurface (Hausdorff, second countable; GH, arc-connected, push-up, chronal neighbours) and …On for an open W; do not carry CompactSlabs as a hypothesis when these hold
- from an open W to the space ↥W: CausallyArcConnectedOn.toSubtype, PushUpOn.toSubtype, ChronalNeighboursOn.toSubtype, IsCauchySurfaceOn.toSubtype, globallyHyperbolic_toSubtype; prove at ⊤, then transport
- a `local notation` for (C.restrict W).toSubtype fails its quotation precheck: write the term out
- without global hyperbolicity the slabs need not be compact: chronological Minkowski space, S = {t = 0} (CausalScaffold.CompactSlabsCounterexample)
