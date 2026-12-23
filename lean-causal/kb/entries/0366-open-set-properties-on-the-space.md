---
id: 0366
title: "A property on an open set W is that property of the space ↥W, both ways"
kind: pattern
created: 2026-12-23
---
- `Causal.OpenSetDictionary`: for `C` on `M`, each property on `W` (arc-connected, push-up, chronal neighbours, tarentin, globally hyperbolic, Cauchy surface, compact slabs, acausal, causally open) is that of `(C.restrict W).toSubtype`: `Causality.…_iff_toSubtype`.
- For `C` on the space `↥W`, read in `M` by `(LocalCausality.ofOpens C).extend`: `LocalCausality.extend_ofOpens_…_iff`. On all of `M`, chronal neighbours fail as soon as `W ≠ M`, and tarentin at every non-isolated point outside `W`: ask the forms on `W`.
