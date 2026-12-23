---
id: 0364
title: "A union of globally hyperbolic developments of S is globally hyperbolic"
kind: pattern
created: 2026-12-23
---
- `Causality.globallyHyperbolicOn_iSup` (two pieces: `globallyHyperbolicOn_sup`), Hausdorff and second countable: each piece globally hyperbolic, causally arc-connected, with push-up and chronal neighbours, `S` a Cauchy surface of each piece and of each overlap. Do not carry the causality of the union (`hcaus`) as a hypothesis.
- The union must glue (`AbsolutelyMinimalOn`); causal arc-connectedness of the union gives it, that of the pieces does not: `timelikeLineTop_union_counterexample`, a precausality (every causality glues, kb/0014). The overlaps cannot be dropped: `timeCylinder_union_counterexample`.
- To compare `≤` of two developments: `Causality.le_of_le_of_mem_Jplus` (for `A ≤ B`, `z ∈ J⁺_B(S)`, `x ∈ A`, `z ≤_B x` give `z ≤_A x`), then argue along the chains of gluing, not along curves of the union.
