---
id: 0014
title: A causality glues; an object that does not is a precausality, and refutes nothing about spacetimes
kind: pitfall
created: 2026-10-29
---
Since T-abs-gluing-field (DEC-167, DEC-308) `Causality` has the field `glues : toPrecausality.Glues`.

- To build one: write its precausality `fooPre`, prove `fooPre_glues` (kb/0369, 0372, 0362, 0360), pass it as the field.
- Every causality has `C.absolutelyMinimalOn W` and `C.absolutelyMinimal`: pass them where a theorem still asks for them.
- One global relation restricted to each open set (`Precausality.ofRelation`) glues only on the diagonal of a Hausdorff
  space: it is no causality. A witness of that kind is a `Precausality` with `OpenChronology`, and its theorem says so
  (`Causal.NoGluing.*`, DEC-309).
- Two causalities equal near every point are equal (`LocalIsomorphism.unique`, `eq_of_agreeOn_locally`).
