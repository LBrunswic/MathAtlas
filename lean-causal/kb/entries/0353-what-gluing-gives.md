---
id: 0353
title: "What gluing gives: causal curves for ≤, and local, invertible morphisms"
kind: fact
created: 2026-12-23
---
- Hausdorff, second countable, globally hyperbolic and gluing on `W`: `x ≤_W y` is realised by a causal curve
  (`Precausality.GloballyHyperbolicOn.exists_causalCurveOn`). Do not ask causal arc-connectedness where only `≤`
  is used. The chronal half fails: `puncturedChronology`.
- The inverse of an injective abstract morphism into a causality that glues is a morphism, and being a
  morphism is local on a source that glues (`IsEMorphismOn.inv_of_glues`, `of_locally`).
- A counterexample without second countability: a long ray makes every curve extensible, so any set is a
  Cauchy surface of that component; a factor ℚ makes `IsRigid` vacuous.
