---
id: 0007
title: "Smooth dependence of an ODE on the initial point: ODE.contDiffOn_flow"
kind: pattern
created: 2026-12-23
---
- `ODE.flow f U` is C^n on its whole maximal domain (`contDiffOn_flow`), for a C^n field on an open
  set of a Banach space; mathlib at this pin has Lipschitz dependence only.
- Homogeneity of geodesics: `ODE.flow_map` with `A (x, v) = (x, c • v)`.
- The implicit function theorem gives `ContDiffAt` at the base point only. For `n = ∞` apply it at
  every point of the domain instead of shrinking a neighbourhood.
- Composition lemmas on `C(K, E)` fail against an expected type (compact-open against the norm
  topology): `have h := hf.continuousLinearMap_comp L` first, then `exact`.
