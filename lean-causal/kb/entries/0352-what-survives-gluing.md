---
id: 0352
title: "Before demoting an object to a precausality, check that it does not glue"
kind: pattern
created: 2026-12-23
---
- `allRelated X` glues iff `X` is preirreducible: a counterexample on a non-Hausdorff space may survive DEC-167.
- To keep on a causality a finding about `allRelated` that speaks of curves, use `pathRelated X`: the same
  causal and inextensible curves, and it glues.
- The order of a linearly ordered space (order topology) glues iff its closed intervals are preconnected.
- A coverage or dependence walk must add the constructors of a structure.
- A def whose hypothesis is a proof it does not use drops the instance binders of the section: write them in
  its signature.
- The restated objects are in the modules `Causal.NoGluing.*`, in the namespace `Causal`: `allRelated X` is a
  precausality, `allRelatedCausality X` the causality of a preirreducible space.
