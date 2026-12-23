---
id: 0350
title: "Restating a theorem on precausalities, and checking it says no less"
kind: pattern
created: 2026-12-23
---
- The curve theory (`Causal.CurvesExtend`, `CauchyExtension`, `Inextensible`) compiles unchanged with
  `Causality` replaced by `Precausality`: it uses neither axiom (c), nor openness, nor gluing.
- To check that a restated theorem says no less, compare the types by `isDefEq` at transparency `.all`
  (`campaign/T-abs-gluing-retype/check.lean`); what differs through a structure only is proved by
  `example : type_of% @old := …` with the bridges.
- To check independence from an object to be deleted, walk the constants transitively.
