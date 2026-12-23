---
id: 0029
title: "A causality on an open set, read in the ambient space"
kind: pattern
created: 2026-12-23
---
- To have a property on an open W ⊆ M for the ambient reading of a causality of W, prove it on the space W and carry it by Causal.LocalCausality.extend_ofOpens_*_iff; for any causality C of M, Causal.Causality.*On_iff_toSubtype. For a metric on W: Lorentz.TimeOrientation.ambientCausality_*.
- Use the forms on W (TarentinOn W, ChronalNeighboursOn W): ChronalNeighbours on M is false for W ≠ M, and Tarentin too if a point outside W is not isolated.
- Two causalities of M agree on W iff their (·.restrict W).toSubtype are equal (restrict_toSubtype_eq_iff): rewriting with that equality transfers every property on W at once.
- A development for the ERS theorems of lean-causal: Lorentz.Quasilinear.ambient_facts_of_contDiffOn, third part.
