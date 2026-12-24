---
id: 0389
title: "A continuous map locally monotone off a closed set is so on it: relations of the set as limits; and offSing, the test of a claim made under (a), (b), (b′)"
kind: pattern
created: 2026-12-23
---
`Causal.Remarks.BranchedMorphisms` (`rem:hypotheses_proposition_prop_gx`, unmarked).

**Across a closed set `Z`.** Let `f` be continuous and locally monotone for `≤` off `Z`. It is so at a point of `Z`
(`locMonoAt_of_axisApprox`) when the source is causally arc-connected and
- `≤` of the target is locally closed there (`SingularLocallyClosed.exists_opens_le_of_mem_closure`, 0380);
- a relation between two points of `Z` is a limit of relations off `Z` (`AxisApprox`; it passes through a `ChartIso`).

Cut a causal curve at its first and last hits of `Z`; nothing is asked of the hits between. The `≪` half is then free
if the target is causally plain with push-up and `f` is open at the points of a dense set (`weakMorphism_of_locMonoAt`).

**The shape of `f⁻¹(Sing)`** for an a.e. `(G,X)`-morphism `f`. Do not classify coverings. Take a function of the model
that the regular charts read as one function `F` of `X`, invariant by the holonomy: `(t, r)` on `E_κ`, `r` on `E₀`. Near a
regular point one `g ∈ G` reads it (`Gauge.local_form`), since a portly set meets a connected open set in a connected
set. At a singular point of the source the preimage may be several half-lines meeting there: do not assume a standard
covering.

**Before proving a claim made « under (a), (b), (b′) »**, try it on `offSing D`, the causality of the curves which avoid
the singular locus: it satisfies all three, and it glues. (b) prescribes the causality of a model on its regular part only.
A claim that fails there needs something of the paper's own causalities, and is to be stated for `E_{≥0}`-manifolds.
