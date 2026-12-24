---
id: 0399
title: "A map open off a thin set is open across it: countable fibres and connectedness, with no degree and no covering"
kind: pattern
created: 2026-12-24
---
`Causal.Remarks.BranchedOpen` (`isOpenMap_of_isAEMorphism`; `rem:hypotheses_proposition_prop_gx`, unmarked).

**`nhds_le_map_of_thin`.** Let `f` be continuous, and open at the points near `x` off a closed set `Z` with dense
complement. It is open at `x` if
- the fibre of `f x` is countable near `x`: spheres of all radii but countably many avoid it, so `x` has small compact
  neighbourhoods `B` with `f x ∉ f(∂B)` (`exists_compact_nhds_of_countable`; discreteness is not needed);
- `f(Z)` meets each slice `{t} × ℂ` of a chart into `ℝ × ℂ` in at most one point: then it does not disconnect a box
  (`isPreconnected_box_diff`), and off it `f(B)` is open and closed.

It is a fact of dimension 3: a line in a box of `ℝ × ℂ`. In `ℝ × ℝ` the complement is not connected.

**Where the thinness comes from.** A weak morphism sends pairwise related points to pairwise related points, and related
points at the same time are equal: so `f(Sing M)` is thin without knowing `f` near `Sing M`. Crossing branch lines and
cone angles above 2π need no care.

**What causality does not give.** At a BTZ point nothing causal forbids `f` to be constant on a piece of the null axis:
use the developing map. One `g ∈ G` reads `f` on a slit neighbourhood (`Gauge.local_form_on`), and the values on the
axis are limits along the slit (`fibre_of_btz`).

No separation of `M` or `N` is used: compact sets live in the source of one chart, their images in that of another.
