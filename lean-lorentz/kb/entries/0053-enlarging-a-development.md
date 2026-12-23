---
id: 0053
title: "Enlarging a development, the union of two, and maximal developments"
kind: pattern
created: 2026-12-23
---
- To enlarge a development `A` inside a larger one near its frontier, with no metric and no slice of your own: `Causal.Causality.exists_enlargement` (`Lorentz/GluedRestart/Extension.lean`). It gives the point `p` first, then an enlargement in every neighbourhood of `p`; so choose the neighbourhood after `p`.
- The union of two GHDs of one function `u` is a GHD when their intersection is one: `WaveData.IsGHD.sup`. The time orientations need not agree. For two functions that agree on the overlap, glue first (`Causal.glueSolutions`, `IsGHD.congr`).
- The domain of a GHD of data on a connected `S` is connected: `WaveData.IsGHD.isPreconnected_domain`.
- (4.83) in a proof: `PrintedBoundaryAt.oneSidedAt` gives small neighbourhoods with a connected trace on `U₁`; then `Causal.Causality.inter_subset_connectedComponentIn` puts the trace in the component of the overlap. Shrinking a neighbourhood does not keep the trace connected.
- A maximal GHD with a short proof: a metric whose cones contain Minkowski's for all values of `u`, and `S ⊆ {t = 0}`; `SlopeTimelike.line_mem` bounds every GHD of the data (`wideData_le_cone`). Its limit: such an equation has a field (4.62), so Corollary 4.71 already gives uniqueness.
- Not to be confused: `Lorentz.Quasilinear.WaveData.IsMaximalGHD` (ERS, domains in one `ℝ^{d+1}`), `Lorentz.IsMaximalGHD` (Sbierski, up to isometry), `WaveData.IsUGHD` and `IsUniqueGHD` (ERS `:1053`).
