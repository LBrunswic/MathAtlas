---
id: 0382
title: "Absolute minimality passes to every open subset under a clopen basis, only to the clopen ones on a Hausdorff, locally path-connected space"
kind: fact
created: 2026-12-23
---
`Causal.NoGluing.MinimalitySubset`, for precausalities (a causality is absolutely minimal on every open set).

- `M` Hausdorff and locally path-connected: an open `U` inherits from every precausality iff it is clopen. The witness
  for a non-closed `U` is `twoTrack`: two disjoint dense tracks in a component of `U`, and a one-way jump allowed only
  in an open set which contains a member of a family `𝒟`. Every cover of `M` has a member that contains one; some cover
  of `U` has none that does. Use it when a boundary point has `U` on one side only (`]0, +∞[`), where the
  transparent-point line does not apply.
- A clopen basis: every open `U` inherits, closed or not. Test a claim about covers on `{0} ∪ {1/(n+1)}` first.

Two sentences are easily confused. « Every cover of `U` is refined by the trace of a cover of `M` iff `U` is clopen »
is true on every Hausdorff `M` (`forall_cover_refined_iff_isClopen`). That a cover of `U` is out of reach does not make
a precausality fail on `U`.
