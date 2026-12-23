---
id: 0064
title: "The unique maximal development: connected overlaps, and cones that turn"
kind: pattern
created: 2026-12-23
---
- For `S` connected, a GHD that contains every GHD of the data exists iff one GHD exists and the domains of any two have a connected intersection: `WaveData.exists_isUMGHD_iff` (`Lorentz/UniqueMaximalGhd/Theorems.lean`). Prove the connectedness (Lemmas 4.70, 4.72), not the agreement of the values.
- For one set of data, agreement on the overlaps is not enough: `coreData_no_isUMGHD` (`LorentzValued.lean`). All GHDs are restrictions of one `u`; two domains go round an axis from the two sides and meet again.
- To make an example with a prescribed `u`: let `g` depend on `du` only and define `F(du)` by the trace, so that `u` solves on the whole space. Then every GHD of its data is a restriction of `u`, by `WaveData.eqOn_of_solves`. A linear term `w` in `u` and a factor `∂_w u` in `F` give `F(0) = 0`.
- Cones that turn once round a circle, with `g` Lorentzian for all `du`: in the plane the turning cannot be undone at `du = 0`; with a third dimension the timelike direction tilts to the axis (`coreG`).
- A form that depends on a parameter: `|·|² - 2 ⟨n, ·⟩²/|n|²` is a Lorentz form with timelike direction `n`, and is its own inverse for the Euclidean metric. This makes `raise` and the trace explicit.
- A metric equal to `euclProdMetric` on the domain: prove `metric k = euclProdMetric …` by `Metric.ext_form`, `rw` with it in `∃ σ : TimeOrientation (metric k), …`.
