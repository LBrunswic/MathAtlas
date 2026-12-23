---
id: 0088
title: "From timelike curves to chronal curves, up to homotopy"
kind: pattern
created: 2026-12-23
---
- To get the ladder's `future_one_connected` for a C² metric: prove `IsFutureOneConnected`, then `TimeOrientation.futureOneConnected_of_c2` (piecewise C¹ curves) or `futureOneConnected_of_smooth` (piecewise smooth curves). For an open set `W`: `IsFutureOneConnected.futureOneConnectedOn`, from the spacetime `W`.
- To replace a chronal curve by a piecewise C^m timelike one in `W`: `TimeOrientation.exists_isGeodesicChain`. The vertices stay on the curve.
- A homotopy that splits a curve at a moving time σ: write it as one point of one geodesic, with the end `c (max s σ)` and the fraction `(s - a)/(max s σ - a)` (`splitGeodesic`). No pasting along `s = σ`. The fraction has no limit at `σ = s = a`; there the geodesics shrink uniformly in the fraction (`IsCompact.eventually_forall_of_forall_eventually`).
- To change a curve piece by piece: induct on the subdivision of `Causal.exists_subdivision_Icc`, keep the curve equal to the old one on `[t i, 1]`, and compose with `ChronallyHomotopicOn.trans`. Homotopies need not be glued along the parameter of the curve.
- The converse, from chronal homotopies to timelike ones, is not proved: every slice would have to be replaced by a chain, continuously in the slice.
