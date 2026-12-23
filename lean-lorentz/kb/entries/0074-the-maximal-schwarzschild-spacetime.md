---
id: 0074
title: "The maximal Schwarzschild spacetime: its regions, its isometries, and the ends of its timelike curves"
kind: pattern
created: 2026-12-23
---
- The spacetime is `Schwarzschild.Maximal d m c`, points ((u, v), θ), with `maxMetric hc`, `maxTime hc`, `hc : 0 ≤ c`, c the zero of r^*. For the printed formulas in d = 3 take `IsPrintedNormalisation m c` (`exists_normalisation_three`): H = {uv < 1} (`kruskalBound_three`), coefficient (16m³/r) e^{-r/2m} (`kruskalCoef_three`).
- Vectors of the plane: future timelike is a, b > 0 (`kruskalTime_isFutureTimelike_iff`). Along `≪`, u and v increase (`max_lt_of_lt`).
- Regions: I is the image of `maxExt`, II of `maxInt`, IV of `maxSwap ∘ maxExt`, III of `maxNeg ∘ maxInt` (`range_maxExt`, …). Each is an extension of Definition 2.15 (`maxExt_isCkExtension`, …). For IV use the swap (u, v) ↦ (v, u), which keeps the time orientation, and not (-u, -v), which reverses it. `maxNeg` is the time reversal for « without loss of generality future directed ».
- v^* on region I: `vStar_maxExt`.
- The end of a future inextendible timelike curve: `max_cases`. If only u and v are known to converge in H: `max_futureExtendible`; the angle converges since |θ(t) - θ(s)| ≤ K((u + v)(t) - (u + v)(s)) (`norm_angle_sub_le`).
- Maps between open sets of vector spaces: `contMDiff_opensMap`, `mfderiv_opensMap`, `isIsometricMap_opensMap`; give F and F' explicitly. Products over two bases: `WarpedProduct.isIsometricMap_prodMap_of_base`, `preserves_prodMap_of_base`; orientations compose by `PreservesTimeOrientation.comp`.
