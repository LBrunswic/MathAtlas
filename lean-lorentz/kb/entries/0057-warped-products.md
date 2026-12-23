---
id: 0057
title: "Warped products `g_B + r² h`, the product manifold, and the round sphere"
kind: pattern
created: 2026-12-23
---
- `open scoped Lorentz.WarpedProduct` gives `ChartedSpace (E × E') (B × F)`; mathlib's instance has the model `ModelProd E E'`, and the two do not meet. Do not `open` the namespace: `contMDiff_fst`, `mfderiv_fst` are mathlib's names too. A differential with values in `E × E'` as a vector space uses `hasMFDerivAt_prodMk_space`, with values in `B × F` `hasMFDerivAt_prodMk`.
- If `B` and `F` are both vector spaces, `warpedMetric` has the product charts, and Lean expects those of the vector space: a type mismatch. Use `TimeOrientation.IsWarpedProductWith τN τB π p r h`, where `N` has any charts; `IsProductWith.isWarpedProductWith` gives it for a Euclidean fibre.
- `(a, b)` is future causal iff `a` is and `r² h(b, b) ≤ -g_B(a, a)`. So `≤`, `≪` and timelike curves project to `B`; a non-relation in `B` gives one in `B × F`, a relation in `B` lifts to every slice `B × {q}`.
- To show that a map sends `≤` to `≤` no isometry is needed: `TimeOrientation.le_map_of_cones`, `lt_map_of_cones`, `IsPiecewiseTimelike.map_of_cones` ask that the differential send future vectors to future vectors.
- Regularity of a metric on a product: by its coefficients. `formIn` in a product chart is `sumForm (g_B part) (r² • h part)` (`formIn_warpField`), and `contMDiffAt_form_iff` passes between C^m of the section and C^m of `formIn`.
- `roundMetric V n` needs `[Fact (finrank ℝ V = n + 1)]`; for `S^{d-1}`, `V = EuclideanSpace ℝ (Fin d)`, `n = d - 1`. `n = 0` is allowed: two points, and a statement « for every `n` » must hold there.
- Global hyperbolicity is known for a Euclidean fibre and `r = 1` only (0051).
- Pitfalls: with `open ContDiff`, `ω` is a token and cannot name a point of the sphere. `diffAt V K f x` and `formAt` keep a `TangentSpace` out of statements where `NormedAddCommGroup` is searched. `contDiff_gram.comp` times out: use `contDiff_gram_right`.
