import Lorentz.WarpedProduct.Examples

/-!
# Warped products `(B × F, g_B + r² h)`

Programme target T-lor-warped-product (`programme/roadmap.toml`; layer 3, model `smooth-lorentz`). **No label is marked.**

`g_B` a time-oriented Lorentzian metric on `B`, `h` a Riemannian metric on `F`, `r : B → ]0, ∞[`, all continuous.

| file | what |
|---|---|
| `WarpedProduct.Manifold` | the manifold `B × F` modelled on `E × E'` (scoped instances) |
| `WarpedProduct.Metric` | `warpedMetric`, `warpedTime`; C^m, locally Lipschitz and continuous data |
| `WarpedProduct.Projection` | `TimeOrientation.IsWarpedProductWith`: future causal and timelike vectors, `≤`, `≪` and timelike curves under the projection to `B`, slices |
| `WarpedProduct.Product` | the same on `B × F`; products of isometries; conformal warped products |
| `WarpedProduct.Sphere` | the round metric of `Sⁿ`, analytic; its rotations |
| `WarpedProduct.Static` | `-dt² + a(t)² h` and `-dt² + h` |
| `WarpedProduct.Examples` | the Schwarzschild exterior over `S²`, an FLRW metric, a Lipschitz scale factor |

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
