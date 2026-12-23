---
id: 0051
title: "Products with a Euclidean space: global hyperbolicity without limit curves"
kind: pattern
created: 2026-12-23
---
- `TimeOrientation.IsProductWith τN τM π f` (`Lorentz/NoUGHDFlat/Product.lean`): `N` is `M × F` with `g_M + |df|²`, `F` Euclidean, given by its two projections. State a product this way and not on `M × F` with the product charts: `ModelProd E F` and `E × F` do not mix well, and an open set of a vector space is then a product at once. For `W × F`, `W` open in a vector space, use `euclProdTime_facts`. For a fibre that is a manifold, or a warping function, see 0057.
- It gives global hyperbolicity, the Cauchy surface `π⁻¹(S)` for ETT's causal curves and for the piecewise C^n timelike curves. Needed: finite dimensions; `M` globally hyperbolic, Hausdorff, second countable; `g_N` of class C², `N` of class C³; `S` a Cauchy surface for ETT's causal curves. Not needed: `M` connected, or bounds on `g_M`. Only a Euclidean fibre is done; the classical statement has any complete Riemannian one, and a converse.
- Without a metric: `HasBoundedFibres C D π f` for two causalities. The one estimate is local: near each point of the base `‖f y - f x‖ ≤ φ (π y) - φ (π x)` along `x ≤ y`. `exists_cone_bound` gives it from `-g(v, v) ≤ ℓ(v)²` on the future cone.
- The step that replaces limit curves is `exists_forall_mem_of_sub_lt`: on a compact set of pairs where a time function increases strictly off an open neighbourhood `O` of the diagonal, a small increase puts the pair in `O`. So a relation in a compact set is a chain of at most `n` short ones, `n` uniform; bounds add up and limits pass by an ultrafilter (`le_of_mem_closure`), given that `≤` is locally closed (`isLocallyClosedLE_causality`, by convex neighbourhoods).
- To pass an example for (4.61) from the plane to `ℝ^{d+1}`: `g(u) + |dw|²`, `F` on the restriction of `du` to the plane, `u` independent of `w`; `formTrace_prod`. The competitors of a UGHD need not be products: the argument uses one point of `S` and continuity (`flatLineData_exists_ne`).
- Pitfall: `contDiff_lineG.comp (contDiff_id.prodMk contDiff_const)` times out; use `contDiff_spiralG_zero`. Pitfall: `exists_between` or `prodForm` in namespace `Lorentz` hides the root name, or clashes with `Lorentz/HyperbolicSystem`.
