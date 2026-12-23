import Lorentz.FlrwCausal.Sphere

/-!
# FLRW spacetimes: Cauchy slices, and Proposition 3.6 of Sbierski 2312.07443

Programme target T-loc-flrw-causal (`programme/roadmap.toml`; layer 3, model `flrw`). **No label is marked**: the paper has no ledger. Source: Sbierski, arXiv 2312.07443, Proposition 3.6, quoted by the
lines of `references/sbierski/text/sbierski2023c.txt`.

* `FlrwCausal.Curves`: how far causal curves go. `FlrwCausal.Cauchy`: the slices are Cauchy surfaces; the past without particle horizons. `FlrwCausal.Sphere`: `K = +1`,
  **`Lorentz.WarpedProduct.flrwSphere_prop_3_6`**, **`flrwSphere_condA`**, **`flrwSphere_condB`**.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
