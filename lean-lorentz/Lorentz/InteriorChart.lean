import Lorentz.InteriorChart.Theorem

/-!
# Steps 1.4, 1.5 and the end of Step 1 of Theorem 4.11 of Sbierski 1507.00601

Programme target T-loc-schw-interior-chart (`programme/roadmap.toml`; layer 3, model `schwarzschild`). **No label is marked.** Source: Sbierski, arXiv 1507.00601, proof of
`schwthm:Inex` (Theorem 4.11), `papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`.

* `InteriorChart.Cones`: the double cone of opening `6/7`. `InteriorChart.Separation`: Step 1.5. `InteriorChart.Chart`: `I⁺(γ(-μ))` in the chart. `InteriorChart.Theorem`: the chart `ψ̃`,
  **`Lorentz.Schwarzschild.InteriorExit.exists_stepOneChart`**.

Theorem 4.11 is proved by contradiction. `Chart` and `Theorem` assume the set-up `InteriorExit`, which the theorem says does not exist: they are steps of that proof, not facts on an existing object. `Cones`
and `Separation` do not depend on it.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/
