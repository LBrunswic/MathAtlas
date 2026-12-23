---
id: 0381
title: "Causal plainness is local, K⁻(x) = I⁻(x) is not: it depends on the whole past of x"
kind: fact
created: 2026-12-23
---
On a T1 space an open set is causally plain iff `M` is so around each of its points
(`Causality.causallyPlainOn_iff_forall_plainAround`, `Causal.LocalPlainness`). But `K⁻(x)` and `I⁻(x)` are sets of the
whole past: at `0` on `halfChronoLine`, plain on `]-1, ∞[`, they are `]-∞, 0[` and `]-1, 0[`.

- What suffices at `x ∈ Z⁻` is `J⁻(I⁻(x)) = I⁻(x)` (`Jminus_density_iff_of_passe_coherent`). Plainness around every point
  of `cl J⁻(x)` gives it (`Kminus_eq_Iminus_of_plainAround_past`); the closure cannot be dropped in general
  (`gapLine_closure_needed`, a line that is not tarentin); it can if `J⁻(x)` is closed or `M` is causally arc-connected.
- A relation `q ≤ y` with `y ≤ x` is one of every open set containing `cl J⁻(x)`, by gluing with the cover
  `{V, (cl J⁻(x))ᶜ}` (`le_of_closure_Jminus_subset`): no curve is needed.
- `CausallyPlainOn.congr` carries plainness between two causalities with the same relations on the open subsets of `W`: a
  line with a bad point inherits it from the timelike line away from that point.
