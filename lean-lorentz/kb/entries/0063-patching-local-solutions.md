---
id: 0063
title: "Patching local solutions, and time orientations of g(u, du)"
kind: pattern
created: 2026-12-23
---
- To patch local solutions along a hypersurface, compare radii: give each point `p` a large domain `W p ⊇ ball (3 r p)` with a solution, and a small `O p ⊆ ball (r p)` on which every solution with the data is that one (`WaveData.exists_localDevelopment_forall`). If `O p` meets `O q` and `r q ≤ r p`, then `O q ⊆ W p`: uniqueness on the smaller one is enough. No tubular neighbourhood (`Lorentz/QuasilinearExistence/Patching.lean`).
- « Every component of an overlap meets `S` »: `Causal.Causality.surface_inter_component_nonempty`, for two open sets with Cauchy surface `S` inside a third that has it too.
- `g(u, du)` is time-orientable for `g` Lorentz metric valued, because `(u, du)` has its values in a vector space (`exists_continuous_timelike`). For `g` Lorentzian along the solution only it can fail (`turnG_one_not_timeOrientable`); a subluminal `g`, or one with (4.62), needs nothing.
- A theorem that takes `LocalExistence g F` has a non-vacuous case with nothing assumed: `waveLine_localExistence`. For given data use `HasLocalSolutions`, which is equivalent to the existence of a GHD for `g` Lorentz metric valued.
