---
id: 0386
title: "A causal vector field through the singular lines: glue vertical fields, and its orbits that meet a line stay in it"
kind: pattern
created: 2026-12-23
---
`Causal.Remarks.SingularVecteur`, `Causal.Remarks.SingularFlow` (`lem:vecteur`, `lem:Sigma_separe`).

**Gluing.** At a singular point every chart of `smoothAtlas` is a chart into a model, and two of them differ by a screw
motion, which keeps the vertical vector. So a partition of unity adds there only vectors `(c, 0)`, `c > 0`: the cover needs no
care. Off the lines the condition is « non-zero future causal in every flat chart », which is convex. Use
`exists_contMDiffSection_forall_mem_convex_of_local`. The field may be null (`∂_τ` on `E₀`), so claim nothing chronal.

**Orbits.** Causality of an integral curve is local. At a regular point use the causal chord lemma `chord_le_of_hasDerivAt`: it is
the timelike one for `γ(σ) + εσ(1, 0)`, with `ε → 0`. At a singular point the field is tangent to the line, so solve the scalar ODE
on the line in one chart and use uniqueness of integral curves (`eventually_mem_sing`); a clopen argument gives that the whole orbit
is in the singular locus (`forall_mem_sing`).

**Elaboration.** With `Causal.Splitting` imported, the search for `SMul (Flat.isom 2) (Minkowski 2)` exceeds its budget: declare a
local instance from the `MulAction`.
