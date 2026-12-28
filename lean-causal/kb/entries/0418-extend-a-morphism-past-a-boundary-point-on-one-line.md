---
id: 0418
title: "Extend a morphism past a boundary point: read it on one vertical line"
kind: pattern
created: 2026-12-28
---
`Causal.Remarks.SingularRestart`, `Causal.CorrespondingSide`, `Causal.VerticalBox` (`prop:Cauchy_non_max`, unmarked).

`U` is a common Cauchy sub-development, `ψ : U → N` a morphism, `p ∈ ∂U` with `J⁻(p) ∩ ∂U ∩ J⁺(S) = {p}`, `q` a cluster point.

1. The vertical line of a chart just below `p` is in `U` (`VerticalBox.exists_line`); it is the singular line if `p` is singular.
2. `ψ(b) → q` as `b → p` in `J⁻(p)` (`CBG.CorrSide.tendsto`), before any extension of `ψ`.
3. `ψ` is one element of the model group near each point of the line, the same along it (`exists_const_along`), and by 2 it
   sends `p` to `q`: this is the germ.
4. It agrees with `ψ` on `O ∩ U` above `S` by rigidity, for a box `O` over a disc inside `U` (`exists_box`).

**Pitfalls.**
- At a BTZ point in the past, `b` just after `p` on the line is in `J⁺(p)`, not in `K⁺(p) = I⁺(p)`. Go through `I⁺(b) ⊆ I⁺(p)`, dense
  in `J⁺(b)`.
- Do not assume that `p` and `q` have the same type. `sing_α(N)` is closed, which gives one direction; pass the condition on `p` to
  `q` and apply the same statement to `ψ⁻¹`.
- Do not use `cor:ext_continue` or `CGHDData.exists_germ`: they follow from the restart.

**One proof for both directions of time.** State it for a causality `C` whose charts have causal vertical lines, and use it for
`C.dual` with the charts upside down (`VertCausal.rev`).

**An instance given by a total map.** `ψ` equal to the identity on `U` and to a constant off `U` is not continuous at `p`, but only
through the junk value `ψ p`: say so.

**Transport of an instance.** To replace the causality of `E₀` by the equal causality of its structure, generalize the open set
first when its proof of openness mentions that causality; or define it by a coordinate, as for `E_π`.
