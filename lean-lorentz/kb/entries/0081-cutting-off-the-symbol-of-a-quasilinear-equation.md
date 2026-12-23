---
id: 0081
title: "Cutting off the symbol of a quasilinear equation, and equations with conformal metrics"
kind: pattern
created: 2026-12-23
---
- To make g(du) = m + du ⊗ du Lorentzian for every du: multiply the square by a smooth weight ψ(y), y = -m⁻¹(du, du), with ψ(y) y < 1 (`BornInfeld.cutWeight`, `cutG`). It stays subluminal, because m plus a non-negative square is: no estimate of cones is needed.
- Normalise by the inverse: `cutG` is `m + ψ du ⊗ du` divided by minus its determinant, `1 - ψ(y) y > 0`, so that its inverse matrix is the printed symbol where nothing is changed (`cutG_inv`, `cutSymbol_eq`).
- With F = 0, an equation multiplied by a positive function of du has a conformal metric and the same developments: `WaveData.conformal`, `WaveData.IsGHD.conformal`. The comparison is asked along the solution only.
- Before a statement on a region of du, compute where the solutions are: here det g̃⁻¹ < -1 on their whole domains, so no domain has to be shrunk (`det_biSymbol_solution_lt`).
- A disconnected overlap of two developments means something for connected domains: put the connectedness in the statement.
