---
id: 0035
title: Lifting density through a finite central cover
kind: pattern
created: 2026-12-09
---
Found by T-egf-spectral-gap-so3 (`EGF.dense_closure_of_su2ToSO3`).
- Let H be the closure of the subgroup the lifts generate. ρ(H) is compact, hence closed, and
  contains a dense subgroup, so ρ(H) = SO(3). Then every U is in H or U · (−1) is.
- If −1 ∉ H, the complement of H is the preimage of H under right multiplication by −1, so H is
  clopen. Connectedness (`EGF.instConnectedSpaceSU2`, by `Function.Surjective.connectedSpace` on the
  Euler angles ℝ³ → SU(2)) gives H = SU(2), with no need to add −1 to the generators.
