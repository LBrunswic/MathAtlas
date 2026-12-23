---
id: 0089
title: "Two causalities on one space: compare them on a basis"
kind: pattern
created: 2026-12-23
---
- To prove two causalities equal: compute both on the members of a basis, then apply `Causal.Causality.eq_of_agree_on_basis` (`Causal.Flat.IsomCausal`). Its two gluing hypotheses are the fields `glues`. No curve of one kind has to be replaced by one of the other.
- In `ℝ × F`, take the convex open sets: segments stay inside, and both relations are the cones (`Lorentz.minkowskiTime_le_iff_of_convex`, `Lorentz.staticCausality_le_iff_of_convex`, and the `lt` forms). On an open set that is not convex the relation can be smaller than the cone restricted to it: in the plane minus the origin, `(-1, -1) ≤ (1, 1)` fails.
- To use a theorem of lean-causal on Minkowski space: `rw [Lorentz.minkowskiTime_causality_eq_minkowski]` for `F = EuclideanSpace ℝ (Fin n)`, `n` the dimension of space; `rw [Lorentz.minkowskiTime_causality_eq_staticCausality]` for any real inner product space `F`. The theorems on `Causal.staticCausality F` ask no finite dimension, except those with `[ProperSpace F]`; a few ask `[CompleteSpace F]` or `[Nontrivial F]`.
- For another `F` of finite dimension: `Lorentz.minkowskiTime_isCausalIso_minkowski` gives a causal isomorphism onto `Causal.minkowski n`; carry the property with the lemmas `Causal.IsCausalIso.…_iff` (`Causal.CausalIsoInvariance`, `Causal.TimelikeHomotopy`).
