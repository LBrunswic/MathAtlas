---
id: 0012
title: "The exponential map: Metric.exp and its API"
kind: pattern
created: 2026-12-23
---
- Pass to a chart by `exp_eq_expIn` and `mem_expDomainIn_iff`. Short geodesics between near points,
  uniformly in the base point: `exists_uniform_normal_ball`. Choose the neighbourhood `W` first.
- A C^m local diffeomorphism between manifolds, `m = ∞` included: give the chart expression as an
  `OpenPartialHomeomorph` and use `isLocalDiffeomorphAt_of_extChartAt`; the C^m inverse on a whole target is
  `exists_openPartialHomeomorph_of_contDiffOn`.
- Vectors at base points that are only propositionally equal: state the equality in `TangentBundle`, and
  rewrite the base point by a lemma `∀ r, r = x → (⟨r, v⟩ : TangentBundle _ _) = ⟨x, v⟩`.
