---
id: 0102
title: "An inextendibility theorem: its setting, its strongest form apart, and a case where a hypothesis fails"
kind: pattern
created: 2026-12-24
---
- `IsPastCkInextendible` quantifies over the extensions, and `IsExtensionOfClass` contains hypotheses on the spacetime itself. So the theorem concludes a conjunction: `IsSettingManifold`, the dimension, `IsCkMetric 2`, the inextendibility (as in 0093).
- Keep every printed hypothesis in the theorem of record, also one that the proof does not use: name it `_h` and say so in the docstring. The stronger form is a second theorem (`flrwHyp_isPastCkInextendible`).
- Ask which hypotheses imply another. In Theorem 1.6 of 2312.07443 `a → 0` and `a(t) exp ∫_t^1 dt'/a → ∞` give « no particle horizons » (`noParticleHorizons_of_growth`). This is a redundancy, not an error.
- For a hypothesis that cannot be dropped, give a spacetime of the same type and time orientation that has all the others and fails the conclusion: `a(t) = t`, the light cone of Minkowski space (`sbierski_theorem_1_6_sharp`). « Cannot be dropped » is not « necessary ».
- To make such an extension: `milne_isIsometricMap` with `coneDiffeo` for the embedding, `exists_lift` and `mem_futureBoundary_of_isPiecewiseTimelikeCurve` for the boundary point (`Lorentz/FlrwHyperbolicInextendible/Milne.lean`).
- For another spacetime with a Cauchy time function, `pastBoundary_eq_empty_of_long_slices` leaves one thing to prove: the curves of the early slices, off `J⁻(q)`, between two past-inextendible curves with futures not comparable, are long.
