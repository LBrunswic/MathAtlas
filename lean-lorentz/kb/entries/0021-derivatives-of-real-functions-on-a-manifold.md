---
id: 0021
title: "Derivatives of a real function on a manifold, and limits at the light cone"
kind: pattern
created: 2026-12-23
---
- The derivative of a real function on M: state inequalities with mathlib's mvfderiv (values in R), HasMFDerivAt for the proof; `mfderiv ... u < 0` has no LT instance, and a type ascription does not help; `(0 : ℝ) < mfderiv ... u` does elaborate (Hypersurface/LevelSet).
- A statement about the relation <=_V q at the limit of <<_V: use the points q' >> q (causality_chronalFutureNeighbours) with the joint continuity of tau, and ge_of_tendsto_of_frequently.
