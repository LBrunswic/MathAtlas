---
id: 0073
title: "Cauchy surfaces of an open subset, graphs in the Schwarzschild interior, lower bounds of lengths in a hypersurface"
kind: pattern
created: 2026-12-23
---
- A Cauchy surface of an open N ⊆ M: show N causally convex, the surface Cauchy in M, and that a point of the surface comparable to a point of N is in N (`IsCauchySurfaceOn.of_causallyConvexIn_of_related`); then `toSubtype`, and `isCauchyHypersurface_of_isCauchySurface` for Definition 2.12. The surface need not lie in N.
- Graphs {r = f(t)} of `M_int`: `StepData.IsProfile`, |f'| < |D(f)|. In the coordinate r*_int (inverse: `radiusInt`) spacelike is slope < 1; build f there with `plateauFn` (slope at most 2).
- A length from below when the speed is bounded in a region only: `exists_segment_crossing` gives a segment of the curve inside the region, then `arcLength_comp_le` on a slightly smaller one, and a limit.
- A hypersurface with an open set of parameters: take `Sig` an `Opens` of ℝ × S^{d-1}; `mfderiv_opens_val` gives the differential of the inclusion.
- A tube about a curve inside I⁺(y): do not deform the curve. `≪` is open, so a small isometry keeps one point of the curve in I⁺(y), and carries the rest of the curve with it (`intIso`, `exists_rotation_sph`).
