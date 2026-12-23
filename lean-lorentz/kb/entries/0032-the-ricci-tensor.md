---
id: 0032
title: "The Ricci tensor and the Ricci-flat class"
kind: pattern
created: 2026-12-23
---
- Metric.riemann and Metric.ricci are on T_x M. To compute them, choose a chart: Metric.dchart_riemann, Metric.ricci_eq_curvatureIn. On a vector space the chart is the identity: find the Christoffel map with eq_christoffel_iff, then curvature_apply and ricciTrace_apply. Models: curvedPlane_ricci, kasner_ricci.
- Signs: R(u, v)w = [∇_u, ∇_v]w - ∇_[u,v] w, Ric(v, w) = tr (u ↦ R(u, v)w); positive on round spheres and on de Sitter space.
- Test a curvature formula in dimension 3 or more, on a metric with distinct factors: in dimension 2 Ric is a multiple of g, and an error of index does not show.
- To move the tensors by an isometric map: IsIsometricOn.ricci_mfderiv_of_finrank_eq (C² is enough). Independence of the chart is the case f = id, so prove one statement for a map between two arbitrary charts.
- The class of the vacuum equation is fun M _ _ _ g ↦ IsRicciFlat M g, with isLocalClass_isRicciFlat and passesToOpens_isRicciFlat. Its local uniqueness, VacuumLocalUniqueness, is vacuumLocalUniqueness (Lorentz/VacuumUniqueness/Local.lean).
- A derivative that must be composed: name it with a type on the model spaces (let D : E →L[ℝ] E' := mfderiv ...). A type ascription is not enough: instances are searched on TangentSpace.
- The maximal development for Ric = 0 is in Lorentz/Ricci/Vacuum.lean: vacuum_exists_isUniversal over a spacetime, vacuum_jetClass_exists_isUniversalIn and vacuum_paperDev_exists_maximal for a first jet, each under VacuumLocalUniqueness: give it vacuumLocalUniqueness.
