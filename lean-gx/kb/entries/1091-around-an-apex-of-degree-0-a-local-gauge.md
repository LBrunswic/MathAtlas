---
id: 1091
title: Around an apex of degree 0 a local gauge has one vector, a multiple of p: RegionShapes.not_down_near
kind: pattern
created: 2026-12-23
---
Found by T-bbs-ds-region-shapes. GX/BBS/HSRegionShapes.lean. (s, t) ↦ [cos t p + sin t w(s)] = arcPt p (vlift s) t is open for 0 < t < π (arcPt_open), so a function that is locally a gauge around the apex has one vector v on all of ℝ × ]0, δ[. vlift_add_one and smul_arcPt give hol v = v. The holonomy is not 1 in degree 0 (DevData.hol_ne_one_of_degree_eq_zero), and a Lorentz map that fixes two independent vectors is 1 (eq_one_of_apply_eq_self_of_linearIndependent), so v = a p. The sign of the gauge of p along the leaves near the apex is apex_sign: it decreases to the future at .btzFuture and .extremeBTZ true, and increases at .btzPast and .extremeBTZ false.
