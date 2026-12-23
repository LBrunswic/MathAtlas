---
id: 1136
title: A circle of photons beside an H whose completion is not a disc is hyperbolic of degree 0: HypDegreeHyperbolic.circleHyperbolicOfDegreeZero, isHyperbolic_of_pair, isHyperbolic_of_twoSides
kind: pattern
created: 2026-12-23
---
Found by T-bbs-hypdegree0-hyperbolic. GX/BBS/HSHypDegreeHyperbolic.lean. Hypotheses: closure H compact, cone angles ≤ 2π (HypDegreeZero.AnglesLe; positivity in either convention gives it), hypCompletion A H not homeomorphic to the plane. For Z a component of the photons, a circle, without singular point, in closure H: every GX.HasLiftedHolonomy f has a fixed point and is hyperbolic (holonomy_hyperbolic). For every hyperbolic-side pair (E, D), singular photons of any degree allowed on Z: isHyperbolic_of_pair. Under GX.LightlikeSides.TwoSides a pair exists: isHyperbolic_of_twoSides. The contrapositive is isOpenDisk_of_parabolic: closure H compact, cone angles ≤ 2π and a pair whose holonomy is parabolic with a fixed point give IsOpenDisk (hypCompletion A H). « H is not a disc » is not enough: completion_needed. A pair exists beside every de Sitter region, no photon being of degree ≥ 4: HypDegreeLightlike.exists_isHypSidePair, and the printed proposition is HypDegreeLightlike.hyperbolicOfDegreeZero_of_photonCircle.
