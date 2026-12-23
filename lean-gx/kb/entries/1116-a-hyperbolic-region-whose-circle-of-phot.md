---
id: 1116
title: A hyperbolic region whose circle of photons is not of degree 0 is a disc, cone points allowed: HypDegreeZero.isOpenDisk_of_surjective, isOpenDisk_of_not_degreeZero, isOpenDisk_of_adjacent
kind: pattern
created: 2026-12-23
---
Found by T-bbs-hypdegree0. GX/BBS/HSHypDegreeZero.lean. Hypotheses: closure H compact, cone angles ≤ 2π (HypDegreeZero.AnglesLe; « some link » and « every link » agree, anglesLe_iff; positivity in either convention gives it, anglesLe_of_isPositive). With a hyperbolic-side pair (E, D), D onto: IsOpenDisk H, frontier H = Z, hypCompletion A H = H, light-like points on Z allowed. For Z without singular point use circleOfDegreeZero or its direct form isOpenDisk_of_not_degreeZero; beside a de Sitter region T with closure T ∩ A.sing = ∅ and no closed causal curve in T, isOpenDisk_of_adjacent (M compact). If H or H̄ is not a disc, exists_fixed_of_pair gives the fixed point of the holonomy of any pair. Only « of degree 0 »: that the circle is hyperbolic and not parabolic is in GX/BBS/HSHypDegreeHyperbolic.lean (HypDegreeHyperbolic.circleHyperbolicOfDegreeZero, isHyperbolic_of_pair), and needs that H̄, not only H, is not a disc.
