---
id: 1119
title: The developing map from the de Sitter side is onto when T has no singular point and frontier T no isolated photon: DeSitterSideFullTurn.full_turn
kind: pattern
created: 2026-12-23
---
Found by T-bbs-ds-side-full-turn. GX/BBS/HSDeSitterSideFullTurn.lean. For every de Sitter-side pair (E, D) of T, Z, b; light-like points are allowed on Z and at the other ends of the leaves, and no circle is asked there. From h : Hyps A T Z b use IsSidePair.surjective hP h hTs hiso; from the separate hypotheses full_turn, or hyps_of. When T is an annulus, hiso comes from AnnulusSides.dsRegion_other_boundary_component, after the extreme BTZ-like end is split off: with one the conclusion can fail (isolated_needed). If Z has no singular point, isSidePair_iff_isDev and circleOfDegreeZero_iff turn the result into « Z is not of degree 0 » for the HS-charts, even if the other circle has light-like points. The steps are stated for Between, which AnnulusFullTurn.Fibred implies.
