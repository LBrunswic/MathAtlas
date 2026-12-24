---
id: 1308
title: To move a statement on a double to a glued surface, prove one HS-isomorphism that is a homeomorphism; situation (4) of the classification then comes in one step
kind: pattern
created: 2026-12-23
---
Found by T-bbs-wbh-printed-cut. GX.PrintedCut.example_three_of_homeo (GX/BBS/WhiteBlackCut.lean): from a homeomorphism Φ : M ≃ₜ N with A.IsIso B Φ, B in GX.Thierry.Example B 3 and B.dsPart = univ, A is in GX.Thierry.Example A 3. The links go both ways by GX.SingularHSStructure.IsApexLink.of_isIso, applied to Φ and to its inverse (IsIso.symm); closed causal curves by GX.PosposSurvival.isClosedCausalCurve_comp_of_isIso; the pieces of the regular part by GX.PosposLeafEnds.mem_regPiece_of_isIso; the surface by IsTopologicalSurface.of_homeomorph. For the other situations the regions have to be carried too. To build Φ for a quotient: map one compact fundamental polygon onto both spaces, compare the fibres, and use Continuous.homeoOfEquivCompactToT2.
