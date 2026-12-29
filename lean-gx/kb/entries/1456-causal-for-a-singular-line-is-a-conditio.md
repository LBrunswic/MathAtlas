---
id: 1456
title: « Causal » for a singular line is a condition on its link, not its direction: GX.GammaLinkCircle.IsCausalLine
kind: pattern
created: 2026-12-29
---
Found by T-bbs-photon-pair-hole. IsCausalLine is bbsdef:Hcausal: the suspension of the link has no singularity of degree ≥ 4 and no closed causal curve; by isCausalLine_iff, the type is neither .misner nor of degree ≥ 4. So a BTZ-like line, which is space-like, is causal (btz_isCausalLine), as a time-like line and a light-like line of degree 2 are (GX.PhotonPair.isCausalLine_of_lightlike). In a docstring that says « all causal », say so. It does not exclude closed causal curves of the spacetime: GX.BTZExtension.three_lines, GX.PhotonPair.PhotonTriangle.three_lines. In these two theorems only the clause on the lines over v₁, v₂ depends on the triangle; a third use should take their link type as a parameter instead of repeating the 80 lines.
