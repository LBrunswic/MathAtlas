---
id: 0421
title: "Points without chronological past are only added below: descent, and how to enlarge a development by them"
kind: pattern
created: 2026-12-28
---
`Causal.BTZCauchyMaximal`, `Causal.BTZCauchyMaximal.Descent`, `Causal.Remarks.BTZCauchyMaximal`. `C.noPast = {x | I⁻(x) = ∅}`: the BTZ points of a
singular flat spacetime.

**The descent.** `A ≤ B` open, `B ∖ A ⊆ C.noPast`. If `A` is globally hyperbolic, or only has a Cauchy surface, `A` is a future set in `B`
(`mem_of_le_of_globallyHyperbolicOn`, `mem_of_le_of_isCauchySurfaceOn`; push-up, arcs, `I⁺(x) ≠ ∅`). So an extension by such points is causally
convex, and its relations are those of the larger space. Method: the first exit `z` of a curve (`exists_first_exit`), then a chronal curve
from `z`, which is outside `C.noPast` at once, and a compact diamond, or the acausality of the surface.

**To meet a Cauchy surface** with a curve that enters `W` at its first point: `exists_mem_of_leave`.

**To enlarge a development**, use `J⁻(S) ∖ C.noPast` or `J⁻(S)`, and prove `J⁺(S)` closed only (`BTZTower.isClosed_Jplus`). `J⁻(S)` closed is not
given by the general theorems when points have no past.

**To test a theorem on maximality**, exhibit its hypotheses true together, and each one alone with the conclusion false.

**A conjecture of the author is behind this** (arXiv 1605.05530, `BTZ_HAL_1.tex:1455`). These files give its causal part; `Causal.Remarks.SingularBTZMaximal`
states it for singular flat spacetimes (entry 0424). Do not write that the conjecture is proved before the author is told, nor without its
meaning of « globally hyperbolic »: « causal, with compact diamonds » in these files, « has a Cauchy surface » in `Causal.Remarks.SingularBTZMaximalPaper` (strict since DEC-384). `M₂` is no longer a hypothesis (entry 0425).
