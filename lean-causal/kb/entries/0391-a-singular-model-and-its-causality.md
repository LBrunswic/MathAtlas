---
id: 0391
title: "A singular model with its causality: reuse the coordinates of `E₀`, read the relations at the line on curves regular at positive parameters; no past at a non-isolated set of points excludes tarentin"
kind: pattern
created: 2026-12-24
---
`Causal.Remarks.MisnerCone` (`cexemple:misner_tarentin`).

**A new singular model on `ℝ × ℂ`.** Reuse the coordinates, cones and segments of `Causal.E0` (`rad`, `Polar`, `axis`, `NullCone`,
`seg`) with new developments: `lift`, its inverse `unlift`, and the polar form of the cone (`nullCone_lift_iff`). Then follow
`Causal.Port.E0Causality`, `E0Strong`, `E0GXStructure` in that order.

**(b′) without a development across the line.** If a causal curve leaves the singular line at once and does not come back, a relation
from a point of the line is realised by a continuous curve which is causal in the regular part at positive parameters
(`Misner.le_iff_fromLine`, `lt_iff_fromLine`). A homeomorphism which respects the line and carries the relations of the regular parts
is then an isomorphism of spacetimes, the line included (`Misner.chartIso_of_regularPush`). Between two types of singular
point, exclude the charts by causality (`Misner.notMem_axis_of_isAEChart_massive`, `_e0`).

**The regular part does not determine the extension.** `Misner.slideCausality` agrees with the causality of the cone off the line, makes the
line causal, and is tarentin. So say which extension you take: here, the curves.

**No past and tarentin.** One isolated point `x` with `J⁻(x) = {x}` does not exclude tarentin (`Causal.no_past_not_enough`, a precausality). A
set of such points without isolated points does: another one is never in `J⁺(x)`
(`Causality.not_tarentin_of_no_past_accumulating`). Before you call « no past, hence not tarentin » a gap, look whether the text says
it of one point or of all of them.

**Gluing a polytope.** Give the quotient topology on `Quot`, prove that the gluing map onto the model is proper and compute its fibres
(`Misner.isProperMap_wedgeMap`, `wedge_fibre`); the homeomorphism, T2 and second countability follow.
