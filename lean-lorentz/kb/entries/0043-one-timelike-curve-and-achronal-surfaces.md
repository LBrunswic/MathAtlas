---
id: 0043
title: "Arguments with one timelike curve, and an achronal surface that is not acausal"
kind: pattern
created: 2026-12-23
---
- A smooth timelike curve without end point through a point, for a metric that is only continuous: take a smooth field in the time orientation (`TimeOrientation.exists_contDiffOn_isFutureTimelike`, finite dimension) and its maximal flow (`isPiecewiseTimelike_flow`, `not_isFutureEnd_flow`). No C² metric and no geodesic is needed.
- To show that a timelike curve from `S` does not leave `U`: `IsTimelikeCauchyOn.mapsTo_of_isAchronal`. The last part of the curve in `U`, continued in `U`, is inextendible, so it meets `S`, against the achronality.
- Cauchy surfaces by timelike curves, and achronal sets, pass to a metric with narrower cones, also on a smaller open set (`IsTimelikeCauchyOn.of_cones`, `isAchronal_of_cones`). For ETT's Cauchy surfaces one needs the nesting of inextensible curves, which is harder.
- « Timelike for the narrower cone is timelike for the wider one » follows from the inclusion of the causal cones (`IsLorentzForm.neg_of_causal`).
- A smooth test surface, achronal and not acausal: the graph of the primitive of a `ContDiffBump` (`rampData`); it is Cauchy in a band by `graph_isTimelikeCauchyOn`.
