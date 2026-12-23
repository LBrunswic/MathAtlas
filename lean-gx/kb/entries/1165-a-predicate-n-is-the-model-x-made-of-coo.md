---
id: 1165
title: A predicate « N is the model X » made of coordinate systems with dense union does not characterise X: test it on an open part of N before naming it
kind: pattern
created: 2026-12-23
---
Found by T-bbs-ads-btz-metric. GX.IsStaticBTZ (GX/BBS/AdSBTZMetric.lean) asks for four charts with the metric (2) of [BTZ], dense union and one point of the horizon. It passes to every open U ⊆ N that contains the four images and one point of the horizon (compiled in lean-gx/campaign/T-bbs-ads-btz-metric/AUDIT-1.json, probe_weak, not in the library), so it holds on E/⟨γ₀⟩ with points of the horizon removed. The theorem is not weaker for it, because it names its space, the quotient of the whole of E. In general: state the property of a named space, say in the docstring what the predicate leaves open, and do not call the predicate a definition of X. Test: restrictOpens to an open dense part, with (Θ R).trans (U.openPartialHomeomorphSubtypeCoe h).symm.
