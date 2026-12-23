---
id: 1086
title: Nearby leaves do not cross a small box twice when the half-leaf ends at a sink: RegionAnnulus.label_local, then exists_lineBox_of_label
kind: pattern
created: 2026-12-23
---
Found by T-bbs-ds-region-annulus (GX/BBS/HSRegionAnnulus.lean). label_local: M Hausdorff, the future half-leaf of p ends at a point with the sink property (RegionAnnulus.Sink), e a chart at p; then for q, q' near p with q →⁺ q', e q' is on the leaf of dS² of e q. Proof by induction on the arcs from p to a point y after which the half-leaves stay away from p: before y the half-leaf of q is close to that of p, which does not come back near p after its beginning, by ConvergesTo.eq_of_cycle and compactness. No hypothesis on closed causal curves, no label near the end. For the past apply it to the antipodal structure A.neg and −ε. To get a LineBox of GX.LineFoliation from it: a chart E ⇀ K × ℝ whose first component is any local label with « same label iff same q », K and B locally homeomorphic to ℝ, is enough (exists_lineBox_of_label, by exists_localHomeo_of_injOn, invariance of domain in dimension 1). For a component of the non-isolated photons local homeomorphy to ℝ is in photonPart_global_topology, without CompactOneManifoldInput.
