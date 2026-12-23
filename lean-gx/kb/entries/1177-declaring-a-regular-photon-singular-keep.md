---
id: 1177
title: Declaring a regular photon singular keeps the hypotheses of the closed causal surfaces, other singular points or not: HyphypTachyon.surface_declareAt, regions_declareAt
kind: pattern
created: 2026-12-23
---
Found by T-bbs-hyphyp-tachyon. GX/BBS/HSHyphypTachyon.lean. Let σ ∉ A.sing, σ ∈ A.photonPart. If A is closed, connected, causal, IsPositiveGlue, with the points of S₂ of non-trivial holonomy, so is LeafExtended.declareAt A σ, with the same S₂ (surface_declareAt); it has the same regions and hypCompletion, and keeps the adjacent pairs (regions_declareAt). isApexLink_declareAt_iff: the links at the other points are the same; parts_declareAt holds for every regular σ, photon or not. HyphypRegular.parts_declareAt and LeafExtended.isSingularHSSurface_declareAt ask A.sing = ∅. The declared point has trivial holonomy: it tests that a hypothesis allows a singular point on C, not that it allows a light-like singularity of the paper.
