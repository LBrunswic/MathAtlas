---
id: 1140
title: A circle contained in the photons is a component of the photons: HypDegreeLightlike.photonCircle_eq_component, eq_component_of_circle
kind: pattern
created: 2026-12-23
---
Found by T-bbs-hypdegree0-lightlike. GX/BBS/HSHypDegreeLightlike.lean. P a subset of a Hausdorff space, every point of P isolated in P or with a line chart (HasRealLineChart; IsSingularHSSurface.photonPart_isolated_or_line gives this if no photon has degree ≥ 4), Z ⊆ P homeomorphic to Circle: Z = connectedComponentIn P z for z ∈ Z, and Z ∈ nonisolatedComponents P. So « a circle of photons » can be stated as Z ⊆ A.photonPart and IsCircle Z. No invariance of domain: read a periodic covering of Z in the line chart, it is injective on an interval, so monotone, and its image is a neighbourhood (exists_open_of_circle).
