---
id: 1352
title: To embed a neighbourhood of a ray of ℬ, less the line, in a quotient of a domain of AdS₃, use GX.existsUnique_isIsometricEmbedding_of_wedge
kind: pattern
created: 2026-12-28
---
Found by T-bbs-s7-pp-model. GX/BBS/AdSBTZRay.lean. Give f on GX.adsBTZWedge η m ε, a local isomorphism (SingularChartStructure.IsLocIso) with the orbits of adsBTZGamma ζ for fibres; the result is the field isom of GX.AdjoinLinesData for the piece GX.adsBTZRayPiece. η = −1 is the future line, 1 the past one; the half-line is ε tanh u < m, so for ε = −1 it is u > −artanh m. For any two local isomorphisms with the same fibres, the first one surjective: IsLocIso.existsUnique_isIsoEmbedding. To work on the quadric and not on the covering, use GX.adsBTZQuadClass, whose x₀ and y₁ are those of the point (GX.x₀_y₁_adsBTZQuadClass).
