---
id: 1388
title: The type of a point of an 𝔼_{≥0}-manifold for papers/btz: GX.BTZType.HasType, GX.BTZType.IsEManifold; GX.IsXAManifold is narrower
kind: pattern
created: 2026-12-29
---
Found by T-btz-curation-general. GX/BTZ/PointTypes.lean. HasType α x: an open neighbourhood of x with an a.e. 𝔼-morphism into 𝔼_α that is an open embedding, for every real α ≥ 0. IsEManifold M A: every singular point has a type in A. No atlas is asked, so a regular 𝔼-manifold is one, and the regular part of M need not be covered by charts centred at singular points, as GX.IsXAManifold asks. At a singular point the types are those of the library's family (hasType_iff_hasXAType), so its results pass over. Local connectedness is not a hypothesis (IsEManifold.locallyConnectedSpace). « Embeds » must be open: half_embeds, the closed half-space, whose structure is a model for singular (G, X)-manifolds with boundary. Before marking a row of btz from a row of gx, compare the class of manifolds.
