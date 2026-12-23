---
id: 1089
title: No de Sitter region lies between two isolated ends: RegionShapes.exists_regionOver gives the component of photons
kind: pattern
created: 2026-12-23
---
Found by T-bbs-ds-region-shapes. GX/BBS/HSRegionShapes.lean. Compact singular HS-surface, no photon of degree ≥ 4, no closed causal curve in T, every point of T ∩ A.sing BTZ-like: then frontier T contains some Z in nonisolatedComponents A.photonPart, and RegionOver A T Z b holds for some b, so T ∖ A.sing ≃ₜ Z × ℝ and T has at most one singular point (subsingleton_sing). Do not treat the case of two BTZ-like or extreme ends: it is empty, although the index formula allows it. Only the shape, annulus or disc (dsShape), needs Z ≃ₜ Circle. With a space-like point of degree 2 in T all this fails: the double of the kite has two BTZ-like points and no photon (kite_btz_needed). The local form not_futureEnd_near needs neither compactness nor causality.
