---
id: 0750
title: GX.E0Spear.isCauchySurface_level is stated for X 
kind: pattern
created: 2026-12-04
---
Found by T-bbs-s6-ghtime-geroch. GX.E0Spear.isCauchySurface_level is stated for X : Type only although its proof is universe-free; lean-causal's universe-polymorphic Causal.Causality.IsCauchyTimeFunction.isCauchySurface_level lives in Causal.Flat.SplittingFull, whose olean is not built at lean-gx's pin, so ParticleGeroch inlines the argument. A candidate for lean-causal's core (Causal.Geroch) or for generalising the Spear lemma.
