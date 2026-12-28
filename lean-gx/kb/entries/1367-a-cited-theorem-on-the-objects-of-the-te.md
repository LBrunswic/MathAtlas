---
id: 1367
title: A cited theorem on the objects of the text: one Prop that quantifies over all of them, with what can be proved left out of it
kind: pattern
created: 2026-12-28
---
Found by T-bbs-s7-pp-surface. GX.HyperbolicHolonomyInput (GX/BBS/SurfacePair.lean) speaks of all compact surfaces with a metric of the text, all base points and all holonomies, one clause for each textbook fact, each with its reference. It was a hypothesis of the theorems, and #print axioms does not show a hypothesis: say so in the header and in the row. (Proved since, GX.hyperbolicHolonomyInput in GX/BBS/SurfaceCyclic.lean; as the input is a Prop, removing it changed no statement.) Existence of the objects (holonomies, lengths, loops) is proved, not put in the input. Check each clause on the limit cases that its hypotheses allow: closed surfaces, disc, annulus.
