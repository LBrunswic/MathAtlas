---
id: 1395
title: HasClause is free in a singular AdS spacetime with a Cauchy surface whose singular lines near the interactions are particles: GX.InteractionClauseCauchy.hasClause_of_near, hasClause_of_cauchy
kind: pattern
created: 2026-12-29
---
Found by T-bbs-s6-clause-cauchy. GX/BBS/InteractionClauseCauchy.lean. HasClause: every causal curve that is only continuous at an interaction has there the clause of record (IsCurveV, DEC-269 (c)). Any Cauchy surface will do, compact or not, and no second countability is asked. HasParticlesNear concerns the lines near the interactions only; HasParticleLines gives it (hasParticlesNear_of_lines). Every theorem of GX.InteractionExtension and GX.InteractionMaximal with (hV : HasClause A) and a Cauchy surface of A takes hasClause_of_cauchy hM hP hS. The link is then compact (compactSpace_of_vertex: a point of a manifold has a compact neighbourhood) and causal (no_closed_curve_of_cauchy). With a tachyon, a photon or a BTZ-like line through the interaction nothing is known; by hand HasClause fails for the suspension of the torus of l.2162, which has no Cauchy surface.
