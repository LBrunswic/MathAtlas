---
id: 1391
title: A Cauchy surface after all the interactions has a neighbourhood with particles only that no future causal curve leaves, S compact or not: GX.InteractionMaximal.exists_part; a curve that starts just before S meets it or stays in a compact set: exists_box
kind: pattern
created: 2026-12-29
---
Found by T-bbs-s6-clause-cauchy. GX/BBS/InteractionMaximal.lean. exists_part (b = true for the future, false for the past) asks HasClause and HasIsolatedInteractions, given by GX.InteractionClauseCauchy.hasClause_of_cauchy and HasParticleLines.hasIsolatedInteractions. It replaces the parts U of GX.InteractionExtension.IsExtensionData.of and exists_data_maximal, and the « the points before some interaction form a closed set » that a direct proof would ask. exists_box is on a Causality that is locally static with S sided (GX.SlicePushOff.IsSided): in a static chart at a point of S, S is a strict graph and the curve is under it. In an extension Y of M use U with what is not before S (exists_sidePiece): there is no I⁺ with interactions.
