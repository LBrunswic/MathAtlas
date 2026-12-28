---
id: 1326
title: To adjoin singular points or lines to a spacetime, use GX.Adjoin, or GX.AdjoinLinesData for lines of ℬ
kind: pattern
created: 2026-12-28
---
Found by T-bbs-s7-pp-adjoin. GX/BBS/AdjoinLines.lean. Give M, the pieces N i and embeddings j i of their regular parts in M: GX.Adjoin builds the space for any (G, X), with sing_eq, t2Space_iff (an equivalence: what is left to prove is exactly that) and exists_homeomorph to recognise the result. For lines of ℬ, GX.AdjoinLinesData.printed gives everything from IsSeparated. Pieces that all map to one space are glued by GX.OverBase.glueData: the relation « equal, or same image » gives the cocycle with no case on the indices. FamilyGlueData wants its pieces in one universe: lift the small ones by GX.SingularChartStructure.ulift.
