---
id: 0391
title: Two FutPast curves concatenate at any junction, singular lines included
kind: pattern
created: 2026-11-29
---
Found by T-bbs-s6-precausality; rewritten after T-bbs-cauchy-printed. Two FutPast curves with γ₁ 1 = γ₂ 0 concatenate at any junction, a point of a singular line included: GX.CauchyPrinted.isCurve_concat (GX/BBS/CauchyPrinted.lean), for R G_κ-invariant and transitive near the diagonal (IsLocTrans). Chains are then single curves in every structure: GX.CauchyPrinted.transGen_curveJoin_iff_all, and precausality_iff_curveJoin for κ ≤ 0. In a file which GX.BBS.CauchyPrinted imports, use chains (Relation.TransGen of GX.CurveJoin), or GX.SingularChartStructure.transGen_curveJoin_iff where no point is a line point.
