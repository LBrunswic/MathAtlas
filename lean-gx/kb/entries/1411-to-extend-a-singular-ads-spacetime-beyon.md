---
id: 1411
title: To extend a singular AdS spacetime beyond a future BTZ-like line: take away a closed part of the line and glue near one of its points, GX.BTZExtension.exists_extension; the closed time-like curve comes from the line alone
kind: pattern
created: 2026-12-29
---
Found by T-bbs-three-lines-ccc. T-bbs-three-lines-ccc. GX/BBS/ThreeLinesCCC.lean. (1) A point whose link has type btzFuture is locally the static black hole AdSBTZSpace 0 ζ: exists_isBTZLine_of_btzFuture, then IsBTZLine.lineChart; exists_box gives neighbourhoods in the invariants x₀, y₁. (2) {t > y₂}/⟨γ₀⟩ (Quo ζ) contains the black hole without its lines (isIso_inQuo). With the whole line the gluing is not Hausdorff, by hand: a point of the horizon and the point of the line with the same y₁ are not separated. So take away F, closed, equal to the singular set near the point (Datum.t2Space, by t2Space_glue_iff). (3) What it does not show: that particles make closed curves. exists_extension has no particle in its hypotheses, and with F the whole singular set of the black hole the result has no singular point at all. An existence claim « a spacetime with these lines has a closed time-like curve » needs at least « connected »: a disjoint union with X₋₁ gives it for any lines.
