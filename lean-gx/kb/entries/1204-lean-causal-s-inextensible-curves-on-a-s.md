---
id: 1204
title: lean-causal's inextensible curves on a singular κ-structure are the maximal causal curves of record: GX.InextensibleCurves.inextensible_iff
kind: pattern
created: 2026-12-23
---
Found by T-bbs-inextensible-curves. GX/BBS/InextensibleCurves.lean. For κ ≤ 0 and C.toPrecausality = A.precausality, with no hypothesis on the singular points: causalCurveIn_iff (C.CausalCurveIn ⊤ I c iff c, reparametrised by [0, 1], is A.IsCurve (KLe κ) on every segment of the interval I) and inextensible_iff. With no interaction, isCauchySurfaceFor_iff has no Causality on the right. To go from a lean-causal CurveOn over [0, 1] to A.IsCurve, use isCurve_iff_curveOn (every κ, R invariant, transitive near the diagonal, reflexive on X_κ). The curves are those of IsCurve, not of IsCurveV: at an interaction only continuity is asked.
