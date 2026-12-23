---
id: 1124
title: To compare how an element of Γ_p moves directions at p and points of ∂ℍ², use the slope B(v, m)/−B(v, p): LightlikeSides.slope
kind: pattern
created: 2026-12-23
---
Found by T-bbs-lightlike-two-sides. GX/BBS/HSLightlikeSides.lean. p light-like, m ⟂ p space-like. The slope of [cos t p + sin t w], 0 < t < π, is that of w (slope_arcPt), so one function serves the directions at p that enter ℍ² and ∂ℍ²₊ ∖ {p}, and no orientation of one against the other has to be proved. slope_le_iff reduces an inequality of slopes to the sign of an area form, which on a lift D of the directions is −κ sin(π(D s′ − D s)), κ > 0 (ArcData.cross); ArcData.slope_succ is the effect of the holonomy.
