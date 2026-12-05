---
id: 0891
title: To build an HS-chart at a singular point onto a tube of 𝔢(L), define the inverse map on ℝ 
kind: pattern
created: 2026-12-04
---
Found by T-bbs-wbh-apex. To build an HS-chart at a singular point onto a tube of 𝔢(L), define the inverse map on ℝ × ℝ with Int.fract and a clamped radius (ContinuousOn.comp_fract handles the seam), descend it through the quotient map (s, τ) ↦ [E s, τ] (GX.DSApex.isQuotientMap_mkE), and get openness from isOpenMap_restrict_of_isCompact on {ht ≤ ε} once the image of {ht < ε} is shown to be an explicit open set; the HS-iso is then checked on ℝ × [0, π] through GX.DSApex.eventually_mkE and a local cone chart GX.DSApex.exists_suspChart_at.
