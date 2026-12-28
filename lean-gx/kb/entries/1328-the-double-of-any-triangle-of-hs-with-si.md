---
id: 1328
title: The double of any triangle of HS² with sides on time-like planes: GX.HSTri.SideTriangle.double, on one fixed 𝕊²
kind: pattern
created: 2026-12-28
---
Found by T-bbs-s7-hs-triangle-double. GX/Lorentz/HSTriangle.lean. The space Dbl = 𝕊² carries barycentric coordinates that do not depend on the triangle, so no affine chart is chosen, and moving or negating the triangle is the identity map of the space (isIso_map, isIso_neg). Put a future vertex at the pole (exists_isPolar; for a past one take the antipodal triangle, neg): the whole double less the opposite side is then an open part of the suspension of coneApexCircle (2γ) (IsPolar.isIso_polar), which gives the apex link and the global comparison at once.
